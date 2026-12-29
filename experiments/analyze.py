#!/usr/bin/env python3
"""Summarize the archived trials or a new run of the forest benchmark."""
from collections import defaultdict
import csv
from itertools import product
from math import isfinite
from pathlib import Path
from statistics import median
import argparse

DATA = Path(__file__).resolve().parent / 'data'
BASE = set('merge tournament nth sort heap cuts loser packed cpu_nth cpu_merge cpu_multiseq cpu_packed'.split())


def require(ok, context):
    if not ok:
        raise ValueError(context)


def grouped(path, dimensions, metric, repeats, *, split_mode=False):
    """Map each workload and method to timings paired by seed and repetition."""
    groups = defaultdict(lambda: defaultdict(dict))
    with path.open(newline='') as f:
        for row in csv.DictReader(f):
            require(None not in row and None not in row.values(), path)
            if 'validation' in row:
                require(row['validation'] == 'ok', row)
            if 'checked' in row:
                require(row['checked'] == '1', row)
            rep = int(row.get('round', row.get('rep')))
            if rep == -1:  # OpenCL warm-up
                continue
            key = tuple(row[k] for k in dimensions.split())
            method = row.get('method', row.get('mode'))
            if split_mode:
                method = row['mode'] + '/' + method
            trial = (row.get('seed'), rep)
            samples = groups[key][method]
            t = float(row[metric]) / (1e6 if metric.endswith('ns') else 1)
            require(trial not in samples and isfinite(t) and t > 0, (path, row))
            samples[trial] = t
    require(groups, path)
    for key, methods in groups.items():
        trials = next(iter(methods.values())).keys()
        require(len(trials) == repeats and all(s.keys() == trials for s in methods.values()),
                (path, key, 'unpaired trials'))
    return groups


def ms(frame, method):
    return median(frame[method].values())


def fastest(frame, candidates):
    return min(set(frame).intersection(candidates), key=lambda k: (ms(frame, k), k))


def compare(frame, a, b):
    savings = [1 - x / frame[b][i] for i, x in frame[a].items()]
    wins = sum(x > 0 for x in savings)
    print(f'  {a} {ms(frame, a):.4f} ms vs {b} {ms(frame, b):.4f} ms'
          f'    wins {wins}/{len(savings)}    paired savings {100*median(savings):+.2f}%')


def forest(path):
    print('\nForest benchmark, median thread CPU time in ms')
    cases = grouped(path, 'shape n b batches', 'thread_ns', 15)
    expected = set('guarded heap lazy nth only_part paper radix staged'.split())
    require(set(cases) == {(s, '32768', '128', '256') for s in ('binary', 'chains128')}, path)
    for key, frame in cases.items():
        require(set(frame) == expected, (path, key))
        trials = set(product(('3109', '17389', '72901'), range(5)))
        require(frame['paper'].keys() == trials, key)
        print(key[0], ' '.join(f'{m}={ms(frame, m):.4f}' for m in sorted(frame)))
        compare(frame, 'only_part', 'guarded')
        compare(frame, 'only_part', 'radix')


def application_trials():
    print('Main sweep, CPU forest prototype against the fastest conventional comparison method')
    specs = [
        ('index', 'run_type shards', 'ready_ms', 9, 6),
        ('queue', 'shape policy n b bytes', 'total_ns', 9, 8),
        ('streams', 'n k q g', 'ns', 15, 16),
        ('gpu', 'n k q', 'wall_ms', 15, 6),
    ]
    ratios = []
    for name, dims, metric, n, count in specs:
        cases = grouped(DATA / (name + '.csv'), dims, metric, n)
        require(len(cases) == count, name)
        for key, frame in sorted(cases.items()):
            impl = 'forest' if name == 'index' else 'paper'
            ref = fastest(frame, BASE)
            ratio = ms(frame, impl) / ms(frame, ref)
            ratios.append(ratio)
            print(f'{name:<8} {" ".join(key):<32} {ms(frame, impl):9.3f} ms'
                  f'    {ref:<14} {ms(frame, ref):8.3f} ms    {ratio:7.2f}x')
        if name == 'streams':
            streams = cases
    print(f'Wins {sum(r < 1 for r in ratios)}/{len(ratios)},'
          f' ratios {min(ratios):.2f}x to {max(ratios):.2f}x')
    print('\nSorted streams, 131072 items, 128 streams, 16 batches')
    for g in ['1', '8', '-8']:
        frame = streams['131072', '128', '16', g]
        print('g =', g)
        compare(frame, 'dualseg', fastest(frame, BASE | {'packedseg'}))
    print('\nBatch count sweep, 131072 items')
    for key, frame in sorted(grouped(DATA / 'batches.csv', 'q', 'ns', 15).items(),
                             key=lambda x: int(x[0][0])):
        print('q =', key[0])
        compare(frame, 'dualseg', fastest(frame, BASE | {'packedseg'}))


def scaling():
    print('\nSquare scaling family, s runs of s items and s batches')
    cases = grouped(DATA / 'scaling.csv', 'n k q', 'ns', 3)
    require(len(cases) == 7, 'scaling')
    for key, frame in sorted(cases.items(), key=lambda x: int(x[0][0])):
        n, k, q = map(int, key)
        require(n == k*k and k == q, key)
        ref = fastest(frame, BASE)
        print(f'n={n:7} s={k:4}    paper {ms(frame, "paper"):.4f} ms'
              f'    {ref} {ms(frame, ref):.4f} ms    {ms(frame, "paper")/ms(frame, ref):.2f}x')


def accelerator():
    print('\nHost-to-host GPU merge vs fastest measured single-core comparison method')
    for suite, n, groups in [('paired', 15, 16), ('crossover', 25, 8)]:
        cases = grouped(DATA / (suite + '.csv'), 'n k q', 'wall_ms', n)
        require(len(cases) == groups, suite)
        for key, frame in sorted(cases.items(), key=lambda x: tuple(map(int, x[0]))):
            print(suite, 'n, k, q =', *key)
            compare(frame, 'gpu_merge', fastest(frame, BASE | {'cpu_dual'}))


def sorted_runs():
    for run in ['1', '2']:
        print('\nParquet writer, run', run)
        path = DATA / f'parquet{run}.csv'
        # Replay and feedback use different numbers of repetitions.
        with path.open(newline='') as f:
            writers = defaultdict(lambda: defaultdict(dict))
            for row in csv.DictReader(f):
                sample = writers[row['setting']][row['method']]
                rep, t = int(row['rep']), int(row['total_ns'])
                require(rep not in sample and t > 0, (path, row))
                sample[rep] = t / 1e6
        for mode, n in [('replay', 7), ('feedback', 5)]:
            print(mode)
            frame = writers[mode]
            for m in ['packed', 'gnu', 'radix']:
                require(frame[m].keys() == set(range(n)), (mode, m))
            compare(frame, 'packed', 'radix')
            compare(frame, 'packed', 'gnu')
        print('Place names, 128 random runs and 16 batches, run', run)
        names = grouped(DATA / f'names{run}.csv', 'shape buckets', 'cpu_ns', 9, split_mode=True)
        frame = names['128', '16']
        compare(frame, 'icu/quota', 'build/partial')
        compare(frame, 'cache/quota', 'cache/partial')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--forest', type=Path, help='only analyze a fresh benchmark CSV')
    args = p.parse_args()
    if args.forest:
        forest(args.forest)
        return
    application_trials()
    forest(DATA / 'forest.csv')
    scaling()
    accelerator()
    sorted_runs()


if __name__ == '__main__':
    main()
