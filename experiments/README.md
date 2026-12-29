# When does partial order information save time?

**The general forest prototype lost all 36 main comparisons.** Its median
elapsed time ranged from 19.02 to 780.24 times that of the fastest conventional
single-core comparison method tested for each case. Specialized algorithms
sometimes saved time on sorted runs. Their gains depended on the cost of
comparisons, the input layout and what the consumer needed.

All measurements here concern forests, heaps, or sorted runs. The general DAG
algorithm in Theorem 1 has no benchmark in this supplement. The Lean proofs
and these experimental implementations are separate projects.

## What you can reproduce

From this directory, check the timing files and recompute the comparisons using
Python 3 and GNU coreutils.

```sh
(cd data && sha256sum -c SHA256SUMS)
python3 analyze.py
```

To repeat the controlled forest benchmark on Linux with GCC, Python 3 and
`taskset`, choose a new output file. The script pins one CPU, builds in
a temporary directory and checks the output against a sorted reference.
Use `CPU=6` before the command to request a specific available logical CPU.

```sh
bash run-forest.sh fresh.csv
python3 analyze.py --forest fresh.csv
```

The [benchmark sources](forest/) and [recorded trials](data/forest.csv)
cover the two shapes below. The remaining experiments include timing records
for reanalysis. Their workload generators, external input data and application
binaries are outside this supplement.

## Where the forest implementation spends time

Each input has 32,768 distinct keys. A request takes 128 labels, for 256
requests in all. Each method produces the batch boundaries and every label.
The timed section includes preprocessing, allocating the output buffer and
copying a 64-byte payload per label after computing all batches. Validation
runs afterwards. The table gives median thread CPU time in milliseconds
for three seeds and five measured repetitions per seed, after warm-up.

| Method in [bench.cpp](forest/bench.cpp) | Binary min-heap | 128 sorted chains |
| --- | ---: | ---: |
| `paper` · [forest prototype](forest/forest_core.hpp) with [soft heap](forest/kkzz.h) | 277.661 | 49.696 |
| `staged` · [staged selection](forest/engine.hpp) | 9.896 | 8.158 |
| `guarded` · [shape-dependent fast path](forest/no_soft.hpp) | 0.304 | 0.846 |
| `only_part` · always start with partitioning, same guard | 0.295 | 0.330 |
| `lazy` · partitioning without the guard | 0.293 | 0.323 |
| `nth` · recursive partitioning with all boundaries known | 0.880 | 0.665 |
| `heap` · repeated heap removal | 0.873 | 0.923 |
| `radix` · full sort on 32-bit keys | 0.186 | 0.178 |

The prototype builds auxiliary tournament nodes, makes repeated heap-selection
trials, filters candidates and repairs the affected paths. It retains
instrumentation. Staged selection changes the batch selection procedure.
The guarded variants try a fast path first and can rebuild the remaining
forest if they exceed their budget. No timed run triggered a rebuild.
The shape rule chose a heap of active roots for 128 chains. Forcing
partitioning won all 15 paired trials there. Radix sorting can inspect key
bytes, an operation unavailable in the comparison model.

The separate stress test exercises the guarded variants under adaptive
batch sizes, including signed integer extremes. The `paper` implementation
uses the number of items as its sentinel and requires distinct keys below
that value. Its timed inputs have negative keys.

## Would larger inputs close the gap?

In the [scaling experiment](data/scaling.csv), $s$ sorted streams have
$s$ records each and the consumer requests $s$ batches of size $s$.
A batch is determined by the $s$ prefix lengths taken from the remaining
streams. They sum to $s$, so there are at most $\binom{2s-1}{s-1}$ choices.
Thus $\log_2 M \le s\log_2\binom{2s-1}{s-1}<2s^2$ and Theorem 2 gives
linear total time in $n=s^2$ on this family.

| Records | Forest prototype (ms) | Best comparison method (ms) | Time ratio |
| ---: | ---: | ---: | ---: |
| 1,024 | 1.142 | 0.0076, packed merge | 151.15 |
| 65,536 | 89.040 | 0.785, packed merge | 113.46 |
| 1,048,576 | 1,651.903 | 13.145, packed merge | 125.67 |
| 4,194,304 | 7,353.806 | 90.300, recursive partitioning | 81.44 |

Ratios use unrounded medians. Only three timed trials were taken per method
at each size. The gap fluctuated, and these inputs establish no crossover.

## When sorted runs help

**File writing.** We simulated 260 already sorted pickup-zone partitions
of the 2,964,624 records in the [January 2024 NYC yellow taxi file](https://d37ci6vzurychx.cloudfront.net/trip-data/yellow_tripdata_2024-01.parquet).
The writer selects rows by pickup time with a unique tie-breaker. It writes
all 19 columns to Parquet, including compression and file close. The table
uses the same 26 requests for every method. It excludes loading the input,
creating sorted partitions and forcing data to disk.

| Seven paired repetitions per run | [Run 1](data/parquet1.csv) | [Run 2](data/parquet2.csv) |
| --- | ---: | ---: |
| Block selection on packed keys, median ms | 648.30 | 611.61 |
| GNU multisequence partition, median ms | 645.30 | 600.97 |
| Full radix sort, median ms | 781.82 | 761.30 |
| Block selection savings vs radix, median of paired percentages | 19.30% | 16.59% |

GNU partitioning obtained similar times. In a separate feedback run the
writer chose the next batch size from the last compressed size. Savings
against radix fell to 13.05% and 14.08% in the two runs. Sorting the input
into partitions solely for this step would introduce an extra cost.

**Costly comparisons.** We split 34,313 [GeoNames](https://www.geonames.org/)
place names into 128 random sorted runs and requested 16 batches of IDs.
A pair of tournament trees adjusted the tentative prefix lengths using
boundary comparisons. With direct ICU comparisons, it beat radix partitioning
that had to build collation keys in all nine trials of each run. With
collation keys cached, radix won all nine trials in each run. Both
[the first run](data/names1.csv) and [the repeat](data/names2.csv) used the
same inputs and trial order. Source data came from [cities15000](https://download.geonames.org/export/dump/cities15000.zip)
on 28 December 2026, using the ID, country code and name fields
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The benchmark
used ICU 78.3 with US English tertiary collation and the ID for ties.

**Overlap.** With 131,072 records, 128 streams and 16 batches, checking for
disjoint ranges before adjusting prefixes took 0.053 ms against 0.277 ms
for the best baseline when there were eight disjoint groups. Moving just one
key per stream into an adjacent group changed the times to 0.954 ms and
0.393 ms. See [streams](data/streams.csv) for the two layouts (`g=8` and
`g=-8`) and the [batch sweep](data/batches.csv) for the fully interleaved case.

**GPU.** At 1,048,576 records, an OpenCL pairwise merge on a Radeon RX 9070 XT
took [3.672 ms for 256 batches](data/paired.csv) against 1.735 ms for the
fastest measured single-core method. In a [separate high-batch sweep](data/crossover.csv)
with fresh seeds and a smaller CPU baseline set, it took 4.301 ms for 4,096
batches against 6.347 ms. GPU times include host transfers and synchronization
after initial setup. The GPU runs a full merge. The forest prototype runs
on the CPU.

## How to interpret the data

- The 36 primary cases comprise six [index builds](data/index.csv) from
  presorted word lists, eight [queue workloads](data/queue.csv), sixteen
  [sorted-stream workloads](data/streams.csv) and six [host-to-host trials](data/gpu.csv).
  The index metric starts after parsing and local sorting. The queue metric
  includes payload copies. The main sweep and the two-shape CPU benchmark
  are separate measurements with different timers.
- The [analysis script](analyze.py) selects the conventional comparison
  method with the smallest median in each case from its `BASE` set.
  This includes full sorting, merging, heap removal and partitioning where
  measured. Some baselines know every batch size in advance. The specialized
  comparisons explicitly add the range-aware merge or the two-tree method.
  Paired savings use the median of $1-t_A/t_B$ over matched repetitions.
  Negative savings mean method A took longer.
- The CPU was an AMD Ryzen 7 9700X. CPU methods used a single pinned thread
  on a machine with other work running. The controlled benchmark used GCC
  16.2.1 with `-O3 -DNDEBUG -march=native`. Results depend on workload,
  implementation and hardware. Repetitions on one dataset share the same input.
- OpenAI Codex developed the experimental implementations and analysis.
  The source bundle collects the controlled benchmark in one translation
  unit with local headers. The archived timings come from the original runs.
