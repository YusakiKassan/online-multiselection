#include "forest_core.hpp"
#include "no_soft.hpp"
#include <array>
#include <chrono>
#include <ctime>
#include <random>
#include <set>
#include <iostream>
#include <stdexcept>
#include <string>
#include <sched.h>
using namespace std;
using Ids = vector<int>;
using Word = uint64_t;
using prefix_guard::label;
using prefix_guard::pack;
using Clock = chrono::steady_clock;
using Payload = array<uint64_t, 8>;
struct Test {
    string shape, policy;
    int n, b;
};
const vector<Test> tests{{"binary", "fixed", 32768, 128},    {"binary", "fixed", 131072, 128},
                         {"binary", "fixed", 32768, 1},      {"binary", "fixed", 32768, 4096},
                         {"binary", "irregular", 32768, 0},  {"chain", "fixed", 32768, 128},
                         {"chains128", "fixed", 32768, 128}, {"roots", "fixed", 32768, 128},
                         {"random", "irregular", 32768, 0},  {"star", "fixed", 32768, 4096},
                         {"comb", "mixed", 32768, 0},        {"killer", "cross", 8192, 0},
                         {"reverse", "huge", 8192, 4096}};
struct Input {
    Ids p, key, batch, truth;
    vector<Payload> data;
};
static Ids ids(int n) {
    Ids a(n);
    iota(a.begin(), a.end(), 0);
    return a;
}
static void check(bool x, const string &what) {
    if (!x)
        throw runtime_error(what);
}
static Input make_case(Test t, int seed) {
    Input d;
    mt19937 gen(seed);
    int n = t.n;
    d.p.assign(n, -1);
    set<int> used;
    while (int(d.key.size()) < n) {
        int v = -1 - int(gen() & 0x7fffffffU);
        if (used.insert(v).second)
            d.key.push_back(v);
    }
    auto order = ids(n);
    if (t.shape == "binary") {
        make_heap(d.key.begin(), d.key.end(), greater<int>());
        for (int i = 1; i < n; ++i)
            d.p[i] = (i - 1) / 2;
    } else if (t.shape == "chain" || t.shape == "random" || t.shape == "comb") {
        sort(order.begin(), order.end(), [&](int i, int j) { return d.key[i] < d.key[j]; });
        for (int i = 1; i < n; ++i) {
            if (t.shape == "chain")
                d.p[order[i]] = order[i - 1];
            if (t.shape == "random" && gen() % 13)
                d.p[order[i]] = order[gen() % i];
            if (t.shape == "comb")
                d.p[order[i]] = order[(i - 1) & ~1];
        }
    } else if (t.shape == "star") {
        int r = min_element(d.key.begin(), d.key.end()) - d.key.begin();
        fill(d.p.begin(), d.p.end(), r);
        d.p[r] = -1;
    } else if (t.shape == "chains128") {
        int m = n / 128;
        for (int v = 0; v < n; v += m) {
            sort(d.key.begin() + v, d.key.begin() + v + m);
            for (int j = 1; j < m; ++j)
                d.p[v + j] = v + j - 1;
        }
    } else if (t.shape == "killer") {
        // Simulate the exact partition swaps when each of the first 64
        // chosen pivots is the remaining minimum, then realize those ranks.
        for (int l = 0; l < 64; ++l) {
            int r = n, mid = l + (r - l) / 2;
            swap(order[mid], order[r - 1]);
            for (int i = l; i < r - 1; ++i)
                swap(order[i], order[l]);
            swap(order[l], order[r - 1]);
        }
        auto values = d.key;
        sort(values.begin(), values.end());
        for (int i = 0; i < n; ++i) {
            d.key[order[i]] = values[i];
            if (i)
                d.p[order[i]] = order[(i - 1) / 2];
        }
    } else if (t.shape == "reverse") {
        sort(d.key.begin(), d.key.end(), greater<int>());
    } else
        check(t.shape == "roots", "unknown distribution");
    if (t.policy == "irregular") {
        int left = n;
        while (left) {
            unsigned exponent = gen() % 13;
            int b = min(left, 1 + int(gen() % (1u << exponent)));
            d.batch.push_back(b);
            left -= b;
        }
    } else if (t.policy == "cross")
        d.batch = {7, 11, 5, 31, n - 54};
    else if (t.policy == "mixed") {
        for (int at = 0; at < n; at += 256) {
            d.batch.push_back(128);
            d.batch.insert(d.batch.end(), 128, 1);
        }
    } else
        d.batch.assign(n / t.b, t.b);
    for (int i = 0; i < n; ++i)
        check(d.key[i] < 0 && (d.p[i] < 0 || d.key[d.p[i]] < d.key[i]), "forest");
    check(accumulate(d.batch.begin(), d.batch.end(), 0) == n, "widths");
    sort(order.begin(), order.end(), [&](int i, int j) { return d.key[i] < d.key[j]; });
    d.truth.resize(n);
    int at = 0;
    for (int j = 0; j < int(d.batch.size()); ++j)
        for (int i = 0; i < d.batch[j]; ++i)
            d.truth[order[at++]] = j;
    d.data.resize(n);
    for (auto &row : d.data)
        for (auto &x : row)
            x = (uint64_t(gen()) << 32) | gen();
    return d;
}
struct Result {
    Ids order, off;
    prefix_guard::Batcher::Counts log;
};
static void recursive_nth(vector<Word> &a, const Ids &prefix, int l, int r) {
    if (r - l <= 1)
        return;
    int mid = (l + r) / 2;
    nth_element(a.begin() + prefix[l], a.begin() + prefix[mid], a.begin() + prefix[r]);
    recursive_nth(a, prefix, l, mid);
    recursive_nth(a, prefix, mid, r);
}
static void solve(const Input &x, const string &method, bool direct_heap, Result &z) {
    const int n = x.p.size();
    if (method == "guarded" || method == "only_part") {
        prefix_guard::Batcher alg(x.p, x.key, 32, method == "only_part" ? 0 : 2);
        z.off.push_back(0);
        for (int b : x.batch) {
            alg.take(b);
            z.off.push_back(alg.output.size());
        }
        z.log = alg.log;
        z.order = move(alg.output);
        return;
    }
    z.order.reserve(n);
    z.off.push_back(0);
    if (method == "paper") {
        Stats stat;
        Forest f(x.p, x.key, stat);
        for (int b : x.batch) {
            auto out = f.take(b);
            z.order.insert(z.order.end(), out.begin(), out.end());
            z.off.push_back(z.order.size());
        }
    } else if (method == "staged") {
        staged::Selector f(x.p, x.key);
        for (int b : x.batch) {
            auto out = f.take(b);
            z.order.insert(z.order.end(), out.begin(), out.end());
            z.off.push_back(z.order.size());
        }
    } else if (method == "walk") {
        int v = -1;
        Ids next(n, -1);
        for (int i = 0; i < n; ++i) {
            int p = x.p[i];
            if (p < 0) {
                if (v >= 0)
                    throw logic_error("second root");
                v = i;
            } else {
                if (next[p] >= 0)
                    throw logic_error("branch");
                next[p] = i;
            }
        }
        for (int b : x.batch) {
            while (b--) {
                z.order.push_back(v);
                v = next[v];
            }
            z.off.push_back(z.order.size());
        }
    } else {
        vector<Word> a;
        a.reserve(n);
        for (int i = 0; i < n; ++i)
            a.push_back(pack(x.key[i], i));
        if (method != "lazy")
            for (int b : x.batch)
                z.off.push_back(z.off.back() + b);
        if (method == "lazy") {
            // Same scan and pivot policy as the guarded partition,
            // with no work limit or forest restart. Online boundaries.
            z.off.resize(1);
            Ids ends{n};
            int pos = 0;
            for (int b : x.batch) {
                int stop = pos + b;
                while (pos < stop) {
                    int r = ends.back();
                    ends.pop_back();
                    if (r <= stop) {
                        do {
                            z.order.push_back(label(a[pos++]));
                        } while (pos < r);
                        continue;
                    }
                    int mid = pos + (r - pos) / 2;
                    Word pivot = a[mid];
                    swap(a[mid], a[r - 1]);
                    int idx = pos;
                    for (int i = pos; i < r - 1; ++i) {
                        Word v = a[i];
                        a[i] = a[idx];
                        a[idx] = v;
                        idx += v < pivot;
                    }
                    swap(a[idx], a[r - 1]);
                    if (idx + 1 < r)
                        ends.push_back(r);
                    ends.push_back(idx + 1);
                    if (pos < idx)
                        ends.push_back(idx);
                }
                z.off.push_back(pos);
            }
            return;
        }
        if (method == "heap") {
            if (!direct_heap)
                make_heap(a.begin(), a.end(), greater<Word>());
            while (!a.empty()) {
                pop_heap(a.begin(), a.end(), greater<Word>());
                z.order.push_back(label(a.back()));
                a.pop_back();
            }
            return;
        }
        if (method == "nth")
            recursive_nth(a, z.off, 0, int(x.batch.size()));
        else if (method == "sort")
            sort(a.begin(), a.end());
        else if (method == "radix") {
            vector<Word> target(n);
            for (int shift = 32; shift < 64; shift += 8) {
                int at[256] = {};
                for (auto v : a)
                    ++at[(v >> shift) & 255];
                int prior = 0;
                for (auto &x : at) {
                    int y = x;
                    x = prior;
                    prior += y;
                }
                for (auto v : a)
                    target[at[(v >> shift) & 255]++] = v;
                a.swap(target);
            }
        } else
            throw runtime_error("unknown method");
        for (auto w : a)
            z.order.push_back(label(w));
    }
}
static long long ns(Clock::time_point a, Clock::time_point b) {
    return chrono::duration_cast<chrono::nanoseconds>(b - a).count();
}
static long long thread_clock() {
    timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t))
        throw runtime_error("CPU timer");
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}
static void bench(const Test &t, const Input &x, const string &mode, int seed, int rep, int ord) {
    int cpu = sched_getcpu();
    auto cpu0 = thread_clock();
    auto start = Clock::now();
    Result z;
    solve(x, mode, t.shape == "binary", z);
    auto mid = Clock::now();
    unique_ptr<Payload[]> output(new Payload[t.n]);
    for (int i = 0; i < t.n; ++i)
        output[i] = x.data[z.order[i]];
    auto finish = Clock::now();
    auto cpu1 = thread_clock();
    check(cpu == sched_getcpu(), "pin CPU");
    check(z.order.size() == x.p.size() && z.off.size() == x.batch.size() + 1, "output lengths");
    vector<uint8_t> seen(t.n);
    for (int j = 0; j < int(x.batch.size()); ++j) {
        check(z.off[j + 1] == z.off[j] + x.batch[j], "batch length");
        for (int i = z.off[j]; i < z.off[j + 1]; ++i) {
            int v = z.order[i];
            check(v >= 0 && v < t.n && !seen[v] && x.truth[v] == j && output[i] == x.data[v],
                  "bad result " + mode);
            seen[v] = 1;
        }
    }
    const auto &l = z.log;
    if (rep >= 0) {
        cout << t.shape << ',' << t.policy << ',' << t.n << ',' << t.b << ',' << x.batch.size()
             << ',' << seed << ',' << rep << ',' << ord << ',' << cpu << ',' << mode << ','
             << ns(start, mid) << ',' << ns(mid, finish) << ',' << ns(start, finish) << ','
             << cpu1 - cpu0 << ',' << l.restarts << ',' << l.spent << ',' << l.earned << ','
             << l.queue << ',' << l.suffix_calls << '\n';
    }
}
static void stress() {
    mt19937 rng(1729);
    long long runs = 0, batches = 0, restarts = 0;
    for (int i = 0; i < 400; ++i) {
        int n = i == 0 ? 1 : 2 + int(rng() % 8192);
        auto ord = ids(n);
        shuffle(ord.begin(), ord.end(), rng);
        Ids p(n, -1), key(n);
        for (int j = 0; j < n; ++j) {
            key[ord[j]] = j == 0 ? INT32_MIN : (j == n - 1 ? INT32_MAX : j - 100);
            if (j && rng() % 5)
                p[ord[j]] = ord[rng() % j];
        }
        for (int mode : {0, 1, 2})
            for (int cap : {0, 1, 32}) {
                prefix_guard::Batcher alg(p, key, cap, mode);
                int at = 0;
                while (at < n) {
                    int b = min(n - at, at ? 1 + (alg.output.back() + 31 * i) % 423 : 1 + i % 117);
                    alg.take(b);
                    auto copy = Ids(alg.output.begin() + at, alg.output.end());
                    sort(copy.begin(), copy.end(), [&](int l, int r) { return key[l] < key[r]; });
                    if (int(copy.size()) != b || !equal(copy.begin(), copy.end(), ord.begin() + at))
                        throw runtime_error("bad adaptive output");
                    at += b;
                    ++batches;
                }
                restarts += alg.log.restarts;
                ++runs;
            }
    }
    cout << "PASS standalone, arbitrary signed keys including limits, runs " << runs
         << ", adaptive batches " << batches << ", restarts " << restarts << '\n';
}
int main(int argc, char **argv) {
    if (argc == 2 && string(argv[1]) == "stress") {
        stress();
        return 0;
    }
    cout << "shape,policy,n,b,batches,seed,rep,order,cpu,mode,algo_ns,copy_ns,total_ns,thread_ns,"
            "restarts,spent,earned,queue,suffix_calls\n";
    for (auto t : tests) {
        if (t.n != 32768 || t.b != 128 || (t.shape != "binary" && t.shape != "chains128"))
            continue;
        vector<string> names = {"paper", "staged", "guarded", "only_part",
                                "heap",  "lazy",   "nth",     "radix"};
        if (t.shape == "chain")
            names.push_back("walk");
        for (int seed : {3109, 17389, 72901}) {
            mt19937 rng(seed ^ t.n ^ t.b);
            auto d = make_case(t, seed);
            for (int rep = -1; rep < 5; ++rep) {
                shuffle(names.begin(), names.end(), rng);
                for (int j = 0; j < int(names.size()); ++j)
                    bench(t, d, names[j], seed, rep, j);
                cout.flush();
            }
        }
    }
}
