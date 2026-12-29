// C++17. Exact batching of a forest of known heap-ordered keys.
// The sentinel is n, so this benchmark requires distinct keys below n.
// Timed inputs use negative signed keys. The test oracle is in bench.cpp.
#include "kkzz.h"
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
using namespace std;

struct Stats : kkzz::Stats {
    long long instances = 0, vertices = 0, batches = 0, recomputed = 0, cmps = 0;
    double nd = 0, max_req_ratio = 0, max_cmp_ratio = 0;
    void report(const string &name) const {
        cout << name << " cases=" << instances << " n_total=" << vertices << " batches=" << batches
             << " trials=" << trials << " sumK=" << requests << " inserts=" << inserted
             << " prunes=" << pruned << " corruptions=" << corrupted << " recomputed=" << recomputed
             << " three_way=" << cmps << fixed << setprecision(3) << " n+D=" << nd
             << " max_sumK/(n+D)=" << max_req_ratio << " max_comparisons/(n+D)=" << max_cmp_ratio
             << '\n';
    }
};

// Immutable true keys and structural copies. Larger IDs first on ties.
// All virtual copies are built bottom up.
struct Node {
    int key, left = -1, right = -1, parent = -1, removed = 0;
    bool dirty = false;
};
struct Less {
    const vector<Node> &node;
    Stats &s;
    bool operator()(int i, int j) const {
        ++s.cmps;
        return node[i].key == node[j].key ? i > j : node[i].key < node[j].key;
    }
};

struct Forest {
    int n, root, left;
    Stats &s;
    vector<Node> node;
    vector<int> slot, sub, lev;
    Less lt;
    void recompute(int i) {
        int l = node[i].left, r = node[i].right;
        if (l < 0) {
            assert(r < 0);
            node[i].key = n;
            return;
        }
        int best = (r < 0 || lt(l, r)) ? l : r;
        node[i].key = node[best].key;
    }
    int add(int l, int r = -1) {
        int i = int(node.size());
        node.push_back(Node{n, l, r});
        if (l >= n)
            node[l].parent = i;
        if (r >= n)
            node[r].parent = i;
        recompute(i);
        return i;
    }
    int build(const vector<int> &group, int lo, int hi) {
        if (lo + 1 == hi)
            return group[lo];
        int mid = (lo + hi) / 2;
        int l = build(group, lo, mid), r = build(group, mid, hi);
        return add(l, r);
    }
    Forest(const vector<int> &par, const vector<int> &key, Stats &st)
        : n(int(par.size())), root(-1), left(n), s(st), slot(n, -1), sub(n, 1), lev(n),
          lt{node, s} {
        assert(n > 0);
        node.reserve(4 * n);
        vector<vector<int>> child(n);
        vector<int> order;
        for (int v = 0; v < n; ++v) {
            node.push_back(Node{key[v]});
            if (par[v] < 0)
                order.push_back(v);
            else
                child[par[v]].push_back(v);
        }
        for (int i = 0; i < int(order.size()); ++i) {
            int v = order[i];
            for (int w : child[v])
                order.push_back(w);
        }
        assert(int(order.size()) == n);
        for (int i = n - 1; i >= 0; --i) {
            int v = order[i];
            if (par[v] >= 0)
                sub[par[v]] += sub[v];
        }
        vector<int> table(n + 1);
        int j = 0;
        for (int t = n; t >= 1; --t) {
            while ((1LL << j) * t < n)
                ++j;
            table[t] = j;
        }
        vector<vector<int>> levels(j + 1);
        for (int v = 0; v < n; ++v)
            lev[v] = table[sub[v]];
        for (int v = 0; v < n; ++v)
            if (par[v] >= 0 && lev[v] == lev[par[v]]) {
                assert(node[par[v]].left < 0);
                node[par[v]].left = v;
            }
        for (int v = 0; v < n; ++v)
            if (par[v] < 0 || lev[v] != lev[par[v]]) {
                int i = add(v);
                levels[lev[v]].push_back(i);
                for (int u = v; u >= 0; u = node[u].left)
                    slot[u] = i;
            }
        for (; j >= 0; --j)
            if (!levels[j].empty()) {
                int p = int(levels[j].size());
                assert(p <= (1LL << j));
                root = add(build(levels[j], 0, p), root);
            }
    }
    int repair(int v) {
        if (v < n || !node[v].dirty)
            return 0;
        int used = 1;
        used += repair(node[v].left);
        used += repair(node[v].right);
        recompute(v);
        node[v].dirty = false;
        return used;
    }
    vector<int> take(int b) {
        assert(b > 0 && b <= left);
        int cap = int(node.size()) - n + left;
        vector<int> real;
        int total = 0;
        auto kids = [&](int i) { return pair<int, int>{node[i].left, node[i].right}; };
        for (int k = b;; k = min(cap, k * 2)) {
            auto candidates = kkzz::select(root, k, lt, kids, s);
            total += k;
            real.clear();
            for (int v : candidates)
                if (v < n)
                    real.push_back(v);
            if (int(real.size()) >= b)
                break;
            assert(k < cap);
        }
        kkzz::keep(real, b, lt);
        vector<int> touched;
        int marked = 0;
        for (int v : real) {
            int i = slot[v];
            assert(i >= n);
            if (node[i].removed++ == 0) {
                touched.push_back(i);
                for (; i >= 0 && !node[i].dirty; i = node[i].parent) {
                    node[i].dirty = true;
                    ++marked;
                }
            }
        }
        // All virtual minima on touched paths precede the last answer.
        // Every other virtual node comes later.
        assert(total <= 4 * (b + marked));
        for (int v : touched) {
            while (node[v].removed) {
                int w = node[v].left;
                assert(w >= 0 && w < n);
                node[v].left = node[w].left;
                --node[v].removed;
            }
        }
        int repaired = repair(root);
        assert(repaired == marked);
        s.recomputed += repaired;
        left -= b;
        ++s.batches;
        return real;
    }
};
