// C++17. Deterministic online batching of a heap-ordered forest.
// Keys are distinct.  Vertex labels are 0..n-1, -1 is a null reference.
// No soft heap, no general heap-select black box, no heuristic fallback.
#pragma once
#include <algorithm>
#include <cassert>
#include <numeric>
#include <vector>
#include <utility>

namespace staged {
using std::vector;
// Deterministic linear selection. The cumulative fast-pivot scan budget
// includes every iteration; on expiry all remaining pivots use BFPRT.
template <class Less> void partition(int *a, int n, int k, Less less, long long budget) {
    for (;;) {
        if (n <= 24) {
            std::sort(a, a + n, less);
            return;
        }
        int p;
        if (budget >= n) {
            budget -= n;
            int x = a[0], y = a[n / 2], z = a[n - 1];
            if (less(y, x))
                std::swap(y, x);
            if (less(z, y))
                y = z;
            p = less(y, x) ? x : y;
        } else {
            budget = 0;
            int m = 0;
            for (int i = 0; i < n; i += 5) {
                int j = std::min(i + 5, n);
                std::sort(a + i, a + j, less);
                std::swap(a[m++], a[i + (j - i) / 2]);
            }
            partition(a, m, m / 2, less, 0);
            p = a[m / 2];
        }
        // All elements are distinct. Find pivot position simultaneously.
        int i = 0, j = n - 1;
        while (i <= j) {
            while (i <= j && less(a[i], p))
                ++i;
            while (i <= j && less(p, a[j]))
                --j;
            if (i <= j) {
                std::swap(a[i], a[j]);
                ++i;
                --j;
            }
        }
        if (k <= j)
            n = j + 1;
        else if (k >= i) {
            a += i;
            k -= i;
            n -= i;
        } else
            return;
    }
}
template <class Less> void trim(vector<int> &a, int k, Less less) {
    if (k < int(a.size())) {
        assert(k >= 1);
        partition(a.data(), int(a.size()), k - 1, less, 4LL * a.size());
        a.resize(k);
    }
}
struct PhaseStats {
    long long small = 0, phases = 0, doublings = 0, probes = 0, sampled = 0, deep = 0, replaced = 0;
    long long partial = 0, row_calls = 0, head_prunes = 0, repairs = 0;
};
struct Selector {
    // depth j, tree leaves are permanent row slots
    struct Level {
        vector<int> rows, tree;
        vector<unsigned char> dirty;
        int base = 1, mass = 0;
    };
    struct Row {
        int j, leaf, cur, end;
    };
    struct Block {
        int row, start, len;
    }; // common stride stored in caller
    struct Group {
        int lo, hi, mass, want, edge = -1;
        vector<int> sample;
    };
    const vector<int> &key;
    int n, H, left;
    vector<Level> level;
    vector<int> suffix, flat, which, pair_count, claimed;
    vector<Row> row;
    PhaseStats stats;
    static int lgup(int m) {
        int h = 0;
        while ((1LL << h) < m)
            ++h;
        return h;
    }
    bool lt(int a, int b) const { return b < 0 ? a >= 0 : a >= 0 && key[a] < key[b]; }
    int best(int a, int b) const { return lt(a, b) ? a : b; }
    int head(int r) const {
        auto z = row[r];
        return z.cur < z.end ? flat[z.cur] : -1;
    }
    explicit Selector(const vector<int> &par, const vector<int> &values)
        : key(values), n(int(par.size())), H(lgup(n)), left(n), level(H + 1), suffix(H + 2, -1),
          which(n) {
        assert(n >= 1 && n == int(key.size()));
        // Use child lists for an arbitrary, not necessarily topological labelling.
        vector<int> first(n, -1), next(n, -1), order, sz(n, 1), lev(n), continuation(n, -1),
            logn(n + 1);
        order.reserve(n);
        flat.reserve(n);
        for (int v = 0; v < n; ++v) {
            if (par[v] < 0)
                order.push_back(v);
            else {
                int u = par[v];
                assert(lt(u, v));
                next[v] = first[u];
                first[u] = v;
            }
        }
        for (int i = 0; i < int(order.size()); ++i)
            for (int v = first[order[i]]; v >= 0; v = next[v])
                order.push_back(v);
        assert(int(order.size()) == n);
        for (int i = n - 1; i >= 0; --i) {
            int v = order[i];
            if (par[v] >= 0)
                sz[par[v]] += sz[v];
        }
        int h = 0;
        for (int s = n; s >= 1; --s) {
            while ((1LL << h) * s < n)
                ++h;
            logn[s] = h;
        }
        for (int v = 0; v < n; ++v)
            lev[v] = logn[sz[v]];
        for (int v = 0; v < n; ++v)
            if (par[v] >= 0 && lev[v] == lev[par[v]]) {
                assert(continuation[par[v]] < 0);
                continuation[par[v]] = v;
            }
        for (int v = 0; v < n; ++v)
            if (par[v] < 0 || lev[v] != lev[par[v]]) {
                int r = int(row.size()), pos = int(flat.size()), j = lev[v];
                for (int u = v; u >= 0; u = continuation[u]) {
                    flat.push_back(u);
                    which[u] = r;
                }
                row.push_back({j, 0, pos, int(flat.size())});
                level[j].mass += int(flat.size()) - pos;
                level[j].rows.push_back(r);
            }
        pair_count.resize(row.size());
        claimed.resize(row.size());
        for (int j = H; j >= 0; --j) {
            auto &z = level[j];
            while (z.base < int(z.rows.size()))
                z.base *= 2;
            z.tree.assign(2 * z.base, -1);
            z.dirty.resize(2 * z.base);
            int p = z.base;
            for (int r : z.rows) {
                row[r].leaf = p;
                z.tree[p++] = head(r);
            }
            for (int i = z.base - 1; i >= 1; --i)
                z.tree[i] = best(z.tree[2 * i], z.tree[2 * i + 1]);
            suffix[j] = best(z.tree[1], suffix[j + 1]);
        }
    }
    // Exactly one current minimum from the levels starting at lo.
    int pop(int lo) {
        int win = suffix[lo];
        assert(win >= 0);
        int r = which[win];
        auto &span = row[r];
        auto &z = level[span.j];
        ++span.cur;
        --z.mass;
        int i = span.leaf;
        z.tree[i] = head(r);
        while ((i /= 2) > 0)
            z.tree[i] = best(z.tree[2 * i], z.tree[2 * i + 1]);
        for (int j = span.j; j >= 0; --j)
            suffix[j] = best(level[j].tree[1], suffix[j + 1]);
        return win;
    }
    int repair(Level &z, int i) {
        if (!z.dirty[i])
            return z.tree[i];
        z.dirty[i] = 0;
        ++stats.repairs;
        return z.tree[i] = best(repair(z, 2 * i), repair(z, 2 * i + 1));
    }
    void advance(const vector<int> &taken, int high) {
        vector<int> hit;
        for (int v : taken) {
            int r = which[v];
            if (!claimed[r]++)
                hit.push_back(r);
        }
        for (int r : hit) {
            auto &a = row[r];
            auto &z = level[a.j];
            z.mass -= claimed[r];
            a.cur += claimed[r];
            claimed[r] = 0;
            assert(a.cur <= a.end);
            z.tree[a.leaf] = head(r);
            for (int i = a.leaf / 2; i && !z.dirty[i]; i /= 2)
                z.dirty[i] = 1;
        }
        for (int j = high; j >= 0; --j)
            suffix[j] = best(repair(level[j], 1), suffix[j + 1]);
    }
    // Keep at most t disjoint tournament subtrees at each depth.
    void heads(int j, int t, vector<Block> &out) {
        const auto &z = level[j];
        auto emit = [&](int r) {
            auto a = row[r];
            if (a.cur < a.end)
                out.push_back({r, a.cur, a.end - a.cur});
        };
        if (int(z.rows.size()) <= 2 * t) {
            for (int r : z.rows)
                emit(r);
            return;
        }
        if (z.mass == 0)
            return;
        vector<int> curr{1}, next;
        while (curr[0] < z.base) {
            next.clear();
            for (int p : curr)
                for (int x = 2 * p; x <= 2 * p + 1; ++x)
                    if (z.tree[x] >= 0)
                        next.push_back(x);
            if (int(next.size()) > t)
                ++stats.head_prunes;
            trim(next, t, [&](int a, int b) { return lt(z.tree[a], z.tree[b]); });
            curr.swap(next);
        }
        for (int i : curr)
            emit(which[z.tree[i]]);
    }
    // Select k positions in a collection of rows with a common stride.
    // The recursive instances use disjoint scratch marks in time.
    vector<int> pick(const vector<Block> &rows, int k, int stride) {
        ++stats.row_calls;
        assert(k > 0);
        auto cmp = [&](int a, int b) { return lt(flat[a], flat[b]); };
        if (k == 1) {
            int v = rows[0].start;
            for (auto r : rows)
                if (cmp(r.start, v))
                    v = r.start;
            return {v};
        }
        int total = 0;
        for (auto r : rows)
            total += r.len;
        assert(k <= total);
        vector<int> res;
        if (rows.size() == 1 || total <= k + int(rows.size())) {
            res.reserve(rows.size() == 1 ? k : total);
            for (auto r : rows)
                for (int i = 0; i < std::min(k, r.len); ++i)
                    res.push_back(r.start + i * stride);
            trim(res, k, cmp);
            return res;
        }
        // At least floor(k/2) pairs exist because total > k + m.
        int h = k / 2;
        vector<int> active;
        for (int i = 0; i < int(rows.size()); ++i)
            if (rows[i].len >= 2)
                active.push_back(i);
        trim(active, h,
             [&](int a, int b) { return cmp(rows[a].start + stride, rows[b].start + stride); });
        vector<Block> paired;
        paired.reserve(active.size());
        for (int i : active) {
            auto r = rows[i];
            paired.push_back({r.row, r.start + stride, r.len / 2});
        }
        auto pair_end = pick(paired, h, 2 * stride);
        res.reserve(2 * h + rows.size());
        for (int pos : pair_end) {
            res.push_back(pos - stride);
            res.push_back(pos);
            pair_count[which[flat[pos]]] += 2;
        }
        for (auto r : rows) {
            int &t = pair_count[r.row];
            if (t < r.len)
                res.push_back(r.start + t * stride);
            t = 0;
        }
        trim(res, k, cmp);
        return res;
    }
    void probe(Group &g) {
        ++stats.probes;
        stats.sampled += g.want;
        vector<Block> rows;
        for (int j = g.lo; j <= g.hi; ++j) {
            if (g.lo == 0) {
                for (int r : level[j].rows) {
                    auto a = row[r];
                    if (a.cur < a.end)
                        rows.push_back({r, a.cur, a.end - a.cur});
                }
            } else
                heads(j, g.want, rows);
        }
        g.sample = pick(rows, g.want, 1);
        for (int &a : g.sample)
            a = flat[a];
        g.edge = g.want == g.mass ? -1
                                  : *std::max_element(g.sample.begin(), g.sample.end(),
                                                      [&](int a, int b) { return lt(a, b); });
    }
    // Return an exact prefix of the shallow and middle levels only.
    vector<int> prefix(int k, int C, int high) {
        vector<Group> gs;
        int shallow = 0;
        for (int j = 0; j <= std::min(C, H); ++j)
            shallow += level[j].mass;
        if (shallow > 0)
            gs.push_back({0, std::min(C, H), shallow, 0, -1, {}});
        for (int j = C + 1; j <= high; ++j)
            if (level[j].mass)
                gs.push_back({j, j, level[j].mass, 0, -1, {}});
        if (gs.empty())
            return {};
        if (gs.size() == 1) {
            auto &g = gs[0];
            g.want = std::min(k, g.mass);
            probe(g);
            return std::move(g.sample);
        }
        int S = 0;
        for (auto &g : gs) {
            int d = std::max(0, g.lo - C);
            g.want = std::min(g.mass, 1 << std::max(0, C - 4 - d));
            S += g.want;
            probe(g);
        }
        assert(S <= k / 2);
        int theta;
        for (;;) {
            theta = -1;
            int i = -1;
            for (int p = 0; p < int(gs.size()); ++p)
                if (lt(gs[p].edge, theta)) {
                    theta = gs[p].edge;
                    i = p;
                }
            if (S >= k || i < 0)
                break;
            ++stats.doublings;
            auto &g = gs[i];
            S -= g.want;
            g.want = std::min(g.mass, 2 * g.want);
            S += g.want;
            probe(g);
        }
        vector<int> res;
        res.reserve(S);
        for (auto &g : gs)
            for (int v : g.sample)
                if (!lt(theta, v))
                    res.push_back(v);
        assert(theta < 0 || int(res.size()) * 4 >= k);
        if (int(res.size()) < k && theta >= 0)
            ++stats.partial;
        trim(res, k, [&](int a, int b) { return lt(a, b); });
        return res;
    }
    vector<int> take(int b) {
        assert(0 < b && b <= left);
        vector<int> out;
        out.reserve(b);
        auto cmp = [&](int a, int x) { return lt(a, x); };
        while (int(out.size()) < b) {
            int k = b - int(out.size());
            if (k < 64) {
                stats.small += k;
                while (k--)
                    out.push_back(pop(0));
                break;
            }
            ++stats.phases;
            int C = lgup(k), high = std::min(2 * C, H);
            auto res = prefix(k, C, high);
            if (int(res.size()) * 4 < k) {
                // All shallow/middle keys are present, so fill the rest.
                while (int(res.size() + out.size()) < b) {
                    out.push_back(pop(high + 1));
                    ++stats.deep;
                }
            }
            // Even if every shallow row was sampled, a deep key might still
            // replace the largest shallow item after mandatory deep fills.
            if (!res.empty() && suffix[high + 1] >= 0) {
                std::make_heap(res.begin(), res.end(), cmp);
                while (!res.empty() && lt(suffix[high + 1], res.front())) {
                    std::pop_heap(res.begin(), res.end(), cmp);
                    res.pop_back();
                    out.push_back(pop(high + 1));
                    ++stats.deep;
                    ++stats.replaced;
                }
            }
            advance(res, high);
            out.insert(out.end(), res.begin(), res.end());
        }
        assert(int(out.size()) == b);
        left -= b;
        return out;
    }
};
} // namespace staged
