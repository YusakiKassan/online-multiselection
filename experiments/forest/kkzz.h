#pragma once
// C++17. Binary-heap selection by Brodal (arXiv:2008.05398, Sec. 3)
// and KKZZ (arXiv:1802.07041, Sec. 3.1).
#include <algorithm>
#include <cassert>
#include <deque>
#include <iterator>
#include <utility>
#include <vector>

namespace kkzz {
using std::deque;
using std::min;
using std::swap;
using std::vector;
struct Stats {
    long long requests = 0, trials = 0, inserted = 0, corrupted = 0, pruned = 0;
};

// BFPRT. Subproblem [lo, hi) uses an absolute target position.
template <class Less> void local_sort(vector<int> &a, int lo, int hi, const Less &lt) {
    for (int i = lo + 1; i < hi; ++i) {
        int x = a[i], j = i;
        while (j > lo && lt(x, a[j - 1])) {
            a[j] = a[j - 1];
            --j;
        }
        a[j] = x;
    }
}
template <class Less>
void select_position(vector<int> &a, int lo, int hi, int target, const Less &lt) {
    assert(lo <= target && target < hi);
    while (hi - lo > 24) {
        int m = lo;
        for (int i = lo; i < hi; i += 5) {
            int end = min(i + 5, hi);
            local_sort(a, i, end, lt);
            swap(a[m++], a[i + (end - i) / 2]);
        }
        int pm = lo + (m - lo) / 2;
        select_position(a, lo, m, pm, lt);
        int pivot = a[pm];
        swap(a[pm], a[hi - 1]);
        int p = lo;
        for (int j = lo; j < hi - 1; ++j)
            if (lt(a[j], pivot)) {
                swap(a[p], a[j]);
                ++p;
            }
        swap(a[p], a[hi - 1]);
        if (target == p)
            return;
        if (target < p)
            hi = p;
        else
            lo = p + 1;
    }
    local_sort(a, lo, hi, lt);
}
template <class Less> void keep(vector<int> &a, int k, const Less &lt) {
    assert(k > 0 && k <= int(a.size()));
    if (k < int(a.size()))
        select_position(a, 0, int(a.size()), k - 1, lt);
    a.resize(k);
}

// Brodal's soft sequence heap, epsilon=1/4, prune at ranks 4,6,8,... .
// One Item and one Run slot per insertion. No scan over the input.
template <class Less> struct Soft {
    struct Chain {
        int head = -1, tail = -1;
    };
    struct Item {
        int vert, cnext = -1, wnext = -1;
        Chain C{}, W{};
        bool corrupted = false;
    };
    struct Run {
        vector<int> seq;
        int start = 0, rank = 0, prev = -1, next = -1, best = -1;
    };
    const Less &lt;
    Stats &s;
    deque<Item> a;
    deque<Run> r;
    int head = -1, current_bad = 0;
    explicit Soft(const Less &cmp, Stats &st) : lt(cmp), s(st) {}
    bool earlier(int i, int j) const { return lt(a[i].vert, a[j].vert); }
    int &link(int i, bool w) { return w ? a[i].wnext : a[i].cnext; }
    void append(Chain &dest, Chain src, bool w) {
        if (src.head < 0)
            return;
        if (dest.head < 0)
            dest = src;
        else {
            link(dest.tail, w) = src.head;
            dest.tail = src.tail;
        }
    }
    void reduce(vector<int> &seq) {
        int m = int(seq.size()), out = 0;
        for (int i = 0; i < m; ++i) {
            int v = seq[i];
            if (i % 2 == 1 && i + 1 < m) {
                ++s.pruned;
                int pre = seq[out - 1], nxt = seq[i + 1];
                append(a[nxt].C, Chain{v, v}, false);
                append(a[nxt].C, a[v].C, false);
                append(a[pre].W, Chain{v, v}, true);
                append(a[pre].W, a[v].W, true);
                a[v].C = Chain{};
                a[v].W = Chain{};
            } else
                seq[out++] = v;
        }
        seq.resize(out);
    }
    int front(int i) const { return r[i].seq[r[i].start]; }
    void suffix(int i) {
        int j = r[i].next;
        r[i].best = (j < 0 || earlier(front(i), front(r[j].best))) ? i : r[j].best;
    }
    void push(int v) {
        int item = int(a.size());
        a.push_back(Item{v});
        ++s.inserted;
        int idx = int(r.size());
        r.emplace_back();
        Run &cur = r[idx];
        cur.seq.push_back(item);
        while (head >= 0 && r[head].rank == cur.rank) {
            Run &y = r[head];
            vector<int> out;
            out.reserve(cur.seq.size() + y.seq.size() - y.start);
            std::merge(cur.seq.begin(), cur.seq.end(), y.seq.begin() + y.start, y.seq.end(),
                       std::back_inserter(out), [&](int i, int j) { return earlier(i, j); });
            cur.seq.swap(out);
            vector<int>().swap(y.seq);
            head = y.next;
            ++cur.rank;
            if (cur.rank > 2 && cur.rank % 2 == 0)
                reduce(cur.seq);
        }
        cur.next = head;
        if (head >= 0)
            r[head].prev = idx;
        head = idx;
        suffix(head);
    }
    // Return exactly the vertices whose children need expansion.
    void pop_for_expansion(vector<int> &expand) {
        assert(head >= 0);
        expand.clear();
        int i = r[head].best, e = front(i);
        Item &x = a[e];
        if (x.C.head >= 0) {
            int v = x.C.head;
            assert(a[v].corrupted);
            --current_bad;
            x.C.head = a[v].cnext;
            if (x.C.head < 0)
                x.C.tail = -1;
            return;
        }
        assert(!x.corrupted);
        expand.push_back(x.vert);
        for (int v = x.W.head; v >= 0; v = a[v].wnext) {
            assert(!a[v].corrupted);
            a[v].corrupted = true;
            expand.push_back(a[v].vert);
            ++current_bad;
            ++s.corrupted;
        }
        assert(4 * current_bad <= int(a.size()));
        ++r[i].start;
        int p = r[i].prev;
        if (r[i].start == int(r[i].seq.size())) {
            int j = r[i].next;
            if (j >= 0)
                r[j].prev = p;
            if (p >= 0)
                r[p].next = j;
            else
                head = j;
        } else
            suffix(i);
        for (; p >= 0; p = r[p].prev)
            suffix(p);
    }
};

// Inputs: IDs >= 0, -1 for missing children, 1 <= k <= number of nodes.
// Distinct keys with deterministic tie-breaking. lt(x,y) orders IDs by key.
// kids(u) returns pair<int,int>. Within one call kids(u) runs at most once.
// O(k) space, independent of ID range. Output is an unsorted k-prefix.
template <class Less, class Children>
vector<int> select(int root, int k, Less lt, Children kids, Stats &s) {
    assert(root >= 0 && k > 0);
    ++s.trials;
    s.requests += k;
    Soft<Less> q(lt, s);
    vector<int> expand, all;
    q.push(root);
    for (int i = 1; i < k; ++i) {
        q.pop_for_expansion(expand);
        for (int u : expand) {
            auto [l, r] = kids(u);
            if (l >= 0)
                q.push(l);
            if (r >= 0)
                q.push(r);
        }
    }
    assert(int(q.a.size()) >= k && int(q.a.size()) <= 4 * k);
    all.reserve(q.a.size());
    for (auto &it : q.a)
        all.push_back(it.vert);
    keep(all, k, lt);
    return all;
}
} // namespace kkzz
