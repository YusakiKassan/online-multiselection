#pragma once
// C++17. No dependency on Forest or KKZZ. Input keys are signed 32-bit
// distinct values, increasing down each parent edge. Keep input arrays alive.
#include "engine.hpp"
#include <algorithm>
#include <cstdint>
#include <functional>
#include <memory>
#include <stdexcept>
#include <vector>
namespace prefix_guard {
using Ids = std::vector<int>;
using Word = uint64_t;
struct Exhausted {};
inline Word pack(int key, int id) {
    return (Word(uint32_t(key) ^ 0x80000000u) << 32) | uint32_t(id);
}
inline int label(Word x) { return int(uint32_t(x)); }
class Batcher {
    const Ids &parent;
    const Ids &key;

  public:
    struct Counts {
        long long earned = 0, spent = 0, suffix_calls = 0, restarts = 0, queue = 0;
    } log;
    Ids output;

  private:
    int factor, n, pos = 0, credit_at = 0;
    long long credit;
    bool use_roots;
    std::vector<Word> a;
    Ids ends, first, link, answer, original, levels, prior;
    Ids remaining_keys;
    std::unique_ptr<staged::Selector> suffix;
    static int lg(int x) { return 31 - __builtin_clz(unsigned(x)); }

  public:
    Batcher(const Batcher &) = delete;
    Batcher &operator=(const Batcher &) = delete;
    explicit Batcher(const Ids &p, const Ids &keys, int c = 32, int mode = 2)
        : parent(p), key(keys), factor(c), n(int(p.size())), credit(1LL * c * n) {
        if (p.empty() || p.size() > (1u << 28) || p.size() != keys.size() || c < 0 || c > 1024)
            throw std::invalid_argument("dimensions or budget");
        output.reserve(n);
        // mode 0 always partitions, mode 1 always uses actual roots,
        // mode 2 selects by a structural statistic only.
        a.reserve(n);
        if (mode == 2) {
            std::vector<uint8_t> internal(n);
            int leaves = n;
            for (int id : p)
                if (id >= 0 && !internal[id]) {
                    --leaves;
                    internal[id] = 1;
                }
            use_roots = (leaves <= std::max(1, n / 32));
        } else
            use_roots = (mode == 1);
        log.queue = use_roots;
        if (use_roots) {
            first.assign(n, -1);
            link.resize(n);
            for (int i = n - 1; i >= 0; --i) {
                if (int v = p[i]; v >= 0) {
                    link[i] = first[v];
                    first[v] = i;
                } else
                    a.push_back(pack(keys[i], i));
            }
            std::make_heap(a.begin(), a.end(), std::greater<Word>());
        } else {
            for (int i = 0; i < n; ++i)
                a.push_back(pack(keys[i], i));
            ends.push_back(n);
        }
    }

  private:
    // Called only when needed. Offline guesses for future batch sizes
    // never enter the calculation. All earlier confirmed batches are usable.
    void replenish(const Ids &delivered) {
        if (levels.empty()) {
            Ids deg(n), sub(n, 1), order;
            for (int u : parent)
                if (u >= 0)
                    ++deg[u];
            for (int i = 0; i < n; ++i)
                if (!deg[i])
                    order.push_back(i);
            for (int i = 0; i < n; ++i) {
                int v = order[i], u = parent[v];
                if (u >= 0) {
                    sub[u] += sub[v];
                    if (!--deg[u])
                        order.push_back(u);
                }
            }
            levels.resize(n);
            for (int i = 0; i < n; ++i)
                levels[i] = lg(n / sub[i]);
        }
        int z = credit_at;
        long long gain = 0;
        for (int b : prior) {
            int cost = b == 1 ? 0 : 1 + lg(b - 1);
            for (int j = 0; j < b; ++j)
                gain += std::max(0, levels[delivered[z++]] - cost);
        }
        credit_at = z;
        credit += gain * factor;
        log.earned += gain;
        prior.clear();
    }
    inline void spend(int amount, const Ids &delivered) {
        if (credit < amount) {
            replenish(delivered);
            if (credit < amount)
                throw Exhausted{};
        }
        credit -= amount;
        log.spent += amount;
    }
    void extract_roots(int b, const Ids &delivered) {
        while (b--) {
            int win = label(a.front());
            answer.push_back(win);
            int child = first[win];
            Word x;
            if (child < 0) {
                x = a.back();
                a.pop_back();
                if (a.empty())
                    continue;
            } else {
                x = pack(key[child], child);
                child = link[child];
            }
            int j = 0;
            if (a.size() > 1)
                spend(lg(int(a.size())), delivered);
            while (2 * j + 1 < int(a.size())) {
                int l = 2 * j + 1;
                if (l + 1 < int(a.size()) && a[l + 1] < a[l])
                    ++l;
                if (x < a[l])
                    break;
                a[j] = a[l];
                j = l;
            }
            a[j] = x;
            while (child >= 0) {
                Word y = pack(key[child], child);
                int pos = a.size();
                spend(lg(pos + 1), delivered);
                a.push_back(y);
                while (pos) {
                    int up = (pos - 1) / 2;
                    if (a[up] < y)
                        break;
                    a[pos] = a[up];
                    pos = up;
                }
                a[pos] = y;
                child = link[child];
            }
        }
    }
    void extract_parts(int b, const Ids &delivered) {
        int stop = pos + b;
        while (pos < stop) {
            int r = ends.back();
            ends.pop_back();
            if (r <= stop) {
                do {
                    answer.push_back(label(a[pos++]));
                } while (pos < r);
                continue;
            }
            spend(r - pos, delivered);
            // A single scan partitions at a midpoint pivot. On an unlucky
            // input the guard above bounds all retries, even if b=1.
            int mid = pos + (r - pos) / 2;
            Word x = a[mid];
            std::swap(a[mid], a[r - 1]);
            int p = pos;
            for (int i = pos; i < r - 1; ++i) {
                Word v = a[i];
                a[i] = a[p];
                a[p] = v;
                p += v < x;
            }
            std::swap(a[p], a[r - 1]);
            if (p + 1 < r)
                ends.push_back(r);
            ends.push_back(p + 1);
            if (pos < p)
                ends.push_back(p);
        }
    }
    void restart() {
        // No tentative labels have reached output. Children of committed
        // parents become new roots. The suffix key vector must outlive Selector.
        Ids map(n), p;
        for (int v : output)
            map[v] = -1;
        for (int v = 0; v < n; ++v)
            if (map[v] >= 0) {
                map[v] = int(original.size());
                original.push_back(v);
                remaining_keys.push_back(key[v]);
            }
        for (int v : original)
            p.push_back(parent[v] < 0 ? -1 : map[parent[v]]);
        suffix = std::make_unique<staged::Selector>(p, remaining_keys);
        ++log.restarts;
    }

  public:
    // Append exactly b labels in arbitrary order. Output is read-only for
    // callers. Earlier labels are never rewritten or requested again.
    void take(int b) {
        if (b < 1 || b > n - int(output.size()))
            throw std::invalid_argument("width");
        if (!suffix) {
            answer.clear();
            try {
                if (use_roots)
                    extract_roots(b, output);
                else
                    extract_parts(b, output);
                prior.push_back(b);
                output.insert(output.end(), answer.begin(), answer.end());
                return;
            } catch (Exhausted &) {
                restart();
            }
        }
        ++log.suffix_calls;
        for (int v : suffix->take(b))
            output.push_back(original[v]);
    }
};
} // namespace prefix_guard
