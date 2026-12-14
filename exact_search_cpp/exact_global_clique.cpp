#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Clock = chrono::steady_clock;

// ============================================================================
// Exact unbanded 2D Wagner-Fischer Levenshtein Edit Distance (zero shortcuts)
// ============================================================================
static inline int lev_exact_bytes(const uint8_t* a, int la, const uint8_t* b, int lb) {
    uint8_t dp[33][33];
    for (int i = 0; i <= la; ++i) dp[i][0] = static_cast<uint8_t>(i);
    for (int j = 0; j <= lb; ++j) dp[0][j] = static_cast<uint8_t>(j);
    for (int i = 1; i <= la; ++i) {
        uint8_t ai = a[i - 1];
        for (int j = 1; j <= lb; ++j) {
            uint8_t del_c = static_cast<uint8_t>(dp[i - 1][j] + 1);
            uint8_t ins_c = static_cast<uint8_t>(dp[i][j - 1] + 1);
            uint8_t sub_c = static_cast<uint8_t>(dp[i - 1][j - 1] + (ai != b[j - 1] ? 1 : 0));
            uint8_t best = del_c < ins_c ? del_c : ins_c;
            if (sub_c < best) best = sub_c;
            dp[i][j] = best;
        }
    }
    return static_cast<int>(dp[la][lb]);
}

static inline int d_rpad(const uint8_t* a, int la, const uint8_t* b, int lb) {
    int mn = la < lb ? la : lb;
    int diff = (la > lb ? la - lb : lb - la);
    for (int i = 0; i < mn; ++i) diff += (a[i] != b[i]);
    return diff;
}
static inline int d_lpad(const uint8_t* a, int la, const uint8_t* b, int lb) {
    int mn = la < lb ? la : lb;
    int diff = (la > lb ? la - lb : lb - la);
    int oa = la - mn, ob = lb - mn;
    for (int i = 0; i < mn; ++i) diff += (a[oa + i] != b[ob + i]);
    return diff;
}
static inline bool fast_lev_ge(const uint8_t* a, int la, const uint8_t* b, int lb, int d) {
    if (d_rpad(a, la, b, lb) < d) return false;
    if (d_lpad(a, la, b, lb) < d) return false;
    if (la > 0 && 1 + d_rpad(a + 1, la - 1, b, lb) < d) return false;
    if (lb > 0 && 1 + d_rpad(a, la, b + 1, lb - 1) < d) return false;
    if (la > 0 && 1 + d_lpad(a, la - 1, b, lb) < d) return false;
    if (lb > 0 && 1 + d_lpad(a, la, b, lb - 1) < d) return false;
    return lev_exact_bytes(a, la, b, lb) >= d;
}

struct WordObj {
    uint8_t len;
    uint8_t s[16];
    uint32_t code;
    uint32_t canon;
    string to_str() const {
        string out(len, '0');
        for (int i = 0; i < len; ++i) out[i] = static_cast<char>('0' + s[i]);
        return out;
    }
};

static inline uint32_t pack_word(const uint8_t* a, int len) {
    uint32_t v = 0;
    for (int i = 0; i < len; ++i) v = (v << 2) | a[i];
    return v;
}

static inline uint32_t canon_code_bytes(const uint8_t* a, int len) {
    int m1[4] = {-1, -1, -1, -1}, nxt1 = 0;
    uint32_t f = 0;
    for (int i = 0; i < len; ++i) {
        uint8_t c = a[i];
        if (m1[c] == -1) m1[c] = nxt1++;
        f = (f << 2) | static_cast<uint32_t>(m1[c]);
    }
    int m2[4] = {-1, -1, -1, -1}, nxt2 = 0;
    uint32_t r = 0;
    for (int i = len - 1; i >= 0; --i) {
        uint8_t c = a[i];
        if (m2[c] == -1) m2[c] = nxt2++;
        r = (r << 2) | static_cast<uint32_t>(m2[c]);
    }
    return f < r ? f : r;
}

static bool verify_words(int q, int n, int d, bool variable, const vector<string>& words) {
    set<string> seen;
    for (const auto& w : words) {
        int L = static_cast<int>(w.size());
        if (variable ? (L < 0 || L > n) : (L != n)) return false;
        for (char c : w) if (c < '0' || c >= '0' + q) return false;
        if (!seen.insert(w).second) return false;
    }
    for (size_t i = 0; i < words.size(); ++i)
        for (size_t j = i + 1; j < words.size(); ++j)
            if (lev_exact_bytes(reinterpret_cast<const uint8_t*>(words[i].data()), static_cast<int>(words[i].size()),
                                reinterpret_cast<const uint8_t*>(words[j].data()), static_cast<int>(words[j].size())) < d)
                return false;
    return true;
}

static void write_witness_file(const string& path, int q, int n, int d, bool variable, const vector<string>& words) {
    ofstream f(path);
    f << "# n = " << n << ", d = " << d << ", q = " << q << "\n";
    if (variable) f << "# family = variable\n";
    f << "# size = " << words.size() << "\n";
    for (const auto& w : words) f << (w.empty() ? "-" : w) << "\n";
}

// ============================================================================
// Exact Bitset k-Clique Solver operating directly on induced subgraph of global graph
// ============================================================================
struct GlobalBitClique {
    int N = 0;
    int W = 0;
    vector<uint64_t> adj;
    int target_k = 0;
    vector<int> best_clique;
    vector<int> cur_clique;
    uint64_t nodes = 0;
    bool found_target = false;

    void init(int n_verts) {
        N = n_verts;
        W = (N + 63) / 64;
        adj.assign(static_cast<size_t>(N) * static_cast<size_t>(W), 0ULL);
    }

    inline void add_edge(int u, int v) {
        adj[static_cast<size_t>(u) * static_cast<size_t>(W) + static_cast<size_t>(v >> 6)] |= (1ULL << (v & 63));
        adj[static_cast<size_t>(v) * static_cast<size_t>(W) + static_cast<size_t>(u >> 6)] |= (1ULL << (u & 63));
    }

    inline bool has_edge(int u, int v) const {
        return (adj[static_cast<size_t>(u) * static_cast<size_t>(W) + static_cast<size_t>(v >> 6)] >> (v & 63)) & 1ULL;
    }

    // Bitset-accelerated greedy sequential coloring on a candidate vector
    void color_sort(const vector<int>& cand, vector<int>& order, vector<int>& colors) const {
        order.clear();
        colors.clear();
        order.reserve(cand.size());
        colors.reserve(cand.size());
        vector<vector<int>> classes;
        for (int v : cand) {
            int placed = -1;
            const uint64_t* row = &adj[static_cast<size_t>(v) * static_cast<size_t>(W)];
            for (int c = 0; c < static_cast<int>(classes.size()); ++c) {
                bool conflict = false;
                for (int u : classes[c]) {
                    if ((row[u >> 6] >> (u & 63)) & 1ULL) { conflict = true; break; }
                }
                if (!conflict) { placed = c; break; }
            }
            if (placed == -1) classes.push_back({v});
            else classes[placed].push_back(v);
        }
        for (int c = 0; c < static_cast<int>(classes.size()); ++c) {
            for (int v : classes[c]) {
                order.push_back(v);
                colors.push_back(c + 1);
            }
        }
    }

    void expand(const vector<int>& cand) {
        if (found_target) return;
        ++nodes;
        int cur = static_cast<int>(cur_clique.size());
        int need = target_k - cur;
        if (need <= 0) {
            best_clique = cur_clique;
            found_target = true;
            return;
        }
        if (static_cast<int>(cand.size()) < need) return;
        if (need == 1) {
            cur_clique.push_back(cand[0]);
            best_clique = cur_clique;
            found_target = true;
            cur_clique.pop_back();
            return;
        }
        vector<int> order, colors;
        color_sort(cand, order, colors);
        for (int i = static_cast<int>(order.size()) - 1; i >= 0; --i) {
            if (found_target) return;
            if (cur + colors[i] < target_k) return;
            int v = order[i];
            cur_clique.push_back(v);
            vector<int> next_cand;
            next_cand.reserve(static_cast<size_t>(i));
            const uint64_t* row = &adj[static_cast<size_t>(v) * static_cast<size_t>(W)];
            for (int j = 0; j < i; ++j) {
                int u = order[j];
                if ((row[u >> 6] >> (u & 63)) & 1ULL) next_cand.push_back(u);
            }
            if (static_cast<int>(next_cand.size()) >= need - 1) expand(next_cand);
            cur_clique.pop_back();
        }
    }

    bool search_in_subset(const vector<int>& subset, int k) {
        target_k = k;
        found_target = false;
        best_clique.clear();
        cur_clique.clear();
        if (k <= 0) { found_target = true; return true; }
        if (static_cast<int>(subset.size()) < k) return false;
        // Build bitmask of subset for fast internal degree computation & k-core peeling
        vector<uint64_t> sub_mask(W, 0ULL);
        for (int u : subset) sub_mask[u >> 6] |= (1ULL << (u & 63));

        // Iterative (k-1)-core peeling directly with bitmasks
        vector<int> cur = subset;
        bool changed = true;
        while (changed) {
            changed = false;
            if (static_cast<int>(cur.size()) < k) return false;
            vector<int> nxt;
            nxt.reserve(cur.size());
            for (int u : cur) {
                int deg = 0;
                const uint64_t* row = &adj[static_cast<size_t>(u) * static_cast<size_t>(W)];
                for (int w = 0; w < W; ++w) deg += __builtin_popcountll(row[w] & sub_mask[w]);
                if (deg >= k - 1) nxt.push_back(u);
                else {
                    sub_mask[u >> 6] &= ~(1ULL << (u & 63));
                    changed = true;
                }
            }
            cur.swap(nxt);
        }
        if (static_cast<int>(cur.size()) < k) return false;

        // Sort surviving vertices by internal degree descending (stable tie on index)
        vector<pair<int, int>> degs;
        degs.reserve(cur.size());
        for (int u : cur) {
            int deg = 0;
            const uint64_t* row = &adj[static_cast<size_t>(u) * static_cast<size_t>(W)];
            for (int w = 0; w < W; ++w) deg += __builtin_popcountll(row[w] & sub_mask[w]);
            degs.push_back({deg, u});
        }
        sort(degs.begin(), degs.end(), [](const pair<int,int>& a, const pair<int,int>& b) {
            if (a.first != b.first) return a.first > b.first;
            return a.second < b.second;
        });
        vector<int> ordered;
        ordered.reserve(degs.size());
        for (auto& p : degs) ordered.push_back(p.second);
        expand(ordered);
        return found_target;
    }
};

static bool brute_has_k_clique(int N, const vector<uint32_t>& adj_mask, int k) {
    uint32_t comb = (1U << k) - 1U;
    uint32_t limit = 1U << N;
    while (comb < limit) {
        bool ok = true;
        uint32_t tmp = comb;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1U;
            uint32_t others = comb & ~(1U << u);
            if ((adj_mask[u] & others) != others) { ok = false; break; }
        }
        if (ok) return true;
        uint32_t c = comb & -comb;
        uint32_t r = comb + c;
        comb = (((r ^ comb) >> 2) / c) | r;
    }
    return false;
}

static int run_selftest() {
    mt19937_64 rng(2026121499ULL);
    int bad = 0;
    for (int g = 0; g < 1000; ++g) {
        int N = 16, k = 4 + (g % 3);
        double p = (k == 4) ? 0.45 : (k == 5 ? 0.60 : 0.70);
        vector<uint32_t> mask(N, 0U);
        GlobalBitClique solver;
        solver.init(N);
        for (int u = 0; u < N; ++u)
            for (int v = u + 1; v < N; ++v)
                if (static_cast<double>(rng() % 10000) / 10000.0 < p) {
                    mask[u] |= (1U << v);
                    mask[v] |= (1U << u);
                    solver.add_edge(u, v);
                }
        vector<int> all(N);
        iota(all.begin(), all.end(), 0);
        bool b1 = brute_has_k_clique(N, mask, k);
        bool b2 = solver.search_in_subset(all, k);
        if (b1 != b2) ++bad;
    }
    if (bad != 0) { cerr << "SELFTEST FAIL bad=" << bad << "\n"; return 1; }
    cout << "GLOBAL-CLIQUE SELFTEST PASS: 1000/1000 random graphs exact.\n";
    return 0;
}

static int run_exact_global(bool variable, int q, int n, int d, const vector<int>& targets,
                            const string& out_prefix, const string& receipt_path) {
    auto t0 = Clock::now();
    vector<WordObj> words;
    int min_L = variable ? d : n;
    for (int L = min_L; L <= n; ++L) {
        size_t total = 1;
        for (int i = 0; i < L; ++i) total *= static_cast<size_t>(q);
        for (size_t idx = 0; idx < total; ++idx) {
            WordObj w;
            w.len = static_cast<uint8_t>(L);
            size_t x = idx;
            for (int i = L - 1; i >= 0; --i) {
                w.s[i] = static_cast<uint8_t>(x % static_cast<size_t>(q));
                x /= static_cast<size_t>(q);
            }
            w.code = pack_word(w.s, L);
            w.canon = canon_code_bytes(w.s, L);
            words.push_back(w);
        }
    }
    int N = static_cast<int>(words.size());
    GlobalBitClique G;
    G.init(N);
    uint64_t edges = 0;
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            if (fast_lev_ge(words[i].s, words[i].len, words[j].s, words[j].len, d)) {
                G.add_edge(i, j);
                ++edges;
            }
        }
    }
    double t_build = chrono::duration<double>(Clock::now() - t0).count();
    cout << "Built global graph " << (variable ? "V_" : "E_") << q << "(" << n << "," << d << "): "
         << "N=" << N << " vertices, E=" << edges << " edges, RAM="
         << fixed << setprecision(1) << (static_cast<double>(G.adj.size() * 8) / (1024.0 * 1024.0))
         << " MB (" << setprecision(3) << t_build << "s)\n" << flush;

    // Collect canonical anchors grouped by length
    vector<int> anchors;
    for (int i = 0; i < N; ++i) {
        if (words[i].canon == words[i].code) anchors.push_back(i);
    }

    ofstream rf(receipt_path);
    rf << "{\n"
       << "  \"family\": \"" << (variable ? "variable" : "fixed") << "\",\n"
       << "  \"q\": " << q << ", \"n\": " << n << ", \"d\": " << d << ",\n"
       << "  \"vertices\": " << N << ", \"edges\": " << edges << ",\n"
       << "  \"anchors_total\": " << anchors.size() << ",\n"
       << "  \"graph_build_sec\": " << fixed << setprecision(3) << t_build << ",\n"
       << "  \"results\": [\n";

    for (size_t ti = 0; ti < targets.size(); ++ti) {
        int target_total = targets[ti];
        int target_long = variable ? (target_total - 1) : target_total;
        int target_nbhd = target_long - 1;
        auto ts = Clock::now();
        G.nodes = 0;
        bool found = false;
        vector<string> found_words;

        for (size_t ai = 0; ai < anchors.size() && !found; ++ai) {
            int a_idx = anchors[ai];
            const WordObj& a = words[a_idx];
            vector<int> nbhd;
            const uint64_t* arow = &G.adj[static_cast<size_t>(a_idx) * static_cast<size_t>(G.W)];
            // Only vertices b with (b.len > a.len) OR (b.len == a.len AND b.canon >= a.code AND b != a)
            for (int j = 0; j < N; ++j) {
                if (!((arow[j >> 6] >> (j & 63)) & 1ULL)) continue;
                if (words[j].len < a.len) continue;
                if (words[j].len == a.len && words[j].canon < a.code) continue;
                nbhd.push_back(j);
            }
            if (static_cast<int>(nbhd.size()) < target_nbhd) continue;
            bool ok = G.search_in_subset(nbhd, target_nbhd);
            if (ok) {
                vector<string> cand;
                if (variable) cand.push_back("");
                cand.push_back(a.to_str());
                for (int v : G.best_clique) cand.push_back(words[v].to_str());
                if (!verify_words(q, n, d, variable, cand) || static_cast<int>(cand.size()) != target_total) {
                    cerr << "FATAL: witness verification failed!\n";
                    return 2;
                }
                found = true;
                found_words = std::move(cand);
                if (!out_prefix.empty() && out_prefix != "-") {
                    write_witness_file(out_prefix + "_size" + to_string(target_total) + ".txt",
                                       q, n, d, variable, found_words);
                }
            }
        }
        double dt = chrono::duration<double>(Clock::now() - ts).count();
        cout << "  target=" << target_total << " (long=" << target_long << ") | anchors=" << anchors.size()
             << " nodes=" << G.nodes << " | found=" << (found ? "TRUE" : "FALSE")
             << " (" << fixed << setprecision(3) << dt << "s)\n" << flush;
        rf << "    {\"target_total\": " << target_total
           << ", \"target_long\": " << target_long
           << ", \"found\": " << (found ? "true" : "false")
           << ", \"nodes\": " << G.nodes
           << ", \"elapsed_sec\": " << fixed << setprecision(3) << dt << "}"
           << (ti + 1 < targets.size() ? "," : "") << "\n";
    }
    rf << "  ]\n}\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    string cmd = argv[1];
    if (cmd == "selftest") return run_selftest();
    if ((cmd == "var" || cmd == "fixed") && argc >= 8) {
        bool var = (cmd == "var");
        int q = atoi(argv[2]), n = atoi(argv[3]), d = atoi(argv[4]);
        string out_prefix = argv[5];
        string receipt_path = argv[6];
        vector<int> targets;
        for (int i = 7; i < argc; ++i) targets.push_back(atoi(argv[i]));
        return run_exact_global(var, q, n, d, targets, out_prefix, receipt_path);
    }
    return 1;
}
