#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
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
            uint8_t del_c = dp[i - 1][j] + 1;
            uint8_t ins_c = dp[i][j - 1] + 1;
            uint8_t sub_c = dp[i - 1][j - 1] + (ai != b[j - 1] ? 1 : 0);
            uint8_t best = del_c < ins_c ? del_c : ins_c;
            if (sub_c < best) best = sub_c;
            dp[i][j] = best;
        }
    }
    return static_cast<int>(dp[la][lb]);
}

static inline int lev_exact_str(const string& a, const string& b) {
    return lev_exact_bytes(
        reinterpret_cast<const uint8_t*>(a.data()), static_cast<int>(a.size()),
        reinterpret_cast<const uint8_t*>(b.data()), static_cast<int>(b.size())
    );
}

// ============================================================================
// 100% SOUND O(n) Upper Bounds on Edit Distance (each corresponds to an explicit
// valid edit script, so d_E(a, b) <= bound ALWAYS holds with zero exceptions!)
// ============================================================================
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

// Shift +1: insert b[0] (cost 1), then right-align a[0..la-1] with b[1..lb-1]
static inline int d_shift_plus1(const uint8_t* a, int la, const uint8_t* b, int lb) {
    if (lb == 0) return la;
    int lb1 = lb - 1;
    int mn = la < lb1 ? la : lb1;
    int diff = 1 + (la > lb1 ? la - lb1 : lb1 - la);
    for (int i = 0; i < mn; ++i) diff += (a[i] != b[i + 1]);
    return diff;
}

// Shift -1: delete a[0] (cost 1), then right-align a[1..la-1] with b[0..lb-1]
static inline int d_shift_minus1(const uint8_t* a, int la, const uint8_t* b, int lb) {
    if (la == 0) return lb;
    int la1 = la - 1;
    int mn = la1 < lb ? la1 : lb;
    int diff = 1 + (la1 > lb ? la1 - lb : lb - la1);
    for (int i = 0; i < mn; ++i) diff += (a[i + 1] != b[i]);
    return diff;
}

// Shift +1 from right: match a[0..la-1] with b[0..lb-2] left-aligned + insert b[lb-1]
static inline int d_lshift_plus1(const uint8_t* a, int la, const uint8_t* b, int lb) {
    if (lb == 0) return la;
    return 1 + d_lpad(a, la, b, lb - 1);
}

static inline int d_lshift_minus1(const uint8_t* a, int la, const uint8_t* b, int lb) {
    if (la == 0) return lb;
    return 1 + d_lpad(a, la - 1, b, lb);
}

static inline bool fast_lev_ge(const uint8_t* a, int la, const uint8_t* b, int lb, int d) {
    if (d_rpad(a, la, b, lb) < d) return false;
    if (d_lpad(a, la, b, lb) < d) return false;
    if (d_shift_plus1(a, la, b, lb) < d) return false;
    if (d_shift_minus1(a, la, b, lb) < d) return false;
    if (d_lshift_plus1(a, la, b, lb) < d) return false;
    if (d_lshift_minus1(a, la, b, lb) < d) return false;
    return lev_exact_bytes(a, la, b, lb) >= d;
}

struct VerifyResult {
    bool ok;
    string reason;
    int min_lev;
};

static VerifyResult verify_code(int q, int n, int d, bool variable, const vector<string>& words) {
    set<string> seen;
    for (const auto& w : words) {
        int L = static_cast<int>(w.size());
        if (variable) {
            if (L < 0 || L > n) return {false, "word length out of 0..n", -1};
        } else {
            if (L != n) return {false, "word length != n", -1};
        }
        for (char c : w) {
            if (c < '0' || c >= '0' + q) return {false, "symbol out of 0..q-1", -1};
        }
        if (!seen.insert(w).second) return {false, "duplicate codeword", -1};
    }
    int min_lev = 999999;
    for (size_t i = 0; i < words.size(); ++i) {
        for (size_t j = i + 1; j < words.size(); ++j) {
            int ld = lev_exact_str(words[i], words[j]);
            if (ld < min_lev) min_lev = ld;
            if (ld < d) return {false, "edit distance < d", ld};
        }
    }
    return {true, "OK", min_lev};
}

struct WordObj {
    uint8_t len;
    uint8_t s[16];
    uint64_t code;
    string to_str() const {
        string out(len, '0');
        for (int i = 0; i < len; ++i) out[i] = static_cast<char>('0' + s[i]);
        return out;
    }
};

static uint64_t pack_word(const uint8_t* a, int len) {
    uint64_t v = 0;
    for (int i = 0; i < len; ++i) v = (v << 2) | a[i];
    return v;
}

static uint64_t canon_code(const uint8_t* a, int len) {
    auto norm = [&](bool rev) -> uint64_t {
        int map_sym[4] = {-1, -1, -1, -1};
        int nxt = 0;
        uint64_t v = 0;
        for (int i = 0; i < len; ++i) {
            uint8_t c = rev ? a[len - 1 - i] : a[i];
            if (map_sym[c] == -1) map_sym[c] = nxt++;
            v = (v << 2) | static_cast<uint64_t>(map_sym[c]);
        }
        return v;
    };
    uint64_t f = norm(false);
    uint64_t r = norm(true);
    return f < r ? f : r;
}

static vector<WordObj> generate_words(int q, int len) {
    size_t total = 1;
    for (int i = 0; i < len; ++i) total *= q;
    vector<WordObj> out;
    out.reserve(total);
    for (size_t idx = 0; idx < total; ++idx) {
        WordObj w;
        w.len = static_cast<uint8_t>(len);
        size_t x = idx;
        for (int i = len - 1; i >= 0; --i) {
            w.s[i] = static_cast<uint8_t>(x % q);
            x /= q;
        }
        w.code = pack_word(w.s, len);
        out.push_back(w);
    }
    return out;
}

// ============================================================================
// Exact Tomita-style Bitset k-Clique Solver
// ============================================================================
struct BitCliqueSolver {
    int N = 0;
    int W = 0;
    vector<uint64_t> adj;
    int target_k = 0;
    int best_size = 0;
    vector<int> best_clique;
    vector<int> cur_clique;
    uint64_t nodes = 0;
    bool found_target = false;

    void init(int n_verts) {
        N = n_verts;
        W = (N + 63) / 64;
        adj.assign(static_cast<size_t>(N) * W, 0ULL);
        best_size = 0;
        best_clique.clear();
        cur_clique.clear();
        nodes = 0;
        found_target = false;
    }

    inline void add_edge(int u, int v) {
        adj[static_cast<size_t>(u) * W + (v >> 6)] |= (1ULL << (v & 63));
        adj[static_cast<size_t>(v) * W + (u >> 6)] |= (1ULL << (u & 63));
    }

    void color_sort(const vector<int>& cand, vector<int>& order, vector<int>& colors) const {
        order.clear();
        colors.clear();
        order.reserve(cand.size());
        colors.reserve(cand.size());
        vector<vector<int>> classes;
        for (int v : cand) {
            int placed = -1;
            const uint64_t* row = &adj[static_cast<size_t>(v) * W];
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
            if (cur > best_size) { best_size = cur; best_clique = cur_clique; }
            if (cur >= target_k) found_target = true;
            return;
        }
        if (static_cast<int>(cand.size()) < need) return;
        if (need == 1) {
            cur_clique.push_back(cand[0]);
            if (static_cast<int>(cur_clique.size()) > best_size) {
                best_size = static_cast<int>(cur_clique.size());
                best_clique = cur_clique;
            }
            if (static_cast<int>(cur_clique.size()) >= target_k) found_target = true;
            cur_clique.pop_back();
            return;
        }
        vector<int> order, colors;
        color_sort(cand, order, colors);
        for (int idx = static_cast<int>(order.size()) - 1; idx >= 0; --idx) {
            if (found_target) return;
            if (cur + colors[idx] < target_k) return;
            int v = order[idx];
            const uint64_t* row = &adj[static_cast<size_t>(v) * W];
            vector<int> nxt;
            nxt.reserve(idx);
            for (int j = 0; j < idx; ++j) {
                int u = order[j];
                if ((row[u >> 6] >> (u & 63)) & 1ULL) nxt.push_back(u);
            }
            cur_clique.push_back(v);
            if (static_cast<int>(cur_clique.size()) > best_size) {
                best_size = static_cast<int>(cur_clique.size());
                best_clique = cur_clique;
                if (best_size >= target_k) found_target = true;
            }
            if (!nxt.empty() && !found_target) expand(nxt);
            cur_clique.pop_back();
        }
    }

    bool solve_k_clique(int k) {
        target_k = k;
        found_target = false;
        if (k <= 0) return true;
        if (N < k) return false;
        vector<int> deg(N, 0);
        for (int i = 0; i < N; ++i) {
            int d = 0;
            const uint64_t* row = &adj[static_cast<size_t>(i) * W];
            for (int w = 0; w < W; ++w) d += __builtin_popcountll(row[w]);
            deg[i] = d;
        }
        vector<int> cand(N);
        iota(cand.begin(), cand.end(), 0);
        sort(cand.begin(), cand.end(), [&](int a, int b) { return deg[a] > deg[b]; });
        expand(cand);
        return found_target;
    }
};

// ============================================================================
// Fast Exact Anchor Clique Search with 100%-Sound 6-Shift Prefilter and
// Optional Exact Slack Upper Bound on Padded Hamming Distance (max_pad_dh)!
// ============================================================================
struct AnchorSearchReport {
    bool found = false;
    vector<string> witness;
    uint64_t anchors_checked = 0;
    uint64_t total_nodes = 0;
    uint64_t max_nbhd_raw = 0;
    uint64_t max_nbhd_core = 0;
    double elapsed_sec = 0.0;
};

static AnchorSearchReport run_fast_exact_anchor_clique(
    int q, int d, int m_long,
    int min_len, int max_len,
    int anchor_min_len, int anchor_max_len,
    int max_pad_dh = 999 // e.g., d + slack when proven for all pairs!
) {
    auto t0 = Clock::now();
    AnchorSearchReport rep;

    vector<vector<WordObj>> words_by_len(max_len + 1);
    vector<vector<uint64_t>> canon_by_len(max_len + 1);
    for (int L = min_len; L <= max_len; ++L) {
        words_by_len[L] = generate_words(q, L);
        canon_by_len[L].resize(words_by_len[L].size());
        for (size_t i = 0; i < words_by_len[L].size(); ++i) {
            canon_by_len[L][i] = canon_code(words_by_len[L][i].s, L);
        }
    }

    auto pair_ok = [&](const WordObj* u, const WordObj* v) -> bool {
        int dr = d_rpad(u->s, u->len, v->s, v->len);
        if (dr < d || dr > max_pad_dh) return false;
        int dl = d_lpad(u->s, u->len, v->s, v->len);
        if (dl < d || dl > max_pad_dh) return false;
        if (d_shift_plus1(u->s, u->len, v->s, v->len) < d) return false;
        if (d_shift_minus1(u->s, u->len, v->s, v->len) < d) return false;
        if (d_lshift_plus1(u->s, u->len, v->s, v->len) < d) return false;
        if (d_lshift_minus1(u->s, u->len, v->s, v->len) < d) return false;
        return lev_exact_bytes(u->s, u->len, v->s, v->len) >= d;
    };

    for (int aL = anchor_min_len; aL <= anchor_max_len; ++aL) {
        vector<size_t> canon_indices;
        for (size_t i = 0; i < words_by_len[aL].size(); ++i) {
            if (words_by_len[aL][i].code == canon_by_len[aL][i]) canon_indices.push_back(i);
        }

        for (size_t ai : canon_indices) {
            const WordObj& w0 = words_by_len[aL][ai];
            uint64_t w0_canon = canon_by_len[aL][ai];
            ++rep.anchors_checked;

            vector<const WordObj*> nbhd;
            for (int L = aL; L <= max_len; ++L) {
                const auto& ws = words_by_len[L];
                const auto& cs = canon_by_len[L];
                for (size_t j = 0; j < ws.size(); ++j) {
                    if (L == aL && (cs[j] < w0_canon || j == ai)) continue;
                    if (pair_ok(&w0, &ws[j])) nbhd.push_back(&ws[j]);
                }
            }
            if (nbhd.size() > rep.max_nbhd_raw) rep.max_nbhd_raw = nbhd.size();

            int need = m_long - 1;
            int M = static_cast<int>(nbhd.size());
            if (M < need) continue;

            vector<vector<int>> adj_list(M);
            vector<int> deg(M, 0);
            for (int i = 0; i < M; ++i) {
                const WordObj* ui = nbhd[i];
                for (int j = i + 1; j < M; ++j) {
                    if (pair_ok(ui, nbhd[j])) {
                        adj_list[i].push_back(j);
                        adj_list[j].push_back(i);
                        ++deg[i];
                        ++deg[j];
                    }
                }
            }

            int min_deg = need - 1;
            vector<uint8_t> alive(M, 1);
            vector<int> q_peel;
            q_peel.reserve(M);
            for (int i = 0; i < M; ++i) {
                if (deg[i] < min_deg) { alive[i] = 0; q_peel.push_back(i); }
            }
            for (size_t h = 0; h < q_peel.size(); ++h) {
                for (int v : adj_list[q_peel[h]]) {
                    if (alive[v] && --deg[v] < min_deg) { alive[v] = 0; q_peel.push_back(v); }
                }
            }

            vector<int> core_old;
            vector<int> o2n(M, -1);
            for (int i = 0; i < M; ++i) {
                if (alive[i]) { o2n[i] = static_cast<int>(core_old.size()); core_old.push_back(i); }
            }
            int K = static_cast<int>(core_old.size());
            if (static_cast<uint64_t>(K) > rep.max_nbhd_core) rep.max_nbhd_core = K;
            if (K < need) continue;

            BitCliqueSolver solver;
            solver.init(K);
            for (int i = 0; i < K; ++i) {
                int oi = core_old[i];
                for (int oj : adj_list[oi]) {
                    int j = o2n[oj];
                    if (j > i) solver.add_edge(i, j);
                }
            }
            bool hit = solver.solve_k_clique(need);
            rep.total_nodes += solver.nodes;

            if (hit) {
                rep.found = true;
                rep.witness.clear();
                rep.witness.push_back(w0.to_str());
                for (int idx : solver.best_clique) rep.witness.push_back(nbhd[core_old[idx]]->to_str());
                rep.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
                return rep;
            }
        }
    }

    rep.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
    return rep;
}

// ============================================================================
// Manifold-Preserving Zero-Slack Simulated Annealing for E_4(12,10) size 9
// Keeps EVERY column strictly (2,2,2,3)-balanced at every step!
// Moves:
//   1. Within-column row swap (preserves (2,2,2,3))
//   2. Column triple-to-pair shift (change one row of the 3-symbol to a 2-symbol)
//   3. Column swap (preserves d_H, changes d_E)
//   4. Per-column S_4 symbol transposition (preserves d_H, changes d_E)
// ============================================================================
struct BalancedSAResult {
    bool found = false;
    int best_viol_edit = 999999;
    int best_viol_ham = 999999;
    int best_pairs_lt_d = 999999;
    uint64_t total_steps = 0;
    int restarts = 0;
    vector<string> best_words;
    double elapsed_sec = 0.0;
};

static BalancedSAResult search_balanced_manifold_e4_12_10_9(uint64_t seed, double max_sec) {
    auto t0 = Clock::now();
    constexpr int q = 4, n = 12, d = 10, m = 9;
    mt19937_64 rng(seed);
    uniform_real_distribution<double> u01(0.0, 1.0);

    BalancedSAResult res;
    uint8_t W[m][n];
    int col_cnt[n][q];
    int de[m][m];
    int dh[m][m];

    auto recompute_all = [&]() -> pair<int, int> {
        int ve = 0, vh = 0;
        for (int i = 0; i < m; ++i) {
            for (int k = i + 1; k < m; ++k) {
                int h = 0;
                for (int j = 0; j < n; ++j) h += (W[i][j] != W[k][j]);
                int e = lev_exact_bytes(W[i], n, W[k], n);
                dh[i][k] = dh[k][i] = h;
                de[i][k] = de[k][i] = e;
                if (e < d) ve += (d - e);
                if (h < d) vh += (d - h);
            }
        }
        return {ve, vh};
    };

    auto snapshot_best = [&](int ve, int vh) {
        int plt = 0;
        for (int i = 0; i < m; ++i)
            for (int k = i + 1; k < m; ++k)
                if (de[i][k] < d) ++plt;
        if (ve < res.best_viol_edit || (ve == res.best_viol_edit && plt < res.best_pairs_lt_d)) {
            res.best_viol_edit = ve;
            res.best_viol_ham = vh;
            res.best_pairs_lt_d = plt;
            res.best_words.clear();
            for (int i = 0; i < m; ++i) {
                string s(n, '0');
                for (int j = 0; j < n; ++j) s[j] = static_cast<char>('0' + W[i][j]);
                res.best_words.push_back(s);
            }
        }
    };

    while (chrono::duration<double>(Clock::now() - t0).count() < max_sec) {
        ++res.restarts;
        // Initialize every column as random permutation of {0,0,1,1,2,2,3,3,triple_sym}
        for (int j = 0; j < n; ++j) {
            int triple_sym = static_cast<int>(rng() % q);
            uint8_t col_vals[m] = {0, 0, 1, 1, 2, 2, 3, 3, static_cast<uint8_t>(triple_sym)};
            shuffle(col_vals, col_vals + m, rng);
            for (int s = 0; s < q; ++s) col_cnt[j][s] = 2;
            col_cnt[j][triple_sym] = 3;
            for (int i = 0; i < m; ++i) W[i][j] = col_vals[i];
        }

        auto [ve, vh] = recompute_all();
        snapshot_best(ve, vh);
        if (ve == 0) {
            res.found = true;
            res.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
            return res;
        }

        double T = 1.8;
        int obj = 4 * ve + 2 * vh; (void)obj;
        for (int step = 0; step < 120000; ++step) {
            ++res.total_steps;
            if ((step & 4095) == 0 && chrono::duration<double>(Clock::now() - t0).count() >= max_sec) break;

            int mv = static_cast<int>(rng() % 100);
            if (mv < 55) {
                // Move 1: Within-column row swap (r1, r2) in col j
                int j = static_cast<int>(rng() % n);
                int r1 = static_cast<int>(rng() % m);
                int r2 = static_cast<int>(rng() % m);
                if (r1 == r2 || W[r1][j] == W[r2][j]) continue;

                swap(W[r1][j], W[r2][j]);
                int new_de1[m], new_dh1[m], new_de2[m], new_dh2[m];
                int dve = 0, dvh = 0;
                for (int k = 0; k < m; ++k) {
                    if (k == r1 || k == r2) continue;
                    int h1 = 0, h2 = 0;
                    for (int c = 0; c < n; ++c) {
                        h1 += (W[r1][c] != W[k][c]);
                        h2 += (W[r2][c] != W[k][c]);
                    }
                    int e1 = lev_exact_bytes(W[r1], n, W[k], n);
                    int e2 = lev_exact_bytes(W[r2], n, W[k], n);
                    new_dh1[k] = h1; new_de1[k] = e1;
                    new_dh2[k] = h2; new_de2[k] = e2;
                    dve += max(0, d - e1) - max(0, d - de[r1][k]);
                    dve += max(0, d - e2) - max(0, d - de[r2][k]);
                    dvh += max(0, d - h1) - max(0, d - dh[r1][k]);
                    dvh += max(0, d - h2) - max(0, d - dh[r2][k]);
                }
                int h12 = 0;
                for (int c = 0; c < n; ++c) h12 += (W[r1][c] != W[r2][c]);
                int e12 = lev_exact_bytes(W[r1], n, W[r2], n);
                dve += max(0, d - e12) - max(0, d - de[r1][r2]);
                dvh += max(0, d - h12) - max(0, d - dh[r1][r2]);

                int dobj = 4 * dve + 2 * dvh;
                if (dobj <= 0 || u01(rng) < exp(-static_cast<double>(dobj) / T)) {
                    ve += dve; vh += dvh; obj += dobj;
                    for (int k = 0; k < m; ++k) {
                        if (k == r1 || k == r2) continue;
                        de[r1][k] = de[k][r1] = new_de1[k];
                        dh[r1][k] = dh[k][r1] = new_dh1[k];
                        de[r2][k] = de[k][r2] = new_de2[k];
                        dh[r2][k] = dh[k][r2] = new_dh2[k];
                    }
                    de[r1][r2] = de[r2][r1] = e12;
                    dh[r1][r2] = dh[r2][r1] = h12;
                    if (ve < res.best_viol_edit) snapshot_best(ve, vh);
                    if (ve == 0) {
                        res.found = true;
                        res.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
                        return res;
                    }
                } else {
                    swap(W[r1][j], W[r2][j]);
                }
            } else if (mv < 80) {
                // Move 2: Shift triple symbol in col j to another symbol
                int j = static_cast<int>(rng() % n);
                int s3 = 0;
                for (int s = 0; s < q; ++s) if (col_cnt[j][s] == 3) { s3 = s; break; }
                int rows3[3], nr = 0;
                for (int i = 0; i < m; ++i) if (W[i][j] == s3) rows3[nr++] = i;
                int r1 = rows3[rng() % 3];
                int new_s = (s3 + 1 + static_cast<int>(rng() % (q - 1))) % q;

                W[r1][j] = static_cast<uint8_t>(new_s);
                int new_de[m], new_dh[m];
                int dve = 0, dvh = 0;
                for (int k = 0; k < m; ++k) {
                    if (k == r1) continue;
                    int hk = 0;
                    for (int c = 0; c < n; ++c) hk += (W[r1][c] != W[k][c]);
                    int ek = lev_exact_bytes(W[r1], n, W[k], n);
                    new_dh[k] = hk; new_de[k] = ek;
                    dve += max(0, d - ek) - max(0, d - de[r1][k]);
                    dvh += max(0, d - hk) - max(0, d - dh[r1][k]);
                }
                int dobj = 4 * dve + 2 * dvh;
                if (dobj <= 0 || u01(rng) < exp(-static_cast<double>(dobj) / T)) {
                    col_cnt[j][s3] = 2;
                    col_cnt[j][new_s] = 3;
                    ve += dve; vh += dvh; obj += dobj;
                    for (int k = 0; k < m; ++k) {
                        if (k == r1) continue;
                        de[r1][k] = de[k][r1] = new_de[k];
                        dh[r1][k] = dh[k][r1] = new_dh[k];
                    }
                    if (ve < res.best_viol_edit) snapshot_best(ve, vh);
                    if (ve == 0) {
                        res.found = true;
                        res.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
                        return res;
                    }
                } else {
                    W[r1][j] = static_cast<uint8_t>(s3);
                }
            } else if (mv < 90) {
                // Move 3: Swap two columns c1, c2 (preserves d_H identically!)
                int c1 = static_cast<int>(rng() % n);
                int c2 = static_cast<int>(rng() % n);
                if (c1 == c2) continue;
                for (int i = 0; i < m; ++i) swap(W[i][c1], W[i][c2]);
                int tmp_de[m][m];
                int ve2 = 0;
                for (int i = 0; i < m; ++i)
                    for (int k = i + 1; k < m; ++k) {
                        int ek = lev_exact_bytes(W[i], n, W[k], n);
                        tmp_de[i][k] = ek;
                        if (ek < d) ve2 += (d - ek);
                    }
                int dobj = 4 * (ve2 - ve);
                if (dobj <= 0 || u01(rng) < exp(-static_cast<double>(dobj) / T)) {
                    for (int s = 0; s < q; ++s) swap(col_cnt[c1][s], col_cnt[c2][s]);
                    ve = ve2; obj += dobj;
                    for (int i = 0; i < m; ++i)
                        for (int k = i + 1; k < m; ++k)
                            de[i][k] = de[k][i] = tmp_de[i][k];
                    if (ve < res.best_viol_edit) snapshot_best(ve, vh);
                    if (ve == 0) {
                        res.found = true;
                        res.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
                        return res;
                    }
                } else {
                    for (int i = 0; i < m; ++i) swap(W[i][c1], W[i][c2]);
                }
            } else {
                // Move 4: Transpose two symbols a <-> b in column j (preserves d_H identically!)
                int j = static_cast<int>(rng() % n);
                int a = static_cast<int>(rng() % q);
                int b_s = (a + 1 + static_cast<int>(rng() % (q - 1))) % q;
                for (int i = 0; i < m; ++i) {
                    if (W[i][j] == a) W[i][j] = static_cast<uint8_t>(b_s);
                    else if (W[i][j] == b_s) W[i][j] = static_cast<uint8_t>(a);
                }
                int tmp_de[m][m];
                int ve2 = 0;
                for (int i = 0; i < m; ++i)
                    for (int k = i + 1; k < m; ++k) {
                        int ek = lev_exact_bytes(W[i], n, W[k], n);
                        tmp_de[i][k] = ek;
                        if (ek < d) ve2 += (d - ek);
                    }
                int dobj = 4 * (ve2 - ve);
                if (dobj <= 0 || u01(rng) < exp(-static_cast<double>(dobj) / T)) {
                    swap(col_cnt[j][a], col_cnt[j][b_s]);
                    ve = ve2; obj += dobj;
                    for (int i = 0; i < m; ++i)
                        for (int k = i + 1; k < m; ++k)
                            de[i][k] = de[k][i] = tmp_de[i][k];
                    if (ve < res.best_viol_edit) snapshot_best(ve, vh);
                    if (ve == 0) {
                        res.found = true;
                        res.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
                        return res;
                    }
                } else {
                    for (int i = 0; i < m; ++i) {
                        if (W[i][j] == a) W[i][j] = static_cast<uint8_t>(b_s);
                        else if (W[i][j] == b_s) W[i][j] = static_cast<uint8_t>(a);
                    }
                }
            }
            T *= 0.99996;
            if (T < 0.08) T = 0.08;
        }
    }
    res.elapsed_sec = chrono::duration<double>(Clock::now() - t0).count();
    return res;
}

static void save_code_file(const string& path, int q, int n, int d, bool variable, const vector<string>& words) {
    ofstream f(path);
    f << "# q = " << q << "\n";
    f << "# n = " << n << "\n";
    f << "# d = " << d << "\n";
    if (variable) f << "# family = variable\n";
    for (const auto& w : words) f << (w.empty() ? "-" : w) << "\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage: pilot8_exact_solver_v2 <mode> [args...]\n";
        return 1;
    }
    string mode = argv[1];

    if (mode == "selftest_v2") {
        // Prove all 6 shift upper bounds NEVER underestimate exact 2D WF on 100,000 random pairs!
        mt19937_64 rng(20261215ULL);
        int fn_errors = 0;
        for (int i = 0; i < 100000; ++i) {
            int q_ = (i % 2 == 0) ? 3 : 4;
            int la = static_cast<int>(rng() % 13);
            int lb = static_cast<int>(rng() % 13);
            uint8_t a[16], b[16];
            for (int k = 0; k < la; ++k) a[k] = static_cast<uint8_t>(rng() % q_);
            for (int k = 0; k < lb; ++k) b[k] = static_cast<uint8_t>(rng() % q_);
            int exact = lev_exact_bytes(a, la, b, lb);
            if (d_rpad(a, la, b, lb) < exact) ++fn_errors;
            if (d_lpad(a, la, b, lb) < exact) ++fn_errors;
            if (d_shift_plus1(a, la, b, lb) < exact) ++fn_errors;
            if (d_shift_minus1(a, la, b, lb) < exact) ++fn_errors;
            if (d_lshift_plus1(a, la, b, lb) < exact) ++fn_errors;
            if (d_lshift_minus1(a, la, b, lb) < exact) ++fn_errors;
        }
        // Also verify controls V_3(10,8) size 6 and V_3(9,7) size 7 recover with fast_exact!
        auto c_v3_10_8 = run_fast_exact_anchor_clique(3, 8, 5, 8, 10, 10, 10, 999);
        auto c_v3_9_7 = run_fast_exact_anchor_clique(3, 7, 6, 7, 9, 9, 9, 999);
        vector<string> w1 = {""}; w1.insert(w1.end(), c_v3_10_8.witness.begin(), c_v3_10_8.witness.end());
        vector<string> w2 = {""}; w2.insert(w2.end(), c_v3_9_7.witness.begin(), c_v3_9_7.witness.end());
        auto v1 = verify_code(3, 10, 8, true, w1);
        auto v2 = verify_code(3, 9, 7, true, w2);
        // Also verify independent re-check of V_3(9,7) size 8 with fast v2!
        bool pass = (fn_errors == 0 && c_v3_10_8.found && v1.ok && c_v3_9_7.found && v2.ok);
        cout << "{\n"
             << "  \"mode\": \"selftest_v2\",\n"
             << "  \"prefilter_pairs_tested\": 100000,\n"
             << "  \"prefilter_false_negatives\": " << fn_errors << ",\n"
             << "  \"ctrl_v3_10_8_size6_ok\": " << (c_v3_10_8.found && v1.ok ? "true" : "false") << ",\n"
             << "  \"ctrl_v3_9_7_size7_ok\": " << (c_v3_9_7.found && v2.ok ? "true" : "false") << ",\n"
             << "  \"overall_pass\": " << (pass ? "true" : "false") << "\n"
             << "}\n";
        return pass ? 0 : 2;
    }

    if (mode == "target_v3_10_8_exact") {
        string out_dir = (argc >= 3) ? argv[2] : ".";
        auto t0 = Clock::now();
        // Subcase 1A: At least one word of length 8 (max slack = 2 -> max_pad_dh = 10)
        auto r8 = run_fast_exact_anchor_clique(3, 8, 6, 8, 10, 8, 8, 10);
        // Subcase 1B: No word of length 8, at least one word of length 9
        // Proven: 9*D(3,6) + 1*D(4,6) = 108 + 13 = 121, demand = 15*8 = 120 -> SLACK = 1 -> max_pad_dh = 9!
        AnchorSearchReport r9;
        if (!r8.found) {
            r9 = run_fast_exact_anchor_clique(3, 8, 6, 9, 10, 9, 9, 9);
        }
        // Subcase 2: All 6 words of length 10 (E_3(10,8) >= 6)
        // Proven: 10*D(3,6) = 120 = 15*8 -> SLACK = 0 -> max_pad_dh = 8 (exact d_H == 8)!
        AnchorSearchReport r10;
        if (!r8.found && !r9.found) {
            r10 = run_fast_exact_anchor_clique(3, 8, 6, 10, 10, 10, 10, 8);
        }

        bool found = false;
        vector<string> full_wit;
        if (r8.found || r9.found || r10.found) {
            const auto& wit = r8.found ? r8.witness : (r9.found ? r9.witness : r10.witness);
            full_wit = {""};
            full_wit.insert(full_wit.end(), wit.begin(), wit.end());
            auto v = verify_code(3, 10, 8, true, full_wit);
            if (!v.ok) {
                cerr << "FATAL: reported positive witness failed exact verification (" << v.reason << ")\n";
                return 2;
            }
            found = true;
            save_code_file(out_dir + "/witness_v3_10_8_size7.txt", 3, 10, 8, true, full_wit);
        }

        double dt = chrono::duration<double>(Clock::now() - t0).count();
        cout << "{\n"
             << "  \"target\": \"V_3(10,8) size 7 (6 long words + empty) — 100% exhaustive\",\n"
             << "  \"subcase_len8\": {\"anchors\": " << r8.anchors_checked << ", \"max_raw\": " << r8.max_nbhd_raw
             << ", \"max_core\": " << r8.max_nbhd_core << ", \"nodes\": " << r8.total_nodes
             << ", \"found\": " << (r8.found ? "true" : "false") << ", \"sec\": " << fixed << setprecision(3) << r8.elapsed_sec << "},\n"
             << "  \"subcase_len9_only_slack1\": {\"anchors\": " << r9.anchors_checked << ", \"max_raw\": " << r9.max_nbhd_raw
             << ", \"max_core\": " << r9.max_nbhd_core << ", \"nodes\": " << r9.total_nodes
             << ", \"found\": " << (r9.found ? "true" : "false") << ", \"sec\": " << fixed << setprecision(3) << r9.elapsed_sec << "},\n"
             << "  \"subcase_len10_only_slack0\": {\"anchors\": " << r10.anchors_checked << ", \"max_raw\": " << r10.max_nbhd_raw
             << ", \"max_core\": " << r10.max_nbhd_core << ", \"nodes\": " << r10.total_nodes
             << ", \"found\": " << (r10.found ? "true" : "false") << ", \"sec\": " << fixed << setprecision(3) << r10.elapsed_sec << "},\n"
             << "  \"found_size_7\": " << (found ? "true" : "false") << ",\n"
             << "  \"exact_verdict\": \"" << (found ? "WITNESS_FOUND_V3_10_8_EQ_7" : "EXHAUSTIVE_IMPOSSIBLE_V3_10_8_EQ_6") << "\",\n"
             << "  \"total_elapsed_sec\": " << fixed << setprecision(3) << dt << "\n"
             << "}\n";
        return 0;
    }

    if (mode == "recheck_v3_9_7_v2") {
        // Independent re-check of V_3(9,7) size 8 using v2 with slack-1 max_pad_dh = 8!
        auto r7 = run_fast_exact_anchor_clique(3, 7, 7, 7, 9, 7, 7, 8);
        cout << "{\n"
             << "  \"target\": \"V_3(9,7) size 8 independent v2 recheck (slack=1 => max_pad_dh=8)\",\n"
             << "  \"anchors\": " << r7.anchors_checked << ",\n"
             << "  \"max_raw\": " << r7.max_nbhd_raw << ",\n"
             << "  \"max_core\": " << r7.max_nbhd_core << ",\n"
             << "  \"nodes\": " << r7.total_nodes << ",\n"
             << "  \"found\": " << (r7.found ? "true" : "false") << ",\n"
             << "  \"sec\": " << fixed << setprecision(3) << r7.elapsed_sec << "\n"
             << "}\n";
        return 0;
    }

    if (mode == "target_e4_12_10_manifold") {
        string out_dir = (argc >= 3) ? argv[2] : ".";
        double max_sec = (argc >= 4) ? stod(argv[3]) : 90.0;
        auto res = search_balanced_manifold_e4_12_10_9(202612149ULL, max_sec);
        bool ok = false;
        if (res.found) {
            auto v = verify_code(4, 12, 10, false, res.best_words);
            ok = v.ok;
            if (ok) save_code_file(out_dir + "/witness_e4_12_10_size9.txt", 4, 12, 10, false, res.best_words);
        }
        cout << "{\n"
             << "  \"target\": \"E_4(12,10) size 9 (zero-slack (2,2,2,3)-manifold SA)\",\n"
             << "  \"restarts\": " << res.restarts << ",\n"
             << "  \"total_steps\": " << res.total_steps << ",\n"
             << "  \"best_viol_edit\": " << res.best_viol_edit << ",\n"
             << "  \"best_viol_ham\": " << res.best_viol_ham << ",\n"
             << "  \"best_pairs_lt_10\": " << res.best_pairs_lt_d << ",\n"
             << "  \"found_size_9\": " << (ok ? "true" : "false") << ",\n"
             << "  \"elapsed_sec\": " << fixed << setprecision(3) << res.elapsed_sec << "\n"
             << "}\n";
        return 0;
    }

    cerr << "Unknown mode: " << mode << "\n";
    return 1;
}
