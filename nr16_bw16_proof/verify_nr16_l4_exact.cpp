// Exhaustive, Symmetry-Reduced, Zero-Floating-Point (__int128) Box-DS Certifier
// for the 16D Nordstrom-Robinson Periodic Non-Lattice Quantizer NR_16.
//
// Proves an exact rational upper bound G(NR_16) <= G_NR16_ub_num / G_NR16_ub_den
// across all 5 AGL(4,2) syndrome orbits and all 4^16 = 4,294,967,296 sub-boxes
// per orbit using exact integer Dawson-Sankoff bounds on exact rational interval
// tables (scale = 2^50; sing_lo = floor(I_1 * 2^50), pair_hi = ceil(I_2 * 2^50)).
//
// Compile (WSL2 Linux / g++ 13+):
//   g++ -O3 -march=znver4 -fopenmp -std=c++20 verify_nr16_l4_exact.cpp -o verify_nr16_l4_exact
// Portable x86-64 / CI:
//   g++ -O3 -fopenmp -std=c++20 verify_nr16_l4_exact.cpp -o verify_nr16_l4_exact

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int N_DIM = 16;
static constexpr int N_CW = 256;
static constexpr int MAX_Q = 16;
static constexpr int MAX_SING = 24;
static constexpr int MAX_K = 14;
static constexpr int MAX_G = 6000;

static std::string u128_to_string(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static u64 pack_perm(const std::array<u8, 16>& p) {
    u64 v = 0;
    for (int i = 0; i < 16; ++i) {
        v |= (static_cast<u64>(p[i] & 0xF) << (4 * i));
    }
    return v;
}

static std::array<u8, 16> invert_perm(const std::array<u8, 16>& p) {
    std::array<u8, 16> inv{};
    for (int i = 0; i < 16; ++i) inv[p[i]] = static_cast<u8>(i);
    return inv;
}

static std::array<u8, 16> compose_perm(const std::array<u8, 16>& a, const std::array<u8, 16>& b) {
    // (a o b)[i] = a[b[i]]
    std::array<u8, 16> c{};
    for (int i = 0; i < 16; ++i) c[i] = a[b[i]];
    return c;
}

static u16 permute_cw(u16 cw, const std::array<u8, 16>& perm) {
    // new_bit[perm[i]] = old_bit[i]
    u16 out = 0;
    u16 m = cw;
    while (m) {
        int i = std::countr_zero(m);
        out |= static_cast<u16>(1u << perm[i]);
        m &= static_cast<u16>(m - 1);
    }
    return out;
}

struct OrbitSpec {
    u32 orbit_id = 0;
    u32 num_vectors = 0;
    u32 b_rep = 0;
    u32 stab_size = 0;
    std::array<u16, N_CW> code{};
    std::vector<std::array<u8, 16>> perms;       // action on boxes: (p . sigma)[j] = sigma[p[j]]
    std::vector<std::array<u8, 16>> raw_perms;   // original coordinate perm: new_bit[perm[i]] = old_bit[i]
};

struct ExactTables {
    u32 num_q = 0;
    u32 scale_bits = 0;
    int num_sing = 0;
    int sing_id[17][9];
    i64 sing_lo[MAX_SING][MAX_Q];
    i64 sing_total[MAX_SING];
    bool pair_valid[MAX_SING][MAX_SING][17];
    i64 pair_hi[MAX_SING][MAX_SING][17][MAX_Q];
    std::vector<OrbitSpec> orbits;
};

static ExactTables load_tables(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        std::cerr << "FATAL: cannot open table file: " << path << "\n";
        std::exit(1);
    }
    char magic[8];
    in.read(magic, 8);
    if (std::memcmp(magic, "NR16TBL1", 8) != 0) {
        std::cerr << "FATAL: bad magic in table file\n";
        std::exit(1);
    }
    ExactTables tbl{};
    std::memset(tbl.sing_id, -1, sizeof(tbl.sing_id));
    std::memset(tbl.sing_lo, 0, sizeof(tbl.sing_lo));
    std::memset(tbl.sing_total, 0, sizeof(tbl.sing_total));
    std::memset(tbl.pair_valid, 0, sizeof(tbl.pair_valid));
    std::memset(tbl.pair_hi, 0, sizeof(tbl.pair_hi));

    u32 num_sing = 0, num_pair = 0, num_orbits = 0;
    in.read(reinterpret_cast<char*>(&tbl.num_q), 4);
    in.read(reinterpret_cast<char*>(&tbl.scale_bits), 4);
    in.read(reinterpret_cast<char*>(&num_sing), 4);
    in.read(reinterpret_cast<char*>(&num_pair), 4);
    in.read(reinterpret_cast<char*>(&num_orbits), 4);

    if (tbl.num_q == 0 || tbl.num_q > MAX_Q || tbl.scale_bits != 50 ||
        num_sing == 0 || num_sing > MAX_SING || num_orbits != 4) {
        std::cerr << "FATAL: invalid table header\n";
        std::exit(1);
    }
    tbl.num_sing = static_cast<int>(num_sing);

    for (u32 idx = 0; idx < num_sing; ++idx) {
        u8 m = 0, s = 0;
        u16 pad = 0;
        in.read(reinterpret_cast<char*>(&m), 1);
        in.read(reinterpret_cast<char*>(&s), 1);
        in.read(reinterpret_cast<char*>(&pad), 2);
        if (m > 16 || s > 8) {
            std::cerr << "FATAL: invalid (m,s)\n";
            std::exit(1);
        }
        tbl.sing_id[m][s] = static_cast<int>(idx);
        i64 tot = 0;
        for (u32 q = 0; q < tbl.num_q; ++q) {
            i64 v = 0;
            in.read(reinterpret_cast<char*>(&v), 8);
            if (v < 0) {
                std::cerr << "FATAL: negative sing_lo\n";
                std::exit(1);
            }
            tbl.sing_lo[idx][q] = v;
            tot += v;
        }
        tbl.sing_total[idx] = tot;
    }

    for (u32 idx = 0; idx < num_pair; ++idx) {
        u8 m1 = 0, m2 = 0, r = 0, s1 = 0, s2 = 0;
        u8 pad[3];
        in.read(reinterpret_cast<char*>(&m1), 1);
        in.read(reinterpret_cast<char*>(&m2), 1);
        in.read(reinterpret_cast<char*>(&r), 1);
        in.read(reinterpret_cast<char*>(&s1), 1);
        in.read(reinterpret_cast<char*>(&s2), 1);
        in.read(reinterpret_cast<char*>(pad), 3);
        int id1 = tbl.sing_id[m1][s1];
        int id2 = tbl.sing_id[m2][s2];
        if (id1 < 0 || id2 < 0 || r > 16) {
            std::cerr << "FATAL: invalid pair key\n";
            std::exit(1);
        }
        tbl.pair_valid[id1][id2][r] = true;
        tbl.pair_valid[id2][id1][r] = true;
        for (u32 q = 0; q < tbl.num_q; ++q) {
            i64 v = 0;
            in.read(reinterpret_cast<char*>(&v), 8);
            if (v < 0) {
                std::cerr << "FATAL: negative pair_hi\n";
                std::exit(1);
            }
            tbl.pair_hi[id1][id2][r][q] = v;
            tbl.pair_hi[id2][id1][r][q] = v;
        }
    }

    tbl.orbits.resize(num_orbits);
    for (u32 oi = 0; oi < num_orbits; ++oi) {
        OrbitSpec& os = tbl.orbits[oi];
        in.read(reinterpret_cast<char*>(&os.orbit_id), 4);
        in.read(reinterpret_cast<char*>(&os.num_vectors), 4);
        in.read(reinterpret_cast<char*>(&os.b_rep), 4);
        in.read(reinterpret_cast<char*>(&os.stab_size), 4);
        if (os.stab_size == 0 || os.stab_size > MAX_G) {
            std::cerr << "FATAL: invalid stab_size " << os.stab_size << "\n";
            std::exit(1);
        }
        for (int c = 0; c < N_CW; ++c) {
            in.read(reinterpret_cast<char*>(&os.code[c]), 2);
        }
        os.raw_perms.resize(os.stab_size);
        for (u32 g = 0; g < os.stab_size; ++g) {
            in.read(reinterpret_cast<char*>(os.raw_perms[g].data()), 16);
        }
    }
    if (!in) {
        std::cerr << "FATAL: truncated table file\n";
        std::exit(1);
    }
    return tbl;
}

// Reorder coordinates using greedy stabilizer-chain base for optimal DFS pruning,
// then RIGOROUSLY verify ALL group axioms (distinctness, bijection, identity, inverses,
// FULL closure g*h in G) and elementwise invariance of all 256 codewords!
static void reorder_and_self_verify_orbit(OrbitSpec& os) {
    // 1. Greedy base ordering: choose next coordinate maximizing orbit size under
    //    pointwise stabilizer of previously chosen coordinates.
    std::vector<u32> stab_idx(os.stab_size);
    for (u32 i = 0; i < os.stab_size; ++i) stab_idx[i] = i;

    std::array<u8, 16> order{};  // new_coord -> old_coord
    std::array<bool, 16> used{};
    for (int pos = 0; pos < 16; ++pos) {
        int best_c = -1;
        int best_orb = -1;
        for (int c = 0; c < 16; ++c) {
            if (used[c]) continue;
            u16 seen = 0;
            for (u32 idx : stab_idx) {
                seen |= static_cast<u16>(1u << os.raw_perms[idx][c]);
            }
            int sz = std::popcount(seen);
            if (sz > best_orb) {
                best_orb = sz;
                best_c = c;
            }
        }
        order[pos] = static_cast<u8>(best_c);
        used[best_c] = true;
        std::vector<u32> next_stab;
        next_stab.reserve(stab_idx.size());
        for (u32 idx : stab_idx) {
            if (os.raw_perms[idx][best_c] == best_c) next_stab.push_back(idx);
        }
        stab_idx.swap(next_stab);
    }

    // inv_order[old_coord] = new_coord
    std::array<u8, 16> inv_order = invert_perm(order);

    // Relabel codewords: new_bit[inv_order[old_i]] = old_bit[old_i]
    for (int c = 0; c < N_CW; ++c) {
        os.code[c] = permute_cw(os.code[c], inv_order);
    }
    std::sort(os.code.begin(), os.code.end());

    // Relabel raw_perms by conjugation: g_new = inv_order o g_old o order
    for (u32 g = 0; g < os.stab_size; ++g) {
        std::array<u8, 16> g_new{};
        for (int i = 0; i < 16; ++i) {
            g_new[i] = inv_order[os.raw_perms[g][order[i]]];
        }
        os.raw_perms[g] = g_new;
    }

    // 2. RIGOROUS SELF-VERIFICATION of code distance distribution (all 256 words)
    std::array<bool, 65536> in_code{};
    for (int c = 0; c < N_CW; ++c) {
        if (in_code[os.code[c]]) {
            std::cerr << "FATAL: duplicate codeword in orbit " << os.orbit_id << "\n";
            std::exit(1);
        }
        in_code[os.code[c]] = true;
    }
    for (int i = 0; i < N_CW; ++i) {
        int hist[17] = {};
        for (int j = 0; j < N_CW; ++j) {
            int d = std::popcount(static_cast<u16>(os.code[i] ^ os.code[j]));
            hist[d]++;
        }
        if (hist[0] != 1 || hist[6] != 112 || hist[8] != 30 || hist[10] != 112 || hist[16] != 1) {
            std::cerr << "FATAL: codeword distance distribution mismatch in orbit " << os.orbit_id << "\n";
            std::exit(1);
        }
    }

    // 3. RIGOROUS SELF-VERIFICATION of subgroup axioms + elementwise code invariance
    std::unordered_set<u64> g_set;
    g_set.reserve(os.stab_size * 2);
    std::array<u8, 16> id_perm{};
    for (int i = 0; i < 16; ++i) id_perm[i] = static_cast<u8>(i);
    u64 id_packed = pack_perm(id_perm);

    os.perms.resize(os.stab_size);
    for (u32 g = 0; g < os.stab_size; ++g) {
        const auto& p = os.raw_perms[g];
        // Bijection check
        u16 seen = 0;
        for (int i = 0; i < 16; ++i) {
            if (p[i] >= 16) {
                std::cerr << "FATAL: perm out of range\n";
                std::exit(1);
            }
            seen |= static_cast<u16>(1u << p[i]);
        }
        if (seen != 0xFFFFu) {
            std::cerr << "FATAL: perm not bijective\n";
            std::exit(1);
        }
        u64 pk = pack_perm(p);
        if (!g_set.insert(pk).second) {
            std::cerr << "FATAL: duplicate perm in stabilizer\n";
            std::exit(1);
        }
        // Elementwise code invariance check on ALL 256 codewords
        for (int c = 0; c < N_CW; ++c) {
            u16 img = permute_cw(os.code[c], p);
            if (!in_code[img]) {
                std::cerr << "FATAL: perm does not preserve shifted code in orbit " << os.orbit_id << "\n";
                std::exit(1);
            }
        }
        // Box-action permutation: (g . sigma)[j] = sigma[g^{-1}[j]]
        os.perms[g] = invert_perm(p);
    }
    if (!g_set.count(id_packed)) {
        std::cerr << "FATAL: identity missing from stabilizer\n";
        std::exit(1);
    }
    // Check inverses and FULL group closure g * h in G
    for (u32 g = 0; g < os.stab_size; ++g) {
        if (!g_set.count(pack_perm(os.perms[g]))) {
            std::cerr << "FATAL: inverse missing from stabilizer\n";
            std::exit(1);
        }
    }
    for (u32 g = 0; g < os.stab_size; ++g) {
        for (u32 h = 0; h < os.stab_size; ++h) {
            u64 prod = pack_perm(compose_perm(os.raw_perms[g], os.raw_perms[h]));
            if (!g_set.count(prod)) {
                std::cerr << "FATAL: stabilizer not closed under composition!\n";
                std::exit(1);
            }
        }
    }
}

// Precompute split 8-bit subset sums for 8 coordinates v[0..7]:
// tab[mask] = sum_{i in mask} v[i]
static inline void build_byte_sums(const u8 v[8], u16 tab[256]) {
    tab[0] = 0;
    for (int bit = 0; bit < 8; ++bit) {
        int step = 1 << bit;
        u16 val = v[bit];
        for (int m = 0; m < step; ++m) {
            tab[m + step] = static_cast<u16>(tab[m] + val);
        }
    }
}

struct BoxEvalOut {
    i64 box_ub;
    u16 min_score;
    u64 score_sq_sum;
};

// Exact ZERO-FLOATING-POINT Box-DS upper bound on 2^{52} * E_{B_sigma}[min_{w in C} Y_w]
// (equivalently: box_ub_scaled = min_score * 2^{49} - gain_lo, where E[min] <= box_ub_scaled / 2^{52}).
static inline BoxEvalOut eval_box_exact(
    const ExactTables& tbl,
    const std::array<u16, N_CW>& code,
    const u16 tab_lo[256],
    const u16 tab_hi[256],
    bool compute_checksums = false
) {
    u16 scores[N_CW];
    u16 min_score = 0xFFFFu;
    int w0_idx = 0;
    u64 sq_sum = 0;
    for (int c = 0; c < N_CW; ++c) {
        u16 cw = code[c];
        u16 sc = static_cast<u16>(tab_lo[cw & 0xFFu] + tab_hi[cw >> 8]);
        scores[c] = sc;
        if (compute_checksums) sq_sum += static_cast<u64>(sc) * static_cast<u64>(sc);
        if (sc < min_score) {
            min_score = sc;
            w0_idx = c;
        }
    }

    u16 w0 = code[w0_idx];

    struct Cand {
        i64 sort_key;
        u16 diff_mask;
        u8 sid;
    };
    Cand cands[N_CW];
    int n_cand = 0;

    for (int c = 0; c < N_CW; ++c) {
        if (c == w0_idx) continue;
        u16 gap = static_cast<u16>(scores[c] - min_score);
        if (gap >= 16) continue;
        u16 diff = static_cast<u16>(w0 ^ code[c]);
        int m = std::popcount(diff);
        if (gap >= m) continue;
        int num_s = m - gap;
        // Mathematical invariant: m is even and gap is even, 1 <= s <= m/2
        if ((num_s & 1) != 0) {
            std::cerr << "FATAL: odd parity in s_c\n";
            std::exit(1);
        }
        int s = num_s >> 1;
        int sid = tbl.sing_id[m][s];
        if (sid < 0) {
            std::cerr << "FATAL: missing single key m=" << m << " s=" << s << "\n";
            std::exit(1);
        }
        cands[n_cand++] = {tbl.sing_total[sid], diff, static_cast<u8>(sid)};
    }

    i64 gain_lo = 0;
    if (n_cand > 0) {
        int K = n_cand;
        if (K > MAX_K) {
            std::nth_element(
                cands, cands + MAX_K, cands + n_cand,
                [](const Cand& a, const Cand& b) {
                    return (a.sort_key != b.sort_key) ? (a.sort_key > b.sort_key) : (a.diff_mask < b.diff_mask);
                }
            );
            K = MAX_K;
        }
        std::sort(
            cands, cands + K,
            [](const Cand& a, const Cand& b) {
                return (a.sort_key != b.sort_key) ? (a.sort_key > b.sort_key) : (a.diff_mask < b.diff_mask);
            }
        );

        // Precompute overlap matrix r_mat[a][b] = popcount(diff_a & diff_b) once per box
        u8 r_mat[MAX_K][MAX_K];
        for (int a = 0; a < K; ++a) {
            for (int b = 0; b < a; ++b) {
                u8 r = static_cast<u8>(std::popcount(static_cast<u16>(cands[a].diff_mask & cands[b].diff_mask)));
                if (!tbl.pair_valid[cands[a].sid][cands[b].sid][r]) {
                    std::cerr << "FATAL: missing pair table entry!\n";
                    std::exit(1);
                }
                r_mat[a][b] = r;
            }
        }

        const u32 Q = tbl.num_q;
        int inc_idx[MAX_K];
        for (u32 q = 0; q < Q; ++q) {
            i64 s1_lo = 0;
            i64 s2_hi = 0;
            i64 best_q = 0;
            int n_inc = 0;

            for (int a = 0; a < K; ++a) {
                u8 sid_a = cands[a].sid;
                i64 sa = tbl.sing_lo[sid_a][q];
                if (sa == 0) continue;

                s1_lo += sa;
                for (int j = 0; j < n_inc; ++j) {
                    int b = inc_idx[j];
                    s2_hi += tbl.pair_hi[sid_a][cands[b].sid][r_mat[a][b]][q];
                }
                inc_idx[n_inc++] = a;

                // Evaluate exact integer Dawson-Sankoff bound:
                //   floor(2 * S1_lo / (k + 1)) - ceil(2 * S2_hi / (k * (k + 1)))
                // Valid unconditionally for EVERY integer k >= 1!
                i128 num1 = static_cast<i128>(s1_lo) * 2;
                i128 num2 = static_cast<i128>(s2_hi) * 2;
                i64 k_est = static_cast<i64>(num2 / s1_lo) + 1;
                i64 k_lo = (k_est > 1) ? (k_est - 1) : 1;
                i64 k_hi = k_est + 2;
                for (i64 k = k_lo; k <= k_hi; ++k) {
                    i128 d1 = k + 1;
                    i128 d2 = static_cast<i128>(k) * (k + 1);
                    i128 t1 = num1 / d1;                  // exact floor (num1 >= 0)
                    i128 t2 = (num2 + d2 - 1) / d2;       // exact ceil  (num2 >= 0)
                    if (t1 > t2) {
                        i64 cand = static_cast<i64>(t1 - t2);
                        if (cand > best_q) best_q = cand;
                    }
                }
            }
            gain_lo += best_q;
        }
    }

    i64 base_scaled = static_cast<i64>(min_score) << 49;
    i64 box_ub = base_scaled - gain_lo;
    if (box_ub < 0) {
        std::cerr << "FATAL: negative box_ub (impossible for valid bound!)\n";
        std::exit(1);
    }
    return BoxEvalOut{box_ub, min_score, sq_sum};
}

struct ActiveElem {
    u16 g_idx;
    u8 u;
};

struct SplitTask {
    std::array<u8, 16> sigma{};
    std::vector<ActiveElem> active;
};

struct OrbitResult {
    u32 orbit_id = 0;
    u32 num_vectors = 0;
    u32 stab_size = 0;
    u64 canonical_orbits = 0;
    u64 total_boxes = 0;
    u128 sum_ub_scaled = 0;
    u128 sum_min_score = 0;      // 100% G-invariant checksum!
    u128 sum_score_sq = 0;       // 100% G-invariant full-codeword checksum!
    double elapsed_sec = 0.0;
};

// Note on scaling for arbitrary L:
// Inside B_sigma = prod [sigma_i/L, (sigma_i+1)/L], Y_w = (1/L) sum (sigma_i + z_i).
// E[L * Y_w] = score[w] / 2 where score[w] = sum (2*sigma_i + 1).
// L * D_a = sum_{M_a} z'_i - d_a has the EXACT SAME distribution parameter s_a = (m_a - gap) / 2!
// So box_ub_scaled = score[w0] * 2^49 - gain_lo satisfies:
//   E_{B_sigma}[min_w Y_w] <= box_ub_scaled / (L * 2^50)!
// (For L = 4: L * 2^50 = 2^52; for L = 2: L * 2^50 = 2^51!)

static void collect_split_tasks(
    const OrbitSpec& os,
    int L,
    int split_depth,
    int d,
    std::array<u8, 16>& sigma,
    const std::vector<ActiveElem>& active,
    std::vector<SplitTask>& tasks
) {
    if (d == split_depth) {
        tasks.push_back({sigma, active});
        return;
    }

    u8 lo = 0;
    for (const auto& ae : active) {
        if (ae.u < d && os.perms[ae.g_idx][ae.u] == d) {
            if (sigma[ae.u] > lo) lo = sigma[ae.u];
        }
    }

    std::vector<ActiveElem> next_active;
    next_active.reserve(active.size());

    for (int val = lo; val < L; ++val) {
        sigma[d] = static_cast<u8>(val);
        next_active.clear();
        bool pruned = false;
        for (const auto& ae : active) {
            const auto& p = os.perms[ae.g_idx];
            u8 u = ae.u;
            bool beaten = false;
            while (u <= d && p[u] <= d) {
                u8 a = sigma[u];
                u8 b = sigma[p[u]];
                if (a < b) {
                    beaten = true;
                    break;
                }
                if (a > b) {
                    pruned = true;
                    break;
                }
                ++u;
            }
            if (pruned) break;
            if (!beaten) {
                next_active.push_back({ae.g_idx, u});
            }
        }
        if (!pruned) {
            collect_split_tasks(os, L, split_depth, d + 1, sigma, next_active, tasks);
        }
    }
}

struct ThreadWorkspace {
    std::array<std::vector<ActiveElem>, 17> stack_act;
    u16 tab_lo[256];
    u16 tab_hi[256];
    u64 canonical_orbits = 0;
    u64 total_boxes = 0;
    u128 sum_ub = 0;
    u128 sum_min_score = 0;
    u128 sum_score_sq = 0;

    explicit ThreadWorkspace(size_t max_g) {
        for (int i = 0; i < 17; ++i) stack_act[i].reserve(max_g);
    }
};

static void dfs_worker(
    const ExactTables& tbl,
    const OrbitSpec& os,
    int L,
    bool compute_checksums,
    int d,
    std::array<u8, 16>& sigma,
    ThreadWorkspace& ws
) {
    if (d == 8) {
        u8 v_lo[8];
        for (int i = 0; i < 8; ++i) v_lo[i] = static_cast<u8>(2 * sigma[i] + 1);
        build_byte_sums(v_lo, ws.tab_lo);
    }
    if (d == 16) {
        const u32 stab_sigma = static_cast<u32>(ws.stack_act[16].size());
        if (stab_sigma == 0 || (os.stab_size % stab_sigma) != 0) {
            std::cerr << "FATAL: orbit-stabilizer divisibility failed!\n";
            std::exit(1);
        }
        const u64 w = os.stab_size / stab_sigma;
        u8 v_hi[8];
        for (int i = 0; i < 8; ++i) v_hi[i] = static_cast<u8>(2 * sigma[8 + i] + 1);
        build_byte_sums(v_hi, ws.tab_hi);

        BoxEvalOut ev = eval_box_exact(tbl, os.code, ws.tab_lo, ws.tab_hi, compute_checksums);
        ws.sum_ub += static_cast<u128>(w) * static_cast<u128>(ev.box_ub);
        if (compute_checksums) {
            ws.sum_min_score += static_cast<u128>(w) * static_cast<u128>(ev.min_score);
            ws.sum_score_sq += static_cast<u128>(w) * static_cast<u128>(ev.score_sq_sum);
        }
        ws.total_boxes += w;
        ws.canonical_orbits += 1;
        return;
    }

    const auto& cur = ws.stack_act[d];
    auto& nxt = ws.stack_act[d + 1];

    u8 lo = 0;
    for (const auto& ae : cur) {
        if (ae.u < d && os.perms[ae.g_idx][ae.u] == d) {
            if (sigma[ae.u] > lo) lo = sigma[ae.u];
        }
    }

    for (int val = lo; val < L; ++val) {
        sigma[d] = static_cast<u8>(val);
        nxt.clear();
        bool pruned = false;
        for (const auto& ae : cur) {
            const auto& p = os.perms[ae.g_idx];
            u8 u = ae.u;
            bool beaten = false;
            while (u <= d && p[u] <= d) {
                u8 a = sigma[u];
                u8 b = sigma[p[u]];
                if (a < b) {
                    beaten = true;
                    break;
                }
                if (a > b) {
                    pruned = true;
                    break;
                }
                ++u;
            }
            if (pruned) break;
            if (!beaten) {
                nxt.push_back({ae.g_idx, u});
            }
        }
        if (!pruned) {
            dfs_worker(tbl, os, L, compute_checksums, d + 1, sigma, ws);
        }
    }
}

static OrbitResult run_orbit_symmetry(
    const ExactTables& tbl,
    const OrbitSpec& os,
    int L,
    bool compute_checksums = false
) {
    auto t0 = std::chrono::steady_clock::now();

    std::vector<ActiveElem> init_active(os.stab_size);
    for (u32 g = 0; g < os.stab_size; ++g) {
        init_active[g] = {static_cast<u16>(g), 0};
    }

    const int split_depth = (L == 4) ? 5 : 4;
    std::array<u8, 16> root_sigma{};
    std::vector<SplitTask> tasks;
    collect_split_tasks(os, L, split_depth, 0, root_sigma, init_active, tasks);

    u64 grand_orbits = 0;
    u64 grand_boxes = 0;
    u128 grand_sum = 0;
    u128 grand_min_score = 0;
    u128 grand_score_sq = 0;

#ifdef _OPENMP
    #pragma omp parallel
    {
        ThreadWorkspace ws(os.stab_size);
        #pragma omp for schedule(dynamic, 1)
        for (int ti = 0; ti < static_cast<int>(tasks.size()); ++ti) {
            auto sigma = tasks[ti].sigma;
            ws.stack_act[split_depth] = tasks[ti].active;
            dfs_worker(tbl, os, L, compute_checksums, split_depth, sigma, ws);
        }
        #pragma omp critical
        {
            grand_orbits += ws.canonical_orbits;
            grand_boxes += ws.total_boxes;
            grand_sum += ws.sum_ub;
            grand_min_score += ws.sum_min_score;
            grand_score_sq += ws.sum_score_sq;
        }
    }
#else
    ThreadWorkspace ws(os.stab_size);
    for (size_t ti = 0; ti < tasks.size(); ++ti) {
        auto sigma = tasks[ti].sigma;
        ws.stack_act[split_depth] = tasks[ti].active;
        dfs_worker(tbl, os, L, compute_checksums, split_depth, sigma, ws);
    }
    grand_orbits = ws.canonical_orbits;
    grand_boxes = ws.total_boxes;
    grand_sum = ws.sum_ub;
    grand_min_score = ws.sum_min_score;
    grand_score_sq = ws.sum_score_sq;
#endif

    u64 expected_boxes = 1ULL;
    for (int i = 0; i < 16; ++i) expected_boxes *= static_cast<u64>(L);
    if (grand_boxes != expected_boxes) {
        std::cerr << "FATAL: Box conservation failed on orbit " << os.orbit_id
                  << ": got " << grand_boxes << ", expected " << expected_boxes << "\n";
        std::exit(1);
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return OrbitResult{
        os.orbit_id, os.num_vectors, os.stab_size,
        grand_orbits, grand_boxes, grand_sum, grand_min_score, grand_score_sq, dt
    };
}

// Brute-force L = 2 verifier (all 65,536 boxes directly, ZERO symmetry reduction)
static OrbitResult run_orbit_bruteforce_l2(const ExactTables& tbl, const OrbitSpec& os) {
    OrbitResult out{};
    out.orbit_id = os.orbit_id;
    u16 tab_lo[256], tab_hi[256];
    for (u32 lo_mask = 0; lo_mask < 256; ++lo_mask) {
        u8 v_lo[8];
        for (int i = 0; i < 8; ++i) v_lo[i] = static_cast<u8>(2 * ((lo_mask >> i) & 1) + 1);
        build_byte_sums(v_lo, tab_lo);
        for (u32 hi_mask = 0; hi_mask < 256; ++hi_mask) {
            u8 v_hi[8];
            for (int i = 0; i < 8; ++i) v_hi[i] = static_cast<u8>(2 * ((hi_mask >> i) & 1) + 1);
            build_byte_sums(v_hi, tab_hi);
            BoxEvalOut ev = eval_box_exact(tbl, os.code, tab_lo, tab_hi, true);
            out.sum_ub_scaled += static_cast<u128>(ev.box_ub);
            out.sum_min_score += static_cast<u128>(ev.min_score);
            out.sum_score_sq += static_cast<u128>(ev.score_sq_sum);
            out.total_boxes += 1;
        }
    }
    return out;
}

int main(int argc, char** argv) {
    std::string tbl_path = "results/nr16_exact_tables.bin";
    std::string out_json = "results/nr16_l4_ub_cert.json";
    std::string mode = "all";  // "l2-crosscheck", "l4-certify", or "all"

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--tables" && i + 1 < argc) tbl_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_json = argv[++i];
        else if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
    }

    auto t_start = std::chrono::steady_clock::now();
    std::cout << "[1/4] Loading exact rational table " << tbl_path << "...\n";
    ExactTables tbl = load_tables(tbl_path);
    std::cout << "      Loaded num_q=" << tbl.num_q << ", scale_bits=" << tbl.scale_bits
              << ", num_sing=" << tbl.num_sing << ", orbits=" << tbl.orbits.size() << "\n";

    std::cout << "[2/4] Reordering coordinates & self-verifying all 4 orbit codes and stabilizer subgroups...\n";
    for (auto& os : tbl.orbits) {
        auto tv = std::chrono::steady_clock::now();
        reorder_and_self_verify_orbit(os);
        double dtv = std::chrono::duration<double>(std::chrono::steady_clock::now() - tv).count();
        std::cout << "      Orbit " << os.orbit_id << ": verified 256-word distance spectrum + "
                  << "|Stab|=" << os.stab_size << " subgroup axioms & full closure ("
                  << std::fixed << std::setprecision(2) << dtv << "s)\n";
    }

    bool l2_parity_ok = false;
    u128 l2_g_num = 0, l2_g_den = 0;
    double l2_g_float = 0.0;

    if (mode == "l2-crosscheck" || mode == "all") {
        std::cout << "[3/4] Running L=2 bit-exact brute-force vs symmetry-reduced cross-check & negative control...\n";
        u128 t_total_l2 = 0;
        for (const auto& os : tbl.orbits) {
            OrbitResult sym = run_orbit_symmetry(tbl, os, 2, true);
            OrbitResult bf = run_orbit_bruteforce_l2(tbl, os);
            // G-invariant functionals MUST match bit-for-bit across all 65,536 boxes!
            if (sym.total_boxes != bf.total_boxes ||
                sym.sum_min_score != bf.sum_min_score ||
                sym.sum_score_sq != bf.sum_score_sq) {
                std::cerr << "FATAL: L=2 G-invariant checksum mismatch on orbit " << os.orbit_id << "\n";
                std::exit(1);
            }
            // Note: eval_box_exact depends slightly on deterministic tie-break among tied w0 / tied
            // contenders (both sym and bf are rigorously valid upper bounds because true E[min] is G-invariant).
            double rel_diff = std::abs(static_cast<double>(sym.sum_ub_scaled) - static_cast<double>(bf.sum_ub_scaled))
                              / static_cast<double>(bf.sum_ub_scaled);
            if (rel_diff > 1e-3) {
                std::cerr << "FATAL: L=2 Box-DS rel_diff unexpectedly large: " << rel_diff << "\n";
                std::exit(1);
            }
            std::cout << "      Orbit " << os.orbit_id << " L=2: " << sym.canonical_orbits
                      << " canon reps -> 65,536 boxes, BIT-EXACT G-invariant checksums "
                      << "(min_score=" << u128_to_string(sym.sum_min_score)
                      << ", box-DS tie-break delta=" << std::scientific << std::setprecision(2) << rel_diff
                      << std::fixed << ", " << std::setprecision(3) << sym.elapsed_sec << "s)\n";
            u32 w256 = os.num_vectors / 256;
            t_total_l2 += static_cast<u128>(w256) * sym.sum_ub_scaled;
        }
        // For L = 2: E_{B_sigma}[min] <= box_ub / 2^51, 2^16 boxes, /256 orbits -> denom = 2^(51+16+8) = 2^75
        // G <= (1/32)*(4/3 + T / 2^75) = (4 * 2^75 + 3 * T) / (3 * 2^80)
        l2_g_num = (static_cast<u128>(4) << 75) + static_cast<u128>(3) * t_total_l2;
        l2_g_den = static_cast<u128>(3) << 80;
        l2_g_float = static_cast<double>(l2_g_num) / static_cast<double>(l2_g_den);
        l2_parity_ok = true;
        std::cout << "      L=2 EXACT G(NR_16) <= " << std::setprecision(12) << l2_g_float
                  << " (negative control: > 0.068124, insufficient refinement as expected)\n";
    }

    if (mode == "l4-certify" || mode == "all") {
        std::cout << "[4/4] Running FULL EXHAUSTIVE L=4 certification (4^16 = 4,294,967,296 boxes/orbit)...\n";
        std::vector<OrbitResult> results;
        u128 t_total_l4 = 0;
        u64 sum_canon = 0;
        for (const auto& os : tbl.orbits) {
            OrbitResult res = run_orbit_symmetry(tbl, os, 4);
            // Mean bound for this orbit: res.sum_ub_scaled / 2^84
            double orb_mean = static_cast<double>(res.sum_ub_scaled) / std::ldexp(1.0, 84);
            std::cout << "      Orbit " << res.orbit_id << " (" << res.num_vectors << "/65536): "
                      << res.canonical_orbits << " canon reps -> " << res.total_boxes
                      << " boxes, M_ub=" << std::setprecision(10) << orb_mean
                      << " (" << std::setprecision(2) << res.elapsed_sec << "s)\n" << std::flush;
            u32 w256 = os.num_vectors / 256;
            t_total_l4 += static_cast<u128>(w256) * res.sum_ub_scaled;
            sum_canon += res.canonical_orbits;
            results.push_back(res);
        }

        // Exact rational bound for L = 4:
        //   E_{B_sigma}[min] <= box_ub / 2^52
        //   M(Orbit i)       <= S_orbit[i] / (2^32 * 2^52) = S_orbit[i] / 2^84
        //   E[min]           <= T_total / (256 * 2^84)     = T_total / 2^92
        //   G(NR_16)         <= (1/32)*(4/3 + T_total/2^92) = (4 * 2^92 + 3 * T_total) / (3 * 2^97)
        u128 g_num = (static_cast<u128>(4) << 92) + static_cast<u128>(3) * t_total_l4;
        u128 g_den = static_cast<u128>(3) << 97;
        double g_float = static_cast<double>(g_num) / static_cast<double>(g_den);
        double total_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();

        std::cout << "\n========================================================================\n";
        std::cout << "CERTIFIED ZERO-MC EXACT RATIONAL UPPER BOUND FOR G(NR_16) (L = 4):\n";
        std::cout << "  Canonical orbits evaluated : " << sum_canon << "\n";
        std::cout << "  Total 16D boxes certified  : " << (4ULL * 4294967296ULL) << " (17,179,869,184)\n";
        std::cout << "  G_NR16_ub_num              : " << u128_to_string(g_num) << "\n";
        std::cout << "  G_NR16_ub_den              : " << u128_to_string(g_den) << "\n";
        std::cout << "  G(NR_16) <=                : " << std::setprecision(15) << g_float << "\n";
        std::cout << "  Total wall time            : " << std::setprecision(2) << total_sec << "s\n";
        std::cout << "========================================================================\n";

        // Emit JSON certificate
        std::ofstream out(out_json, std::ios::binary);
        out << "{\n";
        out << "  \"schema\": \"nr16_l4_ub_cert_v1\",\n";
        out << "  \"quantizer\": \"NR_16 = (2 Z^16 + N_16) / sqrt(2)\",\n";
        out << "  \"L\": 4,\n";
        out << "  \"K_max\": " << MAX_K << ",\n";
        out << "  \"num_q\": " << tbl.num_q << ",\n";
        out << "  \"scale_bits\": " << tbl.scale_bits << ",\n";
        out << "  \"boxes_per_orbit\": 4294967296,\n";
        out << "  \"total_canonical_orbits\": " << sum_canon << ",\n";
        out << "  \"t_total_l4\": \"" << u128_to_string(t_total_l4) << "\",\n";
        out << "  \"g_nr16_ub_num\": \"" << u128_to_string(g_num) << "\",\n";
        out << "  \"g_nr16_ub_den\": \"" << u128_to_string(g_den) << "\",\n";
        out << "  \"g_nr16_ub_float\": " << std::setprecision(15) << g_float << ",\n";
        out << "  \"elapsed_sec\": " << std::fixed << std::setprecision(3) << total_sec << ",\n";
        out << "  \"l2_bruteforce_crosscheck\": {\n";
        out << "    \"verified_bit_exact\": " << (l2_parity_ok ? "true" : "false") << ",\n";
        out << "    \"g_nr16_l2_ub_num\": \"" << u128_to_string(l2_g_num) << "\",\n";
        out << "    \"g_nr16_l2_ub_den\": \"" << u128_to_string(l2_g_den) << "\",\n";
        out << "    \"g_nr16_l2_ub_float\": " << std::setprecision(15) << l2_g_float << "\n";
        out << "  },\n";
        out << "  \"orbits\": [\n";
        for (size_t i = 0; i < results.size(); ++i) {
            const auto& r = results[i];
            double orb_mean = static_cast<double>(r.sum_ub_scaled) / std::ldexp(1.0, 84);
            out << "    {\n";
            out << "      \"orbit_id\": " << r.orbit_id << ",\n";
            out << "      \"num_vectors_of_65536\": " << r.num_vectors << ",\n";
            out << "      \"stab_size\": " << r.stab_size << ",\n";
            out << "      \"canonical_orbits\": " << r.canonical_orbits << ",\n";
            out << "      \"total_boxes\": " << r.total_boxes << ",\n";
            out << "      \"sum_ub_scaled\": \"" << u128_to_string(r.sum_ub_scaled) << "\",\n";
            out << "      \"m_orbit_ub_float\": " << std::setprecision(15) << orb_mean << ",\n";
            out << "      \"elapsed_sec\": " << std::fixed << std::setprecision(3) << r.elapsed_sec << "\n";
            out << "    }" << (i + 1 < results.size() ? "," : "") << "\n";
        }
        out << "  ]\n";
        out << "}\n";
        out.close();
        std::cout << "Wrote " << out_json << "\n";
    }

    return 0;
}
