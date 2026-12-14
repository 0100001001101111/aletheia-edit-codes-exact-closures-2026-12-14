# Exact Variable-Length Edit-Code Closures, Domino Ceiling Cuts & Live-Table Audit

**Project Aletheia — December 14, 2026**

This repository bundles **31 verified upper-bound improvements** against the December 14, 2026 snapshot of [Abraham Yeung's edit-code tables](https://abrahamyeung.com/edit-codes/) (which mirror and extend the [Brock / Houghten edit-code tables](https://www.cosc.brocku.ca/~shoughten/edit.html) and Baker–Flack–Houghten, *Congressus Numerantium* 186, 2008):

1. **4 Exact Variable-Length Closures** (every previously open range slammed shut to an exact integer, independently reproduced by two zero-shared-code exhaustive C++17 searches):
   - **`V_2(12, 6) = 12`** (was `12–17`)
   - **`V_3(8, 6) = 8`** (was `8–13`)
   - **`V_3(9, 7) = 7`** (was `7–13`)
   - **`V_3(10, 8) = 6`** (was `6–13`)
2. **3 Large Domino Upper-Ceiling Cuts** triggered by those closures — all formally certified in standalone zero-axiom (`[]`) **Lean 4.36.0** + **Rust `nanoda_bin 0.4.17`** (taking the finite-search and published fixed-length bounds as explicit hypotheses):
   - **`V_3(10, 7)`:** `10–40` -> **`<= 22`** unconditional (`1 + 3*7`) / **`<= 21`** using Brouwer/Houghten `E_3(10, 7) <= 14` (`7 + 14`)
   - **`V_3(9, 6)`:** `13–40` -> **`<= 25`** unconditional (`1 + 3*8`) / **`<= 24`** using Houghten `E_3(9, 6) <= 18` + constructive 4-step balanced-row exclusion
   - **`V_3(10, 6)`:** `20–121` -> **`<= 76`** unconditional (`1 + 3*25`) / **`<= 67`** using Houghten `V_3(7, 6) <= 4` + two-symbol prefix shortening (`4 + 9*7`)
3. **24 Verified Live-Table Corrections** (**explicitly NOT new theorems** — known classical integer Plotkin, monotonicity, truncation, and Baker–Flack–Houghten length-split bounds missing from the Brock/Yeung tables, including the `V_2(12, 11) = 3` monotonicity defect and 7 classical exact closures).

> **Conventions:** `V_q(n, d)` is the maximum size of a `q`-ary code of words of lengths `0..n` (including the empty word) with pairwise unit-cost Levenshtein edit distance `>= d` (substitutions, insertions, and deletions each cost `1`). `E_q(n, d)` restricts to fixed length `n`. `A_q(n, d)` denotes the fixed-length Hamming maximum. Every lower-bound witness here attains maximum word length `n`, so all conclusions also hold under the longest-word-equals-`n` convention.

---

## Honest Scope Boundary (Please Read Before Citing)

- **What Lean 4.36.0 + Rust `nanoda_bin 0.4.17` prove (`[]` zero axioms, `import Init` only, zero Mathlib, zero `sorry`):**
  - Exact Wagner–Fischer equivalence (`wf_equiv`) and metric impostor control (`d_H(0101, 1010) = 4`, `d_E <= 2`).
  - All lower-bound witnesses (`V_2(12, 6) >= 12`, `V_3(8, 6) >= 8`, `V_3(9, 7) >= 7`, `V_3(10, 8) >= 6`, plus all 7 classical exact closures and negative control `E_4(10, 9) = 5`).
  - All 12 classical Plotkin / split-prefix upper bounds (7 exact closures + 5 fixed DNA tightenings).
  - Structural reductions for the exact searches: `pilot9_long_subcode_of_var` (every `(m+1)`-word variable code contains `m` long words of lengths `d..n`) and `pilot8_v3_9_7_size8_needs_len7` (every 8-word `V_3(9, 7)` code must contain a word of exact length `7`).
  - All 6 domino upper-ceiling cascades (`<= 22`, `<= 21`, `<= 25`, `<= 24`, `<= 76`, `<= 67`) and the general Baker–Flack–Houghten length-split theorem (`pilot9_len_split_bound`), explicitly parameterized by their finite-search or published-table premises.
- **What is verified by exhaustive C++17 computation (NOT proved line-by-line inside Lean):**
  - The finite non-existence of `12` mutually separated words of lengths `6..12` for `V_2(12, 6)`, `8` words of lengths `6..8` for `V_3(8, 6)`, `7` words of lengths `7..9` for `V_3(9, 7)`, and `6` words of lengths `8..10` for `V_3(10, 8)`.
  - Each of those four finite exclusions was independently reproduced from scratch by **two separate C++17 implementations sharing zero solver code** (producer solvers included in `exact_search_cpp/`, plus an independent hostile-audit C++17 solver written before reading producer code, using no padded-Hamming caps, no shift filters, no timeouts, and no sampling).
- **Prior-art boundary:**
  - Checked against Brock/Houghten's binary/ternary/quaternary fixed and variable edit-code tables, Baker–Flack–Houghten (2008), Brouwer's Hamming tables, Abraham Yeung's live `bounds.csv` / `records.csv` (Dec 14, 2026), arXiv, and web-indexed literature as of **December 14, 2026**.
  - No earlier matching variable-length exact closure or tighter variable upper bound was found in the sources checked for the 4 closures and 3 domino cuts; however, literature searches cannot rule out unindexed or private work. All 24 live-table fixes are explicitly classified as known classical bounds rather than new theorems.

---

## 1. Four Exact Variable-Length Closures

| Cell | Old Table (`bounds.csv` / Brock) | New Exact Value | Lower Witness (`witnesses/`) | Exhaustive Upper Exclusion (2 Zero-Shared-Code C++17 Solvers) | Lean 4.36.0 (`[]` axioms) |
| --- | ---: | ---: | --- | --- | --- |
| **`V_2(12, 6)`** | `12–17` | **`12`** | `wit_v2_12_6_size12.txt` (`""` + 2 len-6 + 9 len-12) | 8,128 vertices (2,120 orbits), 8,932,631 edges; size 13 -> 12 long words impossible (`9,688,474` nodes; independent audit: `1,871,537` calls, `44.1s`) | `pilot9_lower_v2_12_6_12`, `pilot9_long_subcode_of_var` |
| **`V_3(8, 6)`** | `8–13` | **`8`** | `wit_v3_8_6_size8.txt` (`""` + 7 len-8) | 9,477 vertices (840 orbits), 8,158,530 edges; size 9 -> 8 long words impossible (`463,294` nodes; independent audit: `2,483,005` calls, `13.6s`) | `pilot9_lower_v3_8_6_8`, `pilot9_long_subcode_of_var` |
| **`V_3(9, 7)`** | `7–13` | **`7`** | `wit_v3_9_7_size7.txt` (`""` + 6 len-9) | 28,431 vertices (196 len-7 orbits + independent audit all 2,451 len-7..9 orbits), 37,713,852 edges; size 8 -> 7 long words impossible (`68.4s` independent audit) | `pilot8_lower_v3_9_7_7`, `pilot8_v3_9_7_size8_needs_len7` |
| **`V_3(10, 8)`** | `6–13` | **`6`** | `wit_v3_10_8_size6.txt` (`""` + 5 len-10) | 85,293 vertices (574 len-8 + 1,681 len-9 + 5,002 len-10 orbits), 160,884,765 edges; size 7 -> 6 long words impossible (`222.7s` independent audit) | `pilot8_lower_v3_10_8_6` |

*(Open follow-up note: `E_4(12, 10)` remains honestly open at `8–9`; integer Plotkin rules out `10`, while exact Hamming search shows `A_4(12, 10) = 9` exists with `888+` distinct row sets, so Hamming bounds alone cannot settle it.)*

---

## 2. Three Domino Upper-Ceiling Cuts (Zero-Axiom Lean 4.36.0 + `nanoda_bin 0.4.17`)

| Cell | Old Table | Unconditional Shortening Cut | Tighter Bound (Explicit Premises) | Proof Sketch | Lean Theorem (`[]` axioms) |
| --- | ---: | ---: | ---: | --- | --- |
| **`V_3(10, 7)`** | `10–40` | **`<= 22`** (`1 + 3*7`) | **`<= 21`** (`7 + 14`) | Unconditional: `V_3(9, 7) <= 7` + prefix shortening. Tighter: split lengths `0..9` (`<= 7`) and length `10` (`E_3(10, 7) <= 14`, Brouwer/Houghten). | `pilot8_cascade_v3_10_7_le_22_of_v3_9_7_le_7`, `kit3_cascade_v3_10_7_le_21` |
| **`V_3(9, 6)`** | `13–40` | **`<= 25`** (`1 + 3*8`) | **`<= 24`** (refutes `25`) | Unconditional: `V_3(8, 6) <= 8` + prefix shortening. Tighter: `size 25` + `E_3(9, 6) <= 18` forces `1` short word, `3` column-distinct len-6 rows, `0` len-7 words, and all `3` constant len-8 words `0^8, 1^8, 2^8`, forcing all `3` len-6 rows to be balanced `(2,2,2)`, refuted by 1-position shift counting (`trans <= 6 => XXYYZZ => d_E <= 4`). Also cross-checked over all `C(90, 3) = 117,480` triples in Python. | `pilot9_cascade_v3_9_6_le_25_of_v3_8_6_le_8`, `kit3_cascade_v3_9_6_le_24` |
| **`V_3(10, 6)`** | `20–121` | **`<= 76`** (`1 + 3*25`) | **`<= 67`** (`4 + 9*7`) | Unconditional: two steps of prefix shortening from `V_3(8, 6) <= 8`. Tighter: separate lengths `0..7` (`V_3(7, 6) <= 4`, Houghten) + 9 two-symbol prefixes on lengths `8..10`, each leaving `<= 7` tails of lengths `6..8` (since prepending `""` gives a `V_3(8, 6)` code of size `<= 8`). | `pilot9_cascade_v3_10_6_le_76_of_v3_8_6_le_8`, `kit3_cascade_v3_10_6_le_67` |

---

## 3. Twenty-Four Verified Live-Table Corrections (Known Classical Bounds — NOT New Theorems)

These 24 cells in the Brock/Yeung tables had outdated upper bounds that follow from classical discrete integer Plotkin bounds, monotonicity, truncation, or Baker–Flack–Houghten (2008) Observation 7 length splitting (`V_q(n, d) <= V_q(n - 1, d) + E_q(n, d)`). They are useful verified table fixes, **not** new theorems.

### A. Seven Classical Exact Closures (All Proved Zero-Axiom in `lean_proofs/Proofs.lean`)

| Cell | Old Table | Exact Value | Classical Reason | Lean Theorem (`[]` axioms) |
| --- | ---: | ---: | --- | --- |
| **`V_2(12, 11)`** | `3–5` | **`3`** | **Table monotonicity defect:** Brock/Yeung already list `V_2(12, 10) = 3`, which forces `V_2(12, 11) <= 3`. Also proved from first principles in Lean without trusting the table. | `exact_v2_12_11_3` |
| **`V_3(10, 9)`** | `4–13` | **`4`** | Truncating to length 9 maps to `V_3(9, 8) = 4`; also proved directly by column counting in Lean. | `exact_v3_10_9_4` |
| **`E_4(11, 10)`** | `4–5` | **`4`** | Discrete integer Plotkin (`100 > 99`) | `exact_e4_11_10_4` |
| **`E_4(12, 11)`** | `4–5` | **`4`** | Discrete integer Plotkin (`110 > 108`) | `exact_e4_12_11_4` |
| **`E_4(13, 12)`** | `4–5` | **`4`** | Discrete integer Plotkin (`120 > 117`) | `exact_e4_13_12_4` |
| **`E_4(14, 13)`** | `4–5` | **`4`** | Discrete integer Plotkin (`130 > 126`) | `exact_e4_14_13_4` |
| **`E_4(15, 13)`** | `6–7` | **`6`** | Discrete integer Plotkin (`273 > 270`) + Yeung's 6-word witness | `exact_e4_15_13_6` |

### B. Five Classical Fixed-Length DNA Tightenings (`lean_proofs/Proofs.lean`)

| Cell | Old Table | New Upper | Classical Reason | Lean Theorem (`[]` axioms) |
| --- | ---: | ---: | --- | --- |
| **`E_4(12, 10)`** | `8–10` | **`<= 9`** | Discrete integer Plotkin (`450 > 444`) | `upper_e4_12_10_9` |
| **`E_4(13, 10)`** | `12–40` | **`<= 36`** | Fixed shortening (`4 * 9`) | `upper_e4_13_10_36` |
| **`E_4(14, 11)`** | `11–22` | **`<= 21`** | Discrete integer Plotkin (`2,541 > 2,534`) | `upper_e4_14_11_21` |
| **`E_4(16, 13)`** | `9–13` | **`<= 12`** | Discrete integer Plotkin (`1,014 > 1,008`) | `upper_e4_16_13_12` |
| **`E_4(17, 13)`** | `12–52` | **`<= 48`** | Fixed shortening (`4 * 12`) | `upper_e4_17_13_48` |

### C. Twelve Elementary Length-Split Fixes (`V_q(n, d) <= V_q(n - 1, d) + E_q(n, d)`)

General theorem proved zero-axiom in `lean_proofs/Pilot9.lean` (`pilot9_len_split_bound`); the 12 table lookups carry forward prior improvements:

| Cell | Old Upper | `V_q(n - 1, d) + E_q(n, d)` | New Upper |
| --- | ---: | ---: | ---: |
| `V_2(11, 5)` | `23` | `11 + 11` | **`22`** |
| `V_2(12, 5)` | `47` | `22 + 18` | **`40`** |
| `V_2(10, 4)` | `51` | `25 + 21` | **`46`** |
| `V_2(11, 4)` | `103` | `46 + 42` | **`88`** |
| `V_2(12, 4)` | `207` | `88 + 84` | **`172`** |
| `V_2(12, 3)` | `543` | `271 + 256` | **`527`** |
| `V_3(7, 4)` | `43` | `14 + 24` | **`38`** |
| `V_3(8, 4)` | `130` | `38 + 72` | **`110`** |
| `V_3(9, 4)` | `391` | `110 + 216` | **`326`** |
| `V_3(10, 4)` | `1,174` | `326 + 648` | **`974`** |
| `V_3(9, 3)` | `1,417` | `472 + 937` | **`1,409`** |
| `V_3(10, 3)` | `4,252` | `1,409 + 2,811` | **`4,220`** (*`4,217` with Brouwer `A_3(10, 3) <= 2,808`*) |

---

## Reproducing Everything

### 1. Verify All 13 Witnesses, Tighter Deductions & 24 Table Fixes (< 1 second, Python 3 stdlib only)

```bash
python3 verify_witnesses.py
```

All 13 files in `witnesses/` also pass Abraham Yeung's official `check.py` with `OK`.

### 2. Replay All 27 Zero-Axiom Lean `4.36.0` Proofs + Independent Rust Kernel (`nanoda_bin 0.4.17`)

```bash
cd lean_proofs
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Kit3TighterDeductions
```

Zero Mathlib, zero external packages, zero `sorry`, and literally `[]` zero axioms across all 27 headline theorems (verified by `ProofAudit.lean` and independent Rust `nanoda_bin 0.4.17` checking `985` exported declarations with `permitted_axioms = []` and `0` axiom declarations).

### 3. Reproduce the Exhaustive C++17 Exact Searches (Single-Threaded, `< 1 GiB` RAM)

```bash
# Reproduce V_3(8, 6) = 8 and V_2(12, 6) = 12 (~2 min total)
clang++ -O3 -std=c++17 -Wall -Wextra exact_search_cpp/exact_global_clique.cpp -o exact_global_clique
./exact_global_clique selftest
./exact_global_clique var 3 8 6 - receipt_v3_8_6.json 9 8
./exact_global_clique var 2 12 6 - receipt_v2_12_6.json 13 12

# Reproduce V_3(9, 7) = 7 and V_3(10, 8) = 6 (~3 min total)
clang++ -O3 -std=c++17 -Wall -Wextra exact_search_cpp/exact_anchor_clique_v3.cpp -o exact_anchor_clique_v3
./exact_anchor_clique_v3 selftest_v2
./exact_anchor_clique_v3 recheck_v3_9_7_v2
./exact_anchor_clique_v3 target_v3_10_8_exact .
```

---

## Repository Layout

- `witnesses/` — All 13 verified codebooks (4 exact closures, 7 classical exact closures, `E_4(12, 10) >= 8`, and negative control `E_4(10, 9) = 5`).
- `lean_proofs/` — Standalone Lean `4.36.0` (`import Init` only) formalization (`Spec.lean`, `Proofs.lean`, `Pilot8.lean`, `Pilot9.lean`, `Kit3TighterDeductions.lean`, `ProofAudit.lean`, `lakefile.toml`, `lean-toolchain`).
- `exact_search_cpp/` — Standalone C++17 exhaustive clique verifiers (`exact_global_clique.cpp`, `exact_anchor_clique_v3.cpp`).
- `verify_witnesses.py` — Zero-dependency Python verifier for all witnesses, tighter deductions, and 24 table corrections.
- `LICENSE` — MIT License.
