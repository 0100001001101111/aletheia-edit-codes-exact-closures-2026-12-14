import Init

/-!
Locked specification for `PILOT6-EDIT-UPPER-CLOSURES`:
Exact Upper-Bound Table Closures & Strict Tightenings on Abraham Yeung's Live Edit-Code Table.
Standalone Lean 4.36.0 `Init` core ONLY (zero Mathlib, zero custom axioms).
-/

namespace AletheiaSpec

/-- Alphabet `{0, 1, 2, 3}` covering binary (`q=2`), ternary (`q=3`), and quaternary DNA (`q=4`). -/
inductive Sym : Type where
  | s0 : Sym
  | s1 : Sym
  | s2 : Sym
  | s3 : Sym

def symEq : Sym → Sym → Bool
  | .s0, .s0 => true  | .s0, .s1 => false | .s0, .s2 => false | .s0, .s3 => false
  | .s1, .s0 => false | .s1, .s1 => true  | .s1, .s2 => false | .s1, .s3 => false
  | .s2, .s0 => false | .s2, .s1 => false | .s2, .s2 => true  | .s2, .s3 => false
  | .s3, .s0 => false | .s3, .s1 => false | .s3, .s2 => false | .s3, .s3 => true

def symVal : Sym → Nat
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3

/-- One single-character Levenshtein edit (unit cost 1): substitution, deletion, or insertion. -/
inductive EditStep : List Sym → List Sym → Prop where
  | sub (pre suf : List Sym) (a b : Sym) : EditStep (pre ++ a :: suf) (pre ++ b :: suf)
  | del (pre suf : List Sym) (a : Sym)   : EditStep (pre ++ a :: suf) (pre ++ suf)
  | ins (pre suf : List Sym) (a : Sym)   : EditStep (pre ++ suf) (pre ++ a :: suf)

/-- `EditLe k u v` holds iff `u` can be transformed into `v` using at most `k` single-character edits. -/
inductive EditLe : Nat → List Sym → List Sym → Prop where
  | refl (k : Nat) (u : List Sym) : EditLe k u u
  | step {k : Nat} {u w v : List Sym} : EditStep u w → EditLe k w v → EditLe (k + 1) u v

/-- Exact Hamming distance on equal-length words. -/
def hamming : List Sym → List Sym → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: xs, b :: ys => (match symEq a b with | true => 0 | false => 1) + hamming xs ys

/-- Pure structural `Nat` minimum. -/
def minNat (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

/-- Base Wagner-Fischer DP row for `u = []`: `[v.length, ..., 0]`. -/
def initRow : List Sym → List Nat
  | [] => [0]
  | _ :: ys => (ys.length + 1) :: initRow ys

/-- One Wagner-Fischer DP row transition (suffix-ordered, pure structural recursion). -/
def stepRow (x : Sym) : List Sym → List Nat → List Nat
  | [], [] => []
  | [], d :: _ => [d + 1]
  | _ :: _, [] => []
  | y :: ys, up :: prevTail =>
    let rest := stepRow x ys prevTail
    match rest with
    | [] => []
    | right :: _ =>
      match prevTail with
      | [] => rest
      | diag :: _ =>
        let cell :=
          match symEq x y with
          | true => diag
          | false => minNat (up + 1) (minNat (right + 1) (diag + 1))
        cell :: rest

/-- Full Wagner-Fischer DP row for `(u, v)`. -/
def dpRow : List Sym → List Sym → List Nat
  | [], v => initRow v
  | x :: xs, v => stepRow x v (dpRow xs v)

/-- Exact Wagner-Fischer Levenshtein edit distance `wfDist u v`. -/
def wfDist (u v : List Sym) : Nat :=
  match dpRow u v with
  | d :: _ => d
  | [] => 0

/-- Exact specification of a `q`-ary fixed-length edit-distance `≥ d` code of length `n` and size `m`. -/
def ValidFixedEditCode (q n d m : Nat) (C : List (List Sym)) : Prop :=
  C.length = m ∧
  (∀ w ∈ C, w.length = n ∧ ∀ s ∈ w, symVal s < q) ∧
  (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length),
    i ≠ j → ¬ EditLe (d - 1) C[i] C[j])

/-- Exact specification of a `q`-ary variable-length edit-distance `≥ d` code of max length `n` and size `m`. -/
def ValidVarEditCode (q n d m : Nat) (C : List (List Sym)) : Prop :=
  C.length = m ∧
  (∀ w ∈ C, w.length ≤ n ∧ ∀ s ∈ w, symVal s < q) ∧
  (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length),
    i ≠ j → ¬ EditLe (d - 1) C[i] C[j])

/-- Universal upper bound `E_q(n, d) ≤ k`. -/
def UpperFixedEditBound (q n d k : Nat) : Prop :=
  ∀ (C : List (List Sym)) (m : Nat), ValidFixedEditCode q n d m C → m ≤ k

/-- Universal upper bound `V_q(n, d) ≤ k`. -/
def UpperVarEditBound (q n d k : Nat) : Prop :=
  ∀ (C : List (List Sym)) (m : Nat), ValidVarEditCode q n d m C → m ≤ k

/-- Exact fixed-length closure `E_q(n, d) = k` (both `≥ k` via witness and `≤ k` universally). -/
def ExactFixedEditSize (q n d k : Nat) : Prop :=
  (∃ C : List (List Sym), ValidFixedEditCode q n d k C) ∧ UpperFixedEditBound q n d k

/-- Exact variable-length closure `V_q(n, d) = k` (both `≥ k` via witness and `≤ k` universally). -/
def ExactVarEditSize (q n d k : Nat) : Prop :=
  (∃ C : List (List Sym), ValidVarEditCode q n d k C) ∧ UpperVarEditBound q n d k

/-- Yeung's verified 6-word witness for `E_4(15, 13) ≥ 6`
    (`edit4_n15_d13_size6.txt`, sorted sha256 `sha256:ce9344d454f22de658d3ee0f38b8a9e612ba34fc591d301565b756538eb00405`). -/
def witE4_15_13_6 : List (List Sym) := [
  [.s0, .s0, .s0, .s1, .s1, .s0, .s1, .s3, .s0, .s0, .s3, .s3, .s3, .s3, .s3],
  [.s1, .s1, .s0, .s3, .s3, .s2, .s1, .s0, .s1, .s1, .s1, .s1, .s1, .s1, .s1],
  [.s1, .s1, .s1, .s1, .s1, .s1, .s2, .s2, .s2, .s2, .s2, .s0, .s2, .s2, .s2],
  [.s2, .s2, .s2, .s2, .s2, .s2, .s3, .s1, .s2, .s1, .s2, .s3, .s0, .s3, .s0],
  [.s2, .s3, .s3, .s0, .s0, .s0, .s0, .s0, .s0, .s2, .s0, .s1, .s0, .s0, .s2],
  [.s3, .s3, .s3, .s2, .s3, .s3, .s3, .s3, .s3, .s3, .s3, .s2, .s2, .s2, .s1]
]

/-- Hidden-answer negative-control 5-word witness for `E_4(10, 9) = 5` (proving `5` MUST be allowed). -/
def witE4_10_9_5 : List (List Sym) := [
  [.s1, .s1, .s1, .s3, .s3, .s0, .s0, .s0, .s2, .s2],
  [.s1, .s0, .s0, .s0, .s1, .s3, .s1, .s2, .s3, .s3],
  [.s3, .s3, .s3, .s1, .s1, .s1, .s0, .s1, .s1, .s0],
  [.s0, .s3, .s2, .s2, .s2, .s3, .s3, .s3, .s2, .s1],
  [.s2, .s2, .s0, .s2, .s0, .s2, .s2, .s0, .s0, .s0]
]

/-- Four constant quaternary words of length `n`. -/
def constWords4 (n : Nat) : List (List Sym) := [
  List.replicate n .s0,
  List.replicate n .s1,
  List.replicate n .s2,
  List.replicate n .s3
]

/-- Empty word + two constant binary words of length `n`. -/
def varConstWords2 (n : Nat) : List (List Sym) := [
  [],
  List.replicate n .s0,
  List.replicate n .s1
]

/-- Empty word + three constant ternary words of length `n`. -/
def varConstWords3 (n : Nat) : List (List Sym) := [
  [],
  List.replicate n .s0,
  List.replicate n .s1,
  List.replicate n .s2
]

/-! ### Locked Theorem Propositions -/

def ImpostorControlProp : Prop :=
  hamming [.s0, .s1, .s0, .s1] [.s1, .s0, .s1, .s0] = 4 ∧
  EditLe 2 [.s0, .s1, .s0, .s1] [.s1, .s0, .s1, .s0]

def WfEquivProp : Prop :=
  ∀ (k : Nat) (u v : List Sym), EditLe k u v ↔ wfDist u v ≤ k

def FixedIntegerPlotkinProp : Prop :=
  ∀ (q n d m b : Nat) (C : List (List Sym)),
    1 ≤ d →
    ValidFixedEditCode q n d m C →
    m * (m - 1) * d + n * ((2 * b + 1) * m) ≤ n * (m * m + q * b * (b + 1))

def VarSplitPrefixPlotkinProp : Prop :=
  ∀ (q n d m b1 b2 : Nat) (C : List (List Sym)),
    1 ≤ d →
    d ≤ n →
    ValidVarEditCode q n d (m + 1) C →
    m * (m - 1) * d + d * ((2 * b1 + 1) * m) + (n - d) * ((2 * b2 + 1) * m) ≤
      d * (m * m + q * b1 * (b1 + 1)) + (n - d) * (m * m + (q + 1) * b2 * (b2 + 1))

def FixedShortenProp : Prop :=
  ∀ (q n d k : Nat),
    1 ≤ d →
    UpperFixedEditBound q n d k →
    UpperFixedEditBound q (n + 1) d (q * k)

def VarShortenProp : Prop :=
  ∀ (q n d k : Nat),
    1 ≤ d →
    UpperVarEditBound q n d k →
    UpperVarEditBound q (n + 1) d (1 + q * k)

-- Hidden-answer negative controls (Rule B5)
def ControlE4_11_11_4Prop : Prop := ExactFixedEditSize 4 11 11 4
def ControlE4_10_9_5Prop  : Prop := ExactFixedEditSize 4 10 9 5
def ControlE4_10_9_NotLe4Prop : Prop := ¬ UpperFixedEditBound 4 10 9 4

-- 5 Exact Fixed-Length Closures (KNOWN_PLOTKIN_MISSING_FROM_TABLE)
def ExactE4_11_10_4Prop : Prop := ExactFixedEditSize 4 11 10 4
def ExactE4_12_11_4Prop : Prop := ExactFixedEditSize 4 12 11 4
def ExactE4_13_12_4Prop : Prop := ExactFixedEditSize 4 13 12 4
def ExactE4_14_13_4Prop : Prop := ExactFixedEditSize 4 14 13 4
def ExactE4_15_13_6Prop : Prop := ExactFixedEditSize 4 15 13 6

-- 2 Exact Variable-Length Closures (BEYOND_HAMMING_PLOTKIN)
def ExactV2_12_11_3Prop : Prop := ExactVarEditSize 2 12 11 3
def ExactV3_10_9_4Prop  : Prop := ExactVarEditSize 3 10 9 4

-- 3 Strict Variable-Length Tightenings (BEYOND_HAMMING_PLOTKIN)
def UpperV3_10_8_7Prop  : Prop := UpperVarEditBound 3 10 8 7
def UpperV3_9_7_8Prop   : Prop := UpperVarEditBound 3 9 7 8
def UpperV3_10_7_25Prop : Prop := UpperVarEditBound 3 10 7 25

-- 5 Strict Fixed-Length Tightenings (KNOWN_PLOTKIN_MISSING_FROM_TABLE)
def UpperE4_12_10_9Prop  : Prop := UpperFixedEditBound 4 12 10 9
def UpperE4_13_10_36Prop : Prop := UpperFixedEditBound 4 13 10 36
def UpperE4_14_11_21Prop : Prop := UpperFixedEditBound 4 14 11 21
def UpperE4_16_13_12Prop : Prop := UpperFixedEditBound 4 16 13 12
def UpperE4_17_13_48Prop : Prop := UpperFixedEditBound 4 17 13 48

end AletheiaSpec
