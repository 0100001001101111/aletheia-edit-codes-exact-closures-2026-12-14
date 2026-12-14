import Spec
import Proofs
import Pilot8
import Pilot9

/-!
`KIT3-TIGHTER-DEDUCTIONS`: Zero-Axiom Lean 4.36.0 Certifications of Codex's Tighter Domino Bounds.

Independently formalizes and proves (with `[]` zero axioms, `import Init` only, zero Mathlib):
  1. `kit3_cascade_v3_10_7_le_21`:
       `UpperVarEditBound 3 9 7 7 → UpperFixedEditBound 3 10 7 14 → UpperVarEditBound 3 10 7 21`
       (`7 + 14 = 21`, combining Pilot 8's `V_3(9,7) ≤ 7` with Brouwer/Houghten `E_3(10,7) ≤ 14`).
  2. `kit3_cascade_v3_10_6_le_67`:
       `UpperVarEditBound 3 7 6 4 → UpperVarEditBound 3 8 6 8 → UpperVarEditBound 3 10 6 67`
       (`4 + 9 * 7 = 67`, partitioning `V_3(10,6)` into lengths `0..7` and 9 two-symbol prefixes
       whose length `6..8` tails each have size `≤ 7` by `V_3(8,6) ≤ 8`).
  3. `kit3_cascade_v3_9_6_le_24`:
       `UpperVarEditBound 3 8 6 8 → UpperFixedEditBound 3 9 6 18 → UpperVarEditBound 3 9 6 24`
       (Full constructive 4-step proof: `size 25` forces `1` short word, `3` column-distinct length-6 rows,
       `0` length-7 words, `≥ 3` length-8 words which must all be constant `0^8, 1^8, 2^8`, forcing all
       three length-6 rows to be balanced `(2,2,2)`, which is impossible by 1-position shift transition
       counting + `d_E(XXYYZZ, YYZZXX) ≤ 4`).

Note: All three theorems take the exact finite-search and published-table bounds as explicit hypotheses.
The exhaustive C++ searches for `V_3(8,6) = 8` and `V_3(9,7) = 7` remain separate audited computations.
-/

namespace Kit3Cert

open AletheiaSpec Pilot6Proofs

/-! ### Part 1: List Filter & Prefix Bucket Helpers -/

private theorem k3_mem_filter {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.filter p → x ∈ xs ∧ p x = true
  | [], _, hm => nomatch hm
  | a :: xs, x, hm => by
    unfold List.filter at hm
    cases hp : p a with
    | false =>
      rw [hp] at hm
      have ⟨h1, h2⟩ := k3_mem_filter hm
      exact ⟨List.Mem.tail a h1, h2⟩
    | true =>
      rw [hp] at hm
      cases hm with
      | head => exact ⟨List.Mem.head xs, hp⟩
      | tail _ hm' =>
        have ⟨h1, h2⟩ := k3_mem_filter hm'
        exact ⟨List.Mem.tail a h1, h2⟩

private theorem k3_filter_part {α : Type} (p : α → Bool) : ∀ (xs : List α),
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length
  | [] => rfl
  | a :: xs => by
    have ih := k3_filter_part p xs
    unfold List.filter
    cases hp : p a with
    | true =>
      change ((xs.filter p).length + 1) + (xs.filter (fun x => !(p x))).length = xs.length + 1
      rw [Nat.add_right_comm, ih]
    | false =>
      change (xs.filter p).length + ((xs.filter (fun x => !(p x))).length + 1) = xs.length + 1
      rw [← Nat.add_assoc, ih]

private theorem k3_filter_sep {α : Type} (p : α → Bool) (R : α → α → Prop) :
    ∀ (xs : List α),
      (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → R xs[i] xs[j]) →
      ∀ (i j : Nat) (hi : i < (xs.filter p).length) (hj : j < (xs.filter p).length),
        i ≠ j → R (xs.filter p)[i] (xs.filter p)[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | a :: xs, hsep, i, j, hi, hj, hij => by
    have htail : ∀ (i' j' : Nat) (hi' : i' < xs.length) (hj' : j' < xs.length), i' ≠ j' → R xs[i'] xs[j'] :=
      fun i' j' hi' hj' hne => hsep (i' + 1) (j' + 1) (Nat.succ_le_succ hi') (Nat.succ_le_succ hj') (fun heq => hne (Nat.succ.inj heq))
    have hmem_idx : ∀ (ys : List α) (y : α), y ∈ ys → ∃ k, ∃ (hk : k < ys.length), ys[k] = y := by
      intro ys; induction ys with
      | nil => intro _ hm; exact nomatch hm
      | cons b ys ih =>
        intro y hm; cases hm with
        | head => exact ⟨0, Nat.succ_le_succ (Nat.zero_le _), rfl⟩
        | tail _ hm' =>
          rcases ih y hm' with ⟨k, hk, heq⟩
          exact ⟨k + 1, Nat.succ_le_succ hk, heq⟩
    cases hp : p a with
    | false =>
      simp only [List.filter, hp] at hi hj ⊢
      exact k3_filter_sep p R xs htail i j hi hj hij
    | true =>
      simp only [List.filter, hp] at hi hj ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ j' =>
          have hj' : j' < (xs.filter p).length := Nat.le_of_succ_le_succ hj
          have hmem : (xs.filter p)[j'] ∈ xs := (k3_mem_filter (List.getElem_mem hj')).1
          rcases hmem_idx xs (xs.filter p)[j'] hmem with ⟨k, hk, heq⟩
          have hr := hsep 0 (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hk) (fun h => Nat.noConfusion h)
          change R a (xs.filter p)[j']
          rw [← heq]
          exact hr
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < (xs.filter p).length := Nat.le_of_succ_le_succ hi
          have hmem : (xs.filter p)[i'] ∈ xs := (k3_mem_filter (List.getElem_mem hi')).1
          rcases hmem_idx xs (xs.filter p)[i'] hmem with ⟨k, hk, heq⟩
          have hr := hsep (k + 1) 0 (Nat.succ_le_succ hk) (Nat.succ_le_succ (Nat.zero_le _)) (fun h => Nat.noConfusion h)
          change R (xs.filter p)[i'] a
          rw [← heq]
          exact hr
        | succ j' =>
          exact k3_filter_sep p R xs htail i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h))

private theorem k3_mem_idx {α : Type} : ∀ (ys : List α) (y : α), y ∈ ys → ∃ k, ∃ (hk : k < ys.length), ys[k] = y
  | [], _, hm => nomatch hm
  | _ :: ys, y, hm => by
    cases hm with
    | head => exact ⟨0, Nat.succ_le_succ (Nat.zero_le _), rfl⟩
    | tail _ hm' =>
      rcases k3_mem_idx ys y hm' with ⟨k, hk, heq⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, heq⟩

private theorem k3_not_le_of_not_ble {a b : Nat} (h : (!(Nat.ble a b)) = true) : ¬ a ≤ b := by
  cases hb : Nat.ble a b with
  | true => rw [hb] at h; exact Bool.noConfusion h
  | false => exact not_le_of_ble_false hb

private theorem k3_gt_of_not_ble {a b : Nat} (h : (!(Nat.ble a b)) = true) : b + 1 ≤ a := by
  cases hb : Nat.ble a b with
  | true => rw [hb] at h; exact Bool.noConfusion h
  | false => exact ble_false_gt hb

/-- First-symbol tail bucket for a list of words. -/
private def k3Bucket (a : Nat) : List (List Sym) → List (List Sym)
  | [] => []
  | [] :: ws => k3Bucket a ws
  | (s :: u) :: ws =>
    match Nat.beq (symVal s) a with
    | true => u :: k3Bucket a ws
    | false => k3Bucket a ws

private theorem k3Bucket_mem {a : Nat} : ∀ (C : List (List Sym)) {u : List Sym},
    u ∈ k3Bucket a C → ∃ s : Sym, symVal s = a ∧ (s :: u) ∈ C
  | [], _, hm => nomatch hm
  | [] :: ws, _, hm =>
    match k3Bucket_mem ws hm with
    | ⟨s, hsa, hs⟩ => ⟨s, hsa, List.Mem.tail [] hs⟩
  | (symH :: u0) :: ws, u, hm => by
    change u ∈ (match Nat.beq (symVal symH) a with | true => u0 :: k3Bucket a ws | false => k3Bucket a ws) at hm
    cases hbeq : Nat.beq (symVal symH) a with
    | true =>
      rw [hbeq] at hm
      cases hm with
      | head => exact ⟨symH, beq_true_eq hbeq, List.Mem.head ws⟩
      | tail _ hm' =>
        match k3Bucket_mem ws hm' with
        | ⟨s, hsa, hs⟩ => exact ⟨s, hsa, List.Mem.tail (symH :: u0) hs⟩
    | false =>
      rw [hbeq] at hm
      match k3Bucket_mem ws hm with
      | ⟨s, hsa, hs⟩ => exact ⟨s, hsa, List.Mem.tail (symH :: u0) hs⟩

private theorem k3Bucket_sum_nonempty (q : Nat) : ∀ (C : List (List Sym)),
    (∀ w ∈ C, 1 ≤ w.length ∧ ∀ s ∈ w, symVal s < q) →
    sumRange q (fun a => (k3Bucket a C).length) = C.length
  | [], _ => sumRange_const 0 q
  | [] :: ws, h => False.elim (no_succ_le_zero (h [] (List.Mem.head ws)).1)
  | (s :: u) :: ws, h => by
    have hs_lt : symVal s < q := (h (s :: u) (List.Mem.head ws)).2 s (List.Mem.head u)
    have hws : ∀ w ∈ ws, 1 ≤ w.length ∧ ∀ x ∈ w, symVal x < q :=
      fun w hw => h w (List.Mem.tail (s :: u) hw)
    have ih := k3Bucket_sum_nonempty q ws hws
    have hstep : ∀ a : Nat,
        (k3Bucket a ((s :: u) :: ws)).length =
          (match Nat.beq (symVal s) a with | true => 1 | false => 0) + (k3Bucket a ws).length := by
      intro a
      change (match Nat.beq (symVal s) a with | true => u :: k3Bucket a ws | false => k3Bucket a ws).length =
             (match Nat.beq (symVal s) a with | true => 1 | false => 0) + (k3Bucket a ws).length
      cases Nat.beq (symVal s) a with
      | true => exact Nat.add_comm (k3Bucket a ws).length 1
      | false => exact (Nat.zero_add _).symm
    have hsum_eq : ∀ K : Nat,
        sumRange K (fun a => (k3Bucket a ((s :: u) :: ws)).length) =
        sumRange K (fun a => (match Nat.beq (symVal s) a with | true => 1 | false => 0) + (k3Bucket a ws).length) := by
      intro K; induction K with
      | zero => rfl
      | succ K ihK =>
        unfold sumRange
        dsimp only
        rw [ihK, hstep K]
    have hind : ∀ K : Nat, symVal s < K →
        sumRange K (fun a => match Nat.beq (symVal s) a with | true => 1 | false => 0) = 1 := by
      intro K; induction K with
      | zero => intro hlt; exact False.elim (no_succ_le_zero hlt)
      | succ K ihK =>
        intro hlt
        unfold sumRange
        dsimp only
        cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hlt) with
        | inl hltK =>
          have hne : Nat.beq (symVal s) K = false := by
            cases hb : Nat.beq (symVal s) K with
            | false => rfl
            | true =>
              have heq := beq_true_eq hb
              rw [heq] at hltK
              exact False.elim (no_succ_le_self hltK)
          rw [hne, ihK hltK, Nat.add_zero]
        | inr heq =>
          rw [heq, beq_refl K]
          have hzero : ∀ M : Nat, M ≤ K →
              sumRange M (fun a => match Nat.beq K a with | true => 1 | false => 0) = 0 := by
            intro M; induction M with
            | zero => intro _; rfl
            | succ M ihM =>
              intro hle
              unfold sumRange
              dsimp only
              have hne : Nat.beq K M = false := by
                cases hb : Nat.beq K M with
                | false => rfl
                | true =>
                  have hkm := beq_true_eq hb
                  rw [hkm] at hle
                  exact False.elim (no_succ_le_self hle)
              rw [hne, ihM (Nat.le_trans (Nat.le_succ M) hle)]
              rfl
          rw [hzero K (Nat.le_refl K), Nat.zero_add]
    rw [hsum_eq q, sumRange_add, hind q hs_lt, ih, Nat.add_comm 1 ws.length]
    rfl

private theorem k3Bucket_sep (a d : Nat) : ∀ (C : List (List Sym)),
    (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length), i ≠ j → ¬ EditLe (d - 1) C[i] C[j]) →
    ∀ (i j : Nat) (hi : i < (k3Bucket a C).length) (hj : j < (k3Bucket a C).length),
      i ≠ j → ¬ EditLe (d - 1) (k3Bucket a C)[i] (k3Bucket a C)[j]
  | [], _ => fun _ _ hi _ _ => False.elim (no_succ_le_zero hi)
  | [] :: ws, hsep => fun i j hi hj hij =>
    k3Bucket_sep a d ws
      (fun i' j' hi' hj' hne => hsep (i' + 1) (j' + 1) (Nat.succ_le_succ hi') (Nat.succ_le_succ hj') (fun h => hne (Nat.succ.inj h)))
      i j hi hj hij
  | (s :: u) :: ws, hsep => by
    have htail : ∀ (i' j' : Nat) (hi' : i' < ws.length) (hj' : j' < ws.length), i' ≠ j' → ¬ EditLe (d - 1) ws[i'] ws[j'] :=
      fun i' j' hi' hj' hne => hsep (i' + 1) (j' + 1) (Nat.succ_le_succ hi') (Nat.succ_le_succ hj') (fun h => hne (Nat.succ.inj h))
    have ih := k3Bucket_sep a d ws htail
    have hidx : ∀ (ys : List (List Sym)) (k : Nat) (hk : k < (k3Bucket a ys).length),
        ∃ (idx : Nat) (hidx : idx < ys.length) (s' : Sym), symVal s' = a ∧ ys[idx] = s' :: (k3Bucket a ys)[k] := by
      intro ys; induction ys with
      | nil => intro _ hk; exact False.elim (no_succ_le_zero hk)
      | cons w ys ihy =>
        intro k hk
        cases w with
        | nil =>
          match ihy k hk with
          | ⟨idx, hidx, s', hs', heq⟩ => exact ⟨idx + 1, Nat.succ_le_succ hidx, s', hs', heq⟩
        | cons sym0 u0 =>
          change k < (match Nat.beq (symVal sym0) a with | true => u0 :: k3Bucket a ys | false => k3Bucket a ys).length at hk
          cases hbeq : Nat.beq (symVal sym0) a with
          | false =>
            rw [hbeq] at hk
            match ihy k hk with
            | ⟨idx, hidx, s', hs', heq⟩ =>
              refine ⟨idx + 1, Nat.succ_le_succ hidx, s', hs', ?_⟩
              simp only [k3Bucket, hbeq]
              exact heq
          | true =>
            rw [hbeq] at hk
            cases k with
            | zero =>
              refine ⟨0, Nat.succ_le_succ (Nat.zero_le _), sym0, beq_true_eq hbeq, ?_⟩
              simp only [k3Bucket, hbeq]; rfl
            | succ k' =>
              match ihy k' (Nat.le_of_succ_le_succ hk) with
              | ⟨idx, hidx, s', hs', heq⟩ =>
                refine ⟨idx + 1, Nat.succ_le_succ hidx, s', hs', ?_⟩
                simp only [k3Bucket, hbeq]
                exact heq
    intro i j hi hj hij hed
    cases hbeq : Nat.beq (symVal s) a with
    | false =>
      simp only [k3Bucket, hbeq] at hi hj hed
      exact ih i j hi hj hij hed
    | true =>
      have hsa : symVal s = a := beq_true_eq hbeq
      simp only [k3Bucket, hbeq] at hi hj hed
      cases i with
      | zero =>
        cases j with
        | zero => exact hij rfl
        | succ j' =>
          match hidx ws j' (Nat.le_of_succ_le_succ hj) with
          | ⟨idx, hidx, s', hs', heq⟩ =>
            have hss' : s = s' := symVal_inj (by rw [hsa, hs'])
            have hed' : EditLe (d - 1) (s :: u) ws[idx] := by
              rw [heq, ← hss']; exact editLe_cons s hed
            exact hsep 0 (idx + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hidx) (fun h => Nat.noConfusion h) hed'
      | succ i' =>
        cases j with
        | zero =>
          match hidx ws i' (Nat.le_of_succ_le_succ hi) with
          | ⟨idx, hidx, s', hs', heq⟩ =>
            have hss' : s = s' := symVal_inj (by rw [hsa, hs'])
            have hed' : EditLe (d - 1) ws[idx] (s :: u) := by
              rw [heq, ← hss']; exact editLe_cons s hed
            exact hsep (idx + 1) 0 (Nat.succ_le_succ hidx) (Nat.succ_le_succ (Nat.zero_le _)) (fun h => Nat.noConfusion h) hed'
        | succ j' =>
          exact ih i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h)) hed

/-- Prepending `[]` to a list of long words (`d ≤ |w| ≤ n`) preserves validity,
    so `UpperVarEditBound q n d (k + 1)` forces `W.length ≤ k`. -/
private theorem k3_long_bound_of_var (q n d k : Nat) (hd : 1 ≤ d)
    (hup : UpperVarEditBound q n d (k + 1)) (W : List (List Sym))
    (hbounds : ∀ w ∈ W, d ≤ w.length ∧ w.length ≤ n ∧ ∀ s ∈ w, symVal s < q)
    (hsep : ∀ (i j : Nat) (hi : i < W.length) (hj : j < W.length), i ≠ j → ¬ EditLe (d - 1) W[i] W[j]) :
    W.length ≤ k := by
  have hvalid : ValidVarEditCode q n d (W.length + 1) ([] :: W) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro w hw
      cases hw with
      | head => exact ⟨Nat.zero_le n, fun _ hm => nomatch hm⟩
      | tail _ hw' => exact ⟨(hbounds w hw').2.1, (hbounds w hw').2.2⟩
    · intro i j hi hj hij hed
      cases i with
      | zero =>
        cases j with
        | zero => exact hij rfl
        | succ j' =>
          have hj' : j' < W.length := Nat.le_of_succ_le_succ hj
          have hlev : W[j'].length ≤ d - 1 := lev_le_of_editLe hed
          have hge : d ≤ W[j'].length := (hbounds W[j'] (List.getElem_mem hj')).1
          cases d with
          | zero => exact no_succ_le_zero hd
          | succ d' => exact no_succ_le_self (Nat.le_trans hge hlev)
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < W.length := Nat.le_of_succ_le_succ hi
          have hlev : W[i'].length ≤ d - 1 := by
            have h1 : lev W[i'] [] ≤ d - 1 := lev_le_of_editLe hed
            rw [lev_nil_right] at h1
            exact h1
          have hge : d ≤ W[i'].length := (hbounds W[i'] (List.getElem_mem hi')).1
          cases d with
          | zero => exact no_succ_le_zero hd
          | succ d' => exact no_succ_le_self (Nat.le_trans hge hlev)
        | succ j' =>
          exact hsep i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h)) hed
  have hle := hup ([] :: W) (W.length + 1) hvalid
  exact Nat.le_of_succ_le_succ hle

/-- One-symbol prefix bucketing on words of lengths `d + 1 .. n + 1`:
    if `UpperVarEditBound q n d (k + 1)`, then at most `q * k` such words exist. -/
private theorem k3_one_prefix_long_bound (q n d k : Nat) (hd : 1 ≤ d)
    (hup : UpperVarEditBound q n d (k + 1)) (L : List (List Sym))
    (hbounds : ∀ w ∈ L, d + 1 ≤ w.length ∧ w.length ≤ n + 1 ∧ ∀ s ∈ w, symVal s < q)
    (hsep : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j → ¬ EditLe (d - 1) L[i] L[j]) :
    L.length ≤ q * k := by
  have hsum := k3Bucket_sum_nonempty q L (fun w hw =>
    ⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le d)) (hbounds w hw).1, (hbounds w hw).2.2⟩)
  rw [← hsum]
  have hle : sumRange q (fun a => (k3Bucket a L).length) ≤ sumRange q (fun _ => k) := by
    apply sumRange_mono
    intro a _
    apply k3_long_bound_of_var q n d k hd hup (k3Bucket a L)
    · intro u hu
      match k3Bucket_mem L hu with
      | ⟨s, _, hs⟩ =>
        have hb := hbounds (s :: u) hs
        exact ⟨Nat.le_of_succ_le_succ hb.1, Nat.le_of_succ_le_succ hb.2.1, fun x hx => hb.2.2 x (List.Mem.tail s hx)⟩
    · exact k3Bucket_sep a d L hsep
  rw [sumRange_const] at hle
  exact hle

/-- Two-symbol prefix bucketing on words of lengths `d + 2 .. n + 2`:
    if `UpperVarEditBound q n d (k + 1)`, then at most `q * (q * k)` such words exist. -/
private theorem k3_two_prefix_long_bound (q n d k : Nat) (hd : 1 ≤ d)
    (hup : UpperVarEditBound q n d (k + 1)) (L : List (List Sym))
    (hbounds : ∀ w ∈ L, d + 2 ≤ w.length ∧ w.length ≤ n + 2 ∧ ∀ s ∈ w, symVal s < q)
    (hsep : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j → ¬ EditLe (d - 1) L[i] L[j]) :
    L.length ≤ q * (q * k) := by
  have hsum := k3Bucket_sum_nonempty q L (fun w hw =>
    ⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (d + 1))) (hbounds w hw).1, (hbounds w hw).2.2⟩)
  rw [← hsum]
  have hle : sumRange q (fun a => (k3Bucket a L).length) ≤ sumRange q (fun _ => q * k) := by
    apply sumRange_mono
    intro a _
    apply k3_one_prefix_long_bound q n d k hd hup (k3Bucket a L)
    · intro u hu
      match k3Bucket_mem L hu with
      | ⟨s, _, hs⟩ =>
        have hb := hbounds (s :: u) hs
        exact ⟨Nat.le_of_succ_le_succ hb.1, Nat.le_of_succ_le_succ hb.2.1, fun x hx => hb.2.2 x (List.Mem.tail s hx)⟩
    · exact k3Bucket_sep a d L hsep
  rw [sumRange_const] at hle
  exact hle

/-! ### Part 2: Edit Distance Bounds for Alignment & Shifts (for `V_3(9, 6) ≤ 24`) -/

private theorem k3_sym_lt3_cases (s : Sym) (h : symVal s < 3) : s = .s0 ∨ s = .s1 ∨ s = .s2 := by
  cases s with
  | s0 => exact Or.inl rfl
  | s1 => exact Or.inr (Or.inl rfl)
  | s2 => exact Or.inr (Or.inr rfl)
  | s3 => exact False.elim (no_succ_le_self h)

private theorem k3_editStep_ins_front (a : Sym) (w : List Sym) : EditStep w (a :: w) :=
  EditStep.ins [] w a

private theorem k3_editStep_del_front (a : Sym) (w : List Sym) : EditStep (a :: w) w :=
  EditStep.del [] w a

private theorem k3_editStep_sub_front (a b : Sym) (w : List Sym) : EditStep (a :: w) (b :: w) :=
  EditStep.sub [] w a b

private theorem k3_append_nil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | a :: xs => congrArg (List.cons a) (k3_append_nil xs)

private theorem k3_append_assoc {α : Type} : ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | a :: xs, ys, zs => congrArg (List.cons a) (k3_append_assoc xs ys zs)

private theorem k3_length_append {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [k3_length_append xs ys, Nat.add_right_comm]

private theorem k3_editStep_ins_end (w : List Sym) (a : Sym) : EditStep w (w ++ [a]) := by
  have h := EditStep.ins w [] a
  rw [k3_append_nil] at h
  exact h

private theorem k3_editStep_del_end (w : List Sym) (a : Sym) : EditStep (w ++ [a]) w := by
  have h := EditStep.del w [] a
  rw [k3_append_nil] at h
  exact h

private theorem k3_editLe_trans : ∀ {k1 k2 : Nat} {u v w : List Sym},
    EditLe k1 u v → EditLe k2 v w → EditLe (k1 + k2) u w
  | _, _, _, _, _, EditLe.refl _ _, h2 => editLe_mono (Nat.le_add_left _ _) h2
  | _, _, _, _, _, EditLe.step hs h1, h2 => by
    rw [Nat.succ_add]
    exact EditLe.step hs (k3_editLe_trans h1 h2)

/-- Equal-length words satisfy `EditLe (hamming u v) u v`. -/
private theorem k3_editLe_hamming : ∀ (u v : List Sym), u.length = v.length → EditLe (hamming u v) u v
  | [], [], _ => EditLe.refl 0 []
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | a :: xs, b :: ys, h => by
    have ih := k3_editLe_hamming xs ys (Nat.succ.inj h)
    unfold hamming
    cases heq : symEq a b with
    | true =>
      have hab := symEq_eq heq
      rw [hab, Nat.zero_add]
      exact editLe_cons b ih
    | false =>
      rw [Nat.add_comm 1 (hamming xs ys)]
      exact EditLe.step (k3_editStep_sub_front a b xs) (editLe_cons b ih)

/-- Match count of two equal-length words. -/
private def matchCount : List Sym → List Sym → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: xs, b :: ys => (match symEq a b with | true => 1 | false => 0) + matchCount xs ys

private theorem hamming_add_matchCount : ∀ (u v : List Sym), u.length = v.length →
    hamming u v + matchCount u v = u.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | a :: xs, b :: ys, h => by
    have ih := hamming_add_matchCount xs ys (Nat.succ.inj h)
    unfold hamming matchCount
    cases symEq a b with
    | true =>
      change (0 + hamming xs ys) + (1 + matchCount xs ys) = xs.length + 1
      rw [Nat.zero_add, Nat.add_left_comm, ih, Nat.add_comm]
    | false =>
      change (1 + hamming xs ys) + (0 + matchCount xs ys) = xs.length + 1
      rw [Nat.zero_add, Nat.add_assoc, ih, Nat.add_comm]

/-- Inserting one symbol anywhere into `v` increases edit distance by at most 1. -/
private theorem k3_editLe_ins_split (pre suf : List Sym) (a : Sym) (u : List Sym) {k : Nat}
    (h : EditLe k u (pre ++ suf)) : EditLe (k + 1) u (pre ++ a :: suf) :=
  k3_editLe_trans h (EditLe.step (EditStep.ins pre suf a) (EditLe.refl 0 _))

/-- Inserting two symbols anywhere into a 6-word gives an 8-word within `hamming + 2` edits. -/
private theorem k3_editLe_ins2 (p1 p2 p3 : List Sym) (a b : Sym) (r : List Sym)
    (hlen : r.length = (p1 ++ p2 ++ p3).length) :
    EditLe (hamming r (p1 ++ p2 ++ p3) + 2) r (p1 ++ a :: p2 ++ b :: p3) := by
  have h0 : EditLe (hamming r (p1 ++ p2 ++ p3)) r (p1 ++ p2 ++ p3) := k3_editLe_hamming r (p1 ++ p2 ++ p3) hlen
  have h1 : EditLe (hamming r (p1 ++ p2 ++ p3) + 1) r ((p1 ++ p2) ++ b :: p3) :=
    k3_editLe_ins_split (p1 ++ p2) p3 b r h0
  have h1' : EditLe (hamming r (p1 ++ p2 ++ p3) + 1) r (p1 ++ (p2 ++ b :: p3)) := by
    rw [← k3_append_assoc p1 p2 (b :: p3)]; exact h1
  have h2 : EditLe (hamming r (p1 ++ p2 ++ p3) + 1 + 1) r (p1 ++ a :: (p2 ++ b :: p3)) :=
    k3_editLe_ins_split p1 (p2 ++ b :: p3) a r h1'
  rw [k3_append_assoc p1 (a :: p2) (b :: p3)]
  exact h2

/-- A 6-word decomposes into `[x0, x1, x2, x3, x4, x5]`. -/
private theorem list_len6_decomp (w : List Sym) (h : w.length = 6) :
    ∃ x0 x1 x2 x3 x4 x5 : Sym, w = [x0, x1, x2, x3, x4, x5] := by
  cases w with
  | nil => exact False.elim (Nat.noConfusion h)
  | cons x0 w1 =>
    cases w1 with
    | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj h))
    | cons x1 w2 =>
      cases w2 with
      | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
      | cons x2 w3 =>
        cases w3 with
        | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
        | cons x3 w4 =>
          cases w4 with
          | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
          | cons x4 w5 =>
            cases w5 with
            | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))))
            | cons x5 w6 =>
              cases w6 with
              | nil => exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩
              | cons _ _ => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))))

/-- A 7-word decomposes into `u ++ [last]` with `u.length = 6`. -/
private theorem list_len7_decomp (w : List Sym) (h : w.length = 7) :
    ∃ x0 x1 x2 x3 x4 x5 x6 : Sym, w = [x0, x1, x2, x3, x4, x5, x6] := by
  cases w with
  | nil => exact False.elim (Nat.noConfusion h)
  | cons x0 w1 =>
    rcases list_len6_decomp w1 (Nat.succ.inj h) with ⟨x1, x2, x3, x4, x5, x6, hw1⟩
    exact ⟨x0, x1, x2, x3, x4, x5, x6, congrArg (List.cons x0) hw1⟩

/-- An 8-word decomposes into `[a0, a1, a2, a3, a4, a5, a6, a7]`. -/
private theorem list_len8_decomp (w : List Sym) (h : w.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 : Sym, w = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  cases w with
  | nil => exact False.elim (Nat.noConfusion h)
  | cons a0 w1 =>
    rcases list_len7_decomp w1 (Nat.succ.inj h) with ⟨a1, a2, a3, a4, a5, a6, a7, hw1⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, congrArg (List.cons a0) hw1⟩

/-- If two length-6 words have `¬ EditLe 5 u v`, then `matchCount u v = 0`. -/
private theorem matchCount_zero_of_len6_sep (u v : List Sym)
    (hu : u.length = 6) (hv : v.length = 6) (hsep : ¬ EditLe 5 u v) :
    matchCount u v = 0 := by
  have hsum := hamming_add_matchCount u v (by rw [hu, hv])
  rw [hu] at hsum
  cases hm : matchCount u v with
  | zero => rfl
  | succ m' =>
    rw [hm] at hsum
    have hle5 : hamming u v ≤ 5 := by
      have h1 : hamming u v + 1 ≤ 6 := by
        rw [← hsum]
        exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m')) (hamming u v)
      exact Nat.le_of_succ_le_succ h1
    exact False.elim (hsep (editLe_mono hle5 (k3_editLe_hamming u v (by rw [hu, hv]))))

/-- Indicator for symbol equality as `Nat`. -/
private def symInd (a b : Sym) : Nat :=
  match symEq a b with
  | true => 1
  | false => 0

/-- Three pairwise distinct symbols in `{s0, s1, s2}` cover every symbol in `{s0, s1, s2}` exactly once. -/
private theorem latin_triple_cover (a b c x : Sym)
    (ha : symVal a < 3) (hb : symVal b < 3) (hc : symVal c < 3) (hx : symVal x < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    symInd a x + symInd b x + symInd c x = 1 := by
  cases a <;> cases b <;> cases c <;> cases x <;>
    first
    | rfl
    | exact False.elim (hab rfl)
    | exact False.elim (hac rfl)
    | exact False.elim (hbc rfl)
    | exact False.elim (no_succ_le_self ha)
    | exact False.elim (no_succ_le_self hb)
    | exact False.elim (no_succ_le_self hc)
    | exact False.elim (no_succ_le_self hx)

/-- If `matchCount u v = 0` on length-6 words, then they disagree at every coordinate. -/
private theorem ne_cols_of_matchCount_zero (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Sym)
    (hm : matchCount [a0, a1, a2, a3, a4, a5] [b0, b1, b2, b3, b4, b5] = 0) :
    a0 ≠ b0 ∧ a1 ≠ b1 ∧ a2 ≠ b2 ∧ a3 ≠ b3 ∧ a4 ≠ b4 ∧ a5 ≠ b5 := by
  have h1 : ∀ (x y : Sym) (k : Nat), (match symEq x y with | true => 1 | false => 0) + k = 0 → x ≠ y ∧ k = 0 := by
    intro x y k h
    cases heq : symEq x y with
    | true =>
      rw [heq, Nat.add_comm 1 k] at h
      exact False.elim (Nat.noConfusion h)
    | false =>
      rw [heq, Nat.zero_add] at h
      exact ⟨fun hxy => by rw [hxy, symEq_refl] at heq; exact Bool.noConfusion heq, h⟩
  unfold matchCount at hm
  rcases h1 a0 b0 _ hm with ⟨c0, hm1⟩
  unfold matchCount at hm1
  rcases h1 a1 b1 _ hm1 with ⟨c1, hm2⟩
  unfold matchCount at hm2
  rcases h1 a2 b2 _ hm2 with ⟨c2, hm3⟩
  unfold matchCount at hm3
  rcases h1 a3 b3 _ hm3 with ⟨c3, hm4⟩
  unfold matchCount at hm4
  rcases h1 a4 b4 _ hm4 with ⟨c4, hm5⟩
  unfold matchCount at hm5
  rcases h1 a5 b5 _ hm5 with ⟨c5, _⟩
  exact ⟨c0, c1, c2, c3, c4, c5⟩

/-- Sum of `matchCount` of three column-distinct length-6 ternary rows against any length-6 ternary word is `6`. -/
private theorem latin_matchCount_sum6 (r0 r1 r2 u : List Sym)
    (hr0 : r0.length = 6 ∧ ∀ s ∈ r0, symVal s < 3)
    (hr1 : r1.length = 6 ∧ ∀ s ∈ r1, symVal s < 3)
    (hr2 : r2.length = 6 ∧ ∀ s ∈ r2, symVal s < 3)
    (hu  : u.length = 6  ∧ ∀ s ∈ u,  symVal s < 3)
    (h01 : ¬ EditLe 5 r0 r1) (h02 : ¬ EditLe 5 r0 r2) (h12 : ¬ EditLe 5 r1 r2) :
    matchCount r0 u + matchCount r1 u + matchCount r2 u = 6 := by
  rcases list_len6_decomp r0 hr0.1 with ⟨a0, a1, a2, a3, a4, a5, er0⟩
  rcases list_len6_decomp r1 hr1.1 with ⟨b0, b1, b2, b3, b4, b5, er1⟩
  rcases list_len6_decomp r2 hr2.1 with ⟨c0, c1, c2, c3, c4, c5, er2⟩
  rcases list_len6_decomp u  hu.1  with ⟨u0, u1, u2, u3, u4, u5, eu⟩
  subst er0 er1 er2 eu
  have m01 := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl h01)
  have m02 := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl h02)
  have m12 := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl h12)
  have ha := hr0.2; have hb := hr1.2; have hc := hr2.2; have hxu := hu.2
  have lt_get : ∀ {x0 x1 x2 x3 x4 x5 : Sym}, (∀ s ∈ [x0, x1, x2, x3, x4, x5], symVal s < 3) →
      symVal x0 < 3 ∧ symVal x1 < 3 ∧ symVal x2 < 3 ∧ symVal x3 < 3 ∧ symVal x4 < 3 ∧ symVal x5 < 3 := by
    intro x0 x1 x2 x3 x4 x5 h
    exact ⟨h x0 (List.Mem.head _),
           h x1 (List.Mem.tail _ (List.Mem.head _)),
           h x2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
           h x3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
           h x4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
           h x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
  rcases lt_get ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
  rcases lt_get hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
  rcases lt_get hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  rcases lt_get hxu with ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩
  have s0 := latin_triple_cover a0 b0 c0 u0 ha0 hb0 hc0 hu0 m01.1 m02.1 m12.1
  have s1 := latin_triple_cover a1 b1 c1 u1 ha1 hb1 hc1 hu1 m01.2.1 m02.2.1 m12.2.1
  have s2 := latin_triple_cover a2 b2 c2 u2 ha2 hb2 hc2 hu2 m01.2.2.1 m02.2.2.1 m12.2.2.1
  have s3 := latin_triple_cover a3 b3 c3 u3 ha3 hb3 hc3 hu3 m01.2.2.2.1 m02.2.2.2.1 m12.2.2.2.1
  have s4 := latin_triple_cover a4 b4 c4 u4 ha4 hb4 hc4 hu4 m01.2.2.2.2.1 m02.2.2.2.2.1 m12.2.2.2.2.1
  have s5 := latin_triple_cover a5 b5 c5 u5 ha5 hb5 hc5 hu5 m01.2.2.2.2.2 m02.2.2.2.2.2 m12.2.2.2.2.2
  have rearr : ∀ (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 z0 z1 z2 z3 z4 z5 : Nat),
      x0 + y0 + z0 = 1 → x1 + y1 + z1 = 1 → x2 + y2 + z2 = 1 →
      x3 + y3 + z3 = 1 → x4 + y4 + z4 = 1 → x5 + y5 + z5 = 1 →
      (x0 + (x1 + (x2 + (x3 + (x4 + (x5 + 0)))))) +
      (y0 + (y1 + (y2 + (y3 + (y4 + (y5 + 0)))))) +
      (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + 0)))))) = 6 := by
    intro x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 z0 z1 z2 z3 z4 z5 e0 e1 e2 e3 e4 e5
    have step : ∀ a b c d e f : Nat, (a + b) + (c + d) + (e + f) = (a + c + e) + (b + d + f) := by
      intro a b c d e f
      have h2 : (a + b) + (c + d) = (a + c) + (b + d) := by
        rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
      rw [h2, Nat.add_assoc (a + c) (b + d) (e + f), Nat.add_left_comm (b + d) e f, ← Nat.add_assoc (a + c) e ((b + d) + f), Nat.add_assoc b d f]
    rw [step, e0, step, e1, step, e2, step, e3, step, e4, step, e5]
  exact rearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0 s1 s2 s3 s4 s5

/-- If `a + b + c = 6` and `a ≤ 2, b ≤ 2, c ≤ 2`, then `a = 2 ∧ b = 2 ∧ c = 2`. -/
private theorem eq2_of_sum6_le2 {a b c : Nat} (hsum : a + b + c = 6) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) :
    a = 2 ∧ b = 2 ∧ c = 2 := by
  have h1 : ∀ x y z : Nat, x + y + z = 6 → x ≤ 2 → y ≤ 2 → z ≤ 2 → x = 2 := by
    intro x y z hs hx hy hz
    cases Nat.lt_or_eq_of_le hx with
    | inr heq => exact heq
    | inl hlt =>
      have hle1 : x ≤ 1 := Nat.le_of_succ_le_succ hlt
      have hle5 : x + y + z ≤ 5 := Nat.add_le_add (Nat.add_le_add hle1 hy) hz
      rw [hs] at hle5
      exact False.elim (no_succ_le_self hle5)
  refine ⟨h1 a b c hsum ha hb hc, ?_, ?_⟩
  · exact h1 b a c (by rw [Nat.add_comm b a]; exact hsum) hb ha hc
  · exact h1 c a b (by rw [Nat.add_comm (c + a) b, Nat.add_comm c a, ← Nat.add_assoc, Nat.add_comm b a]; exact hsum) hc ha hb

/-- If `r0, r1, r2` have `matchCount = 2` on both `u` and `v`, where `u` and `v` differ at only one slot,
    then the symbols at that slot are equal. -/
private theorem eq_of_same_matchCount2_slot (r0 r1 r2 : List Sym)
    (hr0 : r0.length = 6 ∧ ∀ s ∈ r0, symVal s < 3)
    (hr1 : r1.length = 6 ∧ ∀ s ∈ r1, symVal s < 3)
    (hr2 : r2.length = 6 ∧ ∀ s ∈ r2, symVal s < 3)
    (h01 : ¬ EditLe 5 r0 r1) (h02 : ¬ EditLe 5 r0 r2) (h12 : ¬ EditLe 5 r1 r2)
    (p s : List Sym) (x y : Sym)
    (hx : symVal x < 3) (hy : symVal y < 3)
    (hlen : (p ++ x :: s).length = 6)
    (m0 : matchCount r0 (p ++ x :: s) = matchCount r0 (p ++ y :: s))
    (m1 : matchCount r1 (p ++ x :: s) = matchCount r1 (p ++ y :: s))
    (m2 : matchCount r2 (p ++ x :: s) = matchCount r2 (p ++ y :: s)) :
    x = y := by
  -- Helper: matchCount of `r` with `p ++ z :: s` splits into `symInd r[p.length] z + rest`
  have hdiff : ∀ (r p s : List Sym) (x y : Sym),
      r.length = (p ++ x :: s).length →
      matchCount r (p ++ x :: s) = matchCount r (p ++ y :: s) →
      ∃ c : Sym, c ∈ r ∧ symInd c x = symInd c y ∧
        ∀ (k : Nat) (hk : k < r.length), k = p.length → c = r[k] := by
    intro r p; induction p generalizing r with
    | nil =>
      intro s x y hl hm
      cases r with
      | nil => exact False.elim (Nat.noConfusion hl)
      | cons c rs =>
        unfold matchCount at hm
        have heq_ind : symInd c x = symInd c y := by
          have hcancel := fun (a b k : Nat) (h : a + k = b + k) => by
            have h1 : a ≤ b := nat_le_of_add_le_add_right (Nat.le_of_eq h)
            have h2 : b ≤ a := nat_le_of_add_le_add_right (Nat.le_of_eq h.symm)
            exact Nat.le_antisymm h1 h2
          exact hcancel _ _ _ hm
        refine ⟨c, List.Mem.head rs, heq_ind, ?_⟩
        intro k hk hk0
        subst hk0; rfl
    | cons p0 ps ih =>
      intro s x y hl hm
      cases r with
      | nil => exact False.elim (Nat.noConfusion hl)
      | cons c0 rs =>
        unfold matchCount at hm
        have hm' : matchCount rs (ps ++ x :: s) = matchCount rs (ps ++ y :: s) := by
          have hcancel := fun (k a b : Nat) (h : k + a = k + b) => by
            have h1 : a ≤ b := nat_le_of_add_le_add_left (Nat.le_of_eq h)
            have h2 : b ≤ a := nat_le_of_add_le_add_left (Nat.le_of_eq h.symm)
            exact Nat.le_antisymm h1 h2
          exact hcancel _ _ _ hm
        rcases ih rs s x y (Nat.succ.inj hl) hm' with ⟨c, hcmem, hcind, hcget⟩
        refine ⟨c, List.Mem.tail c0 hcmem, hcind, ?_⟩
        intro k hk hkp
        cases k with
        | zero => exact False.elim (Nat.noConfusion hkp)
        | succ k' => exact hcget k' (Nat.le_of_succ_le_succ hk) (Nat.succ.inj hkp)
  rcases hdiff r0 p s x y (by rw [hr0.1, hlen]) m0 with ⟨c0, hc0m, hc0e, hc0g⟩
  rcases hdiff r1 p s x y (by rw [hr1.1, hlen]) m1 with ⟨c1, hc1m, hc1e, hc1g⟩
  rcases hdiff r2 p s x y (by rw [hr2.1, hlen]) m2 with ⟨c2, hc2m, hc2e, hc2g⟩
  have hplt : p.length < 6 := by
    have h1 : p.length + 1 ≤ (p ++ x :: s).length := by
      rw [k3_length_append]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le s.length)) p.length
    rw [hlen] at h1
    exact h1
  -- Since c0 = r0[p.length], c1 = r1[p.length], c2 = r2[p.length] and r0, r1, r2 disagree at every coordinate:
  have hget_ne : ∀ (u v : List Sym), u.length = 6 → v.length = 6 → ¬ EditLe 5 u v →
      ∀ (k : Nat) (hku : k < u.length) (hkv : k < v.length), u[k] ≠ v[k] := by
    intro u v hu hv hsep k hku hkv
    rcases list_len6_decomp u hu with ⟨a0, a1, a2, a3, a4, a5, eu⟩
    rcases list_len6_decomp v hv with ⟨b0, b1, b2, b3, b4, b5, ev⟩
    subst eu ev
    have mc := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl hsep)
    match k with
    | 0 => exact mc.1
    | 1 => exact mc.2.1
    | 2 => exact mc.2.2.1
    | 3 => exact mc.2.2.2.1
    | 4 => exact mc.2.2.2.2.1
    | 5 => exact mc.2.2.2.2.2
    | k' + 6 => exact False.elim (no_succ_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hku)))))))
  have h01c : c0 ≠ c1 := by
    rw [hc0g p.length (by rw [hr0.1]; exact hplt) rfl, hc1g p.length (by rw [hr1.1]; exact hplt) rfl]
    exact hget_ne r0 r1 hr0.1 hr1.1 h01 p.length (by rw [hr0.1]; exact hplt) (by rw [hr1.1]; exact hplt)
  have h02c : c0 ≠ c2 := by
    rw [hc0g p.length (by rw [hr0.1]; exact hplt) rfl, hc2g p.length (by rw [hr2.1]; exact hplt) rfl]
    exact hget_ne r0 r2 hr0.1 hr2.1 h02 p.length (by rw [hr0.1]; exact hplt) (by rw [hr2.1]; exact hplt)
  have h12c : c1 ≠ c2 := by
    rw [hc1g p.length (by rw [hr1.1]; exact hplt) rfl, hc2g p.length (by rw [hr2.1]; exact hplt) rfl]
    exact hget_ne r1 r2 hr1.1 hr2.1 h12 p.length (by rw [hr1.1]; exact hplt) (by rw [hr2.1]; exact hplt)
  have hc0lt := hr0.2 c0 hc0m
  have hc1lt := hr1.2 c1 hc1m
  have hc2lt := hr2.2 c2 hc2m
  -- One of c0, c1, c2 equals x, and since symInd c_i x = symInd c_i y, it equals y too!
  cases c0 <;> cases c1 <;> cases c2 <;> cases x <;> cases y <;>
    first
    | rfl
    | exact False.elim (h01c rfl)
    | exact False.elim (h02c rfl)
    | exact False.elim (h12c rfl)
    | exact False.elim (no_succ_le_self hc0lt)
    | exact False.elim (no_succ_le_self hc1lt)
    | exact False.elim (no_succ_le_self hc2lt)
    | exact False.elim (no_succ_le_self hx)
    | exact False.elim (no_succ_le_self hy)
    | exact False.elim (Nat.noConfusion hc0e)
    | exact False.elim (Nat.noConfusion hc1e)
    | exact False.elim (Nat.noConfusion hc2e)

/-- Alignment of a length-6 word against any 6-subsequence of a length-8 word:
    if `¬ EditLe 5 r w`, then `matchCount r sub ≤ 2`. -/
private theorem matchCount_le_2_of_ins2 (r p1 p2 p3 : List Sym) (a b : Sym)
    (hr : r.length = 6) (hsub : (p1 ++ p2 ++ p3).length = 6)
    (hsep : ¬ EditLe 5 r (p1 ++ a :: p2 ++ b :: p3)) :
    matchCount r (p1 ++ p2 ++ p3) ≤ 2 := by
  cases nat_le_or_gt (matchCount r (p1 ++ p2 ++ p3)) 2 with
  | inl h => exact h
  | inr h3 =>
    have hsum := hamming_add_matchCount r (p1 ++ p2 ++ p3) (by rw [hr, hsub])
    rw [hr] at hsum
    have hham : hamming r (p1 ++ p2 ++ p3) ≤ 3 := by
      have h1 : hamming r (p1 ++ p2 ++ p3) + 3 ≤ 6 := by
        rw [← hsum]
        exact Nat.add_le_add_left h3 _
      exact nat_le_of_add_le_add_right h1
    have hed := editLe_mono (Nat.add_le_add_right hham 2)
      (k3_editLe_ins2 p1 p2 p3 a b r (by rw [hr, hsub]))
    exact False.elim (hsep hed)

/-- Step 2 of Codex's proof: every length-8 word separated by `d_E ≥ 6` from three column-distinct
    length-6 rows must be constant (`List.replicate 8 c`). -/
private theorem len8_word_is_const (r0 r1 r2 w : List Sym)
    (hr0 : r0.length = 6 ∧ ∀ s ∈ r0, symVal s < 3)
    (hr1 : r1.length = 6 ∧ ∀ s ∈ r1, symVal s < 3)
    (hr2 : r2.length = 6 ∧ ∀ s ∈ r2, symVal s < 3)
    (hw  : w.length = 8  ∧ ∀ s ∈ w,  symVal s < 3)
    (h01 : ¬ EditLe 5 r0 r1) (h02 : ¬ EditLe 5 r0 r2) (h12 : ¬ EditLe 5 r1 r2)
    (hs0 : ¬ EditLe 5 r0 w)  (hs1 : ¬ EditLe 5 r1 w)  (hs2 : ¬ EditLe 5 r2 w) :
    ∃ c : Sym, symVal c < 3 ∧ w = List.replicate 8 c := by
  rcases list_len8_decomp w hw.1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, ew⟩
  subst ew
  have hlt : symVal a0 < 3 ∧ symVal a1 < 3 ∧ symVal a2 < 3 ∧ symVal a3 < 3 ∧
             symVal a4 < 3 ∧ symVal a5 < 3 ∧ symVal a6 < 3 ∧ symVal a7 < 3 :=
    ⟨hw.2 a0 (List.Mem.head _),
     hw.2 a1 (List.Mem.tail _ (List.Mem.head _)),
     hw.2 a2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
     hw.2 a3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
     hw.2 a4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
     hw.2 a5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
     hw.2 a6 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))),
     hw.2 a7 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
  rcases hlt with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  -- For any 2-drop decomposition `p1 ++ x :: p2 ++ y :: p3 = w`, all 3 rows have `matchCount = 2`
  have exact2 : ∀ (p1 p2 p3 : List Sym) (x y : Sym),
      p1 ++ x :: p2 ++ y :: p3 = [a0, a1, a2, a3, a4, a5, a6, a7] →
      (p1 ++ p2 ++ p3).length = 6 →
      (∀ s ∈ p1 ++ p2 ++ p3, symVal s < 3) →
      matchCount r0 (p1 ++ p2 ++ p3) = 2 ∧
      matchCount r1 (p1 ++ p2 ++ p3) = 2 ∧
      matchCount r2 (p1 ++ p2 ++ p3) = 2 := by
    intro p1 p2 p3 x y heq hlen hsub_lt
    have m0 := matchCount_le_2_of_ins2 r0 p1 p2 p3 x y hr0.1 hlen (by rw [heq]; exact hs0)
    have m1 := matchCount_le_2_of_ins2 r1 p1 p2 p3 x y hr1.1 hlen (by rw [heq]; exact hs1)
    have m2 := matchCount_le_2_of_ins2 r2 p1 p2 p3 x y hr2.1 hlen (by rw [heq]; exact hs2)
    have hsum := latin_matchCount_sum6 r0 r1 r2 (p1 ++ p2 ++ p3) hr0 hr1 hr2 ⟨hlen, hsub_lt⟩ h01 h02 h12
    exact eq2_of_sum6_le2 hsum m0 m1 m2
  have s_sub : ∀ (x0 x1 x2 x3 x4 x5 : Sym),
      symVal x0 < 3 → symVal x1 < 3 → symVal x2 < 3 → symVal x3 < 3 → symVal x4 < 3 → symVal x5 < 3 →
      ∀ s ∈ [x0, x1, x2, x3, x4, x5], symVal s < 3 := by
    intro x0 x1 x2 x3 x4 x5 k0 k1 k2 k3 k4 k5 s hm
    cases hm with | head => exact k0 | tail _ hm =>
    cases hm with | head => exact k1 | tail _ hm =>
    cases hm with | head => exact k2 | tail _ hm =>
    cases hm with | head => exact k3 | tail _ hm =>
    cases hm with | head => exact k4 | tail _ hm =>
    cases hm with | head => exact k5 | tail _ hm => nomatch hm
  -- 8 concrete 6-subsequences (dropping (0,7), (1,7), (2,7), (3,7), (4,7), (5,7), (6,7), (0,6))
  have e07 : matchCount r0 [a1, a2, a3, a4, a5, a6] = 2 ∧ matchCount r1 [a1, a2, a3, a4, a5, a6] = 2 ∧ matchCount r2 [a1, a2, a3, a4, a5, a6] = 2 :=
    exact2 [] [a1, a2, a3, a4, a5, a6] [] a0 a7 rfl rfl (s_sub _ _ _ _ _ _ h1 h2 h3 h4 h5 h6)
  have e17 : matchCount r0 [a0, a2, a3, a4, a5, a6] = 2 ∧ matchCount r1 [a0, a2, a3, a4, a5, a6] = 2 ∧ matchCount r2 [a0, a2, a3, a4, a5, a6] = 2 :=
    exact2 [a0] [a2, a3, a4, a5, a6] [] a1 a7 rfl rfl (s_sub _ _ _ _ _ _ h0 h2 h3 h4 h5 h6)
  have e27 : matchCount r0 [a0, a1, a3, a4, a5, a6] = 2 ∧ matchCount r1 [a0, a1, a3, a4, a5, a6] = 2 ∧ matchCount r2 [a0, a1, a3, a4, a5, a6] = 2 :=
    exact2 [a0, a1] [a3, a4, a5, a6] [] a2 a7 rfl rfl (s_sub _ _ _ _ _ _ h0 h1 h3 h4 h5 h6)
  have e37 : matchCount r0 [a0, a1, a2, a4, a5, a6] = 2 ∧ matchCount r1 [a0, a1, a2, a4, a5, a6] = 2 ∧ matchCount r2 [a0, a1, a2, a4, a5, a6] = 2 :=
    exact2 [a0, a1, a2] [a4, a5, a6] [] a3 a7 rfl rfl (s_sub _ _ _ _ _ _ h0 h1 h2 h4 h5 h6)
  have e47 : matchCount r0 [a0, a1, a2, a3, a5, a6] = 2 ∧ matchCount r1 [a0, a1, a2, a3, a5, a6] = 2 ∧ matchCount r2 [a0, a1, a2, a3, a5, a6] = 2 :=
    exact2 [a0, a1, a2, a3] [a5, a6] [] a4 a7 rfl rfl (s_sub _ _ _ _ _ _ h0 h1 h2 h3 h5 h6)
  have e57 : matchCount r0 [a0, a1, a2, a3, a4, a6] = 2 ∧ matchCount r1 [a0, a1, a2, a3, a4, a6] = 2 ∧ matchCount r2 [a0, a1, a2, a3, a4, a6] = 2 :=
    exact2 [a0, a1, a2, a3, a4] [a6] [] a5 a7 rfl rfl (s_sub _ _ _ _ _ _ h0 h1 h2 h3 h4 h6)
  have e67 : matchCount r0 [a0, a1, a2, a3, a4, a5] = 2 ∧ matchCount r1 [a0, a1, a2, a3, a4, a5] = 2 ∧ matchCount r2 [a0, a1, a2, a3, a4, a5] = 2 :=
    exact2 [a0, a1, a2, a3, a4, a5] [] [] a6 a7 rfl rfl (s_sub _ _ _ _ _ _ h0 h1 h2 h3 h4 h5)
  have e06 : matchCount r0 [a1, a2, a3, a4, a5, a7] = 2 ∧ matchCount r1 [a1, a2, a3, a4, a5, a7] = 2 ∧ matchCount r2 [a1, a2, a3, a4, a5, a7] = 2 :=
    exact2 [] [a1, a2, a3, a4, a5] [a7] a0 a6 rfl rfl (s_sub _ _ _ _ _ _ h1 h2 h3 h4 h5 h7)
  have q01 : a0 = a1 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [] [a2, a3, a4, a5, a6] a0 a1 h0 h1 rfl (Eq.trans e17.1 e07.1.symm) (Eq.trans e17.2.1 e07.2.1.symm) (Eq.trans e17.2.2 e07.2.2.symm)
  have q12 : a1 = a2 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [a0] [a3, a4, a5, a6] a1 a2 h1 h2 rfl (Eq.trans e27.1 e17.1.symm) (Eq.trans e27.2.1 e17.2.1.symm) (Eq.trans e27.2.2 e17.2.2.symm)
  have q23 : a2 = a3 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [a0, a1] [a4, a5, a6] a2 a3 h2 h3 rfl (Eq.trans e37.1 e27.1.symm) (Eq.trans e37.2.1 e27.2.1.symm) (Eq.trans e37.2.2 e27.2.2.symm)
  have q34 : a3 = a4 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [a0, a1, a2] [a5, a6] a3 a4 h3 h4 rfl (Eq.trans e47.1 e37.1.symm) (Eq.trans e47.2.1 e37.2.1.symm) (Eq.trans e47.2.2 e37.2.2.symm)
  have q45 : a4 = a5 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [a0, a1, a2, a3] [a6] a4 a5 h4 h5 rfl (Eq.trans e57.1 e47.1.symm) (Eq.trans e57.2.1 e47.2.1.symm) (Eq.trans e57.2.2 e47.2.2.symm)
  have q56 : a5 = a6 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [a0, a1, a2, a3, a4] [] a5 a6 h5 h6 rfl (Eq.trans e67.1 e57.1.symm) (Eq.trans e67.2.1 e57.2.1.symm) (Eq.trans e67.2.2 e57.2.2.symm)
  have q67 : a6 = a7 := eq_of_same_matchCount2_slot r0 r1 r2 hr0 hr1 hr2 h01 h02 h12 [a1, a2, a3, a4, a5] [] a6 a7 h6 h7 rfl (Eq.trans e07.1 e06.1.symm) (Eq.trans e07.2.1 e06.2.1.symm) (Eq.trans e07.2.2 e06.2.2.symm)
  refine ⟨a0, h0, ?_⟩
  rw [← q67, ← q56, ← q45, ← q34, ← q23, ← q12, ← q01]
  rfl

/-! ### Part 3: Step 4 — No Three Balanced Length-6 Ternary Words Have Pairwise `d_E ≥ 6` -/

private def countSym (x : Sym) : List Sym → Nat
  | [] => 0
  | s :: xs => symInd s x + countSym x xs

private theorem matchCount_replicate6 (r : List Sym) (x : Sym) (hr : r.length = 6) :
    matchCount r (List.replicate 6 x) = countSym x r := by
  rcases list_len6_decomp r hr with ⟨a0, a1, a2, a3, a4, a5, er⟩
  subst er; rfl

/-- One-position shift edit bound: deleting `u0`, substituting `[u1..u5]` to `[v0..v4]`, inserting `v5`
    costs `7 - matchCount [u1,u2,u3,u4,u5] [v0,v1,v2,v3,v4]`. -/
private theorem shift1_match_le_1 (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 : Sym)
    (hsep : ¬ EditLe 5 [u0, u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4, v5]) :
    matchCount [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] ≤ 1 := by
  cases nat_le_or_gt (matchCount [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4]) 1 with
  | inl h => exact h
  | inr h2 =>
    have hsum : hamming [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] + matchCount [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] = 5 :=
      hamming_add_matchCount [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] rfl
    have hham : hamming [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] ≤ 3 := by
      have h1 : hamming [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] + 2 ≤ 5 := by
        rw [← hsum]
        exact Nat.add_le_add_left h2 _
      exact nat_le_of_add_le_add_right (show hamming [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] + 2 ≤ 3 + 2 from h1)
    have hmid : EditLe 3 [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] :=
      editLe_mono hham (k3_editLe_hamming [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4] rfl)
    have hins : EditLe 4 [u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4, v5] :=
      k3_editLe_trans hmid (EditLe.step (k3_editStep_ins_end [v0, v1, v2, v3, v4] v5) (EditLe.refl 0 _))
    have hdel : EditLe 5 [u0, u1, u2, u3, u4, u5] [v0, v1, v2, v3, v4, v5] :=
      EditLe.step (k3_editStep_del_front u0 [u1, u2, u3, u4, u5]) hins
    exact False.elim (hsep hdel)

/-- Adjacent symbol transition count on a 6-word. -/
private def trans6 (x0 x1 x2 x3 x4 x5 : Sym) : Nat :=
  (match symEq x0 x1 with | true => 0 | false => 1) +
  (match symEq x1 x2 with | true => 0 | false => 1) +
  (match symEq x2 x3 with | true => 0 | false => 1) +
  (match symEq x3 x4 with | true => 0 | false => 1) +
  (match symEq x4 x5 with | true => 0 | false => 1)

/-- For one adjacent pair of columns in a Latin triple, total transitions equal total off-diagonal shift matches. -/
private theorem trans_eq_shift_step (a b c a' b' c' : Sym)
    (ha : symVal a < 3) (hb : symVal b < 3) (hc : symVal c < 3)
    (ha' : symVal a' < 3) (hb' : symVal b' < 3) (hc' : symVal c' < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (match symEq a a' with | true => 0 | false => 1) +
    (match symEq b b' with | true => 0 | false => 1) +
    (match symEq c c' with | true => 0 | false => 1) =
    symInd a' b + symInd a' c + symInd b' a + symInd b' c + symInd c' a + symInd c' b := by
  have one : ∀ (u v w u' : Sym),
      symVal u < 3 → symVal v < 3 → symVal w < 3 → symVal u' < 3 →
      u ≠ v → u ≠ w → v ≠ w →
      (match symEq u u' with | true => 0 | false => 1) = symInd u' v + symInd u' w := by
    intro u v w u' hu hv hw hu' huv huw hvw
    cases u <;> cases v <;> cases w <;> cases u' <;>
      first
      | rfl
      | exact False.elim (huv rfl)
      | exact False.elim (huw rfl)
      | exact False.elim (hvw rfl)
      | exact False.elim (no_succ_le_self hu)
      | exact False.elim (no_succ_le_self hv)
      | exact False.elim (no_succ_le_self hw)
      | exact False.elim (no_succ_le_self hu')
  have e1 := one a b c a' ha hb hc ha' hab hac hbc
  have e2 := one b a c b' hb ha hc hb' (fun h => hab h.symm) hbc hac
  have e3 := one c a b c' hc ha hb hc' (fun h => hac h.symm) (fun h => hbc h.symm) hab
  rw [e1, e2, e3, ← Nat.add_assoc, ← Nat.add_assoc]

/-- Finite Boolean check over `{s0, s1, s2}^6`: every balanced 6-word has `trans6 ≥ 2`,
    and if `trans6 = 2` then it has run-2 form `[x, x, y, y, z, z]`. -/
private def checkBalancedWord (x0 x1 x2 x3 x4 x5 : Sym) : Bool :=
  let w := [x0, x1, x2, x3, x4, x5]
  if Nat.beq (countSym .s0 w) 2 && Nat.beq (countSym .s1 w) 2 && Nat.beq (countSym .s2 w) 2 then
    let t := trans6 x0 x1 x2 x3 x4 x5
    Nat.ble 2 t && (if Nat.beq t 2 then symEq x0 x1 && symEq x2 x3 && symEq x4 x5 else true)
  else true

private def allSym3 (f : Sym → Bool) : Bool :=
  f .s0 && f .s1 && f .s2

private theorem allSym3_sound {f : Sym → Bool} (h : allSym3 f = true) (s : Sym) (hs : symVal s < 3) :
    f s = true := by
  unfold allSym3 at h
  cases h0 : f .s0 <;> cases h1 : f .s1 <;> cases h2 : f .s2 <;>
    (try (rw [h0, h1, h2] at h; exact Bool.noConfusion h))
  cases s with
  | s0 => exact h0
  | s1 => exact h1
  | s2 => exact h2
  | s3 => exact False.elim (no_succ_le_self hs)

private theorem checkBalancedWord_all :
    allSym3 (fun x0 => allSym3 (fun x1 => allSym3 (fun x2 =>
      allSym3 (fun x3 => allSym3 (fun x4 => allSym3 (fun x5 =>
        checkBalancedWord x0 x1 x2 x3 x4 x5)))))) = true := rfl

private theorem balanced_trans6_ge2_and_run2 (x0 x1 x2 x3 x4 x5 : Sym)
    (h0 : symVal x0 < 3) (h1 : symVal x1 < 3) (h2 : symVal x2 < 3)
    (h3 : symVal x3 < 3) (h4 : symVal x4 < 3) (h5 : symVal x5 < 3)
    (hb0 : countSym .s0 [x0, x1, x2, x3, x4, x5] = 2)
    (hb1 : countSym .s1 [x0, x1, x2, x3, x4, x5] = 2)
    (hb2 : countSym .s2 [x0, x1, x2, x3, x4, x5] = 2) :
    2 ≤ trans6 x0 x1 x2 x3 x4 x5 ∧
    (trans6 x0 x1 x2 x3 x4 x5 = 2 → x0 = x1 ∧ x2 = x3 ∧ x4 = x5) := by
  have hc := allSym3_sound (allSym3_sound (allSym3_sound (allSym3_sound
    (allSym3_sound (allSym3_sound checkBalancedWord_all x0 h0) x1 h1) x2 h2) x3 h3) x4 h4) x5 h5
  unfold checkBalancedWord at hc
  dsimp only at hc
  rw [hb0, hb1, hb2] at hc
  cases hble : Nat.ble 2 (trans6 x0 x1 x2 x3 x4 x5) with
  | false =>
    rw [hble] at hc; exact Bool.noConfusion hc
  | true =>
    refine ⟨ble_true_le hble, ?_⟩
    intro ht2
    rw [hble, ht2] at hc
    cases e01 : symEq x0 x1 <;> cases e23 : symEq x2 x3 <;> cases e45 : symEq x4 x5 <;>
      (try (rw [e01, e23, e45] at hc; exact Bool.noConfusion hc))
    exact ⟨symEq_eq e01, symEq_eq e23, symEq_eq e45⟩

/-- Moving a 2-symbol run from front to back or back to front costs at most 4 edits. -/
private theorem editLe4_cyclic_left (x y z : Sym) :
    EditLe 4 [x, x, y, y, z, z] [y, y, z, z, x, x] := by
  have s1 : EditStep [x, x, y, y, z, z] [x, y, y, z, z] := k3_editStep_del_front x [x, y, y, z, z]
  have s2 : EditStep [x, y, y, z, z] [y, y, z, z] := k3_editStep_del_front x [y, y, z, z]
  have s3 : EditStep [y, y, z, z] [y, y, z, z, x] := k3_editStep_ins_end [y, y, z, z] x
  have s4 : EditStep [y, y, z, z, x] [y, y, z, z, x, x] := k3_editStep_ins_end [y, y, z, z, x] x
  exact EditLe.step s1 (EditLe.step s2 (EditLe.step s3 (EditLe.step s4 (EditLe.refl 0 _))))

private theorem editLe4_cyclic_right (x y z : Sym) :
    EditLe 4 [x, x, y, y, z, z] [z, z, x, x, y, y] := by
  have s1 : EditStep [x, x, y, y, z, z] [x, x, y, y, z] := k3_editStep_del_end [x, x, y, y, z] z
  have s2 : EditStep [x, x, y, y, z] [x, x, y, y] := k3_editStep_del_end [x, x, y, y] z
  have s3 : EditStep [x, x, y, y] [z, x, x, y, y] := k3_editStep_ins_front z [x, x, y, y]
  have s4 : EditStep [z, x, x, y, y] [z, z, x, x, y, y] := k3_editStep_ins_front z [z, x, x, y, y]
  exact EditLe.step s1 (EditLe.step s2 (EditLe.step s3 (EditLe.step s4 (EditLe.refl 0 _))))

/-- Step 4: No three balanced length-6 ternary words have pairwise `d_E ≥ 6`. -/
private theorem no_three_balanced_len6 (r0 r1 r2 : List Sym)
    (hr0 : r0.length = 6 ∧ ∀ s ∈ r0, symVal s < 3)
    (hr1 : r1.length = 6 ∧ ∀ s ∈ r1, symVal s < 3)
    (hr2 : r2.length = 6 ∧ ∀ s ∈ r2, symVal s < 3)
    (hb0 : countSym .s0 r0 = 2 ∧ countSym .s1 r0 = 2 ∧ countSym .s2 r0 = 2)
    (hb1 : countSym .s0 r1 = 2 ∧ countSym .s1 r1 = 2 ∧ countSym .s2 r1 = 2)
    (hb2 : countSym .s0 r2 = 2 ∧ countSym .s1 r2 = 2 ∧ countSym .s2 r2 = 2)
    (h01 : ¬ EditLe 5 r0 r1) (h10 : ¬ EditLe 5 r1 r0)
    (h02 : ¬ EditLe 5 r0 r2) (h20 : ¬ EditLe 5 r2 r0)
    (h12 : ¬ EditLe 5 r1 r2) (h21 : ¬ EditLe 5 r2 r1) : False := by
  rcases list_len6_decomp r0 hr0.1 with ⟨a0, a1, a2, a3, a4, a5, er0⟩
  rcases list_len6_decomp r1 hr1.1 with ⟨b0, b1, b2, b3, b4, b5, er1⟩
  rcases list_len6_decomp r2 hr2.1 with ⟨c0, c1, c2, c3, c4, c5, er2⟩
  subst er0 er1 er2
  have lt_get : ∀ {x0 x1 x2 x3 x4 x5 : Sym}, (∀ s ∈ [x0, x1, x2, x3, x4, x5], symVal s < 3) →
      symVal x0 < 3 ∧ symVal x1 < 3 ∧ symVal x2 < 3 ∧ symVal x3 < 3 ∧ symVal x4 < 3 ∧ symVal x5 < 3 := by
    intro x0 x1 x2 x3 x4 x5 h
    exact ⟨h x0 (List.Mem.head _),
           h x1 (List.Mem.tail _ (List.Mem.head _)),
           h x2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
           h x3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
           h x4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
           h x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
  rcases lt_get hr0.2 with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
  rcases lt_get hr1.2 with ⟨hb0', hb1', hb2', hb3', hb4', hb5'⟩
  rcases lt_get hr2.2 with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  have m01 := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl h01)
  have m02 := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl h02)
  have m12 := ne_cols_of_matchCount_zero _ _ _ _ _ _ _ _ _ _ _ _ (matchCount_zero_of_len6_sep _ _ rfl rfl h12)
  -- Each of the 6 ordered pairs contributes ≤ 1 shift match
  have s01 := shift1_match_le_1 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 h01
  have s02 := shift1_match_le_1 a0 a1 a2 a3 a4 a5 c0 c1 c2 c3 c4 c5 h02
  have s10 := shift1_match_le_1 b0 b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 h10
  have s12 := shift1_match_le_1 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 h12
  have s20 := shift1_match_le_1 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 h20
  have s21 := shift1_match_le_1 c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5 h21
  -- Total transitions across all 3 rows equal sum of the 6 ordered shift matches (≤ 6)
  have t0 := trans_eq_shift_step a0 b0 c0 a1 b1 c1 ha0 hb0' hc0 ha1 hb1' hc1 m01.1 m02.1 m12.1
  have t1 := trans_eq_shift_step a1 b1 c1 a2 b2 c2 ha1 hb1' hc1 ha2 hb2' hc2 m01.2.1 m02.2.1 m12.2.1
  have t2 := trans_eq_shift_step a2 b2 c2 a3 b3 c3 ha2 hb2' hc2 ha3 hb3' hc3 m01.2.2.1 m02.2.2.1 m12.2.2.1
  have t3 := trans_eq_shift_step a3 b3 c3 a4 b4 c4 ha3 hb3' hc3 ha4 hb4' hc4 m01.2.2.2.1 m02.2.2.2.1 m12.2.2.2.1
  have t4 := trans_eq_shift_step a4 b4 c4 a5 b5 c5 ha4 hb4' hc4 ha5 hb5' hc5 m01.2.2.2.2.1 m02.2.2.2.2.1 m12.2.2.2.2.1
  have hsum_trans : trans6 a0 a1 a2 a3 a4 a5 + trans6 b0 b1 b2 b3 b4 b5 + trans6 c0 c1 c2 c3 c4 c5 ≤ 6 := by
    have hshift_sum :
        matchCount [a1, a2, a3, a4, a5] [b0, b1, b2, b3, b4] +
        matchCount [a1, a2, a3, a4, a5] [c0, c1, c2, c3, c4] +
        matchCount [b1, b2, b3, b4, b5] [a0, a1, a2, a3, a4] +
        matchCount [b1, b2, b3, b4, b5] [c0, c1, c2, c3, c4] +
        matchCount [c1, c2, c3, c4, c5] [a0, a1, a2, a3, a4] +
        matchCount [c1, c2, c3, c4, c5] [b0, b1, b2, b3, b4] ≤ 6 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s01 s02) s10) s12) s20) s21
    have heq :
        trans6 a0 a1 a2 a3 a4 a5 + trans6 b0 b1 b2 b3 b4 b5 + trans6 c0 c1 c2 c3 c4 c5 =
        matchCount [a1, a2, a3, a4, a5] [b0, b1, b2, b3, b4] +
        matchCount [a1, a2, a3, a4, a5] [c0, c1, c2, c3, c4] +
        matchCount [b1, b2, b3, b4, b5] [a0, a1, a2, a3, a4] +
        matchCount [b1, b2, b3, b4, b5] [c0, c1, c2, c3, c4] +
        matchCount [c1, c2, c3, c4, c5] [a0, a1, a2, a3, a4] +
        matchCount [c1, c2, c3, c4, c5] [b0, b1, b2, b3, b4] := by
      unfold trans6 matchCount
      have hrearr :
          ∀ (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4
             x00 x01 x02 x03 x04 x05 x10 x11 x12 x13 x14 x15
             x20 x21 x22 x23 x24 x25 x30 x31 x32 x33 x34 x35
             x40 x41 x42 x43 x44 x45 : Nat),
            p0 + q0 + r0 = x00 + x01 + x02 + x03 + x04 + x05 →
            p1 + q1 + r1 = x10 + x11 + x12 + x13 + x14 + x15 →
            p2 + q2 + r2 = x20 + x21 + x22 + x23 + x24 + x25 →
            p3 + q3 + r3 = x30 + x31 + x32 + x33 + x34 + x35 →
            p4 + q4 + r4 = x40 + x41 + x42 + x43 + x44 + x45 →
            (p0 + p1 + p2 + p3 + p4) + (q0 + q1 + q2 + q3 + q4) + (r0 + r1 + r2 + r3 + r4) =
            (x00 + (x10 + (x20 + (x30 + (x40 + 0))))) +
            (x01 + (x11 + (x21 + (x31 + (x41 + 0))))) +
            (x02 + (x12 + (x22 + (x32 + (x42 + 0))))) +
            (x03 + (x13 + (x23 + (x33 + (x43 + 0))))) +
            (x04 + (x14 + (x24 + (x34 + (x44 + 0))))) +
            (x05 + (x15 + (x25 + (x35 + (x45 + 0))))) := by
        intro p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4
              x00 x01 x02 x03 x04 x05 x10 x11 x12 x13 x14 x15
              x20 x21 x22 x23 x24 x25 x30 x31 x32 x33 x34 x35
              x40 x41 x42 x43 x44 x45 e0 e1 e2 e3 e4
        have split2 : ∀ a0 a1 b0 b1 : Nat, (a0 + a1) + (b0 + b1) = (a0 + b0) + (a1 + b1) := by
          intro a0 a1 b0 b1
          rw [Nat.add_assoc a0 a1 (b0 + b1), Nat.add_left_comm a1 b0 b1, ← Nat.add_assoc a0 b0 (a1 + b1)]
        have split6 : ∀ a0 a1 b0 b1 c0 c1 d0 d1 f0 f1 g0 g1 : Nat,
            (a0 + a1) + (b0 + b1) + (c0 + c1) + (d0 + d1) + (f0 + f1) + (g0 + g1) =
            (a0 + b0 + c0 + d0 + f0 + g0) + (a1 + b1 + c1 + d1 + f1 + g1) := by
          intro a0 a1 b0 b1 c0 c1 d0 d1 f0 f1 g0 g1
          rw [split2 a0 a1 b0 b1, split2 (a0 + b0) (a1 + b1) c0 c1,
              split2 (a0 + b0 + c0) (a1 + b1 + c1) d0 d1,
              split2 (a0 + b0 + c0 + d0) (a1 + b1 + c1 + d1) f0 f1,
              split2 (a0 + b0 + c0 + d0 + f0) (a1 + b1 + c1 + d1 + f1) g0 g1]
        have rhs_split :
            (x00 + (x10 + (x20 + (x30 + (x40 + 0))))) +
            (x01 + (x11 + (x21 + (x31 + (x41 + 0))))) +
            (x02 + (x12 + (x22 + (x32 + (x42 + 0))))) +
            (x03 + (x13 + (x23 + (x33 + (x43 + 0))))) +
            (x04 + (x14 + (x24 + (x34 + (x44 + 0))))) +
            (x05 + (x15 + (x25 + (x35 + (x45 + 0))))) =
            (x00 + x01 + x02 + x03 + x04 + x05) +
            (x10 + x11 + x12 + x13 + x14 + x15) +
            (x20 + x21 + x22 + x23 + x24 + x25) +
            (x30 + x31 + x32 + x33 + x34 + x35) +
            (x40 + x41 + x42 + x43 + x44 + x45) := by
          rw [Nat.add_zero x40, Nat.add_zero x41, Nat.add_zero x42, Nat.add_zero x43, Nat.add_zero x44, Nat.add_zero x45]
          rw [split6, split6, split6, split6]
          rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
        have split3 : ∀ a0 a1 b0 b1 c0 c1 : Nat,
            (a0 + a1) + (b0 + b1) + (c0 + c1) = (a0 + b0 + c0) + (a1 + b1 + c1) := by
          intro a0 a1 b0 b1 c0 c1
          rw [split2 a0 a1 b0 b1, split2 (a0 + b0) (a1 + b1) c0 c1]
        have lhs_split : (p0 + p1 + p2 + p3 + p4) + (q0 + q1 + q2 + q3 + q4) + (r0 + r1 + r2 + r3 + r4) =
            (p0 + q0 + r0) + (p1 + q1 + r1) + (p2 + q2 + r2) + (p3 + q3 + r3) + (p4 + q4 + r4) := by
          rw [split3 (p0 + p1 + p2 + p3) p4 (q0 + q1 + q2 + q3) q4 (r0 + r1 + r2 + r3) r4,
              split3 (p0 + p1 + p2) p3 (q0 + q1 + q2) q3 (r0 + r1 + r2) r3,
              split3 (p0 + p1) p2 (q0 + q1) q2 (r0 + r1) r2,
              split3 p0 p1 q0 q1 r0 r1]
        rw [lhs_split, rhs_split, e0, e1, e2, e3, e4]
      exact hrearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t0 t1 t2 t3 t4
    rw [heq]
    exact hshift_sum
  have g0 := balanced_trans6_ge2_and_run2 a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hb0.1 hb0.2.1 hb0.2.2
  have g1 := balanced_trans6_ge2_and_run2 b0 b1 b2 b3 b4 b5 hb0' hb1' hb2' hb3' hb4' hb5' hb1.1 hb1.2.1 hb1.2.2
  have g2 := balanced_trans6_ge2_and_run2 c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5 hb2.1 hb2.2.1 hb2.2.2
  -- All three must have trans6 = 2
  have eq2_ge2 : ∀ x y z : Nat, 2 ≤ x → 2 ≤ y → 2 ≤ z → x + y + z ≤ 6 → x = 2 ∧ y = 2 ∧ z = 2 := by
    intro x y z hx hy hz hs
    have hsum6 : x + y + z = 6 := Nat.le_antisymm hs (Nat.add_le_add (Nat.add_le_add hx hy) hz)
    have hx2 : x ≤ 2 := by
      have h : x + 4 ≤ 6 := by rw [← hsum6, Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add hy hz) x
      exact nat_le_of_add_le_add_right (show x + 4 ≤ 2 + 4 from h)
    have hy2 : y ≤ 2 := by
      have h : y + 4 ≤ 6 := by
        have h' : y + (x + z) = 6 := by rw [← hsum6, Nat.add_comm x y, Nat.add_assoc y x z]
        rw [← h']; exact Nat.add_le_add_left (Nat.add_le_add hx hz) y
      exact nat_le_of_add_le_add_right (show y + 4 ≤ 2 + 4 from h)
    have hz2 : z ≤ 2 := by
      have h : z + 4 ≤ 6 := by
        have h' : z + (x + y) = 6 := by rw [← hsum6, Nat.add_comm]
        rw [← h']; exact Nat.add_le_add_left (Nat.add_le_add hx hy) z
      exact nat_le_of_add_le_add_right (show z + 4 ≤ 2 + 4 from h)
    exact ⟨Nat.le_antisymm hx2 hx, Nat.le_antisymm hy2 hy, Nat.le_antisymm hz2 hz⟩
  rcases eq2_ge2 _ _ _ g0.1 g1.1 g2.1 hsum_trans with ⟨et0, et1, _⟩
  rcases g0.2 et0 with ⟨ea01, ea23, ea45⟩
  rcases g1.2 et1 with ⟨eb01, eb23, eb45⟩
  subst ea01 ea23 ea45 eb01 eb23 eb45
  -- Now r0 = [a0, a0, a2, a2, a4, a4] and r1 = [b0, b0, b2, b2, b4, b4],
  -- balanced => (a0, a2, a4) and (b0, b2, b4) are permutations of (s0, s1, s2) differing at every slot!
  -- Every such pair is a cyclic rotation, hence EditLe 4 r0 r1!
  have run2_ne : ∀ (x y z : Sym), symVal x < 3 → symVal y < 3 → symVal z < 3 →
      countSym .s0 [x, x, y, y, z, z] = 2 ∧ countSym .s1 [x, x, y, y, z, z] = 2 ∧ countSym .s2 [x, x, y, y, z, z] = 2 →
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro x y z hx hy hz h
    let chk : Sym → Sym → Sym → Bool := fun u v w =>
      if Nat.beq (countSym .s0 [u, u, v, v, w, w]) 2 &&
         Nat.beq (countSym .s1 [u, u, v, v, w, w]) 2 &&
         Nat.beq (countSym .s2 [u, u, v, v, w, w]) 2 then
        !(symEq u v) && !(symEq u w) && !(symEq v w)
      else true
    have hall : allSym3 (fun u => allSym3 (fun v => allSym3 (fun w => chk u v w))) = true := rfl
    have hc := allSym3_sound (allSym3_sound (allSym3_sound hall x hx) y hy) z hz
    dsimp only [chk] at hc
    rw [h.1, h.2.1, h.2.2] at hc
    cases e1 : symEq x y <;> cases e2 : symEq x z <;> cases e3 : symEq y z <;>
      (try (rw [e1, e2, e3] at hc; exact Bool.noConfusion hc))
    exact ⟨fun e => by rw [e, symEq_refl] at e1; exact Bool.noConfusion e1,
           fun e => by rw [e, symEq_refl] at e2; exact Bool.noConfusion e2,
           fun e => by rw [e, symEq_refl] at e3; exact Bool.noConfusion e3⟩
  have ha_ne := run2_ne a0 a2 a4 ha0 ha2 ha4 hb0
  have hb_ne := run2_ne b0 b2 b4 hb0' hb2' hb4' hb1
  have symEq_false_of_ne : ∀ {x y : Sym}, x ≠ y → symEq x y = false := by
    intro x y hne
    cases heq : symEq x y with
    | false => rfl
    | true => exact False.elim (hne (symEq_eq heq))
  let checkDer : Sym → Sym → Sym → Sym → Sym → Sym → Bool :=
    fun x0 x2 x4 y0 y2 y4 =>
      if !(symEq x0 x2) && !(symEq x0 x4) && !(symEq x2 x4) &&
         !(symEq y0 y2) && !(symEq y0 y4) && !(symEq y2 y4) &&
         !(symEq x0 y0) && !(symEq x2 y2) && !(symEq x4 y4) then
        (symEq y0 x2 && symEq y2 x4 && symEq y4 x0) ||
        (symEq y0 x4 && symEq y2 x0 && symEq y4 x2)
      else true
  have hder_all :
      allSym3 (fun x0 => allSym3 (fun x2 => allSym3 (fun x4 =>
        allSym3 (fun y0 => allSym3 (fun y2 => allSym3 (fun y4 =>
          checkDer x0 x2 x4 y0 y2 y4)))))) = true := rfl
  have hder := allSym3_sound (allSym3_sound (allSym3_sound (allSym3_sound
    (allSym3_sound (allSym3_sound hder_all a0 ha0) a2 ha2) a4 ha4) b0 hb0') b2 hb2') b4 hb4'
  dsimp only [checkDer] at hder
  rw [symEq_false_of_ne ha_ne.1, symEq_false_of_ne ha_ne.2.1, symEq_false_of_ne ha_ne.2.2,
      symEq_false_of_ne hb_ne.1, symEq_false_of_ne hb_ne.2.1, symEq_false_of_ne hb_ne.2.2,
      symEq_false_of_ne m01.1, symEq_false_of_ne m01.2.2.1, symEq_false_of_ne m01.2.2.2.2.1] at hder
  have hder' : ((symEq b0 a2 && symEq b2 a4 && symEq b4 a0) ||
                (symEq b0 a4 && symEq b2 a0 && symEq b4 a2)) = true := hder
  have hcontra : EditLe 4 [a0, a0, a2, a2, a4, a4] [b0, b0, b2, b2, b4, b4] := by
    cases hleft : (symEq b0 a2 && symEq b2 a4 && symEq b4 a0) with
    | true =>
      cases e1 : symEq b0 a2 <;> cases e2 : symEq b2 a4 <;> cases e3 : symEq b4 a0 <;>
        (try (rw [e1, e2, e3] at hleft; exact Bool.noConfusion hleft))
      rw [symEq_eq e1, symEq_eq e2, symEq_eq e3]
      exact editLe4_cyclic_left a0 a2 a4
    | false =>
      rw [hleft] at hder'
      cases e1 : symEq b0 a4 <;> cases e2 : symEq b2 a0 <;> cases e3 : symEq b4 a2 <;>
        (try (rw [e1, e2, e3] at hder'; exact Bool.noConfusion hder'))
      rw [symEq_eq e1, symEq_eq e2, symEq_eq e3]
      exact editLe4_cyclic_right a0 a2 a4
  exact h01 (editLe_mono (Nat.le_succ 4) hcontra)

end Kit3Cert

open AletheiaSpec Pilot6Proofs Kit3Cert

/-! ### Part 4: Headline Zero-Axiom Kit 3 Theorems -/

/-- Tighter Domino Cut #1: `V_3(10, 7) ≤ 21` from `V_3(9, 7) ≤ 7` and `E_3(10, 7) ≤ 14` (`7 + 14 = 21`). -/
theorem kit3_cascade_v3_10_7_le_21 :
    UpperVarEditBound 3 9 7 7 →
    UpperFixedEditBound 3 10 7 14 →
    UpperVarEditBound 3 10 7 21 :=
  pilot9_len_split_bound 3 9 7 7 14

/-- Tighter Domino Cut #2: `V_3(10, 6) ≤ 67` from `V_3(7, 6) ≤ 4` and `V_3(8, 6) ≤ 8` (`4 + 9 * 7 = 67`). -/
theorem kit3_cascade_v3_10_6_le_67 :
    UpperVarEditBound 3 7 6 4 →
    UpperVarEditBound 3 8 6 8 →
    UpperVarEditBound 3 10 6 67 := by
  intro h7 h8 C m hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  let Cshort := C.filter (fun w => Nat.ble w.length 7)
  let Clong := C.filter (fun w => !(Nat.ble w.length 7))
  have hshort_valid : ValidVarEditCode 3 7 6 Cshort.length Cshort := by
    refine ⟨rfl, ?_, k3_filter_sep (fun w => Nat.ble w.length 7) (fun u v => ¬ EditLe 5 u v) C hsep⟩
    intro w hw
    have hm := k3_mem_filter hw
    exact ⟨ble_true_le hm.2, (hbounds w hm.1).2⟩
  have hshort_le : Cshort.length ≤ 4 := h7 Cshort Cshort.length hshort_valid
  have hlong_le : Clong.length ≤ 3 * (3 * 7) := by
    apply k3_two_prefix_long_bound 3 8 6 7 (Nat.succ_le_succ (Nat.zero_le _)) h8 Clong
    · intro w hw
      have hm := k3_mem_filter hw
      have hb := hbounds w hm.1
      exact ⟨k3_gt_of_not_ble hm.2, hb.1, hb.2⟩
    · exact k3_filter_sep (fun w => !(Nat.ble w.length 7)) (fun u v => ¬ EditLe 5 u v) C hsep
  have hpart := k3_filter_part (fun w : List Sym => Nat.ble w.length 7) C
  rw [hlen] at hpart
  rw [← hpart]
  exact Nat.add_le_add hshort_le hlong_le

/-- Tighter Domino Cut #3: `V_3(9, 6) ≤ 24` from `V_3(8, 6) ≤ 8` and `E_3(9, 6) ≤ 18`.
    Full constructive 4-step proof in zero-axiom Lean 4.36.0! -/
theorem kit3_cascade_v3_9_6_le_24 :
    UpperVarEditBound 3 8 6 8 →
    UpperFixedEditBound 3 9 6 18 →
    UpperVarEditBound 3 9 6 24 := by
  intro h8 hfix C m hC
  cases nat_le_or_gt m 24 with
  | inl hle => exact hle
  | inr h25 =>
    rcases hC with ⟨hlen, hbounds, hsep⟩
    -- Partition C into lengths <=5, length 6, and lengths 7..9
    let Cshort := C.filter (fun w => Nat.ble w.length 5)
    let Cge6 := C.filter (fun w => !(Nat.ble w.length 5))
    let C6 := Cge6.filter (fun w => Nat.beq w.length 6)
    let C789 := Cge6.filter (fun w => !(Nat.beq w.length 6))
    let C7 := C789.filter (fun w => Nat.beq w.length 7)
    let C89 := C789.filter (fun w => !(Nat.beq w.length 7))
    let C8 := C89.filter (fun w => Nat.beq w.length 8)
    let C9 := C89.filter (fun w => !(Nat.beq w.length 8))
    have hsep_short := k3_filter_sep (fun w => Nat.ble w.length 5) (fun u v => ¬ EditLe 5 u v) C hsep
    have hsep_ge6 := k3_filter_sep (fun w => !(Nat.ble w.length 5)) (fun u v => ¬ EditLe 5 u v) C hsep
    have hsep_6 := k3_filter_sep (fun w => Nat.beq w.length 6) (fun u v => ¬ EditLe 5 u v) Cge6 hsep_ge6
    have hsep_789 := k3_filter_sep (fun w => !(Nat.beq w.length 6)) (fun u v => ¬ EditLe 5 u v) Cge6 hsep_ge6
    have hsep_7 := k3_filter_sep (fun w => Nat.beq w.length 7) (fun u v => ¬ EditLe 5 u v) C789 hsep_789
    have hsep_89 := k3_filter_sep (fun w => !(Nat.beq w.length 7)) (fun u v => ¬ EditLe 5 u v) C789 hsep_789
    have hsep_8 := k3_filter_sep (fun w => Nat.beq w.length 8) (fun u v => ¬ EditLe 5 u v) C89 hsep_89
    have hsep_9 := k3_filter_sep (fun w => !(Nat.beq w.length 8)) (fun u v => ¬ EditLe 5 u v) C89 hsep_89
    -- 1. Cshort.length <= 1
    have hshort_le_1 : Cshort.length ≤ 1 := by
      cases nat_le_or_gt Cshort.length 1 with
      | inl h => exact h
      | inr h2 =>
        have h0 : 0 < Cshort.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) h2
        have hs0 := k3_mem_filter (List.getElem_mem h0)
        have hs1 := k3_mem_filter (List.getElem_mem h2)
        have hed := editLe_mono (maxNat_le (ble_true_le hs0.2) (ble_true_le hs1.2))
          (editLe_max_len Cshort[0] Cshort[1])
        exact False.elim (hsep_short 0 1 h0 h2 (fun h => Nat.noConfusion h) hed)
    -- 2. Every word in C789 has length 7..9, so C789.length <= 3*7 = 21
    have h789_bounds : ∀ w ∈ C789, 7 ≤ w.length ∧ w.length ≤ 9 ∧ ∀ s ∈ w, symVal s < 3 := by
      intro w hw
      have hm1 := k3_mem_filter hw
      have hm2 := k3_mem_filter hm1.1
      have hb := hbounds w hm2.1
      have hge6 : 6 ≤ w.length := k3_gt_of_not_ble hm2.2
      have hne6 : w.length ≠ 6 := by
        intro heq
        have hbt : Nat.beq w.length 6 = true := by rw [heq]; rfl
        have hbf := hm1.2
        rw [hbt] at hbf; exact Bool.noConfusion hbf
      cases Nat.lt_or_eq_of_le hge6 with
      | inl hgt => exact ⟨hgt, hb.1, hb.2⟩
      | inr heq => exact False.elim (hne6 heq.symm)
    have h789_le_21 : C789.length ≤ 21 :=
      k3_one_prefix_long_bound 3 8 6 7 (Nat.succ_le_succ (Nat.zero_le _)) h8 C789 h789_bounds hsep_789
    -- 3. Partition count gives C6.length >= 3
    have hp1 := k3_filter_part (fun w : List Sym => Nat.ble w.length 5) C
    have hp2 := k3_filter_part (fun w : List Sym => Nat.beq w.length 6) Cge6
    rw [hlen] at hp1
    have hsum1 : Cshort.length + (C6.length + C789.length) = m := by rw [hp2]; exact hp1
    have h6_ge_3 : 3 ≤ C6.length := by
      have hle : Cshort.length + (C6.length + C789.length) ≤ 1 + (C6.length + 21) :=
        Nat.add_le_add hshort_le_1 (Nat.add_le_add_left h789_le_21 C6.length)
      rw [hsum1] at hle
      have h25' : 3 + 22 ≤ C6.length + 22 := by
        have htr := Nat.le_trans h25 hle
        have hre : 1 + (C6.length + 21) = C6.length + 22 := by
          rw [Nat.add_left_comm, Nat.add_comm 1 21]
        rw [hre] at htr; exact htr
      exact nat_le_of_add_le_add_right h25'
    -- Extract the 3 length-6 rows r0, r1, r2
    have h0_6 : 0 < C6.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) h6_ge_3
    have h1_6 : 1 < C6.length := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) h6_ge_3
    have h2_6 : 2 < C6.length := h6_ge_3
    let r0 := C6[0]
    let r1 := C6[1]
    let r2 := C6[2]
    have h6_mem : ∀ w ∈ C6, w.length = 6 ∧ ∀ s ∈ w, symVal s < 3 := by
      intro w hw
      have hm1 := k3_mem_filter hw
      have hm2 := k3_mem_filter hm1.1
      exact ⟨beq_true_eq hm1.2, (hbounds w hm2.1).2⟩
    have hr0 := h6_mem r0 (List.getElem_mem h0_6)
    have hr1 := h6_mem r1 (List.getElem_mem h1_6)
    have hr2 := h6_mem r2 (List.getElem_mem h2_6)
    have h01 : ¬ EditLe 5 r0 r1 := hsep_6 0 1 h0_6 h1_6 (fun h => Nat.noConfusion h)
    have h10 : ¬ EditLe 5 r1 r0 := hsep_6 1 0 h1_6 h0_6 (fun h => Nat.noConfusion h)
    have h02 : ¬ EditLe 5 r0 r2 := hsep_6 0 2 h0_6 h2_6 (fun h => Nat.noConfusion h)
    have h20 : ¬ EditLe 5 r2 r0 := hsep_6 2 0 h2_6 h0_6 (fun h => Nat.noConfusion h)
    have h12 : ¬ EditLe 5 r1 r2 := hsep_6 1 2 h1_6 h2_6 (fun h => Nat.noConfusion (Nat.succ.inj h))
    have h21 : ¬ EditLe 5 r2 r1 := hsep_6 2 1 h2_6 h1_6 (fun h => Nat.noConfusion (Nat.succ.inj h))
    -- 4. C6.length <= 3 (a 4th length-6 word would match one of r0, r1, r2 in column 0)
    have h6_le_3 : C6.length ≤ 3 := by
      cases nat_le_or_gt C6.length 3 with
      | inl h => exact h
      | inr h4 =>
        let r3 := C6[3]
        have hr3 := h6_mem r3 (List.getElem_mem h4)
        have h03 : ¬ EditLe 5 r0 r3 := hsep_6 0 3 h0_6 h4 (fun h => Nat.noConfusion h)
        have h13 : ¬ EditLe 5 r1 r3 := hsep_6 1 3 h1_6 h4 (fun h => Nat.noConfusion (Nat.succ.inj h))
        have h23 : ¬ EditLe 5 r2 r3 := hsep_6 2 3 h2_6 h4 (fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
        have m0 := matchCount_zero_of_len6_sep r0 r3 hr0.1 hr3.1 h03
        have m1 := matchCount_zero_of_len6_sep r1 r3 hr1.1 hr3.1 h13
        have m2 := matchCount_zero_of_len6_sep r2 r3 hr2.1 hr3.1 h23
        have hsum6 := latin_matchCount_sum6 r0 r1 r2 r3 hr0 hr1 hr2 hr3 h01 h02 h12
        rw [m0, m1, m2] at hsum6
        exact False.elim (Nat.noConfusion hsum6)
    -- Helper: any word in C789 is separated by ¬ EditLe 5 from r0, r1, r2 (since C6 and C789 are disjoint filters of Cge6)
    have sep_from_r : ∀ w ∈ C789, ¬ EditLe 5 r0 w ∧ ¬ EditLe 5 r1 w ∧ ¬ EditLe 5 r2 w := by
      intro w hw
      have hlen_w : w.length ≠ 6 := by
        have h7 := (h789_bounds w hw).1
        intro heq; rw [heq] at h7; exact no_succ_le_self h7
      have hw_ge6 : w ∈ Cge6 := (k3_mem_filter hw).1
      rcases k3_mem_idx Cge6 w hw_ge6 with ⟨kw, hkw, ekw⟩
      have one_r : ∀ (r : List Sym), r ∈ C6 → ¬ EditLe 5 r w := by
        intro r hr
        have hr_ge6 : r ∈ Cge6 := (k3_mem_filter hr).1
        have hr_len6 : r.length = 6 := (h6_mem r hr).1
        rcases k3_mem_idx Cge6 r hr_ge6 with ⟨kr, hkr, ekr⟩
        have hne : kr ≠ kw := by
          intro heq
          subst heq
          have hrw : r = w := by rw [← ekr, ekw]
          rw [hrw] at hr_len6
          exact hlen_w hr_len6
        have hs := hsep_ge6 kr kw hkr hkw hne
        rw [ekr, ekw] at hs
        exact hs
      exact ⟨one_r r0 (List.getElem_mem h0_6), one_r r1 (List.getElem_mem h1_6), one_r r2 (List.getElem_mem h2_6)⟩
    -- 5. C7.length = 0 (Step 1: no length-7 word can be at distance >= 6 from r0, r1, r2)
    have h7_zero : C7.length = 0 := by
      cases h7c : C7.length with
      | zero => rfl
      | succ k7 =>
        have h0_7 : 0 < C7.length := by rw [h7c]; exact Nat.succ_le_succ (Nat.zero_le k7)
        let w := C7[0]
        have hm7 := k3_mem_filter (List.getElem_mem h0_7)
        have hwl : w.length = 7 := beq_true_eq hm7.2
        have hwb := h789_bounds w hm7.1
        have hwsep := sep_from_r w hm7.1
        rcases list_len7_decomp w hwl with ⟨x0, x1, x2, x3, x4, x5, x6, ew⟩
        let u := [x0, x1, x2, x3, x4, x5]
        have hu_lt : ∀ s ∈ u, symVal s < 3 := by
          intro s hs
          have hsw : s ∈ w := by rw [ew]; exact List.mem_append_left [x6] hs
          exact hwb.2.2 s hsw
        have hmc_le1 : ∀ (r : List Sym), r.length = 6 → ¬ EditLe 5 r w → matchCount r u ≤ 1 := by
          intro r hr hns
          cases nat_le_or_gt (matchCount r u) 1 with
          | inl h => exact h
          | inr h2 =>
            have hsum := hamming_add_matchCount r u (by rw [hr]; rfl)
            rw [hr] at hsum
            have hham : hamming r u ≤ 4 := by
              have h1 : hamming r u + 2 ≤ 6 := by rw [← hsum]; exact Nat.add_le_add_left h2 _
              exact nat_le_of_add_le_add_right h1
            have hed : EditLe 5 r w := by
              rw [ew]
              exact editLe_mono (Nat.add_le_add_right hham 1)
                (k3_editLe_trans (k3_editLe_hamming r u (by rw [hr]; rfl))
                  (EditLe.step (k3_editStep_ins_end u x6) (EditLe.refl 0 _)))
            exact False.elim (hns hed)
        have m0 := hmc_le1 r0 hr0.1 hwsep.1
        have m1 := hmc_le1 r1 hr1.1 hwsep.2.1
        have m2 := hmc_le1 r2 hr2.1 hwsep.2.2
        have hsum6 := latin_matchCount_sum6 r0 r1 r2 u hr0 hr1 hr2 ⟨rfl, hu_lt⟩ h01 h02 h12
        have hle3 : matchCount r0 u + matchCount r1 u + matchCount r2 u ≤ 3 :=
          Nat.add_le_add (Nat.add_le_add m0 m1) m2
        rw [hsum6] at hle3
        exact False.elim (not_le_of_ble_false (by rfl) hle3)
    -- 6. C9.length <= 18 by hfix
    have h9_valid : ValidFixedEditCode 3 9 6 C9.length C9 := by
      refine ⟨rfl, ?_, hsep_9⟩
      intro w hw
      have hm9 := k3_mem_filter hw
      have hm89 := k3_mem_filter hm9.1
      have hwb := h789_bounds w hm89.1
      have hne7 : w.length ≠ 7 := by
        intro heq; have hb : Nat.beq w.length 7 = true := by rw [heq]; rfl
        have hbf := hm89.2; rw [hb] at hbf; exact Bool.noConfusion hbf
      have hne8 : w.length ≠ 8 := by
        intro heq; have hb : Nat.beq w.length 8 = true := by rw [heq]; rfl
        have hbf := hm9.2; rw [hb] at hbf; exact Bool.noConfusion hbf
      cases Nat.lt_or_eq_of_le hwb.1 with
      | inr e7 => exact False.elim (hne7 e7.symm)
      | inl hge8 =>
        cases Nat.lt_or_eq_of_le hge8 with
        | inr e8 => exact False.elim (hne8 e8.symm)
        | inl hge9 => exact ⟨Nat.le_antisymm hwb.2.1 hge9, hwb.2.2⟩
    have h9_le_18 : C9.length ≤ 18 := hfix C9 C9.length h9_valid
    -- 7. Partition count gives C8.length >= 3
    have hp3 := k3_filter_part (fun w : List Sym => Nat.beq w.length 7) C789
    have hp4 := k3_filter_part (fun w : List Sym => Nat.beq w.length 8) C89
    have h789_eq : C789.length = C8.length + C9.length := by
      rw [← hp3, h7_zero, Nat.zero_add, hp4]
    have h8_ge_3 : 3 ≤ C8.length := by
      have hle : Cshort.length + (C6.length + (C8.length + C9.length)) ≤ 1 + (3 + (C8.length + 18)) :=
        Nat.add_le_add hshort_le_1 (Nat.add_le_add h6_le_3 (Nat.add_le_add_left h9_le_18 C8.length))
      rw [← h789_eq, hsum1] at hle
      have h25' : 3 + 22 ≤ C8.length + 22 := by
        have htr := Nat.le_trans h25 hle
        have hre : 1 + (3 + (C8.length + 18)) = C8.length + 22 := by
          rw [← Nat.add_assoc 1 3, Nat.add_left_comm (1 + 3) C8.length 18]
        rw [hre] at htr; exact htr
      exact nat_le_of_add_le_add_right h25'
    -- 8. Every word in C8 is constant, so all 3 constants 0^8, 1^8, 2^8 occur in C8!
    have h0_8 : 0 < C8.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) h8_ge_3
    have h1_8 : 1 < C8.length := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) h8_ge_3
    have h2_8 : 2 < C8.length := h8_ge_3
    have h8_const : ∀ (idx : Nat) (hidx : idx < C8.length),
        ∃ c : Sym, symVal c < 3 ∧ C8[idx] = List.replicate 8 c := by
      intro idx hidx
      have hm8 := k3_mem_filter (List.getElem_mem hidx)
      have hm89 := k3_mem_filter hm8.1
      have hwb := h789_bounds C8[idx] hm89.1
      have hsep_w := sep_from_r C8[idx] hm89.1
      exact len8_word_is_const r0 r1 r2 C8[idx] hr0 hr1 hr2 ⟨beq_true_eq hm8.2, hwb.2.2⟩ h01 h02 h12 hsep_w.1 hsep_w.2.1 hsep_w.2.2
    rcases h8_const 0 h0_8 with ⟨k0, hk0lt, ek0⟩
    rcases h8_const 1 h1_8 with ⟨k1, hk1lt, ek1⟩
    rcases h8_const 2 h2_8 with ⟨k2, hk2lt, ek2⟩
    have hk01 : k0 ≠ k1 := by
      intro heq
      have hsame : C8[0] = C8[1] := by rw [ek0, ek1, heq]
      have hns := hsep_8 0 1 h0_8 h1_8 (fun h => Nat.noConfusion h)
      rw [hsame] at hns; exact hns (EditLe.refl 5 _)
    have hk02 : k0 ≠ k2 := by
      intro heq
      have hsame : C8[0] = C8[2] := by rw [ek0, ek2, heq]
      have hns := hsep_8 0 2 h0_8 h2_8 (fun h => Nat.noConfusion h)
      rw [hsame] at hns; exact hns (EditLe.refl 5 _)
    have hk12 : k1 ≠ k2 := by
      intro heq
      have hsame : C8[1] = C8[2] := by rw [ek1, ek2, heq]
      have hns := hsep_8 1 2 h1_8 h2_8 (fun h => Nat.noConfusion (Nat.succ.inj h))
      rw [hsame] at hns; exact hns (EditLe.refl 5 _)
    have all_const_in_C789 : ∀ s : Sym, symVal s < 3 → List.replicate 8 s ∈ C789 := by
      intro s hs
      have hmem8 : ∀ (idx : Nat) (hidx : idx < C8.length), C8[idx] ∈ C789 :=
        fun idx hidx => (k3_mem_filter (k3_mem_filter (List.getElem_mem hidx)).1).1
      have h0m : List.replicate 8 k0 ∈ C789 := by rw [← ek0]; exact hmem8 0 h0_8
      have h1m : List.replicate 8 k1 ∈ C789 := by rw [← ek1]; exact hmem8 1 h1_8
      have h2m : List.replicate 8 k2 ∈ C789 := by rw [← ek2]; exact hmem8 2 h2_8
      cases k0 <;> cases k1 <;> cases k2 <;> cases s <;>
        first
        | exact h0m | exact h1m | exact h2m
        | exact False.elim (hk01 rfl) | exact False.elim (hk02 rfl) | exact False.elim (hk12 rfl)
        | exact False.elim (no_succ_le_self hk0lt) | exact False.elim (no_succ_le_self hk1lt)
        | exact False.elim (no_succ_le_self hk2lt) | exact False.elim (no_succ_le_self hs)
    -- 9. Therefore r0, r1, r2 are ALL balanced (count of s0, s1, s2 each equals 2)
    have count_sum6 : ∀ w : List Sym, w.length = 6 → (∀ s ∈ w, symVal s < 3) →
        countSym .s0 w + countSym .s1 w + countSym .s2 w = 6 := by
      intro w hwl hwlt
      rcases list_len6_decomp w hwl with ⟨x0, x1, x2, x3, x4, x5, ew⟩
      subst ew
      have c1 : ∀ x : Sym, symVal x < 3 → symInd x .s0 + symInd x .s1 + symInd x .s2 = 1 := by
        intro x hx; cases x with | s0 => rfl | s1 => rfl | s2 => rfl | s3 => exact False.elim (no_succ_le_self hx)
      have e0 := c1 x0 (hwlt x0 (List.Mem.head _))
      have e1 := c1 x1 (hwlt x1 (List.Mem.tail _ (List.Mem.head _)))
      have e2 := c1 x2 (hwlt x2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      have e3 := c1 x3 (hwlt x3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      have e4 := c1 x4 (hwlt x4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      have e5 := c1 x5 (hwlt x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
      unfold countSym
      have rearr : ∀ (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : Nat),
          a0 + b0 + c0 = 1 → a1 + b1 + c1 = 1 → a2 + b2 + c2 = 1 →
          a3 + b3 + c3 = 1 → a4 + b4 + c4 = 1 → a5 + b5 + c5 = 1 →
          (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + 0)))))) +
          (b0 + (b1 + (b2 + (b3 + (b4 + (b5 + 0)))))) +
          (c0 + (c1 + (c2 + (c3 + (c4 + (c5 + 0)))))) = 6 := by
        intro a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 f0 f1 f2 f3 f4 f5
        have step : ∀ p q r s t u : Nat, (p + q) + (r + s) + (t + u) = (p + r + t) + (q + s + u) := by
          intro p q r s t u
          have h2 : (p + q) + (r + s) = (p + r) + (q + s) := by
            rw [Nat.add_assoc p q (r + s), Nat.add_left_comm q r s, ← Nat.add_assoc p r (q + s)]
          rw [h2, Nat.add_assoc (p + r) (q + s) (t + u), Nat.add_left_comm (q + s) t u, ← Nat.add_assoc (p + r) t ((q + s) + u), Nat.add_assoc q s u]
        rw [step, f0, step, f1, step, f2, step, f3, step, f4, step, f5]
      exact rearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4 e5
    have is_bal : ∀ (r : List Sym), r.length = 6 → (∀ s ∈ r, symVal s < 3) →
        (∀ s : Sym, symVal s < 3 → ¬ EditLe 5 r (List.replicate 8 s)) →
        countSym .s0 r = 2 ∧ countSym .s1 r = 2 ∧ countSym .s2 r = 2 := by
      intro r hr hrl hns
      have cle2 : ∀ s : Sym, symVal s < 3 → countSym s r ≤ 2 := by
        intro s hs
        have hmc : matchCount r (List.replicate 6 s) ≤ 2 :=
          matchCount_le_2_of_ins2 r [s, s, s, s, s, s] [] [] s s hr rfl (hns s hs)
        rw [matchCount_replicate6 r s hr] at hmc
        exact hmc
      exact eq2_of_sum6_le2 (count_sum6 r hr hrl)
        (cle2 .s0 (Nat.succ_le_succ (Nat.zero_le _)))
        (cle2 .s1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
        (cle2 .s2 (Nat.le_refl 3))
    have bal0 := is_bal r0 hr0.1 hr0.2 (fun s hs => (sep_from_r _ (all_const_in_C789 s hs)).1)
    have bal1 := is_bal r1 hr1.1 hr1.2 (fun s hs => (sep_from_r _ (all_const_in_C789 s hs)).2.1)
    have bal2 := is_bal r2 hr2.1 hr2.2 (fun s hs => (sep_from_r _ (all_const_in_C789 s hs)).2.2)
    -- 10. Contradiction by Step 4!
    exact False.elim (no_three_balanced_len6 r0 r1 r2 hr0 hr1 hr2 bal0 bal1 bal2 h01 h10 h02 h20 h12 h21)
