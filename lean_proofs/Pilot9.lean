import Spec
import Proofs

/-!
`PILOT9-BOUNDARY-SWEEP`: Zero-Axiom Lean 4.36.0 Certifications.
Certifies:
  1. Verified lower witnesses:
     - `V_3(8, 6) >= 8` (`witV3_8_6_8`, matching `data/wit_v3_8_6_size8.txt`, `check.py OK`)
     - `V_2(12, 6) >= 12` (`witV2_12_6_12`, matching `data/wit_v2_12_6_size12.txt`, `check.py OK`)
  2. Exact short-word reduction theorem `pilot9_long_subcode_of_var`:
     For every `q, n, d, m` with `d >= 1`, any valid variable-length code `C` of size `m + 1`
     contains a mutually separated subcode `W` of size `m` whose words all satisfy `d <= |w| <= n`.
     (Certifies the reduction of `V_3(8,6)` size `9 -> 8` long words of lengths `6..8`,
      and `V_2(12,6)` size `13 -> 12` long words of lengths `6..12`.)
  3. Exact conditional shortening cascades from `V_3(8, 6) <= 8`:
     - `pilot9_cascade_v3_9_6_le_25_of_v3_8_6_le_8`: `V_3(8, 6) <= 8 -> V_3(9, 6) <= 25`
     - `pilot9_cascade_v3_10_6_le_76_of_v3_8_6_le_8`: `V_3(8, 6) <= 8 -> V_3(10, 6) <= 76`
  4. General Baker-Flack-Houghten length-split theorem `pilot9_len_split_bound`:
     `UpperVarEditBound q n d v -> UpperFixedEditBound q (n + 1) d e -> UpperVarEditBound q (n + 1) d (v + e)`
     plus concrete instantiations `V_3(8,6) <= 11` and `V_2(11,5) <= 22`.

Standalone Lean 4.36.0 `Init` core ONLY (zero Mathlib, zero sorry, zero axioms `[]`).
Note: The finite exhaustive C++ clique non-existence searches (`V_3(8,6)` size 9 and `V_2(12,6)` size 13)
are separate audited finite computations and are NOT claimed to be proved inside Lean.
-/

namespace Pilot9Cert

open AletheiaSpec Pilot6Proofs

/-- Verified 8-word witness for `V_3(8, 6) >= 8` (`data/wit_v3_8_6_size8.txt`, `check.py OK`). -/
def witV3_8_6_8 : List (List Sym) := [
  [],
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s2, .s2, .s1, .s2, .s0, .s2, .s0, .s1],
  [.s1, .s1, .s0, .s2, .s1, .s2, .s1, .s0],
  [.s2, .s2, .s0, .s0, .s1, .s1, .s2, .s2],
  [.s1, .s1, .s1, .s1, .s0, .s0, .s2, .s2],
  [.s0, .s0, .s2, .s2, .s2, .s2, .s2, .s2],
  [.s0, .s0, .s1, .s1, .s1, .s1, .s1, .s1]
]

/-- Verified 12-word witness for `V_2(12, 6) >= 12` (`data/wit_v2_12_6_size12.txt`, `check.py OK`). -/
def witV2_12_6_12 : List (List Sym) := [
  [],
  [.s0, .s0, .s0, .s0, .s0, .s0],
  [.s1, .s0, .s1, .s0, .s1, .s0, .s1, .s0, .s1, .s0, .s1, .s0],
  [.s0, .s0, .s1, .s1, .s0, .s0, .s0, .s0, .s1, .s0, .s0, .s1],
  [.s1, .s1, .s0, .s0, .s1, .s1, .s1, .s1, .s0, .s0, .s1, .s1],
  [.s1, .s1, .s1, .s1, .s1, .s0, .s0, .s1, .s1, .s1, .s1, .s1],
  [.s0, .s0, .s1, .s1, .s1, .s1, .s1, .s1, .s1, .s1, .s0, .s0],
  [.s1, .s1, .s0, .s0, .s0, .s0, .s0, .s0, .s1, .s1, .s0, .s0],
  [.s0, .s0, .s0, .s0, .s0, .s1, .s0, .s1, .s1, .s1, .s1, .s1],
  [.s1, .s1, .s1, .s1, .s1, .s1, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s0, .s0, .s1, .s1, .s0, .s0, .s0, .s0, .s0],
  [.s1, .s1, .s1, .s1, .s1, .s1]
]

private theorem p9_mem_filter {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.filter p → x ∈ xs ∧ p x = true
  | [], _, hm => nomatch hm
  | a :: xs, x, hm => by
    unfold List.filter at hm
    cases hp : p a with
    | false =>
      rw [hp] at hm
      have ⟨h1, h2⟩ := p9_mem_filter hm
      exact ⟨List.Mem.tail a h1, h2⟩
    | true =>
      rw [hp] at hm
      cases hm with
      | head => exact ⟨List.Mem.head xs, hp⟩
      | tail _ hm' =>
        have ⟨h1, h2⟩ := p9_mem_filter hm'
        exact ⟨List.Mem.tail a h1, h2⟩

private theorem p9_filter_part_pred {α : Type} (p : α → Bool) : ∀ (xs : List α),
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length
  | [] => rfl
  | a :: xs => by
    have ih := p9_filter_part_pred p xs
    unfold List.filter
    cases hp : p a with
    | true =>
      change ((xs.filter p).length + 1) + (xs.filter (fun x => !(p x))).length = xs.length + 1
      rw [Nat.add_right_comm, ih]
    | false =>
      change (xs.filter p).length + ((xs.filter (fun x => !(p x))).length + 1) = xs.length + 1
      rw [← Nat.add_assoc, ih]

private theorem p9_filter_part_len (d : Nat) : ∀ (C : List (List Sym)),
    (C.filter (fun w => Nat.ble (w.length + 1) d)).length +
    (C.filter (fun w => Nat.ble d w.length)).length = C.length
  | [] => rfl
  | w :: ws => by
    have ih := p9_filter_part_len d ws
    unfold List.filter
    cases h1 : Nat.ble (w.length + 1) d with
    | true =>
      have h2 : Nat.ble d w.length = false := by
        cases hc : Nat.ble d w.length with
        | false => rfl
        | true =>
          have hlt := ble_true_le h1
          have hge := ble_true_le hc
          exact False.elim (no_succ_le_self (Nat.le_trans hlt hge))
      rw [h2]
      change ((ws.filter (fun w => Nat.ble (w.length + 1) d)).length + 1) +
             (ws.filter (fun w => Nat.ble d w.length)).length = ws.length + 1
      rw [Nat.add_right_comm, ih]
    | false =>
      have h2 : Nat.ble d w.length = true := by
        cases hc : Nat.ble d w.length with
        | true => rfl
        | false =>
          cases nat_le_or_gt d w.length with
          | inl hge => exact False.elim (not_le_of_ble_false hc hge)
          | inr hlt => exact False.elim (not_le_of_ble_false h1 hlt)
      rw [h2]
      change (ws.filter (fun w => Nat.ble (w.length + 1) d)).length +
             ((ws.filter (fun w => Nat.ble d w.length)).length + 1) = ws.length + 1
      rw [← Nat.add_assoc, ih]

private theorem p9_filter_sep {α : Type} (p : α → Bool) (R : α → α → Prop) :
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
      exact p9_filter_sep p R xs htail i j hi hj hij
    | true =>
      simp only [List.filter, hp] at hi hj ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ j' =>
          have hj' : j' < (xs.filter p).length := Nat.le_of_succ_le_succ hj
          have hmem : (xs.filter p)[j'] ∈ xs := (p9_mem_filter (List.getElem_mem hj')).1
          rcases hmem_idx xs (xs.filter p)[j'] hmem with ⟨k, hk, heq⟩
          have hr := hsep 0 (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hk) (fun h => Nat.noConfusion h)
          change R a (xs.filter p)[j']
          rw [← heq]
          exact hr
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < (xs.filter p).length := Nat.le_of_succ_le_succ hi
          have hmem : (xs.filter p)[i'] ∈ xs := (p9_mem_filter (List.getElem_mem hi')).1
          rcases hmem_idx xs (xs.filter p)[i'] hmem with ⟨k, hk, heq⟩
          have hr := hsep (k + 1) 0 (Nat.succ_le_succ hk) (Nat.succ_le_succ (Nat.zero_le _)) (fun h => Nat.noConfusion h)
          change R (xs.filter p)[i'] a
          rw [← heq]
          exact hr
        | succ j' =>
          exact p9_filter_sep p R xs htail i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h))

private theorem p9_length_take_eq {α : Type} : ∀ (k : Nat) (xs : List α), k ≤ xs.length → (xs.take k).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => False.elim (no_succ_le_zero h)
  | k + 1, _ :: xs, h => congrArg Nat.succ (p9_length_take_eq k xs (Nat.le_of_succ_le_succ h))

private theorem p9_getElem_take {α : Type} : ∀ (k : Nat) (xs : List α) (i : Nat)
    (hi : i < (xs.take k).length) (hi2 : i < xs.length), (xs.take k)[i] = xs[i]
  | 0, _, _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ + 1, [], _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ + 1, _ :: _, 0, _, _ => rfl
  | k + 1, _ :: xs, i + 1, hi, hi2 =>
    p9_getElem_take k xs i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi2)

private theorem p9_nat_le_of_add_le_add_left : ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, _, _, h => by simpa [Nat.zero_add] using h
  | k + 1, a, b, h => by
    have h' : (k + a) + 1 ≤ (k + b) + 1 := by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact h
    exact p9_nat_le_of_add_le_add_left (Nat.le_of_succ_le_succ h')

private theorem p9_eq_of_le_succ_and_not_le {a n : Nat} (hle : a ≤ n + 1) (hgt : ¬ a ≤ n) : a = n + 1 := by
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact False.elim (hgt (Nat.le_of_succ_le_succ hlt))
  | inr heq => exact heq

private theorem p9_not_le_of_ble_false_not {a b : Nat} (h : (!(Nat.ble a b)) = true) : ¬ a ≤ b := by
  cases hb : Nat.ble a b with
  | true => rw [hb] at h; exact Bool.noConfusion h
  | false => exact not_le_of_ble_false hb

end Pilot9Cert

open AletheiaSpec Pilot6Proofs Pilot9Cert

/-- Certified lower witness: `V_3(8, 6) >= 8`. -/
theorem pilot9_lower_v3_8_6_8 : ∃ C : List (List Sym), ValidVarEditCode 3 8 6 8 C :=
  ⟨witV3_8_6_8, checkVarCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

/-- Certified lower witness: `V_2(12, 6) >= 12`. -/
theorem pilot9_lower_v2_12_6_12 : ∃ C : List (List Sym), ValidVarEditCode 2 12 6 12 C :=
  ⟨witV2_12_6_12, checkVarCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

/-- Exact short-word elimination reduction:
    For any `q, n, d, m` with `d >= 1`, EVERY valid `(m+1)`-word variable-length edit code `C`
    contains a valid `m`-word subcode `W` whose words ALL have length in `[d, n]`.
    (Certifies the reduction for both `V_3(8,6)` size `9 -> 8` long words and `V_2(12,6)` size `13 -> 12` long words.) -/
theorem pilot9_long_subcode_of_var (q n d m : Nat) (hd : 1 ≤ d) :
    ∀ C : List (List Sym), ValidVarEditCode q n d (m + 1) C →
      ∃ W : List (List Sym),
        W.length = m ∧
        (∀ w ∈ W, d ≤ w.length ∧ w.length ≤ n ∧ ∀ s ∈ w, symVal s < q) ∧
        (∀ (i j : Nat) (hi : i < W.length) (hj : j < W.length),
          i ≠ j → ¬ EditLe (d - 1) W[i] W[j]) := by
  intro C hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  let short := C.filter (fun w => Nat.ble (w.length + 1) d)
  let long := C.filter (fun w => Nat.ble d w.length)
  have hshort_le_1 : short.length ≤ 1 := by
    cases nat_le_or_gt short.length 1 with
    | inl h => exact h
    | inr h2 =>
      have h0 : 0 < short.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) h2
      have h1 : 1 < short.length := h2
      have hs0 := p9_mem_filter (List.getElem_mem h0)
      have hs1 := p9_mem_filter (List.getElem_mem h1)
      have hl0_raw : short[0].length + 1 ≤ d := ble_true_le hs0.2
      have hl1_raw : short[1].length + 1 ≤ d := ble_true_le hs1.2
      have hl0 : short[0].length ≤ d - 1 := by
        cases d with
        | zero => exact False.elim (no_succ_le_zero hd)
        | succ d' => exact Nat.le_of_succ_le_succ hl0_raw
      have hl1 : short[1].length ≤ d - 1 := by
        cases d with
        | zero => exact False.elim (no_succ_le_zero hd)
        | succ d' => exact Nat.le_of_succ_le_succ hl1_raw
      have hed := editLe_mono (maxNat_le hl0 hl1) (editLe_max_len short[0] short[1])
      have hnosep := p9_filter_sep (fun w => Nat.ble (w.length + 1) d) (fun u v => ¬ EditLe (d - 1) u v) C hsep
      exact False.elim (hnosep 0 1 h0 h1 (fun h => Nat.noConfusion h) hed)
  have hpart := p9_filter_part_len d C
  rw [hlen] at hpart
  have hlong_ge_m : m ≤ long.length := by
    have h1 : 1 + m ≤ 1 + long.length := by
      have hcm : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [hcm, ← hpart]
      exact Nat.add_le_add_right hshort_le_1 long.length
    exact p9_nat_le_of_add_le_add_left h1
  refine ⟨long.take m, p9_length_take_eq m long hlong_ge_m, ?_, ?_⟩
  · intro w hw
    have hlong := p9_mem_filter (List.mem_of_mem_take hw)
    have hb := hbounds w hlong.1
    exact ⟨ble_true_le hlong.2, hb.1, hb.2⟩
  · intro i j hi hj hij
    have hlongsep := p9_filter_sep (fun w => Nat.ble d w.length) (fun u v => ¬ EditLe (d - 1) u v) C hsep
    have hWlen : (long.take m).length = m := p9_length_take_eq m long hlong_ge_m
    have hiL : i < long.length := Nat.lt_of_lt_of_le hi (by rw [hWlen]; exact hlong_ge_m)
    have hjL : j < long.length := Nat.lt_of_lt_of_le hj (by rw [hWlen]; exact hlong_ge_m)
    rw [p9_getElem_take m long i hi hiL, p9_getElem_take m long j hj hjL]
    exact hlongsep i j hiL hjL hij

/-- Exact unconditional shortening cascade: `V_3(8, 6) <= 8` implies `V_3(9, 6) <= 25` (`1 + 3*8`). -/
theorem pilot9_cascade_v3_9_6_le_25_of_v3_8_6_le_8 :
    UpperVarEditBound 3 8 6 8 → UpperVarEditBound 3 9 6 25 :=
  fun h => Pilot6Proofs.var_shorten_bound 3 8 6 8 (Nat.succ_le_succ (Nat.zero_le _)) h

/-- Exact chained unconditional shortening cascade: `V_3(8, 6) <= 8` implies `V_3(10, 6) <= 76` (`1 + 3*25`). -/
theorem pilot9_cascade_v3_10_6_le_76_of_v3_8_6_le_8 :
    UpperVarEditBound 3 8 6 8 → UpperVarEditBound 3 10 6 76 :=
  fun h => Pilot6Proofs.var_shorten_bound 3 9 6 25 (Nat.succ_le_succ (Nat.zero_le _))
    (pilot9_cascade_v3_9_6_le_25_of_v3_8_6_le_8 h)

/-- General Baker-Flack-Houghten length-split bound:
    `V_q(n, d) <= v` and `E_q(n+1, d) <= e` imply `V_q(n+1, d) <= v + e`. -/
theorem pilot9_len_split_bound (q n d v e : Nat) :
    UpperVarEditBound q n d v →
    UpperFixedEditBound q (n + 1) d e →
    UpperVarEditBound q (n + 1) d (v + e) := by
  intro hv he C m hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  let Cshort := C.filter (fun w => Nat.ble w.length n)
  let Ctop := C.filter (fun w => !(Nat.ble w.length n))
  have hshort_valid : ValidVarEditCode q n d Cshort.length Cshort := by
    refine ⟨rfl, ?_, p9_filter_sep (fun w => Nat.ble w.length n) (fun u v => ¬ EditLe (d - 1) u v) C hsep⟩
    intro w hw
    have hm := p9_mem_filter hw
    exact ⟨ble_true_le hm.2, (hbounds w hm.1).2⟩
  have htop_valid : ValidFixedEditCode q (n + 1) d Ctop.length Ctop := by
    refine ⟨rfl, ?_, p9_filter_sep (fun w => !(Nat.ble w.length n)) (fun u v => ¬ EditLe (d - 1) u v) C hsep⟩
    intro w hw
    have hm := p9_mem_filter hw
    have hb := hbounds w hm.1
    exact ⟨p9_eq_of_le_succ_and_not_le hb.1 (p9_not_le_of_ble_false_not hm.2), hb.2⟩
  have hle_v : Cshort.length ≤ v := hv Cshort Cshort.length hshort_valid
  have hle_e : Ctop.length ≤ e := he Ctop Ctop.length htop_valid
  have hpart := p9_filter_part_pred (fun w : List Sym => Nat.ble w.length n) C
  rw [hlen] at hpart
  rw [← hpart]
  exact Nat.add_le_add hle_v hle_e

/-- Concrete elementary length-split table correction: `V_3(8,6) <= 11` from `V_3(7,6) <= 4` & `E_3(8,6) <= 7`. -/
theorem pilot9_elem_v3_8_6_le_11 :
    UpperVarEditBound 3 7 6 4 → UpperFixedEditBound 3 8 6 7 → UpperVarEditBound 3 8 6 11 :=
  pilot9_len_split_bound 3 7 6 4 7

/-- Concrete elementary length-split table correction: `V_2(11,5) <= 22` from `V_2(10,5) <= 11` & `E_2(11,5) <= 11`. -/
theorem pilot9_elem_v2_11_5_le_22 :
    UpperVarEditBound 2 10 5 11 → UpperFixedEditBound 2 11 5 11 → UpperVarEditBound 2 11 5 22 :=
  pilot9_len_split_bound 2 10 5 11 11
