import Spec
import Proofs

/-!
`PILOT8-ONE-GAP-CLOSURES`: Zero-Axiom Lean 4.36.0 Certifications.
Certifies:
  1. Verified lower witnesses for V_3(9,7) >= 7, V_3(10,8) >= 6, E_4(12,10) >= 8.
  2. Exact structural reduction theorem `pilot8_v3_9_7_size8_needs_len7`:
     EVERY valid 8-word V_3(9,7) code MUST contain at least one word of exact length 7
     (via mixed-alphabet integer Plotkin: 8*16 + 18 = 146 < 147 = 21*7).
  3. Exact conditional shortening cascade `pilot8_cascade_v3_10_7_le_22_of_v3_9_7_le_7`:
     V_3(9,7) <= 7 -> V_3(10,7) <= 22 (unconditional variable-length shortening 1 + 3*7 = 22).
Standalone Lean 4.36.0 `Init` core ONLY (zero Mathlib, zero sorry, zero axioms `[]`).
-/

namespace Pilot8Cert

open AletheiaSpec Pilot6Proofs

/-- Verified 7-word witness for `V_3(9, 7) >= 7` (`data/ctrl_v3_9_7_size7.txt`, `check.py OK`). -/
def witV3_9_7_7 : List (List Sym) := [
  [],
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0, .s1],
  [.s1, .s1, .s2, .s2, .s1, .s1, .s0, .s0, .s0],
  [.s2, .s0, .s0, .s1, .s1, .s2, .s2, .s2, .s0],
  [.s1, .s1, .s1, .s0, .s0, .s2, .s2, .s1, .s2],
  [.s2, .s2, .s2, .s2, .s2, .s0, .s1, .s2, .s2],
  [.s0, .s2, .s1, .s1, .s1, .s1, .s1, .s1, .s1]
]

/-- Verified 6-word witness for `V_3(10, 8) >= 6` (`data/ctrl_v3_10_8_size6.txt`, `check.py OK`). -/
def witV3_10_8_6 : List (List Sym) := [
  [],
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s0, .s2, .s1, .s0, .s1, .s2, .s2, .s1, .s1, .s1],
  [.s2, .s2, .s2, .s2, .s0, .s0, .s1, .s1, .s2, .s2],
  [.s1, .s1, .s1, .s1, .s1, .s1, .s0, .s0, .s2, .s2],
  [.s1, .s1, .s2, .s2, .s2, .s2, .s2, .s2, .s0, .s0]
]

/-- Verified 8-word witness for `E_4(12, 10) >= 8` (`data/ctrl_e4_12_10_size8.txt`, `check.py OK`). -/
def witE4_12_10_8 : List (List Sym) := [
  [.s3, .s3, .s1, .s2, .s0, .s0, .s0, .s0, .s0, .s1, .s3, .s3],
  [.s1, .s1, .s1, .s1, .s1, .s3, .s1, .s3, .s0, .s3, .s0, .s2],
  [.s1, .s3, .s1, .s0, .s2, .s2, .s2, .s2, .s2, .s2, .s2, .s0],
  [.s2, .s2, .s0, .s3, .s3, .s0, .s0, .s3, .s2, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s0, .s0, .s1, .s1, .s1, .s1, .s1, .s2, .s2],
  [.s2, .s2, .s2, .s2, .s1, .s1, .s2, .s2, .s3, .s1, .s1, .s1],
  [.s0, .s0, .s2, .s3, .s2, .s2, .s3, .s3, .s3, .s3, .s3, .s3],
  [.s3, .s3, .s3, .s3, .s3, .s3, .s3, .s1, .s1, .s2, .s1, .s1]
]

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem p8_length_map {α β : Type} (f : α → β) : ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (p8_length_map f xs)

private theorem p8_mem_filter {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.filter p → x ∈ xs ∧ p x = true
  | [], _, hm => nomatch hm
  | a :: xs, x, hm => by
    unfold List.filter at hm
    cases hp : p a with
    | false =>
      rw [hp] at hm
      have ⟨h1, h2⟩ := p8_mem_filter hm
      exact ⟨List.Mem.tail a h1, h2⟩
    | true =>
      rw [hp] at hm
      cases hm with
      | head => exact ⟨List.Mem.head xs, hp⟩
      | tail _ hm' =>
        have ⟨h1, h2⟩ := p8_mem_filter hm'
        exact ⟨List.Mem.tail a h1, h2⟩

private theorem p8_filter_part (d : Nat) : ∀ (C : List (List Sym)),
    (C.filter (fun w => Nat.ble (w.length + 1) d)).length +
    (C.filter (fun w => Nat.ble d w.length)).length = C.length
  | [] => rfl
  | w :: ws => by
    have ih := p8_filter_part d ws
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

private theorem p8_length_take_eq {α : Type} : ∀ (k : Nat) (xs : List α), k ≤ xs.length → (xs.take k).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => False.elim (no_succ_le_zero h)
  | k + 1, _ :: xs, h => congrArg Nat.succ (p8_length_take_eq k xs (Nat.le_of_succ_le_succ h))

private theorem p8_getElem_take {α : Type} : ∀ (k : Nat) (xs : List α) (i : Nat)
    (hi : i < (xs.take k).length) (hi2 : i < xs.length), (xs.take k)[i] = xs[i]
  | 0, _, _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ + 1, [], _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ + 1, _ :: _, 0, _, _ => rfl
  | k + 1, _ :: xs, i + 1, hi, hi2 =>
    p8_getElem_take k xs i (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hi2)

private theorem p8_filter_sep {α : Type} (p : α → Bool) (R : α → α → Prop) :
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
      exact p8_filter_sep p R xs htail i j hi hj hij
    | true =>
      simp only [List.filter, hp] at hi hj ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ j' =>
          have hj' : j' < (xs.filter p).length := Nat.le_of_succ_le_succ hj
          have hmem : (xs.filter p)[j'] ∈ xs := (p8_mem_filter (List.getElem_mem hj')).1
          rcases hmem_idx xs (xs.filter p)[j'] hmem with ⟨k, hk, heq⟩
          have hr := hsep 0 (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hk) (fun h => Nat.noConfusion h)
          change R a (xs.filter p)[j']
          rw [← heq]
          exact hr
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < (xs.filter p).length := Nat.le_of_succ_le_succ hi
          have hmem : (xs.filter p)[i'] ∈ xs := (p8_mem_filter (List.getElem_mem hi')).1
          rcases hmem_idx xs (xs.filter p)[i'] hmem with ⟨k, hk, heq⟩
          have hr := hsep (k + 1) 0 (Nat.succ_le_succ hk) (Nat.succ_le_succ (Nat.zero_le _)) (fun h => Nat.noConfusion h)
          change R (xs.filter p)[i'] a
          rw [← heq]
          exact hr
        | succ j' =>
          exact p8_filter_sep p R xs htail i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h))

/-- Constructive check for a word of exact length `k` in a list. -/
def hasWordOfLen (k : Nat) : List (List Sym) → Bool
  | [] => false
  | w :: ws => if Nat.beq w.length k then true else hasWordOfLen k ws

private theorem exists_of_hasWordOfLen_true {k : Nat} : ∀ {C : List (List Sym)},
    hasWordOfLen k C = true → ∃ w ∈ C, w.length = k
  | [], h => Bool.noConfusion h
  | w :: ws, h => by
    unfold hasWordOfLen at h
    cases hb : Nat.beq w.length k with
    | true => exact ⟨w, List.Mem.head ws, beq_true_eq hb⟩
    | false =>
      rw [hb] at h
      rcases exists_of_hasWordOfLen_true h with ⟨w', hw', hl'⟩
      exact ⟨w', List.Mem.tail w hw', hl'⟩

private theorem ne_of_hasWordOfLen_false {k : Nat} : ∀ {C : List (List Sym)},
    hasWordOfLen k C = false → ∀ w ∈ C, w.length ≠ k
  | [], _, _, hm => nomatch hm
  | w :: ws, h, w', hm => by
    unfold hasWordOfLen at h
    cases hb : Nat.beq w.length k with
    | true => rw [hb] at h; exact Bool.noConfusion h
    | false =>
      rw [hb] at h
      cases hm with
      | head =>
        intro heq
        rw [heq, nat_beq_refl k] at hb
        exact Bool.noConfusion hb
      | tail _ hm' => exact ne_of_hasWordOfLen_false h w' hm'

private theorem ge_succ_of_ge_and_ne {a k : Nat} (hle : k ≤ a) (hne : a ≠ k) : k + 1 ≤ a := by
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (hne heq.symm)

private theorem no_7_words_len_8_9_v3_9_7 (W : List (List Sym))
    (hWlen : W.length = 7)
    (hWbounds : ∀ w ∈ W, 8 ≤ w.length ∧ w.length ≤ 9 ∧ ∀ s ∈ w, symVal s < 3)
    (hWsep : ∀ (i j : Nat) (hi : i < W.length) (hj : j < W.length), i ≠ j → ¬ EditLe 6 W[i] W[j]) :
    False := by
  have hlow := pairSumHamming_lower_of_sep 3 9 7 (Nat.succ_le_succ (Nat.zero_le _)) W
    (fun w hw => ⟨(hWbounds w hw).2.1, (hWbounds w hw).2.2⟩) hWsep
  rw [hWlen] at hlow
  have hmat : ∀ r ∈ W.map (padWord 3 9),
      r.length = 8 + 1 ∧
      (∀ (i : Nat) (hi : i < r.length), i < 8 → r[i] < 3) ∧
      (∀ x ∈ r, x < 4) := by
    intro r hr
    have hmem : ∀ (xs : List (List Sym)),
        (∀ w ∈ xs, 8 ≤ w.length ∧ w.length ≤ 9 ∧ ∀ s ∈ w, symVal s < 3) →
        r ∈ xs.map (padWord 3 9) →
        r.length = 8 + 1 ∧ (∀ (i : Nat) (hi : i < r.length), i < 8 → r[i] < 3) ∧ ∀ x ∈ r, x < 4 := by
      intro xs; induction xs with
      | nil => intro _ hm; exact nomatch hm
      | cons w xs ih =>
        intro hxs hm; cases hm with
        | head =>
          have hw := hxs w (List.Mem.head xs)
          refine ⟨?_, ?_, ?_⟩
          · exact padWord_length 3 9 w hw.2.1
          · intro i hi hi8
            exact padWord_prefix_lt 3 9 w hw.2.2 i hi (Nat.lt_of_lt_of_le hi8 hw.1)
          · exact padWord_mem_lt 3 9 w hw.2.2
        | tail _ hm' => exact ih (fun w' hw' => hxs w' (List.Mem.tail w hw')) hm'
    exact hmem W hWbounds hr
  have hup := matrix_plotkin_mixed 3 4 2 1 8 1 (W.map (padWord 3 9)) hmat
  rw [p8_length_map, hWlen] at hup
  have hcomb := Nat.add_le_add_right (Nat.add_le_add_right hlow (8 * ((2 * 2 + 1) * 7))) (1 * ((2 * 1 + 1) * 7))
  have hfinal := Nat.le_trans hcomb hup
  exact not_le_of_ble_false (by rfl) hfinal

end Pilot8Cert

open AletheiaSpec Pilot6Proofs Pilot8Cert

/-- Certified lower witness: `V_3(9, 7) >= 7`. -/
theorem pilot8_lower_v3_9_7_7 : ∃ C : List (List Sym), ValidVarEditCode 3 9 7 7 C :=
  ⟨witV3_9_7_7, checkVarCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

/-- Certified lower witness: `V_3(10, 8) >= 6`. -/
theorem pilot8_lower_v3_10_8_6 : ∃ C : List (List Sym), ValidVarEditCode 3 10 8 6 C :=
  ⟨witV3_10_8_6, checkVarCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

/-- Certified lower witness: `E_4(12, 10) >= 8`. -/
theorem pilot8_lower_e4_12_10_8 : ∃ C : List (List Sym), ValidFixedEditCode 4 12 10 8 C :=
  ⟨witE4_12_10_8, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

/-- Exact structural reduction: EVERY 8-word `V_3(9, 7)` code MUST contain a word of exact length 7.
    (Proves exhaustiveness of the 196-anchor length-7 search in `pilot8_exact_solver`.) -/
theorem pilot8_v3_9_7_size8_needs_len7 :
    ∀ C : List (List Sym), ValidVarEditCode 3 9 7 8 C → ∃ w ∈ C, w.length = 7 := by
  intro C hC
  cases hhas : hasWordOfLen 7 C with
  | true => exact exists_of_hasWordOfLen_true hhas
  | false =>
    have hne7 := ne_of_hasWordOfLen_false hhas
    rcases hC with ⟨hlen, hbounds, hsep⟩
    let short := C.filter (fun w => Nat.ble (w.length + 1) 7)
    let long := C.filter (fun w => Nat.ble 7 w.length)
    have hshort_le_1 : short.length ≤ 1 := by
      cases nat_le_or_gt short.length 1 with
      | inl h => exact h
      | inr h2 =>
        have h0 : 0 < short.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) h2
        have h1 : 1 < short.length := h2
        have hs0 := p8_mem_filter (List.getElem_mem h0)
        have hs1 := p8_mem_filter (List.getElem_mem h1)
        have hl0 : short[0].length ≤ 6 := Nat.le_of_succ_le_succ (ble_true_le hs0.2)
        have hl1 : short[1].length ≤ 6 := Nat.le_of_succ_le_succ (ble_true_le hs1.2)
        have hed := editLe_mono (maxNat_le hl0 hl1) (editLe_max_len short[0] short[1])
        have hnosep := p8_filter_sep (fun w => Nat.ble (w.length + 1) 7) (fun u v => ¬ EditLe 6 u v) C hsep
        exact False.elim (hnosep 0 1 h0 h1 (fun h => Nat.noConfusion h) hed)
    have hpart := p8_filter_part 7 C
    rw [hlen] at hpart
    have hlong_ge_7 : 7 ≤ long.length := by
      have h1 : 8 ≤ 1 + long.length := by
        rw [← hpart]
        exact Nat.add_le_add_right hshort_le_1 long.length
      exact nat_le_of_add_le_add_left h1
    let W := long.take 7
    have hWlen : W.length = 7 := p8_length_take_eq 7 long hlong_ge_7
    have hWbounds : ∀ w ∈ W, 8 ≤ w.length ∧ w.length ≤ 9 ∧ ∀ s ∈ w, symVal s < 3 := by
      intro w hw
      have hlong := p8_mem_filter (List.mem_of_mem_take hw)
      have hb := hbounds w hlong.1
      have hge7 : 7 ≤ w.length := ble_true_le hlong.2
      exact ⟨ge_succ_of_ge_and_ne hge7 (hne7 w hlong.1), hb.1, hb.2⟩
    have hWsep : ∀ (i j : Nat) (hi : i < W.length) (hj : j < W.length), i ≠ j → ¬ EditLe 6 W[i] W[j] := by
      intro i j hi hj hij
      have hlongsep := p8_filter_sep (fun w => Nat.ble 7 w.length) (fun u v => ¬ EditLe 6 u v) C hsep
      have hiL : i < long.length := Nat.lt_of_lt_of_le hi (by rw [hWlen]; exact hlong_ge_7)
      have hjL : j < long.length := Nat.lt_of_lt_of_le hj (by rw [hWlen]; exact hlong_ge_7)
      rw [p8_getElem_take 7 long i hi hiL, p8_getElem_take 7 long j hj hjL]
      exact hlongsep i j hiL hjL hij
    exact False.elim (no_7_words_len_8_9_v3_9_7 W hWlen hWbounds hWsep)

/-- Exact variable-length shortening cascade: `V_3(9, 7) <= 7` implies `V_3(10, 7) <= 22` unconditionally. -/
theorem pilot8_cascade_v3_10_7_le_22_of_v3_9_7_le_7 :
    UpperVarEditBound 3 9 7 7 → UpperVarEditBound 3 10 7 22 :=
  fun h => Pilot6Proofs.var_shorten_bound 3 9 7 7 (Nat.succ_le_succ (Nat.zero_le _)) h
