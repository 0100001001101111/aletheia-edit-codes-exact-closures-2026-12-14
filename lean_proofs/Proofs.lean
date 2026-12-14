import Spec

/-!
Zero-axiom (`[]`) standalone Lean 4.36.0 (`Init` core only) proofs for
`PILOT6-EDIT-UPPER-CLOSURES`:
  - Core Levenshtein / Wagner-Fischer equivalence (`wf_equiv`, `impostor_control`)
  - Master Theorem 1: `fixed_integer_plotkin` (discrete integer q-ary Plotkin bound)
  - Master Theorem 2: `var_split_prefix_plotkin` (variable-length edit-metric split-prefix Plotkin bound)
  - Prefix shortening theorems: `fixed_shorten_bound`, `var_shorten_bound`
  - Hidden-answer negative controls: `control_e4_11_11_4`, `control_e4_10_9_5`, `control_e4_10_9_not_le_4`
  - 7 Exact table closures (5 fixed + 2 variable)
  - 8 Additional strict upper-bound tightenings (3 variable + 5 fixed)
-/

open AletheiaSpec

namespace Pilot6Proofs

/-! ### Part 1: Pure constructive `Nat`, `Bool`, and `Sym` lemmas (zero axioms) -/

theorem symEq_refl : ∀ (x : Sym), symEq x x = true
  | .s0 => rfl | .s1 => rfl | .s2 => rfl | .s3 => rfl

theorem symEq_eq : ∀ {x y : Sym}, symEq x y = true → x = y
  | .s0, .s0, _ => rfl | .s1, .s1, _ => rfl | .s2, .s2, _ => rfl | .s3, .s3, _ => rfl
  | .s0, .s1, h => Bool.noConfusion h | .s0, .s2, h => Bool.noConfusion h | .s0, .s3, h => Bool.noConfusion h
  | .s1, .s0, h => Bool.noConfusion h | .s1, .s2, h => Bool.noConfusion h | .s1, .s3, h => Bool.noConfusion h
  | .s2, .s0, h => Bool.noConfusion h | .s2, .s1, h => Bool.noConfusion h | .s2, .s3, h => Bool.noConfusion h
  | .s3, .s0, h => Bool.noConfusion h | .s3, .s1, h => Bool.noConfusion h | .s3, .s2, h => Bool.noConfusion h

theorem symVal_inj : ∀ {x y : Sym}, symVal x = symVal y → x = y
  | .s0, .s0, _ => rfl | .s1, .s1, _ => rfl | .s2, .s2, _ => rfl | .s3, .s3, _ => rfl
  | .s0, .s1, h => Bool.noConfusion (congrArg (Nat.beq 0) h)
  | .s0, .s2, h => Bool.noConfusion (congrArg (Nat.beq 0) h)
  | .s0, .s3, h => Bool.noConfusion (congrArg (Nat.beq 0) h)
  | .s1, .s0, h => Bool.noConfusion (congrArg (Nat.beq 1) h)
  | .s1, .s2, h => Bool.noConfusion (congrArg (Nat.beq 1) h)
  | .s1, .s3, h => Bool.noConfusion (congrArg (Nat.beq 1) h)
  | .s2, .s0, h => Bool.noConfusion (congrArg (Nat.beq 2) h)
  | .s2, .s1, h => Bool.noConfusion (congrArg (Nat.beq 2) h)
  | .s2, .s3, h => Bool.noConfusion (congrArg (Nat.beq 2) h)
  | .s3, .s0, h => Bool.noConfusion (congrArg (Nat.beq 3) h)
  | .s3, .s1, h => Bool.noConfusion (congrArg (Nat.beq 3) h)
  | .s3, .s2, h => Bool.noConfusion (congrArg (Nat.beq 3) h)

theorem no_succ_le_zero : ∀ {n : Nat}, n + 1 ≤ 0 → False := fun h => nomatch h

theorem no_succ_le_self : ∀ {n : Nat}, n + 1 ≤ n → False
  | 0, h => no_succ_le_zero h
  | _ + 1, h => no_succ_le_self (Nat.le_of_succ_le_succ h)

theorem ble_true_le : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_true_le (a := a) (b := b) h)

theorem ble_false_gt : ∀ {a b : Nat}, Nat.ble a b = false → b + 1 ≤ a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false_gt (a := a) (b := b) h)

theorem not_le_of_ble_false {a b : Nat} (hf : Nat.ble a b = false) (h : a ≤ b) : False :=
  no_succ_le_self (Nat.le_trans (ble_false_gt hf) h)

theorem nat_le_or_gt (a b : Nat) : a ≤ b ∨ b + 1 ≤ a := by
  cases h : Nat.ble a b with
  | true => exact Or.inl (ble_true_le h)
  | false => exact Or.inr (ble_false_gt h)

theorem beq_true_eq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true_eq (a := a) (b := b) h)

theorem beq_refl : ∀ (a : Nat), Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl a

theorem beq_false_ne {a b : Nat} (h : Nat.beq a b = false) (heq : a = b) : False := by
  rw [heq, beq_refl] at h
  exact Bool.noConfusion h

theorem beq_symm : ∀ (a b : Nat), Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_symm a b

theorem ble_neg_succ : ∀ (a b : Nat), (Nat.ble (a + 1) b = true ∧ Nat.ble b a = false) ∨ (Nat.ble (a + 1) b = false ∧ Nat.ble b a = true)
  | _, 0 => Or.inr ⟨rfl, rfl⟩
  | 0, _ + 1 => Or.inl ⟨rfl, rfl⟩
  | a + 1, b + 1 => ble_neg_succ a b

theorem nat_le_of_add_le_add_left : ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_le_of_add_le_add_left (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right {k a b : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_le_of_add_le_add_left h

theorem exists_add_of_le : ∀ {a b : Nat}, a ≤ b → ∃ k, b = a + k
  | 0, b, _ => ⟨b, (Nat.zero_add b).symm⟩
  | a + 1, 0, h => False.elim (no_succ_le_zero h)
  | a + 1, b + 1, h =>
    match exists_add_of_le (Nat.le_of_succ_le_succ h) with
    | ⟨k, hk⟩ => ⟨k, by rw [hk, Nat.succ_add]⟩

private theorem add_swap_mid (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem my_add_mul (a b : Nat) : ∀ (c : Nat), (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, my_add_mul a b c]
    rw [Nat.add_assoc (a * c), Nat.add_assoc (a * c)]
    apply congrArg (a * c + ·)
    rw [← Nat.add_assoc (b * c), Nat.add_comm (b * c) a, Nat.add_assoc]

private theorem my_mul_assoc (a b : Nat) : ∀ (c : Nat), a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, my_mul_assoc a b c]

private theorem my_sub_add_cancel : ∀ {n m : Nat}, m ≤ n → n - m + m = n
  | n, 0, _ => rfl
  | 0, _ + 1, h => False.elim (no_succ_le_zero h)
  | n + 1, m + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (my_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem my_add_sub_of_le {m n : Nat} (h : m ≤ n) : m + (n - m) = n := by
  rw [Nat.add_comm]
  exact my_sub_add_cancel h

private theorem my_length_map {α β : Type} (f : α → β) : ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (my_length_map f xs)

private theorem my_length_append {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [my_length_append xs ys, Nat.succ_add]

private theorem my_length_replicate {α : Type} (a : α) : ∀ (n : Nat), (List.replicate n a).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (my_length_replicate a n)

private theorem my_append_nil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (my_append_nil xs)

private theorem my_length_take_eq {α : Type} : ∀ (k : Nat) (xs : List α), k ≤ xs.length → (xs.take k).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => False.elim (no_succ_le_zero h)
  | k + 1, _ :: xs, h => congrArg Nat.succ (my_length_take_eq k xs (Nat.le_of_succ_le_succ h))

private theorem my_getElem_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < (xs.map f).length) (hi' : i < xs.length),
      (xs.map f)[i] = f xs[i]
  | [], _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, hi, hi' => my_getElem_map f xs i (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hi')

private theorem my_getElem_take {α : Type} :
    ∀ (k : Nat) (xs : List α) (i : Nat) (hi : i < (xs.take k).length) (hi' : i < xs.length),
      (xs.take k)[i] = xs[i]
  | 0, _, _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ + 1, [], _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ + 1, _ :: _, 0, _, _ => rfl
  | k + 1, _ :: xs, i + 1, hi, hi' => my_getElem_take k xs i (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hi')

/-- Discrete quadratic convexity support line: `(2*b + 1) * c ≤ c*c + b*(b + 1)` for ALL `c, b : Nat`. -/
private theorem convex_sq_ge (b : Nat) : ∀ (k : Nat),
    (2 * b + 1) * (b + k) ≤ (b + k) * (b + k) + b * (b + 1)
  | 0 => by
    rw [Nat.add_zero, my_add_mul, Nat.one_mul, Nat.two_mul, my_add_mul, Nat.mul_succ, Nat.add_assoc]
    exact Nat.le_refl _
  | k + 1 => by
    have ih := convex_sq_ge b k
    have hstepL : (2 * b + 1) * (b + (k + 1)) = (2 * b + 1) * (b + k) + (2 * b + 1) := by
      rw [← Nat.add_assoc, Nat.mul_succ]
    have hsq : (b + k + 1) * (b + k + 1) = (b + k) * (b + k) + (2 * b + 1 + 2 * k) := by
      rw [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc ((b + k) * (b + k))]
      apply congrArg ((b + k) * (b + k) + ·)
      rw [Nat.two_mul b, Nat.two_mul k]
      rw [← Nat.add_assoc (b + k) (b + k) 1]
      rw [← Nat.add_assoc (b + k) b k, add_swap_mid b k b]
      rw [Nat.add_assoc (b + b) k k, add_swap_mid (b + b) (k + k) 1]
    have hstepR : (b + (k + 1)) * (b + (k + 1)) + b * (b + 1) =
        ((b + k) * (b + k) + b * (b + 1)) + (2 * b + 1 + 2 * k) := by
      rw [← Nat.add_assoc b k 1, hsq, add_swap_mid]
    rw [hstepL, hstepR]
    exact Nat.add_le_add ih (Nat.le_add_right (2 * b + 1) (2 * k))

private theorem convex_sq_le (c : Nat) : ∀ (k : Nat),
    (2 * (c + k) + 1) * c ≤ c * c + (c + k) * (c + k + 1)
  | 0 => by
    rw [Nat.add_zero, my_add_mul, Nat.one_mul, Nat.two_mul, my_add_mul, Nat.mul_succ, Nat.add_assoc]
    exact Nat.le_refl _
  | k + 1 => by
    have ih := convex_sq_le c k
    have hstepL : (2 * (c + (k + 1)) + 1) * c = (2 * (c + k) + 1) * c + 2 * c := by
      rw [← Nat.add_assoc, Nat.mul_succ, add_swap_mid, my_add_mul]
    have hprod : (c + k + 1) * (c + k + 1 + 1) = (c + k) * (c + k + 1) + (2 * c + (2 * k + 2)) := by
      rw [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc ((c + k) * (c + k + 1))]
      apply congrArg ((c + k) * (c + k + 1) + ·)
      rw [Nat.two_mul c, Nat.two_mul k]
      rw [Nat.add_assoc (c + k) 1 (c + k + 1)]
      rw [Nat.add_comm 1 (c + k + 1), ← Nat.add_assoc (c + k) (c + k + 1) 1]
      rw [← Nat.add_assoc (c + k) (c + k) 1]
      rw [← Nat.add_assoc (c + k) c k, add_swap_mid c k c]
      rw [Nat.add_assoc (c + c) k k, Nat.add_assoc (c + c) (k + k) 1, Nat.add_assoc (c + c) (k + k + 1) 1]
    have hstepR : c * c + (c + (k + 1)) * (c + (k + 1) + 1) =
        (c * c + (c + k) * (c + k + 1)) + (2 * c + (2 * k + 2)) := by
      rw [← Nat.add_assoc c k 1, hprod, ← Nat.add_assoc]
    rw [hstepL, hstepR]
    exact Nat.add_le_add ih (Nat.le_add_right (2 * c) (2 * k + 2))

theorem convex_sq (c b : Nat) : (2 * b + 1) * c ≤ c * c + b * (b + 1) := by
  cases nat_le_or_gt b c with
  | inl hbc =>
    match exists_add_of_le hbc with
    | ⟨k, hk⟩ => rw [hk]; exact convex_sq_ge b k
  | inr hcb =>
    match exists_add_of_le (Nat.le_of_succ_le hcb) with
    | ⟨k, hk⟩ => rw [hk]; exact convex_sq_le c k

/-! ### Part 2: Pure zero-axiom Wagner-Fischer equivalence (`wf_equiv`) -/

theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact Nat.le_of_succ_le (ble_false_gt h)

theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  cases h : Nat.ble a b with
  | true => exact ble_true_le h
  | false => exact Nat.le_refl b

theorem le_minNat {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ minNat a b := by
  unfold minNat
  cases Nat.ble a b with
  | true => exact ha
  | false => exact hb

theorem minNat_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    minNat a1 b1 ≤ minNat a2 b2 :=
  le_minNat (Nat.le_trans (minNat_le_left a1 b1) ha) (Nat.le_trans (minNat_le_right a1 b1) hb)

theorem minNat_le_or {a b k : Nat} (h : minNat a b ≤ k) : a ≤ k ∨ b ≤ k := by
  unfold minNat at h
  cases hble : Nat.ble a b with
  | true => rw [hble] at h; exact Or.inl h
  | false => rw [hble] at h; exact Or.inr h

theorem minNat_succ_right (a b : Nat) : minNat a b + 1 = minNat (a + 1) (b + 1) := by
  unfold minNat
  change (match Nat.ble a b with | true => a | false => b) + 1 =
         (match Nat.ble a b with | true => a + 1 | false => b + 1)
  cases Nat.ble a b with
  | true => rfl
  | false => rfl

def levAux (x : Sym) (levXs : List Sym → Nat) (xsLen : Nat) : List Sym → Nat
  | [] => xsLen + 1
  | y :: ys =>
    match symEq x y with
    | true => levXs ys
    | false => minNat (levXs (y :: ys) + 1) (minNat (levAux x levXs xsLen ys + 1) (levXs ys + 1))

def lev : List Sym → List Sym → Nat
  | [], v => v.length
  | x :: xs, v => levAux x (lev xs) xs.length v

theorem lev_nil_left (v : List Sym) : lev [] v = v.length := rfl
theorem lev_nil_right : ∀ (u : List Sym), lev u [] = u.length
  | [] => rfl
  | _ :: _ => rfl

theorem lev_cons_cons (x : Sym) (xs : List Sym) (y : Sym) (ys : List Sym) :
    lev (x :: xs) (y :: ys) =
      match symEq x y with
      | true => lev xs ys
      | false => minNat (lev xs (y :: ys) + 1) (minNat (lev (x :: xs) ys + 1) (lev xs ys + 1)) := rfl

def levList (u : List Sym) : List Sym → List Nat
  | [] => [lev u []]
  | y :: ys => lev u (y :: ys) :: levList u ys

theorem initRow_eq_levList : ∀ (v : List Sym), initRow v = levList [] v
  | [] => rfl
  | _ :: ys => congrArg (fun t => (ys.length + 1) :: t) (initRow_eq_levList ys)

theorem stepRow_eq_levList (x : Sym) (xs : List Sym) :
    ∀ (v : List Sym), stepRow x v (levList xs v) = levList (x :: xs) v
  | [] => by change [lev xs [] + 1] = [xs.length + 1]; rw [lev_nil_right]
  | y :: ys => by
    change (let rest := stepRow x ys (levList xs ys)
            match rest with
            | [] => []
            | right :: _ =>
              match levList xs ys with
              | [] => rest
              | diag :: _ =>
                let cell :=
                  match symEq x y with
                  | true => diag
                  | false => minNat (lev xs (y :: ys) + 1) (minNat (right + 1) (diag + 1))
                cell :: rest) = lev (x :: xs) (y :: ys) :: levList (x :: xs) ys
    rw [stepRow_eq_levList x xs ys]
    cases ys with | nil => rfl | cons _ _ => rfl

theorem dpRow_eq_levList : ∀ (u v : List Sym), dpRow u v = levList u v
  | [], v => initRow_eq_levList v
  | x :: xs, v => by
    change stepRow x v (dpRow xs v) = levList (x :: xs) v
    rw [dpRow_eq_levList xs v]
    exact stepRow_eq_levList x xs v

theorem wfDist_eq_lev (u v : List Sym) : wfDist u v = lev u v := by
  unfold wfDist
  rw [dpRow_eq_levList u v]
  cases v with | nil => rfl | cons _ _ => rfl

theorem lev_self : ∀ (u : List Sym), lev u u = 0
  | [] => rfl
  | x :: xs => by rw [lev_cons_cons, symEq_refl]; exact lev_self xs

private theorem lev_left_of_right (x : Sym) (xs : List Sym)
    (hR : ∀ y ys, lev xs (y :: ys) ≤ lev xs ys + 1 ∧ lev xs ys ≤ lev xs (y :: ys) + 1) :
    ∀ (v : List Sym), lev (x :: xs) v ≤ lev xs v + 1 ∧ lev xs v ≤ lev (x :: xs) v + 1
  | [] => by
    rw [lev_nil_right, lev_nil_right]
    exact ⟨Nat.le_refl _, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))⟩
  | y :: ys => by
    have hys := lev_left_of_right x xs hR ys
    have hr := hR y ys
    rw [lev_cons_cons]
    cases symEq x y with
    | true => exact ⟨hr.2, hr.1⟩
    | false =>
      constructor
      · exact minNat_le_left _ _
      · rw [minNat_succ_right, minNat_succ_right]
        refine le_minNat ?_ (le_minNat ?_ ?_)
        · exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))
        · exact Nat.le_trans hr.1 (Nat.succ_le_succ hys.2)
        · exact Nat.le_succ_of_le hr.1

theorem lev_right_bounds :
    ∀ (u : List Sym) (y : Sym) (ys : List Sym),
      lev u (y :: ys) ≤ lev u ys + 1 ∧ lev u ys ≤ lev u (y :: ys) + 1
  | [], _, ys => ⟨Nat.le_refl _, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))⟩
  | x :: xs, y, ys => by
    have hR := lev_right_bounds xs
    have hL := lev_left_of_right x xs hR
    rw [lev_cons_cons]
    cases symEq x y with
    | true => exact ⟨(hL ys).2, (hL ys).1⟩
    | false =>
      constructor
      · exact Nat.le_trans (minNat_le_right _ _) (minNat_le_left _ _)
      · rw [minNat_succ_right, minNat_succ_right]
        refine le_minNat ?_ (le_minNat ?_ ?_)
        · exact Nat.le_trans (hL ys).1 (Nat.succ_le_succ (hR y ys).2)
        · exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))
        · exact Nat.le_succ_of_le (hL ys).1

theorem lev_left_bounds (x : Sym) (xs : List Sym) (v : List Sym) :
    lev (x :: xs) v ≤ lev xs v + 1 ∧ lev xs v ≤ lev (x :: xs) v + 1 :=
  lev_left_of_right x xs (lev_right_bounds xs) v

theorem lev_cons_le_diag (a : Sym) (xs : List Sym) (y : Sym) (ys : List Sym) :
    lev (a :: xs) (y :: ys) ≤ lev xs ys + 1 := by
  rw [lev_cons_cons]
  cases symEq a y with
  | true => exact Nat.le_succ_of_le (Nat.le_refl _)
  | false => exact Nat.le_trans (minNat_le_right _ _) (minNat_le_right _ _)

theorem lev_sub_head (a b : Sym) (xs : List Sym) :
    ∀ (v : List Sym), lev (a :: xs) v ≤ lev (b :: xs) v + 1
  | [] => by rw [lev_nil_right, lev_nil_right]; exact Nat.le_succ_of_le (Nat.le_refl _)
  | y :: ys => by
    have ih := lev_sub_head a b xs ys
    rw [lev_cons_cons b xs y ys]
    cases symEq b y with
    | true => exact lev_cons_le_diag a xs y ys
    | false =>
      rw [minNat_succ_right, minNat_succ_right]
      refine le_minNat ?_ (le_minNat ?_ ?_)
      · exact Nat.le_succ_of_le (lev_left_bounds a xs (y :: ys)).1
      · exact Nat.le_trans (lev_right_bounds (a :: xs) y ys).1 (Nat.succ_le_succ ih)
      · exact Nat.le_succ_of_le (lev_cons_le_diag a xs y ys)

private theorem lev_cons_mono_step (p : Sym) (u w : List Sym)
    (h : ∀ v, lev u v ≤ lev w v + 1) :
    ∀ (v : List Sym), lev (p :: u) v ≤ lev (p :: w) v + 1
  | [] => by
    have h0 := h []
    rw [lev_nil_right, lev_nil_right] at h0
    rw [lev_nil_right, lev_nil_right]
    exact Nat.succ_le_succ h0
  | y :: ys => by
    have ih := lev_cons_mono_step p u w h ys
    rw [lev_cons_cons p u y ys, lev_cons_cons p w y ys]
    cases symEq p y with
    | true => exact h ys
    | false =>
      rw [minNat_succ_right, minNat_succ_right]
      exact minNat_mono (Nat.succ_le_succ (h (y :: ys)))
        (minNat_mono (Nat.succ_le_succ ih) (Nat.succ_le_succ (h ys)))

theorem lev_prefix_mono (pre : List Sym) (u w : List Sym)
    (h : ∀ v, lev u v ≤ lev w v + 1) :
    ∀ (v : List Sym), lev (pre ++ u) v ≤ lev (pre ++ w) v + 1 :=
  match pre with
  | [] => h
  | p :: pre' => lev_cons_mono_step p (pre' ++ u) (pre' ++ w) (lev_prefix_mono pre' u w h)

theorem lev_editStep_le {u w : List Sym} (hs : EditStep u w) (v : List Sym) :
    lev u v ≤ lev w v + 1 := by
  cases hs with
  | sub pre suf a b => exact lev_prefix_mono pre (a :: suf) (b :: suf) (lev_sub_head a b suf) v
  | del pre suf a   => exact lev_prefix_mono pre (a :: suf) suf (fun v' => (lev_left_bounds a suf v').1) v
  | ins pre suf a   => exact lev_prefix_mono pre suf (a :: suf) (fun v' => (lev_left_bounds a suf v').2) v

theorem lev_le_of_editLe : ∀ {k : Nat} {u v : List Sym}, EditLe k u v → lev u v ≤ k
  | _, u, _, EditLe.refl _ _ => by rw [lev_self u]; exact Nat.zero_le _
  | _ + 1, u, v, EditLe.step hs hrest =>
    Nat.le_trans (lev_editStep_le hs v) (Nat.succ_le_succ (lev_le_of_editLe hrest))

theorem editLe_mono {k1 k2 : Nat} {u v : List Sym} (hk : k1 ≤ k2) :
    EditLe k1 u v → EditLe k2 u v := by
  intro h
  induction h generalizing k2 with
  | refl _ u => exact EditLe.refl k2 u
  | step hs _ ih =>
    cases k2 with
    | zero => exact False.elim (no_succ_le_zero hk)
    | succ k2' => exact EditLe.step hs (ih (Nat.le_of_succ_le_succ hk))

theorem editStep_cons (x : Sym) {u w : List Sym} (h : EditStep u w) :
    EditStep (x :: u) (x :: w) := by
  cases h with
  | sub pre suf a b => exact EditStep.sub (x :: pre) suf a b
  | del pre suf a   => exact EditStep.del (x :: pre) suf a
  | ins pre suf a   => exact EditStep.ins (x :: pre) suf a

theorem editLe_cons (x : Sym) {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k (x :: u) (x :: v) := by
  induction h with
  | refl _k u => exact EditLe.refl _k (x :: u)
  | step hs _ ih => exact EditLe.step (editStep_cons x hs) ih

theorem editLe_nil_left : ∀ (v : List Sym), EditLe v.length [] v
  | [] => EditLe.refl 0 []
  | y :: ys => EditLe.step (EditStep.ins [] [] y) (editLe_cons y (editLe_nil_left ys))

theorem editLe_nil_right : ∀ (u : List Sym), EditLe u.length u []
  | [] => EditLe.refl 0 []
  | x :: xs => EditLe.step (EditStep.del [] xs x) (editLe_nil_right xs)

private theorem editLe_of_lev_le_cons (x : Sym) (xs : List Sym)
    (ih_xs : ∀ (v : List Sym) (k : Nat), lev xs v ≤ k → EditLe k xs v) :
    ∀ (v : List Sym) (k : Nat), lev (x :: xs) v ≤ k → EditLe k (x :: xs) v
  | [], k, h => editLe_mono h (editLe_nil_right (x :: xs))
  | y :: ys, k, h => by
    rw [lev_cons_cons] at h
    cases hxy : symEq x y with
    | true =>
      rw [hxy] at h
      have heq := symEq_eq hxy
      rw [heq]
      exact editLe_cons y (ih_xs ys k h)
    | false =>
      rw [hxy] at h
      cases minNat_le_or h with
      | inl hdel =>
        cases k with
        | zero => exact False.elim (no_succ_le_zero hdel)
        | succ k' => exact EditLe.step (EditStep.del [] xs x) (ih_xs (y :: ys) k' (Nat.le_of_succ_le_succ hdel))
      | inr hrest =>
        cases minNat_le_or hrest with
        | inl hins =>
          cases k with
          | zero => exact False.elim (no_succ_le_zero hins)
          | succ k' =>
            exact EditLe.step (EditStep.ins [] (x :: xs) y)
              (editLe_cons y (editLe_of_lev_le_cons x xs ih_xs ys k' (Nat.le_of_succ_le_succ hins)))
        | inr hsub =>
          cases k with
          | zero => exact False.elim (no_succ_le_zero hsub)
          | succ k' => exact EditLe.step (EditStep.sub [] xs x y) (editLe_cons y (ih_xs ys k' (Nat.le_of_succ_le_succ hsub)))

theorem editLe_of_lev_le : ∀ (u v : List Sym) (k : Nat), lev u v ≤ k → EditLe k u v
  | [], v, _, h => editLe_mono h (editLe_nil_left v)
  | x :: xs, v, k, h => editLe_of_lev_le_cons x xs (editLe_of_lev_le xs) v k h

/-! ### Part 3: Column-wise Discrete Plotkin Engine over `List Nat` -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_map_add {α : Type} (f g : α → Nat) : ∀ (xs : List α),
    sumList (xs.map fun x => f x + g x) = sumList (xs.map f) + sumList (xs.map g)
  | [] => rfl
  | x :: xs => by
    change (f x + g x) + sumList (xs.map fun z => f z + g z) =
      (f x + sumList (xs.map f)) + (g x + sumList (xs.map g))
    rw [sumList_map_add f g xs]
    rw [Nat.add_assoc (f x) (g x), Nat.add_assoc (f x) (sumList (xs.map f))]
    apply congrArg (f x + ·)
    rw [← Nat.add_assoc (g x), Nat.add_comm (g x) (sumList (xs.map f)), Nat.add_assoc]

theorem sumList_map_const {α : Type} (c : Nat) : ∀ (xs : List α),
    sumList (xs.map fun _ => c) = xs.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: xs => by
    change c + sumList (xs.map fun _ => c) = (xs.length + 1) * c
    rw [sumList_map_const c xs, Nat.succ_mul, Nat.add_comm]

theorem sumList_map_mono {α : Type} {f g : α → Nat} : ∀ (xs : List α),
    (∀ x ∈ xs, f x ≤ g x) → sumList (xs.map f) ≤ sumList (xs.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h =>
    Nat.add_le_add
      (h x (List.Mem.head xs))
      (sumList_map_mono xs (fun y hy => h y (List.Mem.tail x hy)))

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_add (f g : Nat → Nat) : ∀ (K : Nat),
    sumRange K (fun a => f a + g a) = sumRange K f + sumRange K g
  | 0 => rfl
  | k + 1 => by
    change sumRange k (fun a => f a + g a) + (f k + g k) =
      (sumRange k f + f k) + (sumRange k g + g k)
    rw [sumRange_add f g k]
    rw [Nat.add_assoc (sumRange k f), Nat.add_assoc (sumRange k f)]
    apply congrArg (sumRange k f + ·)
    rw [← Nat.add_assoc (sumRange k g), Nat.add_comm (sumRange k g) (f k), Nat.add_assoc]

theorem sumRange_const (c : Nat) : ∀ (K : Nat), sumRange K (fun _ => c) = K * c
  | 0 => (Nat.zero_mul c).symm
  | k + 1 => by
    change sumRange k (fun _ => c) + c = (k + 1) * c
    rw [sumRange_const c k, Nat.succ_mul]

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) : ∀ (K : Nat),
    sumRange K (fun a => c * f a) = c * sumRange K f
  | 0 => (Nat.mul_zero c).symm
  | k + 1 => by
    change sumRange k (fun a => c * f a) + c * f k = c * (sumRange k f + f k)
    rw [sumRange_mul_left c f k, Nat.mul_add]

theorem sumRange_mono {f g : Nat → Nat} : ∀ (K : Nat),
    (∀ a, a < K → f a ≤ g a) → sumRange K f ≤ sumRange K g
  | 0, _ => Nat.le_refl 0
  | k + 1, h =>
    Nat.add_le_add
      (sumRange_mono k (fun a ha => h a (Nat.le_succ_of_le ha)))
      (h k (Nat.le_refl (k + 1)))

theorem sumRange_indicator (x : Nat) (v : Nat → Nat) : ∀ (K : Nat),
    x < K → sumRange K (fun a => match Nat.beq a x with | true => v a | false => 0) = v x
  | 0, hx => False.elim (no_succ_le_zero hx)
  | k + 1, hx => by
    change sumRange k (fun a => match Nat.beq a x with | true => v a | false => 0) +
           (match Nat.beq k x with | true => v k | false => 0) = v x
    cases hkx : Nat.beq k x with
    | true =>
      have heq : k = x := beq_true_eq hkx
      rw [heq]
      have hzero : ∀ (m : Nat), m ≤ x →
          sumRange m (fun a => match Nat.beq a x with | true => v a | false => 0) = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ih =>
          intro hm
          change sumRange m' _ + (match Nat.beq m' x with | true => v m' | false => 0) = 0
          rw [ih (Nat.le_of_succ_le hm)]
          cases hmx : Nat.beq m' x with
          | true =>
            have hmeq : m' = x := beq_true_eq hmx
            rw [hmeq] at hm
            exact False.elim (no_succ_le_self hm)
          | false => rfl
      rw [hzero x (Nat.le_refl x), Nat.zero_add]
    | false =>
      have hlt : x < k := by
        cases nat_le_or_gt (x + 1) k with
        | inl h => exact h
        | inr h =>
          have hxk : x = k := Nat.le_antisymm (Nat.le_of_succ_le_succ hx) (Nat.le_of_succ_le_succ h)
          exact False.elim (beq_false_ne hkx hxk.symm)
      rw [Nat.add_zero]
      exact sumRange_indicator x v k hlt

def countNat (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (match Nat.beq a x with | true => 1 | false => 0) + countNat a xs

theorem sumRange_count (K : Nat) : ∀ (col : List Nat),
    (∀ x ∈ col, x < K) → sumRange K (fun a => countNat a col) = col.length
  | [], _ => by
    change sumRange K (fun _ => 0) = 0
    rw [sumRange_const, Nat.mul_zero]
  | x :: xs, h => by
    change sumRange K (fun a => (match Nat.beq a x with | true => 1 | false => 0) + countNat a xs) = xs.length + 1
    rw [sumRange_add]
    rw [sumRange_indicator x (fun _ => 1) K (h x (List.Mem.head xs))]
    rw [sumRange_count K xs (fun y hy => h y (List.Mem.tail x hy))]
    exact Nat.add_comm 1 xs.length

theorem sumList_count_eq_sumRange_mul (K : Nat) (ys : List Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < K) →
    sumList (xs.map fun x => countNat x ys) = sumRange K (fun a => countNat a xs * countNat a ys)
  | [], _ => by
    change 0 = sumRange K (fun a => 0 * countNat a ys)
    have h0 : ∀ k, sumRange k (fun a => 0 * countNat a ys) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih => change sumRange k' _ + 0 * countNat k' ys = 0; rw [ih, Nat.zero_mul]
    exact (h0 K).symm
  | x :: xs, h => by
    change countNat x ys + sumList (xs.map fun z => countNat z ys) =
      sumRange K (fun a => ((match Nat.beq a x with | true => 1 | false => 0) + countNat a xs) * countNat a ys)
    have hrw : ∀ k, sumRange k (fun a => ((match Nat.beq a x with | true => 1 | false => 0) + countNat a xs) * countNat a ys) =
        sumRange k (fun a => (match Nat.beq a x with | true => countNat a ys | false => 0) + countNat a xs * countNat a ys) := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih =>
        change sumRange k' _ + (((match Nat.beq k' x with | true => 1 | false => 0) + countNat k' xs) * countNat k' ys) =
               sumRange k' _ + ((match Nat.beq k' x with | true => countNat k' ys | false => 0) + countNat k' xs * countNat k' ys)
        rw [ih, my_add_mul]
        cases Nat.beq k' x with
        | true => rw [Nat.one_mul]
        | false => rw [Nat.zero_mul]
    rw [hrw K, sumRange_add]
    rw [sumRange_indicator x (fun a => countNat a ys) K (h x (List.Mem.head xs))]
    rw [sumList_count_eq_sumRange_mul K ys xs (fun y hy => h y (List.Mem.tail x hy))]

def disagreeCol (col : List Nat) : Nat :=
  sumList (col.map fun x => sumList (col.map fun y => match Nat.beq x y with | true => 0 | false => 1))

def agreeCol (col : List Nat) : Nat :=
  sumList (col.map fun x => countNat x col)

theorem countNat_eq_sumList (x : Nat) : ∀ (ys : List Nat),
    countNat x ys = sumList (ys.map fun y => match Nat.beq x y with | true => 1 | false => 0)
  | [] => rfl
  | y :: ys => by
    change (match Nat.beq x y with | true => 1 | false => 0) + countNat x ys =
           (match Nat.beq x y with | true => 1 | false => 0) + sumList (ys.map _)
    rw [countNat_eq_sumList x ys]

theorem disagreeCol_add_agreeCol (col : List Nat) :
    disagreeCol col + agreeCol col = col.length * col.length := by
  unfold disagreeCol agreeCol
  have h1 : sumList (col.map fun x => countNat x col) =
      sumList (col.map fun x => sumList (col.map fun y => match Nat.beq x y with | true => 1 | false => 0)) := by
    have haux : ∀ (xs : List Nat), sumList (xs.map fun x => countNat x col) =
        sumList (xs.map fun x => sumList (col.map fun y => match Nat.beq x y with | true => 1 | false => 0)) := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        change countNat x col + sumList _ = sumList _ + sumList _
        rw [countNat_eq_sumList x col, ih]
    exact haux col
  rw [h1, ← sumList_map_add]
  have h2 : ∀ (xs : List Nat),
      sumList (xs.map fun x =>
        sumList (col.map fun y => match Nat.beq x y with | true => 0 | false => 1) +
        sumList (col.map fun y => match Nat.beq x y with | true => 1 | false => 0)) =
      xs.length * col.length := by
    intro xs; induction xs with
    | nil => exact (Nat.zero_mul col.length).symm
    | cons x xs ih =>
      change (sumList _ + sumList _) + sumList _ = (xs.length + 1) * col.length
      rw [← sumList_map_add]
      have hrow : ∀ (ys : List Nat),
          sumList (ys.map fun y =>
            (match Nat.beq x y with | true => 0 | false => 1) +
            (match Nat.beq x y with | true => 1 | false => 0)) = ys.length := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ihy =>
          change ((match Nat.beq x y with | true => 0 | false => 1) +
                  (match Nat.beq x y with | true => 1 | false => 0)) + sumList _ = ys.length + 1
          rw [ihy]
          cases Nat.beq x y with
          | true => exact Nat.add_comm 1 ys.length
          | false => exact Nat.add_comm 1 ys.length
      rw [hrow col, ih, Nat.succ_mul, Nat.add_comm]
  exact h2 col

/-- Single-column discrete Plotkin bound over an alphabet of size `K`, for any integer slope `b`. -/
theorem column_plotkin_bound (K b : Nat) (col : List Nat) (h : ∀ x ∈ col, x < K) :
    disagreeCol col + (2 * b + 1) * col.length ≤ col.length * col.length + K * (b * (b + 1)) := by
  have hconv : sumRange K (fun a => (2 * b + 1) * countNat a col) ≤
      sumRange K (fun a => countNat a col * countNat a col + b * (b + 1)) :=
    sumRange_mono K (fun a _ => convex_sq (countNat a col) b)
  rw [sumRange_mul_left, sumRange_count K col h] at hconv
  rw [sumRange_add, sumRange_const] at hconv
  have hagree : agreeCol col = sumRange K (fun a => countNat a col * countNat a col) :=
    sumList_count_eq_sumRange_mul K col col h
  rw [← hagree] at hconv
  have hadd := Nat.add_le_add_left hconv (disagreeCol col)
  rw [← Nat.add_assoc (disagreeCol col) (agreeCol col), disagreeCol_add_agreeCol col] at hadd
  exact hadd

/-! ### Part 4: Matrix-level Hamming sum & padded edit-distance bridge -/

def natHamming : List Nat → List Nat → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: xs, b :: ys => (match Nat.beq a b with | true => 0 | false => 1) + natHamming xs ys

def pairSumHamming (M : List (List Nat)) : Nat :=
  sumList (M.map fun u => sumList (M.map fun v => natHamming u v))

def matHeads (M : List (List Nat)) : List Nat :=
  M.map fun r => match r with | a :: _ => a | [] => 0

def matTails (M : List (List Nat)) : List (List Nat) :=
  M.map fun r => match r with | _ :: t => t | [] => []

theorem matHeads_length (M : List (List Nat)) : (matHeads M).length = M.length := my_length_map _ _
theorem matTails_length (M : List (List Nat)) : (matTails M).length = M.length := my_length_map _ _

theorem pairSumHamming_nil_cols : ∀ (M : List (List Nat)),
    (∀ r ∈ M, r.length = 0) → pairSumHamming M = 0 := by
  intro M hM
  unfold pairSumHamming
  have houter : ∀ (xs : List (List Nat)), (∀ r ∈ xs, r.length = 0) →
      sumList (xs.map fun u => sumList (M.map fun v => natHamming u v)) = 0 := by
    intro xs hxs; induction xs with
    | nil => rfl
    | cons u xs ih =>
      change sumList (M.map fun v => natHamming u v) + sumList _ = 0
      have hu : u = [] := by
        have hl := hxs u (List.Mem.head xs)
        cases u with | nil => rfl | cons _ _ => exact False.elim (Nat.noConfusion hl)
      have hinner : ∀ (ys : List (List Nat)), sumList (ys.map fun v => natHamming [] v) = 0 := by
        intro ys; induction ys with
        | nil => rfl
        | cons v ys ihy =>
          change natHamming [] v + sumList _ = 0
          cases v with
          | nil => change 0 + sumList _ = 0; rw [Nat.zero_add]; exact ihy
          | cons _ _ => change 0 + sumList _ = 0; rw [Nat.zero_add]; exact ihy
      rw [hu, hinner M, Nat.zero_add]
      exact ih (fun r hr => hxs r (List.Mem.tail u hr))
  exact houter M hM

private theorem add_four_swap (x y z w : Nat) : (x + y) + (z + w) = (x + z) + (y + w) := by
  rw [Nat.add_assoc x y (z + w), Nat.add_assoc x z (y + w)]
  apply congrArg (x + ·)
  rw [← Nat.add_assoc y z w, Nat.add_comm y z, Nat.add_assoc z y w]

theorem pairSumHamming_peel (M : List (List Nat)) (hnonempty : ∀ r ∈ M, 1 ≤ r.length) :
    pairSumHamming M = disagreeCol (matHeads M) + pairSumHamming (matTails M) := by
  unfold pairSumHamming disagreeCol matHeads matTails
  have hmap_inner : ∀ (u : List Nat) (hu : 1 ≤ u.length) (ys : List (List Nat)) (hys : ∀ v ∈ ys, 1 ≤ v.length),
      sumList (ys.map fun v => natHamming u v) =
        sumList ((ys.map fun r => match r with | a :: _ => a | [] => 0).map
          fun y => match Nat.beq (match u with | a :: _ => a | [] => 0) y with | true => 0 | false => 1) +
        sumList ((ys.map fun r => match r with | _ :: t => t | [] => []).map
          fun t => natHamming (match u with | _ :: ut => ut | [] => []) t) := by
    intro u hu ys
    induction ys with
    | nil => intro _; rfl
    | cons v ys ih =>
      intro hys
      have hv := hys v (List.Mem.head ys)
      cases u with
      | nil => exact False.elim (no_succ_le_zero hu)
      | cons a ut =>
        cases v with
        | nil => exact False.elim (no_succ_le_zero hv)
        | cons b vt =>
          change ((match Nat.beq a b with | true => 0 | false => 1) + natHamming ut vt) + sumList _ =
                 ((match Nat.beq a b with | true => 0 | false => 1) + sumList _) + (natHamming ut vt + sumList _)
          rw [ih (fun w hw => hys w (List.Mem.tail (b :: vt) hw))]
          exact add_four_swap _ _ _ _
  have houter : ∀ (xs : List (List Nat)), (∀ r ∈ xs, 1 ≤ r.length) →
      sumList (xs.map fun u => sumList (M.map fun v => natHamming u v)) =
        sumList ((xs.map fun r => match r with | a :: _ => a | [] => 0).map
          fun x => sumList ((M.map fun r => match r with | a :: _ => a | [] => 0).map
            fun y => match Nat.beq x y with | true => 0 | false => 1)) +
        sumList ((xs.map fun r => match r with | _ :: t => t | [] => []).map
          fun ut => sumList ((M.map fun r => match r with | _ :: t => t | [] => []).map
            fun vt => natHamming ut vt)) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons u xs ih =>
      intro hxs
      have hu := hxs u (List.Mem.head xs)
      change sumList (M.map fun v => natHamming u v) + sumList _ =
             (sumList _ + sumList _) + (sumList _ + sumList _)
      rw [hmap_inner u hu M hnonempty]
      rw [ih (fun r hr => hxs r (List.Mem.tail u hr))]
      exact add_four_swap _ _ _ _
  exact houter M hnonempty

/-- Uniform-alphabet matrix Plotkin bound: `n` columns, each entry `< K`. -/
theorem matrix_plotkin_uniform (K b : Nat) : ∀ (n : Nat) (M : List (List Nat)),
    (∀ r ∈ M, r.length = n ∧ ∀ x ∈ r, x < K) →
    pairSumHamming M + n * ((2 * b + 1) * M.length) ≤ n * (M.length * M.length + K * (b * (b + 1)))
  | 0, M, hM => by
    rw [pairSumHamming_nil_cols M (fun r hr => (hM r hr).1)]
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | n + 1, M, hM => by
    have hne : ∀ r ∈ M, 1 ≤ r.length := fun r hr => by
      rw [(hM r hr).1]; exact Nat.succ_le_succ (Nat.zero_le n)
    rw [pairSumHamming_peel M hne]
    have hhead : ∀ x ∈ matHeads M, x < K := by
      intro x hx
      unfold matHeads at hx
      have hmem : ∀ (xs : List (List Nat)),
          (∀ r ∈ xs, r.length = n + 1 ∧ ∀ z ∈ r, z < K) →
          x ∈ xs.map (fun r => match r with | a :: _ => a | [] => 0) → x < K := by
        intro xs; induction xs with
        | nil => intro _ hm; exact nomatch hm
        | cons r xs ih =>
          intro hxs hm
          cases hm with
          | head =>
            have hr := hxs r (List.Mem.head xs)
            cases r with
            | nil => exact False.elim (Nat.noConfusion hr.1)
            | cons a t => exact hr.2 a (List.Mem.head t)
          | tail _ hm' => exact ih (fun w hw => hxs w (List.Mem.tail r hw)) hm'
      exact hmem M hM hx
    have htail : ∀ r ∈ matTails M, r.length = n ∧ ∀ x ∈ r, x < K := by
      intro r hr
      unfold matTails at hr
      have hmem : ∀ (xs : List (List Nat)),
          (∀ w ∈ xs, w.length = n + 1 ∧ ∀ z ∈ w, z < K) →
          r ∈ xs.map (fun w => match w with | _ :: t => t | [] => []) →
          r.length = n ∧ ∀ x ∈ r, x < K := by
        intro xs; induction xs with
        | nil => intro _ hm; exact nomatch hm
        | cons w xs ih =>
          intro hxs hm
          cases hm with
          | head =>
            have hw := hxs w (List.Mem.head xs)
            cases w with
            | nil => exact False.elim (Nat.noConfusion hw.1)
            | cons a t => exact ⟨Nat.succ.inj hw.1, fun x hx => hw.2 x (List.Mem.tail a hx)⟩
          | tail _ hm' => exact ih (fun w' hw' => hxs w' (List.Mem.tail w hw')) hm'
      exact hmem M hM hr
    have hcol := column_plotkin_bound K b (matHeads M) hhead
    rw [matHeads_length] at hcol
    have ih := matrix_plotkin_uniform K b n (matTails M) htail
    rw [matTails_length] at ih
    have hsum := Nat.add_le_add ih hcol
    rw [Nat.succ_mul n ((2 * b + 1) * M.length), Nat.succ_mul n (M.length * M.length + K * (b * (b + 1)))]
    have hlhs : disagreeCol (matHeads M) + pairSumHamming (matTails M) + (n * ((2 * b + 1) * M.length) + (2 * b + 1) * M.length) =
        (pairSumHamming (matTails M) + n * ((2 * b + 1) * M.length)) + (disagreeCol (matHeads M) + (2 * b + 1) * M.length) := by
      rw [Nat.add_comm (disagreeCol (matHeads M)) (pairSumHamming (matTails M))]
      rw [Nat.add_assoc (pairSumHamming (matTails M)), Nat.add_assoc (pairSumHamming (matTails M))]
      apply congrArg (pairSumHamming (matTails M) + ·)
      rw [← Nat.add_assoc (disagreeCol (matHeads M)), Nat.add_comm (disagreeCol (matHeads M)), Nat.add_assoc]
    rw [hlhs]
    exact hsum

/-- Mixed-alphabet matrix Plotkin bound: `d` prefix columns `< K1`, followed by `t` tail columns `< K2`. -/
theorem matrix_plotkin_mixed (K1 K2 b1 b2 : Nat) : ∀ (d t : Nat) (M : List (List Nat)),
    (∀ r ∈ M, r.length = d + t ∧
      (∀ (i : Nat) (hi : i < r.length), i < d → r[i] < K1) ∧
      (∀ x ∈ r, x < K2)) →
    pairSumHamming M + d * ((2 * b1 + 1) * M.length) + t * ((2 * b2 + 1) * M.length) ≤
      d * (M.length * M.length + K1 * (b1 * (b1 + 1))) + t * (M.length * M.length + K2 * (b2 * (b2 + 1)))
  | 0, t, M, hM => by
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    exact matrix_plotkin_uniform K2 b2 t M (fun r hr => by
      have h := hM r hr
      rw [Nat.zero_add] at h
      exact ⟨h.1, h.2.2⟩)
  | d + 1, t, M, hM => by
    have hne : ∀ r ∈ M, 1 ≤ r.length := fun r hr => by
      rw [(hM r hr).1, Nat.succ_add]; exact Nat.succ_le_succ (Nat.zero_le (d + t))
    rw [pairSumHamming_peel M hne]
    have hhead : ∀ x ∈ matHeads M, x < K1 := by
      intro x hx
      unfold matHeads at hx
      have hmem : ∀ (xs : List (List Nat)),
          (∀ r ∈ xs, r.length = d + 1 + t ∧ (∀ (i : Nat) (hi : i < r.length), i < d + 1 → r[i] < K1) ∧ ∀ z ∈ r, z < K2) →
          x ∈ xs.map (fun r => match r with | a :: _ => a | [] => 0) → x < K1 := by
        intro xs; induction xs with
        | nil => intro _ hm; exact nomatch hm
        | cons r xs ih =>
          intro hxs hm
          cases hm with
          | head =>
            have hr := hxs r (List.Mem.head xs)
            cases r with
            | nil => rw [Nat.succ_add] at hr; exact False.elim (Nat.noConfusion hr.1)
            | cons a rest =>
              exact hr.2.1 0 (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le d))
          | tail _ hm' => exact ih (fun w hw => hxs w (List.Mem.tail r hw)) hm'
      exact hmem M hM hx
    have htail : ∀ r ∈ matTails M, r.length = d + t ∧
        (∀ (i : Nat) (hi : i < r.length), i < d → r[i] < K1) ∧ (∀ x ∈ r, x < K2) := by
      intro r hr
      unfold matTails at hr
      have hmem : ∀ (xs : List (List Nat)),
          (∀ w ∈ xs, w.length = d + 1 + t ∧ (∀ (i : Nat) (hi : i < w.length), i < d + 1 → w[i] < K1) ∧ ∀ z ∈ w, z < K2) →
          r ∈ xs.map (fun w => match w with | _ :: rest => rest | [] => []) →
          r.length = d + t ∧ (∀ (i : Nat) (hi : i < r.length), i < d → r[i] < K1) ∧ ∀ x ∈ r, x < K2 := by
        intro xs; induction xs with
        | nil => intro _ hm; exact nomatch hm
        | cons w xs ih =>
          intro hxs hm
          cases hm with
          | head =>
            have hw := hxs w (List.Mem.head xs)
            cases w with
            | nil => rw [Nat.succ_add] at hw; exact False.elim (Nat.noConfusion hw.1)
            | cons a rest =>
              refine ⟨?_, ?_, ?_⟩
              · rw [Nat.succ_add] at hw; exact Nat.succ.inj hw.1
              · intro i hi hid
                exact hw.2.1 (i + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hid)
              · intro x hx; exact hw.2.2 x (List.Mem.tail a hx)
          | tail _ hm' => exact ih (fun w' hw' => hxs w' (List.Mem.tail w hw')) hm'
      exact hmem M hM hr
    have hcol := column_plotkin_bound K1 b1 (matHeads M) hhead
    rw [matHeads_length] at hcol
    have ih := matrix_plotkin_mixed K1 K2 b1 b2 d t (matTails M) htail
    rw [matTails_length] at ih
    have hsum := Nat.add_le_add ih hcol
    rw [Nat.succ_mul d ((2 * b1 + 1) * M.length), Nat.succ_mul d (M.length * M.length + K1 * (b1 * (b1 + 1)))]
    have hlhs : disagreeCol (matHeads M) + pairSumHamming (matTails M) +
        (d * ((2 * b1 + 1) * M.length) + (2 * b1 + 1) * M.length) + t * ((2 * b2 + 1) * M.length) =
        (pairSumHamming (matTails M) + d * ((2 * b1 + 1) * M.length) + t * ((2 * b2 + 1) * M.length)) +
        (disagreeCol (matHeads M) + (2 * b1 + 1) * M.length) := by
      have hA : disagreeCol (matHeads M) + pairSumHamming (matTails M) +
          (d * ((2 * b1 + 1) * M.length) + (2 * b1 + 1) * M.length) =
          (pairSumHamming (matTails M) + d * ((2 * b1 + 1) * M.length)) +
          (disagreeCol (matHeads M) + (2 * b1 + 1) * M.length) := by
        rw [Nat.add_comm (disagreeCol (matHeads M)) (pairSumHamming (matTails M))]
        rw [Nat.add_assoc (pairSumHamming (matTails M)), Nat.add_assoc (pairSumHamming (matTails M))]
        apply congrArg (pairSumHamming (matTails M) + ·)
        rw [← Nat.add_assoc (disagreeCol (matHeads M)), Nat.add_comm (disagreeCol (matHeads M)), Nat.add_assoc]
      rw [hA, Nat.add_assoc, Nat.add_comm (disagreeCol (matHeads M) + (2 * b1 + 1) * M.length), ← Nat.add_assoc]
    have hrhs : d * (M.length * M.length + K1 * (b1 * (b1 + 1))) + (M.length * M.length + K1 * (b1 * (b1 + 1))) +
        t * (M.length * M.length + K2 * (b2 * (b2 + 1))) =
        (d * (M.length * M.length + K1 * (b1 * (b1 + 1))) + t * (M.length * M.length + K2 * (b2 * (b2 + 1)))) +
        (M.length * M.length + K1 * (b1 * (b1 + 1))) := by
      rw [Nat.add_assoc, Nat.add_comm (M.length * M.length + K1 * (b1 * (b1 + 1))), ← Nat.add_assoc]
    rw [hlhs, hrhs]
    exact hsum

/-! ### Part 5: Padded Hamming distance bounds Levenshtein edit distance -/

def padWord (q n : Nat) (w : List Sym) : List Nat :=
  w.map symVal ++ List.replicate (n - w.length) q

theorem padWord_length (q n : Nat) (w : List Sym) (hw : w.length ≤ n) :
    (padWord q n w).length = n := by
  unfold padWord
  rw [my_length_append, my_length_map, my_length_replicate]
  exact my_add_sub_of_le hw

theorem padWord_zero (q : Nat) : padWord q 0 [] = [] := rfl

theorem padWord_succ_nil (q n : Nat) : padWord q (n + 1) [] = q :: padWord q n [] := by
  unfold padWord
  change List.replicate (n + 1) q = q :: List.replicate n q
  rfl

theorem padWord_succ_cons (q n : Nat) (a : Sym) (xs : List Sym) :
    padWord q (n + 1) (a :: xs) = symVal a :: padWord q n xs := by
  unfold padWord
  change symVal a :: (xs.map symVal ++ List.replicate (n + 1 - (xs.length + 1)) q) =
         symVal a :: (xs.map symVal ++ List.replicate (n - xs.length) q)
  rw [Nat.succ_sub_succ]

theorem editLe_natHamming_pad (q : Nat) : ∀ (n : Nat) (u v : List Sym),
    u.length ≤ n → v.length ≤ n →
    (∀ s ∈ u, symVal s < q) → (∀ s ∈ v, symVal s < q) →
    EditLe (natHamming (padWord q n u) (padWord q n v)) u v
  | 0, u, v, hu, hv, _, _ => by
    cases u with
    | nil =>
      cases v with
      | nil => exact EditLe.refl 0 []
      | cons _ _ => exact False.elim (no_succ_le_zero hv)
    | cons _ _ => exact False.elim (no_succ_le_zero hu)
  | n + 1, [], [], _, _, _, _ => by
    rw [padWord_succ_nil]
    change EditLe ((match Nat.beq q q with | true => 0 | false => 1) + natHamming (padWord q n []) (padWord q n [])) [] []
    exact EditLe.refl _ []
  | n + 1, [], b :: ys, _, hv, _, hqv => by
    rw [padWord_succ_nil, padWord_succ_cons]
    have hne : Nat.beq q (symVal b) = false := by
      cases h : Nat.beq q (symVal b) with
      | false => rfl
      | true =>
        have heq := beq_true_eq h
        have hlt := hqv b (List.Mem.head ys)
        rw [← heq] at hlt
        exact False.elim (no_succ_le_self hlt)
    change EditLe ((match Nat.beq q (symVal b) with | true => 0 | false => 1) + natHamming (padWord q n []) (padWord q n ys)) [] (b :: ys)
    rw [hne, Nat.add_comm 1]
    have ih := editLe_natHamming_pad q n [] ys (Nat.zero_le n) (Nat.le_of_succ_le_succ hv)
      (fun _ h => nomatch h) (fun s hs => hqv s (List.Mem.tail b hs))
    exact EditLe.step (EditStep.ins [] [] b) (editLe_cons b ih)
  | n + 1, a :: xs, [], hu, _, hqu, _ => by
    rw [padWord_succ_cons, padWord_succ_nil]
    have hne : Nat.beq (symVal a) q = false := by
      cases h : Nat.beq (symVal a) q with
      | false => rfl
      | true =>
        have heq := beq_true_eq h
        have hlt := hqu a (List.Mem.head xs)
        rw [heq] at hlt
        exact False.elim (no_succ_le_self hlt)
    change EditLe ((match Nat.beq (symVal a) q with | true => 0 | false => 1) + natHamming (padWord q n xs) (padWord q n [])) (a :: xs) []
    rw [hne, Nat.add_comm 1]
    have ih := editLe_natHamming_pad q n xs [] (Nat.le_of_succ_le_succ hu) (Nat.zero_le n)
      (fun s hs => hqu s (List.Mem.tail a hs)) (fun _ h => nomatch h)
    exact EditLe.step (EditStep.del [] xs a) ih
  | n + 1, a :: xs, b :: ys, hu, hv, hqu, hqv => by
    rw [padWord_succ_cons, padWord_succ_cons]
    change EditLe ((match Nat.beq (symVal a) (symVal b) with | true => 0 | false => 1) + natHamming (padWord q n xs) (padWord q n ys)) (a :: xs) (b :: ys)
    have ih := editLe_natHamming_pad q n xs ys (Nat.le_of_succ_le_succ hu) (Nat.le_of_succ_le_succ hv)
      (fun s hs => hqu s (List.Mem.tail a hs)) (fun s hs => hqv s (List.Mem.tail b hs))
    cases h : Nat.beq (symVal a) (symVal b) with
    | true =>
      have hab : a = b := symVal_inj (beq_true_eq h)
      rw [Nat.zero_add, hab]
      exact editLe_cons b ih
    | false =>
      rw [Nat.add_comm 1]
      exact EditLe.step (EditStep.sub [] xs a b) (editLe_cons b ih)

theorem padWord_mem_lt (q n : Nat) (w : List Sym) (hq : ∀ s ∈ w, symVal s < q) :
    ∀ x ∈ padWord q n w, x < q + 1 := by
  intro x hx
  unfold padWord at hx
  have hmem : ∀ (xs ys : List Nat), x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
    intro xs ys; induction xs with
    | nil => intro hm; exact Or.inr hm
    | cons a xs ih =>
      intro hm; cases hm with
      | head => exact Or.inl (List.Mem.head xs)
      | tail _ hm' =>
        cases ih hm' with
        | inl h1 => exact Or.inl (List.Mem.tail a h1)
        | inr h2 => exact Or.inr h2
  cases hmem _ _ hx with
  | inl h1 =>
    have hmap : ∀ (ws : List Sym), (∀ s ∈ ws, symVal s < q) → x ∈ ws.map symVal → x < q := by
      intro ws; induction ws with
      | nil => intro _ hm; exact nomatch hm
      | cons s ws ih =>
        intro hws hm; cases hm with
        | head => exact hws s (List.Mem.head ws)
        | tail _ hm' => exact ih (fun s' hs' => hws s' (List.Mem.tail s hs')) hm'
    exact Nat.le_succ_of_le (hmap w hq h1)
  | inr h2 =>
    have hrep : ∀ (k : Nat), x ∈ List.replicate k q → x = q := by
      intro k; induction k with
      | zero => intro hm; exact nomatch hm
      | succ k' ih =>
        intro hm; cases hm with
        | head => rfl
        | tail _ hm' => exact ih hm'
    rw [hrep _ h2]
    exact Nat.le_refl (q + 1)

theorem padWord_prefix_lt (q n : Nat) (w : List Sym) (hq : ∀ s ∈ w, symVal s < q) :
    ∀ (i : Nat) (hi : i < (padWord q n w).length), i < w.length → (padWord q n w)[i] < q := by
  have hgen : ∀ (ws : List Sym) (suf : List Nat) (i : Nat) (hi : i < (ws.map symVal ++ suf).length),
      (∀ s ∈ ws, symVal s < q) → i < ws.length → (ws.map symVal ++ suf)[i] < q := by
    intro ws; induction ws with
    | nil => intro _ _ _ _ hlt; exact False.elim (no_succ_le_zero hlt)
    | cons s ws ih =>
      intro suf i hi hws hlt
      cases i with
      | zero => exact hws s (List.Mem.head ws)
      | succ i' =>
        exact ih suf i' (Nat.le_of_succ_le_succ hi) (fun s' hs' => hws s' (List.Mem.tail s hs')) (Nat.le_of_succ_le_succ hlt)
  intro i hi hlt
  exact hgen w (List.replicate (n - w.length) q) i hi hq hlt

/-! ### Part 6: Pairwise lower bound for codes (`m * (m - 1) * d ≤ pairSumHamming`) -/

private theorem sumList_ge_except_one {α : Type} (f : α → Nat) (d : Nat) :
    ∀ (xs : List α) (i : Nat), i < xs.length →
      (∀ (j : Nat) (hj : j < xs.length), j ≠ i → d ≤ f xs[j]) →
      (xs.length - 1) * d ≤ sumList (xs.map f)
  | [], _, hi, _ => False.elim (no_succ_le_zero hi)
  | x :: xs, 0, _, h => by
    change xs.length * d ≤ f x + sumList (xs.map f)
    have hrest : xs.length * d ≤ sumList (xs.map f) := by
      have hall : ∀ (ys : List α), (∀ (j : Nat) (hj : j < ys.length), d ≤ f ys[j]) → ys.length * d ≤ sumList (ys.map f) := by
        intro ys; induction ys with
        | nil => intro _; change 0 * d ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
        | cons y ys ih =>
          intro hys
          change (ys.length + 1) * d ≤ f y + sumList (ys.map f)
          rw [Nat.succ_mul, Nat.add_comm]
          exact Nat.add_le_add (hys 0 (Nat.succ_le_succ (Nat.zero_le _)))
            (ih (fun j hj => hys (j + 1) (Nat.succ_le_succ hj)))
      exact hall xs (fun j hj => h (j + 1) (Nat.succ_le_succ hj) (fun h0 => Nat.noConfusion h0))
    exact Nat.le_trans hrest (Nat.le_add_left _ _)
  | x :: xs, i + 1, hi, h => by
    have hi' : i < xs.length := Nat.le_of_succ_le_succ hi
    have hne : 0 ≠ i + 1 := fun h0 => Nat.noConfusion h0
    have h0 : d ≤ f x := h 0 (Nat.succ_le_succ (Nat.zero_le _)) hne
    have ih := sumList_ge_except_one f d xs i hi' (fun j hj hji =>
      h (j + 1) (Nat.succ_le_succ hj) (fun heq => hji (Nat.succ.inj heq)))
    have hlen : xs.length = (xs.length - 1) + 1 := by
      cases xs with
      | nil => exact False.elim (no_succ_le_zero hi')
      | cons _ _ => rfl
    change xs.length * d ≤ f x + sumList (xs.map f)
    rw [hlen, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add h0 ih

theorem pairSumHamming_lower_of_sep (q n d : Nat) (hd : 1 ≤ d) (C : List (List Sym))
    (hbounds : ∀ w ∈ C, w.length ≤ n ∧ ∀ s ∈ w, symVal s < q)
    (hsep : ∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length), i ≠ j → ¬ EditLe (d - 1) C[i] C[j]) :
    C.length * (C.length - 1) * d ≤ pairSumHamming (C.map (padWord q n)) := by
  unfold pairSumHamming
  have hrow : ∀ (i : Nat) (hi : i < C.length),
      (C.length - 1) * d ≤ sumList ((C.map (padWord q n)).map fun v => natHamming (padWord q n C[i]) v) := by
    intro i hi
    have hmap_len : (C.map (padWord q n)).length = C.length := my_length_map _ _
    have hi' : i < (C.map (padWord q n)).length := by rw [hmap_len]; exact hi
    have hle := sumList_ge_except_one (fun v => natHamming (padWord q n C[i]) v) d (C.map (padWord q n)) i hi' (by
      intro j hj hji
      have hjC : j < C.length := by rw [← hmap_len]; exact hj
      have hget : (C.map (padWord q n))[j] = padWord q n C[j] := my_getElem_map (padWord q n) C j hj hjC
      rw [hget]
      have hbi := hbounds C[i] (List.getElem_mem hi)
      have hbj := hbounds C[j] (List.getElem_mem hjC)
      have hed := editLe_natHamming_pad q n C[i] C[j] hbi.1 hbj.1 hbi.2 hbj.2
      cases nat_le_or_gt (natHamming (padWord q n C[i]) (padWord q n C[j])) (d - 1) with
      | inl hsmall =>
        exact False.elim (hsep i j hi hjC (fun heq => hji heq.symm) (editLe_mono hsmall hed))
      | inr hbig =>
        have hsub : (d - 1) + 1 = d := my_sub_add_cancel hd
        rw [hsub] at hbig
        exact hbig)
    rw [hmap_len] at hle
    exact hle
  have houter : ∀ (k : Nat) (hk : k ≤ C.length) (xs : List (List Sym)),
      xs.length = k →
      (∀ (idx : Nat) (hidx : idx < xs.length), ∃ (i : Nat) (hi : i < C.length), xs[idx] = C[i]) →
      k * ((C.length - 1) * d) ≤ sumList ((xs.map (padWord q n)).map fun u => sumList ((C.map (padWord q n)).map fun v => natHamming u v)) := by
    intro k; induction k with
    | zero =>
      intro _ xs hlen _
      rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ k' ih =>
      intro hk xs hlen hmem
      cases xs with
      | nil => exact False.elim (Nat.noConfusion hlen)
      | cons u xs' =>
        have h0 := hmem 0 (Nat.succ_le_succ (Nat.zero_le _))
        match h0 with
        | ⟨i, hi, hu⟩ =>
          change (k' + 1) * ((C.length - 1) * d) ≤
            sumList ((C.map (padWord q n)).map fun v => natHamming (padWord q n u) v) + sumList _
          have hu' : u = C[i] := hu
          rw [Nat.succ_mul, Nat.add_comm, hu']
          exact Nat.add_le_add (hrow i hi)
            (ih (Nat.le_of_succ_le hk) xs' (Nat.succ.inj hlen) (fun idx hidx => hmem (idx + 1) (Nat.succ_le_succ hidx)))
  have hres := houter C.length (Nat.le_refl _) C rfl (fun idx hidx => ⟨idx, hidx, rfl⟩)
  rw [my_mul_assoc]
  exact hres

/-! ### Part 7: Master Theorem 1 (Fixed-Length Integer Plotkin) -/

theorem fixed_integer_plotkin : AletheiaSpec.FixedIntegerPlotkinProp := by
  intro q n d m b C hd hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  have hlow := pairSumHamming_lower_of_sep q n d hd C
    (fun w hw => ⟨Nat.le_of_eq (hbounds w hw).1, (hbounds w hw).2⟩) hsep
  have hmat : ∀ r ∈ C.map (padWord q n), r.length = n ∧ ∀ x ∈ r, x < q := by
    intro r hr
    have hmem : ∀ (xs : List (List Sym)),
        (∀ w ∈ xs, w.length = n ∧ ∀ s ∈ w, symVal s < q) →
        r ∈ xs.map (padWord q n) → r.length = n ∧ ∀ x ∈ r, x < q := by
      intro xs; induction xs with
      | nil => intro _ hm; exact nomatch hm
      | cons w xs ih =>
        intro hxs hm; cases hm with
        | head =>
          have hw := hxs w (List.Mem.head xs)
          have hpw : padWord q n w = w.map symVal := by
            unfold padWord
            rw [hw.1, Nat.sub_self]
            exact my_append_nil _
          rw [hpw]
          refine ⟨by rw [my_length_map, hw.1], ?_⟩
          intro x hx
          have hm2 : ∀ (ws : List Sym), (∀ s ∈ ws, symVal s < q) → x ∈ ws.map symVal → x < q := by
            intro ws; induction ws with
            | nil => intro _ h2; exact nomatch h2
            | cons s ws ih2 =>
              intro hws h2; cases h2 with
              | head => exact hws s (List.Mem.head ws)
              | tail _ h2' => exact ih2 (fun s' hs' => hws s' (List.Mem.tail s hs')) h2'
          exact hm2 w hw.2 hx
        | tail _ hm' => exact ih (fun w' hw' => hxs w' (List.Mem.tail w hw')) hm'
    exact hmem C hbounds hr
  have hup := matrix_plotkin_uniform q b n (C.map (padWord q n)) hmat
  rw [my_length_map, hlen, ← my_mul_assoc q b (b + 1)] at hup
  rw [hlen] at hlow
  exact Nat.le_trans (Nat.add_le_add_right hlow _) hup

/-- Helper: taking the first `k` words of a valid fixed code preserves validity. -/
theorem validFixed_take {q n d m k : Nat} {C : List (List Sym)} (hk : k ≤ m)
    (hC : ValidFixedEditCode q n d m C) : ValidFixedEditCode q n d k (C.take k) := by
  rcases hC with ⟨hlen, hbounds, hsep⟩
  have htlen : (C.take k).length = k := my_length_take_eq k C (by rw [hlen]; exact hk)
  refine ⟨htlen, ?_, ?_⟩
  · intro w hw
    exact hbounds w (List.mem_of_mem_take hw)
  · intro i j hi hj hij
    have hiC : i < C.length := Nat.lt_of_lt_of_le hi (by rw [htlen, hlen]; exact hk)
    have hjC : j < C.length := Nat.lt_of_lt_of_le hj (by rw [htlen, hlen]; exact hk)
    rw [my_getElem_take k C i hi hiC, my_getElem_take k C j hj hjC]
    exact hsep i j hiC hjC hij

/-- Helper: if integer Plotkin rejects size `k + 1` (with witness slope `b`), then `E_q(n, d) ≤ k`. -/
theorem upper_fixed_of_plotkin (q n d k b : Nat) (hd : 1 ≤ d)
    (hbad : Nat.ble ((k + 1) * k * d + n * ((2 * b + 1) * (k + 1))) (n * ((k + 1) * (k + 1) + q * b * (b + 1))) = false) :
    UpperFixedEditBound q n d k := by
  intro C m hC
  cases nat_le_or_gt m k with
  | inl hle => exact hle
  | inr hgt =>
    have hsub := validFixed_take hgt hC
    have hplot := fixed_integer_plotkin q n d (k + 1) b (C.take (k + 1)) hd hsub
    exact False.elim (not_le_of_ble_false hbad hplot)

/-! ### Part 8: Master Theorem 2 (Variable-Length Split-Prefix Edit-Metric Plotkin) -/

def maxNat (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

theorem maxNat_le {a b k : Nat} (ha : a ≤ k) (hb : b ≤ k) : maxNat a b ≤ k := by
  unfold maxNat
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

theorem maxNat_succ (a b : Nat) : maxNat (a + 1) (b + 1) = maxNat a b + 1 := by
  unfold maxNat
  change (match Nat.ble a b with | true => b + 1 | false => a + 1) =
         (match Nat.ble a b with | true => b | false => a) + 1
  cases Nat.ble a b with
  | true => rfl
  | false => rfl

/-- Any two words are at Levenshtein distance at most `max(|u|, |v|)`. -/
theorem editLe_max_len : ∀ (u v : List Sym), EditLe (maxNat u.length v.length) u v
  | [], v => editLe_nil_left v
  | a :: xs, [] => editLe_nil_right (a :: xs)
  | a :: xs, b :: ys => by
    change EditLe (maxNat (xs.length + 1) (ys.length + 1)) (a :: xs) (b :: ys)
    rw [maxNat_succ]
    exact EditLe.step (EditStep.sub [] xs a b) (editLe_cons b (editLe_max_len xs ys))

/-- Filter sublists preserve separation: any pair of distinct indices in `C.filter p` maps to distinct indices in `C`. -/
private theorem filter_sep_preserve {α : Type} (p : α → Bool) (R : α → α → Prop) :
    ∀ (C : List α),
      (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length), i ≠ j → R C[i] C[j]) →
      (∀ (i j : Nat) (hi : i < (C.filter p).length) (hj : j < (C.filter p).length), i ≠ j → R (C.filter p)[i] (C.filter p)[j])
  | [], _ => fun _ _ hi _ _ => False.elim (no_succ_le_zero hi)
  | x :: xs, hsep => by
    have htail : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → R xs[i] xs[j] :=
      fun i j hi hj hij => hsep (i + 1) (j + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hj) (fun heq => hij (Nat.succ.inj heq))
    have ih := filter_sep_preserve p R xs htail
    have hmem_idx : ∀ (ys : List α) (k : Nat) (hk : k < (ys.filter p).length),
        ∃ (idx : Nat) (hidx : idx < ys.length), (ys.filter p)[k] = ys[idx] := by
      intro ys; induction ys with
      | nil => intro _ hk; exact False.elim (no_succ_le_zero hk)
      | cons y ys ihy =>
        intro k hk
        cases hpy : p y with
        | false =>
          have hk' : k < (ys.filter p).length := by
            simp only [List.filter, hpy] at hk; exact hk
          match ihy k hk' with
          | ⟨idx, hidx, heq⟩ =>
            refine ⟨idx + 1, Nat.succ_le_succ hidx, ?_⟩
            simp only [List.filter, hpy]
            exact heq
        | true =>
          cases k with
          | zero =>
            refine ⟨0, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
            simp only [List.filter, hpy]; rfl
          | succ k' =>
            have hk' : k' < (ys.filter p).length := by
              simp only [List.filter, hpy] at hk; exact Nat.le_of_succ_le_succ hk
            match ihy k' hk' with
            | ⟨idx, hidx, heq⟩ =>
              refine ⟨idx + 1, Nat.succ_le_succ hidx, ?_⟩
              simp only [List.filter, hpy]
              exact heq
    intro i j hi hj hij
    cases hpx : p x with
    | false =>
      simp only [List.filter, hpx] at hi hj ⊢
      exact ih i j hi hj hij
    | true =>
      simp only [List.filter, hpx] at hi hj ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ j' =>
          have hj' : j' < (xs.filter p).length := Nat.le_of_succ_le_succ hj
          match hmem_idx xs j' hj' with
          | ⟨idx, hidx, heq⟩ =>
            change R x (xs.filter p)[j']
            rw [heq]
            exact hsep 0 (idx + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hidx) (fun h => Nat.noConfusion h)
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < (xs.filter p).length := Nat.le_of_succ_le_succ hi
          match hmem_idx xs i' hi' with
          | ⟨idx, hidx, heq⟩ =>
            change R (xs.filter p)[i'] x
            rw [heq]
            exact hsep (idx + 1) 0 (Nat.succ_le_succ hidx) (Nat.succ_le_succ (Nat.zero_le _)) (fun h => Nat.noConfusion h)
        | succ j' =>
          exact ih i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h))

private theorem filter_partition_length (d : Nat) : ∀ (C : List (List Sym)),
    (C.filter fun w => Nat.ble (w.length + 1) d).length + (C.filter fun w => Nat.ble d w.length).length = C.length
  | [] => rfl
  | w :: ws => by
    have ih := filter_partition_length d ws
    change (match Nat.ble (w.length + 1) d with | true => w :: _ | false => _).length +
           (match Nat.ble d w.length with | true => w :: _ | false => _).length = ws.length + 1
    cases ble_neg_succ w.length d with
    | inl h =>
      rw [h.1, h.2]
      change ((ws.filter _).length + 1) + (ws.filter _).length = ws.length + 1
      rw [Nat.succ_add, ih]
    | inr h =>
      rw [h.1, h.2]
      change (ws.filter _).length + ((ws.filter _).length + 1) = ws.length + 1
      rw [Nat.add_succ, ih]

private theorem mem_of_mem_filter {α : Type} {p : α → Bool} : ∀ {xs : List α} {x : α},
    x ∈ xs.filter p → x ∈ xs ∧ p x = true
  | [], _, hm => nomatch hm
  | y :: ys, x, hm => by
    change x ∈ (match p y with | true => y :: ys.filter p | false => ys.filter p) at hm
    cases hpy : p y with
    | true =>
      rw [hpy] at hm
      cases hm with
      | head => exact ⟨List.Mem.head ys, hpy⟩
      | tail _ hm' =>
        have hr := mem_of_mem_filter hm'
        exact ⟨List.Mem.tail y hr.1, hr.2⟩
    | false =>
      rw [hpy] at hm
      have hr := mem_of_mem_filter hm
      exact ⟨List.Mem.tail y hr.1, hr.2⟩

theorem var_split_prefix_plotkin : AletheiaSpec.VarSplitPrefixPlotkinProp := by
  intro q n d m b1 b2 C hd hdn hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  let short := C.filter (fun w => Nat.ble (w.length + 1) d)
  let long := C.filter (fun w => Nat.ble d w.length)
  have hshort_le_1 : short.length ≤ 1 := by
    cases nat_le_or_gt short.length 1 with
    | inl h => exact h
    | inr h2 =>
      have h0 : 0 < short.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) h2
      have h1 : 1 < short.length := h2
      have hs0 := mem_of_mem_filter (List.getElem_mem h0)
      have hs1 := mem_of_mem_filter (List.getElem_mem h1)
      have hl0 : short[0].length ≤ d - 1 := by
        have hlt := ble_true_le hs0.2
        have hsub : (d - 1) + 1 = d := my_sub_add_cancel hd
        rw [← hsub] at hlt
        exact Nat.le_of_succ_le_succ hlt
      have hl1 : short[1].length ≤ d - 1 := by
        have hlt := ble_true_le hs1.2
        have hsub : (d - 1) + 1 = d := my_sub_add_cancel hd
        rw [← hsub] at hlt
        exact Nat.le_of_succ_le_succ hlt
      have hed := editLe_mono (maxNat_le hl0 hl1) (editLe_max_len short[0] short[1])
      have hnosep := filter_sep_preserve (fun w => Nat.ble (w.length + 1) d) (fun u v => ¬ EditLe (d - 1) u v) C hsep
      exact False.elim (hnosep 0 1 h0 h1 (fun h => Nat.noConfusion h) hed)
  have hpart := filter_partition_length d C
  rw [hlen] at hpart
  have hlong_ge_m : m ≤ long.length := by
    have h1 : m + 1 ≤ 1 + long.length := by
      rw [← hpart]
      exact Nat.add_le_add_right hshort_le_1 long.length
    rw [Nat.add_comm m 1] at h1
    exact nat_le_of_add_le_add_left h1
  let W := long.take m
  have hWlen : W.length = m := my_length_take_eq m long hlong_ge_m
  have hWbounds : ∀ w ∈ W, d ≤ w.length ∧ w.length ≤ n ∧ ∀ s ∈ w, symVal s < q := by
    intro w hw
    have hlong := mem_of_mem_filter (List.mem_of_mem_take hw)
    have hb := hbounds w hlong.1
    exact ⟨ble_true_le hlong.2, hb.1, hb.2⟩
  have hWsep : ∀ (i j : Nat) (hi : i < W.length) (hj : j < W.length), i ≠ j → ¬ EditLe (d - 1) W[i] W[j] := by
    intro i j hi hj hij
    have hlongsep := filter_sep_preserve (fun w => Nat.ble d w.length) (fun u v => ¬ EditLe (d - 1) u v) C hsep
    have hiL : i < long.length := Nat.lt_of_lt_of_le hi (by rw [hWlen]; exact hlong_ge_m)
    have hjL : j < long.length := Nat.lt_of_lt_of_le hj (by rw [hWlen]; exact hlong_ge_m)
    rw [my_getElem_take m long i hi hiL, my_getElem_take m long j hj hjL]
    exact hlongsep i j hiL hjL hij
  have hlow := pairSumHamming_lower_of_sep q n d hd W
    (fun w hw => ⟨(hWbounds w hw).2.1, (hWbounds w hw).2.2⟩) hWsep
  rw [hWlen] at hlow
  have hmat : ∀ r ∈ W.map (padWord q n),
      r.length = d + (n - d) ∧
      (∀ (i : Nat) (hi : i < r.length), i < d → r[i] < q) ∧
      (∀ x ∈ r, x < q + 1) := by
    intro r hr
    have hmem : ∀ (xs : List (List Sym)),
        (∀ w ∈ xs, d ≤ w.length ∧ w.length ≤ n ∧ ∀ s ∈ w, symVal s < q) →
        r ∈ xs.map (padWord q n) →
        r.length = d + (n - d) ∧ (∀ (i : Nat) (hi : i < r.length), i < d → r[i] < q) ∧ ∀ x ∈ r, x < q + 1 := by
      intro xs; induction xs with
      | nil => intro _ hm; exact nomatch hm
      | cons w xs ih =>
        intro hxs hm; cases hm with
        | head =>
          have hw := hxs w (List.Mem.head xs)
          refine ⟨?_, ?_, ?_⟩
          · rw [padWord_length q n w hw.2.1, my_add_sub_of_le hdn]
          · intro i hi hid
            exact padWord_prefix_lt q n w hw.2.2 i hi (Nat.lt_of_lt_of_le hid hw.1)
          · exact padWord_mem_lt q n w hw.2.2
        | tail _ hm' => exact ih (fun w' hw' => hxs w' (List.Mem.tail w hw')) hm'
    exact hmem W hWbounds hr
  have hup := matrix_plotkin_mixed q (q + 1) b1 b2 d (n - d) (W.map (padWord q n)) hmat
  rw [my_length_map, hWlen, ← my_mul_assoc q b1 (b1 + 1), ← my_mul_assoc (q + 1) b2 (b2 + 1)] at hup
  have hcomb := Nat.add_le_add_right (Nat.add_le_add_right hlow (d * ((2 * b1 + 1) * m))) ((n - d) * ((2 * b2 + 1) * m))
  exact Nat.le_trans hcomb hup

/-- Helper: taking the first `k` words of a valid variable-length code preserves validity. -/
theorem validVar_take {q n d m k : Nat} {C : List (List Sym)} (hk : k ≤ m)
    (hC : ValidVarEditCode q n d m C) : ValidVarEditCode q n d k (C.take k) := by
  rcases hC with ⟨hlen, hbounds, hsep⟩
  have htlen : (C.take k).length = k := my_length_take_eq k C (by rw [hlen]; exact hk)
  refine ⟨htlen, ?_, ?_⟩
  · intro w hw; exact hbounds w (List.mem_of_mem_take hw)
  · intro i j hi hj hij
    have hiC : i < C.length := Nat.lt_of_lt_of_le hi (by rw [htlen, hlen]; exact hk)
    have hjC : j < C.length := Nat.lt_of_lt_of_le hj (by rw [htlen, hlen]; exact hk)
    rw [my_getElem_take k C i hi hiC, my_getElem_take k C j hj hjC]
    exact hsep i j hiC hjC hij

/-- Helper: if split-prefix Plotkin rejects size `k + 1` (i.e. `m = k` long words + 1 short word), then `V_q(n, d) ≤ k`. -/
theorem upper_var_of_split_plotkin (q n d k b1 b2 : Nat) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hbad : Nat.ble (k * (k - 1) * d + d * ((2 * b1 + 1) * k) + (n - d) * ((2 * b2 + 1) * k))
                    (d * (k * k + q * b1 * (b1 + 1)) + (n - d) * (k * k + (q + 1) * b2 * (b2 + 1))) = false) :
    UpperVarEditBound q n d k := by
  intro C m hC
  cases nat_le_or_gt m k with
  | inl hle => exact hle
  | inr hgt =>
    have hsub := validVar_take hgt hC
    have hplot := var_split_prefix_plotkin q n d k b1 b2 (C.take (k + 1)) hd hdn hsub
    exact False.elim (not_le_of_ble_false hbad hplot)

/-! ### Part 9: First-Symbol Prefix Shortening Bounds (Fixed & Variable) -/

def bucketTail (a : Nat) : List (List Sym) → List (List Sym)
  | [] => []
  | [] :: ws => bucketTail a ws
  | (s :: u) :: ws =>
    match Nat.beq (symVal s) a with
    | true => u :: bucketTail a ws
    | false => bucketTail a ws

def emptyCount : List (List Sym) → Nat
  | [] => 0
  | [] :: ws => 1 + emptyCount ws
  | (_ :: _) :: ws => emptyCount ws

theorem bucket_sum_length (q : Nat) : ∀ (C : List (List Sym)),
    (∀ w ∈ C, ∀ s ∈ w, symVal s < q) →
    emptyCount C + sumRange q (fun a => (bucketTail a C).length) = C.length
  | [], _ => by
    change 0 + sumRange q (fun _ => 0) = 0
    rw [sumRange_const, Nat.mul_zero]
  | [] :: ws, h => by
    have ih := bucket_sum_length q ws (fun w hw => h w (List.Mem.tail [] hw))
    change (1 + emptyCount ws) + sumRange q (fun a => (bucketTail a ws).length) = ws.length + 1
    rw [Nat.add_assoc, ih, Nat.add_comm]
  | (s :: u) :: ws, h => by
    have ih := bucket_sum_length q ws (fun w hw => h w (List.Mem.tail (s :: u) hw))
    have hs : symVal s < q := h (s :: u) (List.Mem.head ws) s (List.Mem.head u)
    change emptyCount ws + sumRange q (fun a =>
      (match Nat.beq (symVal s) a with | true => u :: bucketTail a ws | false => bucketTail a ws).length) = ws.length + 1
    have hstep : ∀ k, sumRange k (fun a =>
        (match Nat.beq (symVal s) a with | true => u :: bucketTail a ws | false => bucketTail a ws).length) =
        sumRange k (fun a => (match Nat.beq a (symVal s) with | true => 1 | false => 0) + (bucketTail a ws).length) := by
      intro k; induction k with
      | zero => rfl
      | succ k' ihk =>
        change sumRange k' _ + (match Nat.beq (symVal s) k' with | true => u :: bucketTail k' ws | false => bucketTail k' ws).length =
               sumRange k' _ + ((match Nat.beq k' (symVal s) with | true => 1 | false => 0) + (bucketTail k' ws).length)
        rw [ihk, beq_symm k' (symVal s)]
        cases Nat.beq (symVal s) k' with
        | true => exact congrArg (sumRange k' _ + ·) (Nat.add_comm _ 1)
        | false => exact congrArg (sumRange k' _ + ·) (Nat.zero_add _).symm
    rw [hstep q, sumRange_add, sumRange_indicator (symVal s) (fun _ => 1) q hs]
    rw [← Nat.add_assoc, Nat.add_comm (emptyCount ws) 1, Nat.add_assoc, ih, Nat.add_comm]

theorem emptyCount_zero_of_fixed (n : Nat) : ∀ (C : List (List Sym)),
    (∀ w ∈ C, w.length = n + 1) → emptyCount C = 0
  | [], _ => rfl
  | [] :: ws, h => False.elim (Nat.noConfusion (h [] (List.Mem.head ws)))
  | (_ :: _) :: ws, h => emptyCount_zero_of_fixed n ws (fun w hw => h w (List.Mem.tail _ hw))

private theorem emptyCount_le_1_of_sep (d : Nat) : ∀ (C : List (List Sym)),
    (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length), i ≠ j → ¬ EditLe (d - 1) C[i] C[j]) →
    emptyCount C ≤ 1
  | [], _ => Nat.zero_le 1
  | [] :: ws, hsep => by
    change 1 + emptyCount ws ≤ 1
    have hzero : ∀ (xs : List (List Sym)),
        (∀ (j : Nat) (hj : j < xs.length), ¬ EditLe (d - 1) [] xs[j]) → emptyCount xs = 0 := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons w xs ih =>
        intro hxs
        cases w with
        | nil => exact False.elim (hxs 0 (Nat.succ_le_succ (Nat.zero_le _)) (EditLe.refl (d - 1) []))
        | cons _ _ => exact ih (fun j hj => hxs (j + 1) (Nat.succ_le_succ hj))
    rw [hzero ws (fun j hj => hsep 0 (j + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hj) (fun h => Nat.noConfusion h))]
    exact Nat.le_refl 1
  | (_ :: _) :: ws, hsep =>
    emptyCount_le_1_of_sep d ws (fun i j hi hj hij =>
      hsep (i + 1) (j + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hj) (fun h => hij (Nat.succ.inj h)))

private theorem bucketTail_sep (a d : Nat) : ∀ (C : List (List Sym)),
    (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length), i ≠ j → ¬ EditLe (d - 1) C[i] C[j]) →
    (∀ (i j : Nat) (hi : i < (bucketTail a C).length) (hj : j < (bucketTail a C).length),
      i ≠ j → ¬ EditLe (d - 1) (bucketTail a C)[i] (bucketTail a C)[j])
  | [], _ => fun _ _ hi _ _ => False.elim (no_succ_le_zero hi)
  | [] :: ws, hsep =>
    bucketTail_sep a d ws (fun i j hi hj hij =>
      hsep (i + 1) (j + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hj) (fun h => hij (Nat.succ.inj h)))
  | (s :: u) :: ws, hsep => by
    have htail : ∀ (i j : Nat) (hi : i < ws.length) (hj : j < ws.length), i ≠ j → ¬ EditLe (d - 1) ws[i] ws[j] :=
      fun i j hi hj hij => hsep (i + 1) (j + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hj) (fun h => hij (Nat.succ.inj h))
    have ih := bucketTail_sep a d ws htail
    have hmem_idx : ∀ (ys : List (List Sym)) (k : Nat) (hk : k < (bucketTail a ys).length),
        ∃ (idx : Nat) (hidx : idx < ys.length) (s' : Sym), symVal s' = a ∧ ys[idx] = s' :: (bucketTail a ys)[k] := by
      intro ys; induction ys with
      | nil => intro _ hk; exact False.elim (no_succ_le_zero hk)
      | cons w ys ihy =>
        intro k hk
        cases w with
        | nil =>
          match ihy k hk with
          | ⟨idx, hidx, s', hs', heq⟩ => exact ⟨idx + 1, Nat.succ_le_succ hidx, s', hs', heq⟩
        | cons sym0 u0 =>
          change k < (match Nat.beq (symVal sym0) a with | true => u0 :: bucketTail a ys | false => bucketTail a ys).length at hk
          cases hbeq : Nat.beq (symVal sym0) a with
          | false =>
            rw [hbeq] at hk
            match ihy k hk with
            | ⟨idx, hidx, s', hs', heq⟩ =>
              refine ⟨idx + 1, Nat.succ_le_succ hidx, s', hs', ?_⟩
              simp only [bucketTail, hbeq]
              exact heq
          | true =>
            rw [hbeq] at hk
            cases k with
            | zero =>
              refine ⟨0, Nat.succ_le_succ (Nat.zero_le _), sym0, beq_true_eq hbeq, ?_⟩
              simp only [bucketTail, hbeq]; rfl
            | succ k' =>
              match ihy k' (Nat.le_of_succ_le_succ hk) with
              | ⟨idx, hidx, s', hs', heq⟩ =>
                refine ⟨idx + 1, Nat.succ_le_succ hidx, s', hs', ?_⟩
                simp only [bucketTail, hbeq]
                exact heq
    intro i j hi hj hij hed
    cases hbeq : Nat.beq (symVal s) a with
    | false =>
      simp only [bucketTail, hbeq] at hi hj hed
      exact ih i j hi hj hij hed
    | true =>
      have hsa : symVal s = a := beq_true_eq hbeq
      simp only [bucketTail, hbeq] at hi hj hed
      cases i with
      | zero =>
        cases j with
        | zero => exact hij rfl
        | succ j' =>
          match hmem_idx ws j' (Nat.le_of_succ_le_succ hj) with
          | ⟨idx, hidx, s', hs', heq⟩ =>
            have hss' : s = s' := symVal_inj (by rw [hsa, hs'])
            have hed' : EditLe (d - 1) (s :: u) ws[idx] := by
              rw [heq, ← hss']
              exact editLe_cons s hed
            exact hsep 0 (idx + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ hidx) (fun h => Nat.noConfusion h) hed'
      | succ i' =>
        cases j with
        | zero =>
          match hmem_idx ws i' (Nat.le_of_succ_le_succ hi) with
          | ⟨idx, hidx, s', hs', heq⟩ =>
            have hss' : s = s' := symVal_inj (by rw [hsa, hs'])
            have hed' : EditLe (d - 1) ws[idx] (s :: u) := by
              rw [heq, ← hss']
              exact editLe_cons s hed
            exact hsep (idx + 1) 0 (Nat.succ_le_succ hidx) (Nat.succ_le_succ (Nat.zero_le _)) (fun h => Nat.noConfusion h) hed'
        | succ j' =>
          exact ih i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hij (congrArg Nat.succ h)) hed

private theorem bucketTail_mem {a : Nat} : ∀ (C : List (List Sym)) {u : List Sym},
    u ∈ bucketTail a C → ∃ s : Sym, (s :: u) ∈ C
  | [], _, hm => nomatch hm
  | [] :: ws, u, hm =>
    match bucketTail_mem ws hm with
    | ⟨s, hs⟩ => ⟨s, List.Mem.tail [] hs⟩
  | (symH :: u0) :: ws, u, hm => by
    change u ∈ (match Nat.beq (symVal symH) a with | true => u0 :: bucketTail a ws | false => bucketTail a ws) at hm
    cases hbeq : Nat.beq (symVal symH) a with
    | true =>
      rw [hbeq] at hm
      cases hm with
      | head => exact ⟨symH, List.Mem.head ws⟩
      | tail _ hm' =>
        match bucketTail_mem ws hm' with
        | ⟨s, hs⟩ => exact ⟨s, List.Mem.tail (symH :: u0) hs⟩
    | false =>
      rw [hbeq] at hm
      match bucketTail_mem ws hm with
      | ⟨s, hs⟩ => exact ⟨s, List.Mem.tail (symH :: u0) hs⟩

theorem fixed_shorten_bound : AletheiaSpec.FixedShortenProp := by
  intro q n d k _hd hup C m hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  have hsum := bucket_sum_length q C (fun w hw => (hbounds w hw).2)
  rw [emptyCount_zero_of_fixed n C (fun w hw => (hbounds w hw).1), Nat.zero_add, hlen] at hsum
  rw [← hsum]
  have hle : sumRange q (fun a => (bucketTail a C).length) ≤ sumRange q (fun _ => k) := by
    apply sumRange_mono
    intro a _
    apply hup (bucketTail a C) (bucketTail a C).length
    refine ⟨rfl, ?_, bucketTail_sep a d C hsep⟩
    intro u hu
    match bucketTail_mem C hu with
    | ⟨s, hs⟩ =>
      have hb := hbounds (s :: u) hs
      exact ⟨Nat.succ.inj hb.1, fun x hx => hb.2 x (List.Mem.tail s hx)⟩
  rw [sumRange_const] at hle
  exact hle

theorem var_shorten_bound : AletheiaSpec.VarShortenProp := by
  intro q n d k _hd hup C m hC
  rcases hC with ⟨hlen, hbounds, hsep⟩
  have hsum := bucket_sum_length q C (fun w hw => (hbounds w hw).2)
  rw [hlen] at hsum
  rw [← hsum]
  have he := emptyCount_le_1_of_sep d C hsep
  have hle : sumRange q (fun a => (bucketTail a C).length) ≤ sumRange q (fun _ => k) := by
    apply sumRange_mono
    intro a _
    apply hup (bucketTail a C) (bucketTail a C).length
    refine ⟨rfl, ?_, bucketTail_sep a d C hsep⟩
    intro u hu
    match bucketTail_mem C hu with
    | ⟨s, hs⟩ =>
      have hb := hbounds (s :: u) hs
      exact ⟨Nat.le_of_succ_le_succ hb.1, fun x hx => hb.2 x (List.Mem.tail s hx)⟩
  rw [sumRange_const] at hle
  exact Nat.add_le_add he hle

/-! ### Part 10: Pure Boolean Witness Checkers (Zero-Axiom Reflection via `wfDist`) -/

def allSymLt (q : Nat) : List Sym → Bool
  | [] => true
  | s :: xs => if Nat.ble (symVal s + 1) q then allSymLt q xs else false

theorem allSymLt_sound {q : Nat} : ∀ {w : List Sym}, allSymLt q w = true → ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | s :: xs, h, s', hm => by
    unfold allSymLt at h
    cases hb : Nat.ble (symVal s + 1) q with
    | false => rw [hb] at h; exact Bool.noConfusion h
    | true =>
      rw [hb] at h
      cases hm with
      | head => exact ble_true_le hb
      | tail _ hm' => exact allSymLt_sound h s' hm'

def checkWordsFixed (q n : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws => if Nat.beq w.length n then (if allSymLt q w then checkWordsFixed q n ws else false) else false

theorem checkWordsFixed_sound {q n : Nat} : ∀ {C : List (List Sym)},
    checkWordsFixed q n C = true → ∀ w ∈ C, w.length = n ∧ ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | w :: ws, h, w', hm => by
    unfold checkWordsFixed at h
    cases hl : Nat.beq w.length n with
    | false => rw [hl] at h; exact Bool.noConfusion h
    | true =>
      rw [hl] at h
      cases hs : allSymLt q w with
      | false => rw [hs] at h; exact Bool.noConfusion h
      | true =>
        rw [hs] at h
        cases hm with
        | head => exact ⟨beq_true_eq hl, allSymLt_sound hs⟩
        | tail _ hm' => exact checkWordsFixed_sound h w' hm'

def checkWordsVar (q n : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws => if Nat.ble w.length n then (if allSymLt q w then checkWordsVar q n ws else false) else false

theorem checkWordsVar_sound {q n : Nat} : ∀ {C : List (List Sym)},
    checkWordsVar q n C = true → ∀ w ∈ C, w.length ≤ n ∧ ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | w :: ws, h, w', hm => by
    unfold checkWordsVar at h
    cases hl : Nat.ble w.length n with
    | false => rw [hl] at h; exact Bool.noConfusion h
    | true =>
      rw [hl] at h
      cases hs : allSymLt q w with
      | false => rw [hs] at h; exact Bool.noConfusion h
      | true =>
        rw [hs] at h
        cases hm with
        | head => exact ⟨ble_true_le hl, allSymLt_sound hs⟩
        | tail _ hm' => exact checkWordsVar_sound h w' hm'

def checkDistAgainst (d : Nat) (u : List Sym) : List (List Sym) → Bool
  | [] => true
  | v :: vs =>
    if Nat.ble d (wfDist u v) then
      if Nat.ble d (wfDist v u) then checkDistAgainst d u vs else false
    else false

theorem checkDistAgainst_sound {d : Nat} {u : List Sym} : ∀ {vs : List (List Sym)},
    checkDistAgainst d u vs = true → ∀ v ∈ vs, d ≤ wfDist u v ∧ d ≤ wfDist v u
  | [], _, _, hm => nomatch hm
  | v :: vs, h, v', hm => by
    unfold checkDistAgainst at h
    cases h1 : Nat.ble d (wfDist u v) with
    | false => rw [h1] at h; exact Bool.noConfusion h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble d (wfDist v u) with
      | false => rw [h2] at h; exact Bool.noConfusion h
      | true =>
        rw [h2] at h
        cases hm with
        | head => exact ⟨ble_true_le h1, ble_true_le h2⟩
        | tail _ hm' => exact checkDistAgainst_sound h v' hm'

def checkPairwise (d : Nat) : List (List Sym) → Bool
  | [] => true
  | u :: us => if checkDistAgainst d u us then checkPairwise d us else false

theorem checkPairwise_sound {d : Nat} (hd : 1 ≤ d) : ∀ {C : List (List Sym)},
    checkPairwise d C = true →
    ∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length), i ≠ j → ¬ EditLe (d - 1) C[i] C[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | u :: us, h, i, j, hi, hj, hij => by
    unfold checkPairwise at h
    cases ha : checkDistAgainst d u us with
    | false => rw [ha] at h; exact Bool.noConfusion h
    | true =>
      rw [ha] at h
      have hdist := checkDistAgainst_sound ha
      have hcontra : ∀ (a b : List Sym), d ≤ wfDist a b → ¬ EditLe (d - 1) a b := by
        intro a b hge hed
        have hle := lev_le_of_editLe hed
        rw [← wfDist_eq_lev] at hle
        have hcomb := Nat.le_trans hge hle
        have hsub : (d - 1) + 1 = d := my_sub_add_cancel hd
        rw [← hsub] at hcomb
        exact no_succ_le_self hcomb
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ j' =>
          have hj' : j' < us.length := Nat.le_of_succ_le_succ hj
          exact hcontra u us[j'] (hdist us[j'] (List.getElem_mem hj')).1
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < us.length := Nat.le_of_succ_le_succ hi
          exact hcontra us[i'] u (hdist us[i'] (List.getElem_mem hi')).2
        | succ j' =>
          exact checkPairwise_sound hd h i' j' (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun heq => hij (congrArg Nat.succ heq))

def checkFixedCode (q n d m : Nat) (C : List (List Sym)) : Bool :=
  if Nat.beq C.length m then
    if checkWordsFixed q n C then checkPairwise d C else false
  else false

theorem checkFixedCode_sound {q n d m : Nat} {C : List (List Sym)} (hd : 1 ≤ d)
    (h : checkFixedCode q n d m C = true) : ValidFixedEditCode q n d m C := by
  unfold checkFixedCode at h
  cases hl : Nat.beq C.length m with
  | false => rw [hl] at h; exact Bool.noConfusion h
  | true =>
    rw [hl] at h
    cases hw : checkWordsFixed q n C with
    | false => rw [hw] at h; exact Bool.noConfusion h
    | true =>
      rw [hw] at h
      exact ⟨beq_true_eq hl, checkWordsFixed_sound hw, checkPairwise_sound hd h⟩

def checkVarCode (q n d m : Nat) (C : List (List Sym)) : Bool :=
  if Nat.beq C.length m then
    if checkWordsVar q n C then checkPairwise d C else false
  else false

theorem checkVarCode_sound {q n d m : Nat} {C : List (List Sym)} (hd : 1 ≤ d)
    (h : checkVarCode q n d m C = true) : ValidVarEditCode q n d m C := by
  unfold checkVarCode at h
  cases hl : Nat.beq C.length m with
  | false => rw [hl] at h; exact Bool.noConfusion h
  | true =>
    rw [hl] at h
    cases hw : checkWordsVar q n C with
    | false => rw [hw] at h; exact Bool.noConfusion h
    | true =>
      rw [hw] at h
      exact ⟨beq_true_eq hl, checkWordsVar_sound hw, checkPairwise_sound hd h⟩

end Pilot6Proofs

/-! ### Exported Headline Theorems (all verified zero-axiom `[]`) -/

open Pilot6Proofs

theorem impostor_control : AletheiaSpec.ImpostorControlProp := by
  constructor
  · rfl
  · refine EditLe.step
      (EditStep.del [] [.s1, .s0, .s1] .s0)
      (EditLe.step
        (EditStep.ins [.s1, .s0, .s1] [] .s0)
        (EditLe.refl 0 [.s1, .s0, .s1, .s0]))

theorem wf_equiv : AletheiaSpec.WfEquivProp := by
  intro k u v
  rw [wfDist_eq_lev u v]
  exact ⟨lev_le_of_editLe, editLe_of_lev_le u v k⟩

theorem fixed_integer_plotkin : AletheiaSpec.FixedIntegerPlotkinProp :=
  Pilot6Proofs.fixed_integer_plotkin

theorem var_split_prefix_plotkin : AletheiaSpec.VarSplitPrefixPlotkinProp :=
  Pilot6Proofs.var_split_prefix_plotkin

theorem fixed_shorten_bound : AletheiaSpec.FixedShortenProp :=
  Pilot6Proofs.fixed_shorten_bound

theorem var_shorten_bound : AletheiaSpec.VarShortenProp :=
  Pilot6Proofs.var_shorten_bound

-- Hidden-answer negative controls (Rule B5)
theorem control_e4_11_11_4 : AletheiaSpec.ControlE4_11_11_4Prop :=
  ⟨⟨constWords4 11, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 11 11 4 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

theorem control_e4_10_9_5 : AletheiaSpec.ControlE4_10_9_5Prop :=
  ⟨⟨witE4_10_9_5, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 10 9 5 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

theorem control_e4_10_9_not_le_4 : AletheiaSpec.ControlE4_10_9_NotLe4Prop := by
  intro hle4
  have h5 : 5 ≤ 4 := hle4 witE4_10_9_5 5 (checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl)
  exact no_succ_le_self h5

-- 5 Exact Fixed-Length Closures (KNOWN_PLOTKIN_MISSING_FROM_TABLE)
theorem exact_e4_11_10_4 : AletheiaSpec.ExactE4_11_10_4Prop :=
  ⟨⟨constWords4 11, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 11 10 4 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

theorem exact_e4_12_11_4 : AletheiaSpec.ExactE4_12_11_4Prop :=
  ⟨⟨constWords4 12, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 12 11 4 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

theorem exact_e4_13_12_4 : AletheiaSpec.ExactE4_13_12_4Prop :=
  ⟨⟨constWords4 13, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 13 12 4 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

theorem exact_e4_14_13_4 : AletheiaSpec.ExactE4_14_13_4Prop :=
  ⟨⟨constWords4 14, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 14 13 4 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

theorem exact_e4_15_13_6 : AletheiaSpec.ExactE4_15_13_6Prop :=
  ⟨⟨witE4_15_13_6, checkFixedCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_fixed_of_plotkin 4 15 13 6 1 (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩

-- 2 Exact Variable-Length Closures (BEYOND_HAMMING_PLOTKIN)
theorem exact_v2_12_11_3 : AletheiaSpec.ExactV2_12_11_3Prop :=
  ⟨⟨varConstWords2 12, checkVarCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_var_of_split_plotkin 2 12 11 3 1 1 (Nat.succ_le_succ (Nat.zero_le _)) (ble_true_le rfl) rfl⟩

theorem exact_v3_10_9_4 : AletheiaSpec.ExactV3_10_9_4Prop :=
  ⟨⟨varConstWords3 10, checkVarCode_sound (Nat.succ_le_succ (Nat.zero_le _)) rfl⟩,
   upper_var_of_split_plotkin 3 10 9 4 1 1 (Nat.succ_le_succ (Nat.zero_le _)) (ble_true_le rfl) rfl⟩

-- 3 Strict Variable-Length Tightenings (BEYOND_HAMMING_PLOTKIN)
theorem upper_v3_10_8_7 : AletheiaSpec.UpperV3_10_8_7Prop :=
  upper_var_of_split_plotkin 3 10 8 7 2 1 (Nat.succ_le_succ (Nat.zero_le _)) (ble_true_le rfl) rfl

theorem upper_v3_9_7_8 : AletheiaSpec.UpperV3_9_7_8Prop :=
  upper_var_of_split_plotkin 3 9 7 8 2 2 (Nat.succ_le_succ (Nat.zero_le _)) (ble_true_le rfl) rfl

theorem upper_v3_10_7_25 : AletheiaSpec.UpperV3_10_7_25Prop :=
  Pilot6Proofs.var_shorten_bound 3 9 7 8 (Nat.succ_le_succ (Nat.zero_le _)) upper_v3_9_7_8

-- 5 Strict Fixed-Length Tightenings (KNOWN_PLOTKIN_MISSING_FROM_TABLE)
theorem upper_e4_12_10_9 : AletheiaSpec.UpperE4_12_10_9Prop :=
  upper_fixed_of_plotkin 4 12 10 9 2 (Nat.succ_le_succ (Nat.zero_le _)) rfl

theorem upper_e4_13_10_36 : AletheiaSpec.UpperE4_13_10_36Prop :=
  Pilot6Proofs.fixed_shorten_bound 4 12 10 9 (Nat.succ_le_succ (Nat.zero_le _)) upper_e4_12_10_9

theorem upper_e4_14_11_21 : AletheiaSpec.UpperE4_14_11_21Prop :=
  upper_fixed_of_plotkin 4 14 11 21 5 (Nat.succ_le_succ (Nat.zero_le _)) rfl

theorem upper_e4_16_13_12 : AletheiaSpec.UpperE4_16_13_12Prop :=
  upper_fixed_of_plotkin 4 16 13 12 3 (Nat.succ_le_succ (Nat.zero_le _)) rfl

theorem upper_e4_17_13_48 : AletheiaSpec.UpperE4_17_13_48Prop :=
  Pilot6Proofs.fixed_shorten_bound 4 16 13 12 (Nat.succ_le_succ (Nat.zero_le _)) upper_e4_16_13_12
