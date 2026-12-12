module

public import NormAttainment.Construction.Walsh.Sign
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The matrices of one level

Fix a level `t` and write `M = 4^t`. The rows of Sylvester's Hadamard matrix of order `8 M` are
labelled by `Row t = (ZMod 2)^{2t} × (ZMod 2)^3`, and so are its columns; the entry is
`had r s = chi r.1 s.1 * chi r.2 s.2`.

For a function `v : Lv t → Ex` (from `(ZMod 2)^{2t}` to `(ZMod 2)^3`) we use the `M` columns
`colp v x = (x, v x)` (the graph of `v`) for the matrix `P` and the `4 M` columns
`colq v (x, d) = (x, v x + (1, d))` for the matrix `Q`; these `5 M` columns are distinct. The
column `x` of `P` also carries the sign `sgn (ε x)`, and the entries are normalized by `2^{-t}`
and `2^{-(t+1)}`.

The columns of `P` and `Q` are orthonormal up to the factors `8` and `2` (`sum_P_mul_P`,
`sum_Q_mul_Q`, `sum_P_mul_Q`). The inner product of two rows `r, r'` of `P` is
`rowSum v (r + r') / M`, and for `Q` it is `rowSum v (r + r')` times a sum of four signs, divided
by `4 M`, where `rowSum v s = ∑ x, had s (x, v x)` (`sum_P_mul_P_row`, `sum_Q_mul_Q_row`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment

namespace Walsh

open Finset

/-- The labels of level `t`: `(ZMod 2)^{2t}`, a set of `4^t` elements. -/
abbrev Lv (t : ℕ) : Type := Fin (2 * t) → ZMod 2

/-- Three extra coordinates. -/
abbrev Ex : Type := Fin 3 → ZMod 2

/-- Two extra coordinates. -/
abbrev Dx : Type := Fin 2 → ZMod 2

/-- The rows (and the columns) of the Hadamard matrix of order `8 · 4^t`. -/
abbrev Row (t : ℕ) : Type := Lv t × Ex

lemma card_lv (t : ℕ) : Fintype.card (Lv t) = 4 ^ t := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]; norm_num

lemma card_ex : Fintype.card Ex = 8 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl

lemma card_dx : Fintype.card Dx = 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl

lemma card_row (t : ℕ) : Fintype.card (Row t) = 8 * 4 ^ t := by
  rw [Fintype.card_prod, card_lv, card_ex, mul_comm]

lemma card_lv_dx (t : ℕ) : Fintype.card (Lv t × Dx) = 4 ^ (t + 1) := by
  rw [Fintype.card_prod, card_lv, card_dx, pow_succ]

lemma row_add_eq_zero_iff {t : ℕ} (r r' : Row t) : r + r' = 0 ↔ r = r' := by
  rw [Prod.ext_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    add_eq_zero_iff_eq, add_eq_zero_iff_eq]

/-! ### Sylvester's Hadamard matrix of order `8 · 4^t` -/

/-- The entry `(r, s)` of Sylvester's Hadamard matrix of order `8 · 4^t`. -/
def had {t : ℕ} (r s : Row t) : ℝ := chi r.1 s.1 * chi r.2 s.2

variable {t : ℕ}

lemma had_mul_had (r r' s : Row t) : had r s * had r' s = had (r + r') s := by
  simp only [had, Prod.fst_add, Prod.snd_add, chi_add_left]; ring

lemma had_mul_self (r s : Row t) : had r s * had r s = 1 := by
  rw [had_mul_had, (row_add_eq_zero_iff r r).mpr rfl]
  simp [had]

lemma had_eq_one_or (r s : Row t) : had r s = 1 ∨ had r s = -1 :=
  mul_self_eq_one_iff.mp (had_mul_self r s)

lemma abs_had (r s : Row t) : |had r s| = 1 := by
  rcases had_eq_one_or r s with h | h <;> rw [h] <;> norm_num

/-- Orthogonality of the columns of the Hadamard matrix. -/
lemma sum_had_mul_had (s s' : Row t) :
    ∑ r, had r s * had r s' = if s = s' then 8 * 4 ^ t else 0 := by
  calc ∑ r, had r s * had r s'
      = ∑ x : Lv t, ∑ e : Ex, (chi x s.1 * chi x s'.1) * (chi e s.2 * chi e s'.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [had]; ring
    _ = (∑ x : Lv t, chi x s.1 * chi x s'.1) * ∑ e : Ex, chi e s.2 * chi e s'.2 := by
        rw [Finset.sum_mul_sum]
    _ = _ := by
        rw [sum_chi_mul_chi, sum_chi_mul_chi]
        by_cases h : s = s'
        · subst h
          simp only [ite_true, pow_mul]
          norm_num [mul_comm]
        · have h' : ¬(s.1 = s'.1 ∧ s.2 = s'.2) := fun h' => h (Prod.ext h'.1 h'.2)
          rw [not_and_or] at h'
          rcases h' with h' | h' <;> simp [h, h']

/-! ### The columns -/

/-- The columns of `P`: the graph of `v`. -/
def colp (v : Lv t → Ex) (x : Lv t) : Row t := (x, v x)

/-- The columns of `Q`: `(x, v x + (1, d))`. -/
def colq (v : Lv t → Ex) (y : Lv t × Dx) : Row t := (y.1, v y.1 + Fin.cons 1 y.2)

lemma colp_injective (v : Lv t → Ex) : Function.Injective (colp v) :=
  fun _ _ h => congrArg Prod.fst h

lemma colq_injective (v : Lv t → Ex) : Function.Injective (colq v) := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  simp only [colq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : (Fin.cons 1 d : Ex) = Fin.cons 1 d' := add_left_cancel h2
  rw [Fin.cons_right_injective (α := fun _ => ZMod 2) 1 h3]

lemma colp_ne_colq (v : Lv t → Ex) (x : Lv t) (y : Lv t × Dx) : colp v x ≠ colq v y := by
  obtain ⟨x', d⟩ := y
  intro h
  simp only [colp, colq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : (Fin.cons 1 d : Ex) = 0 := by
    have := congrArg (· - v x) h2
    simpa using this.symm
  have h4 := congrFun h3 0
  simp at h4

/-! ### The matrices `P` and `Q` -/

/-- The level-`t` matrix `P`: rows `Row t`, columns `Lv t`, entries `± 2^{-t}`. -/
def P (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r : Row t) (x : Lv t) : ℝ :=
  sgn (ε x) * had r (colp v x) / 2 ^ t

/-- The level-`t` matrix `Q`: rows `Row t`, columns `Lv t × Dx`, entries `± 2^{-(t+1)}`. -/
def Q (v : Lv t → Ex) (r : Row t) (y : Lv t × Dx) : ℝ :=
  had r (colq v y) / 2 ^ (t + 1)

lemma four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num

lemma P_sq (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r : Row t) (x : Lv t) :
    P v ε r x ^ 2 = 1 / 4 ^ t := by
  have h1 := sgn_mul_self (ε x)
  have h2 := had_mul_self r (colp v x)
  rw [P, four_pow_eq, div_pow, mul_pow, sq, sq, sq, h1, h2]
  ring

lemma Q_sq (v : Lv t → Ex) (r : Row t) (y : Lv t × Dx) :
    Q v r y ^ 2 = 1 / 4 ^ (t + 1) := by
  have h2 := had_mul_self r (colq v y)
  rw [Q, four_pow_eq, div_pow, sq, sq, h2]

lemma sum_P_mul_P (v : Lv t → Ex) (ε : Lv t → ZMod 2) (x x' : Lv t) :
    ∑ r, P v ε r x * P v ε r x' = if x = x' then 8 else 0 := by
  have h : ∀ r, P v ε r x * P v ε r x' =
      sgn (ε x) * sgn (ε x') / 4 ^ t * (had r (colp v x) * had r (colp v x')) := by
    intro r; rw [P, P, four_pow_eq]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had]
  by_cases hx : x = x'
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left rfl, sgn_mul_self]
    field_simp
  · rw [ite_eq_right ((colp_injective v).ne hx), ite_eq_right hx, mul_zero]

lemma sum_Q_mul_Q (v : Lv t → Ex) (y y' : Lv t × Dx) :
    ∑ r, Q v r y * Q v r y' = if y = y' then 2 else 0 := by
  have h : ∀ r, Q v r y * Q v r y' =
      1 / 4 ^ (t + 1) * (had r (colq v y) * had r (colq v y')) := by
    intro r; rw [Q, Q, four_pow_eq]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had]
  by_cases hy : y = y'
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ]
    field_simp
    norm_num
  · rw [ite_eq_right ((colq_injective v).ne hy), ite_eq_right hy, mul_zero]

lemma sum_P_mul_Q (v : Lv t → Ex) (ε : Lv t → ZMod 2) (x : Lv t) (y : Lv t × Dx) :
    ∑ r, P v ε r x * Q v r y = 0 := by
  have h : ∀ r, P v ε r x * Q v r y =
      sgn (ε x) / (2 ^ t * 2 ^ (t + 1)) * (had r (colp v x) * had r (colq v y)) := by
    intro r; rw [P, Q]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had, ite_eq_right (colp_ne_colq v x y), mul_zero]

/-! ### Inner products of rows -/

/-- The sum `∑ x, had s (x, v x)` controlling the inner products of the rows. -/
def rowSum (v : Lv t → Ex) (s : Row t) : ℝ := ∑ x, had s (colp v x)

lemma rowSum_of_snd_eq_zero (v : Lv t → Ex) {s : Row t} (hs : s.2 = 0) (hs' : s ≠ 0) :
    rowSum v s = 0 := by
  have h1 : s.1 ≠ 0 := by
    intro h1; exact hs' (Prod.ext h1 hs)
  simp only [rowSum, had, colp, hs, chi_zero_left, mul_one, sum_chi, ite_eq_right h1]

lemma sum_P_mul_P_row (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r r' : Row t) :
    ∑ x, P v ε r x * P v ε r' x = rowSum v (r + r') / 4 ^ t := by
  have h : ∀ x, P v ε r x * P v ε r' x = had (r + r') (colp v x) / 4 ^ t := by
    intro x
    rw [P, P, four_pow_eq, ← had_mul_had]
    have h1 := sgn_mul_self (ε x)
    field_simp
    linear_combination (had r (colp v x) * had r' (colp v x)) * h1
  simp only [h, ← Finset.sum_div, rowSum]

/-- The four signs `had s (0, (1, d))` that multiply `rowSum` in the inner products of rows of `Q`. -/
def dSum (s : Row t) : ℝ := ∑ d : Dx, chi s.2 (Fin.cons 1 d)

lemma abs_dSum_le (s : Row t) : |dSum s| ≤ 4 := by
  calc |dSum s| ≤ ∑ d : Dx, |chi s.2 (Fin.cons 1 d)| := Finset.abs_sum_le_sum_abs _ _
    _ = 4 := by simp [abs_chi]

lemma sum_Q_mul_Q_row (v : Lv t → Ex) (r r' : Row t) :
    ∑ y, Q v r y * Q v r' y = rowSum v (r + r') * dSum (r + r') / 4 ^ (t + 1) := by
  have h : ∀ y, Q v r y * Q v r' y = had (r + r') (colq v y) / 4 ^ (t + 1) := by
    intro y
    rw [Q, Q, four_pow_eq, ← had_mul_had]
    field_simp
  simp only [h, ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type, rowSum, dSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [had, colq, colp, chi_add_right]
  ring

end Walsh

end NormAttainment
