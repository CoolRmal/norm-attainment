module

public import NormAttainment.Construction.Walsh.Level
public import NormAttainment.Construction.Walsh.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Choosing the columns and the column signs of one level

For `t ≥ 16` we choose, by the union bound `exists_forall_abs_sum_lt`,

* a function `v : Lv t → Ex` with all row sums `rowSum v s` (`s.2 ≠ 0`) below `lam t = M^{3/4}/2`
  (`exists_isGood`); this gives the row bounds `row_pp`, `row_qq` of `P` and `Q`
  (`abs_sum_P_mul_P_le`, `abs_sum_Q_mul_Q_le`), the sums with `s.2 = 0` being exactly zero;
* given the data `v` of level `t` and `v'` of level `t + 1`, column signs `ε` on level `t + 1`
  for which the rows of `P v' ε` are almost orthogonal to the rows of `Q v` on their common level
  (`exists_isCrossGood`, `abs_sum_P_mul_Q_le`).

Here `M = 4^t`. The fourth root `aq t = (4^t)^{1/4}` turns the bounds `N^{-1/4}` of the interface
into polynomial inequalities. The numerical inequalities for `t ≥ 16` follow from
`x^n / n! ≤ exp x`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

namespace Walsh

open Finset Real

/-! ### The fourth root of `4^t` -/

/-- `aq t = (4^t)^{1/4} = 2^{t/2}`. -/
def aq (t : ℕ) : ℝ := ((4 : ℝ) ^ t) ^ (1 / 4 : ℝ)

lemma aq_pos (t : ℕ) : 0 < aq t := Real.rpow_pos_of_pos (by positivity) _

lemma aq_pow_four (t : ℕ) : aq t ^ 4 = 4 ^ t := by
  rw [aq, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)

lemma aq_sq (t : ℕ) : aq t ^ 2 = 2 ^ t := by
  have h : (aq t ^ 2) ^ 2 = ((2 : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul, aq_pow_four, ← pow_mul, mul_comm, pow_mul]; norm_num
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h

lemma rpow_four_pow_neg_quarter (t : ℕ) : ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) = (aq t)⁻¹ :=
  Real.rpow_neg (by positivity) _

lemma aq_succ_le (t : ℕ) : aq (t + 1) ≤ 2 * aq t := by
  have h1 := aq_sq (t + 1)
  have h2 := aq_sq t
  have h3 : aq (t + 1) ^ 2 ≤ (2 * aq t) ^ 2 := by
    rw [mul_pow, h1, h2, pow_succ]
    have : (0 : ℝ) < 2 ^ t := by positivity
    nlinarith
  have h4 := aq_pos t
  exact (pow_le_pow_iff_left₀ (aq_pos _).le (by positivity) two_ne_zero).mp h3

/-! ### Numerical inequalities -/

lemma two_pow_ge {t : ℕ} (ht : 16 ≤ t) : (65536 : ℝ) ≤ 2 ^ t :=
  calc (65536 : ℝ) = 2 ^ 16 := by norm_num
    _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht

lemma num_row {x : ℝ} (hx : 65536 ≤ x) : 2 * (8 * x ^ 2) * exp (-(x / 8)) < 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp (x := x / 8) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h' : 2 * (8 * x ^ 2) < (x / 8) ^ 3 / 6 := by
    nlinarith [mul_pos (pow_pos hx0 2) (by linarith : (0 : ℝ) < x - 49152)]
  linarith

lemma num_cross {x : ℝ} (hx : 65536 ≤ x) :
    2 * (8 * (4 * x ^ 2) * (8 * x ^ 2)) * exp (-x) < 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp (x := x) hx0.le 5
  have h120 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h120] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h' : 2 * (8 * (4 * x ^ 2) * (8 * x ^ 2)) < x ^ 5 / 120 := by
    nlinarith [mul_pos (pow_pos hx0 4) (by linarith : (0 : ℝ) < x - 61440)]
  linarith

/-! ### The columns: small row sums -/

/-- The threshold `M^{3/4}/2` for the row sums of level `t`. -/
def lam (t : ℕ) : ℝ := aq t ^ 3 / 2

lemma lam_pos (t : ℕ) : 0 < lam t := by
  have := aq_pos t
  unfold lam; positivity

/-- `v` is good: all the row sums `rowSum v s` with `s.2 ≠ 0` are below `lam t`. -/
def IsGood {t : ℕ} (v : Lv t → Ex) : Prop := ∀ s : Row t, s.2 ≠ 0 → |rowSum v s| < lam t

/-- Good columns exist on all levels `t ≥ 16`. -/
lemma exists_isGood {t : ℕ} (ht : 16 ≤ t) : ∃ v : Lv t → Ex, IsGood v := by
  have hκ : (Fintype.card {s : Row t // s.2 ≠ 0} : ℝ) ≤ 8 * 4 ^ t := by
    have := Fintype.card_subtype_le (fun s : Row t => s.2 ≠ 0)
    rw [card_row] at this
    exact_mod_cast this
  have hexp : lam t ^ 2 / (2 * (Fintype.card (Lv t) : ℝ)) = 2 ^ t / 8 := by
    have h3 : lam t ^ 2 = (aq t ^ 2) ^ 3 / 4 := by rw [lam]; ring
    rw [card_lv, h3, aq_sq]
    push_cast
    rw [four_pow_eq]
    field_simp
    ring
  obtain ⟨v, hv⟩ := exists_forall_abs_sum_lt (ι := Lv t) (E := Ex)
    (κ := {s : Row t // s.2 ≠ 0})
    (fun s x e => had s.1 (x, e))
    (fun s x e => had_eq_one_or _ _)
    (fun s x => by
      simp only [had]
      rw [← Finset.mul_sum, sum_chi, ite_eq_right s.2, mul_zero])
    (lam_pos t).le
    (by rw [card_lv]; positivity)
    (by
      rw [hexp]
      calc 2 * (Fintype.card {s : Row t // s.2 ≠ 0} : ℝ) * exp (-(2 ^ t / 8))
          ≤ 2 * (8 * 4 ^ t) * exp (-(2 ^ t / 8)) := by gcongr
        _ = 2 * (8 * ((2 : ℝ) ^ t) ^ 2) * exp (-(2 ^ t / 8)) := by rw [four_pow_eq, sq]
        _ < 1 := num_row (two_pow_ge ht))
  exact ⟨v, fun s hs => hv ⟨s, hs⟩⟩

lemma IsGood.abs_rowSum_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) {r r' : Row t}
    (h : r ≠ r') : |rowSum v (r + r')| ≤ lam t := by
  by_cases hs : (r + r').2 = 0
  · rw [rowSum_of_snd_eq_zero v hs (fun h' => h ((row_add_eq_zero_iff r r').mp h')), abs_zero]
    exact (lam_pos t).le
  · exact (hv _ hs).le

/-- The rows of `P` are almost orthogonal. -/
lemma abs_sum_P_mul_P_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) (ε : Lv t → ZMod 2)
    {r r' : Row t} (h : r ≠ r') :
    |∑ x, P v ε r x * P v ε r' x| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) := by
  rw [sum_P_mul_P_row, rpow_four_pow_neg_quarter, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ t), div_le_iff₀ (by positivity), ← aq_pow_four]
  have h1 := hv.abs_rowSum_le h
  have h2 := aq_pos t
  calc |rowSum v (r + r')| ≤ lam t := h1
    _ ≤ aq t ^ 3 := by rw [lam]; linarith [pow_pos h2 3]
    _ = (aq t)⁻¹ * aq t ^ 4 := by field_simp

/-- The rows of `Q` are almost orthogonal. -/
lemma abs_sum_Q_mul_Q_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) {r r' : Row t}
    (h : r ≠ r') :
    |∑ y, Q v r y * Q v r' y| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  rw [sum_Q_mul_Q_row, rpow_four_pow_neg_quarter, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (t + 1)), div_le_iff₀ (by positivity)]
  have h1 := hv.abs_rowSum_le h
  have h2 := abs_dSum_le (r + r')
  have h3 := aq_succ_le t
  have h4 := aq_pos t
  have h5 := aq_pos (t + 1)
  calc |rowSum v (r + r')| * |dSum (r + r')| ≤ lam t * 4 :=
        mul_le_mul h1 h2 (abs_nonneg _) (lam_pos t).le
    _ ≤ (aq (t + 1))⁻¹ * 4 ^ (t + 1) := by
        rw [pow_succ, ← aq_pow_four, lam, inv_mul_eq_div, le_div_iff₀ h5]
        nlinarith [pow_pos h4 3]

/-! ### The column signs: the cross condition -/

/-- The sign `had r (colp v' y) * had r' (colq v (φ y))` on the common level `t + 1`. -/
def crossSign {t : ℕ} (v : Lv t → Ex) (v' : Lv (t + 1) → Ex) (φ : Lv (t + 1) → Lv t × Dx)
    (r : Row (t + 1)) (r' : Row t) (y : Lv (t + 1)) : ℝ :=
  had r (colp v' y) * had r' (colq v (φ y))

/-- The column signs `ε` of level `t + 1` are good for the cross condition. -/
def IsCrossGood {t : ℕ} (v : Lv t → Ex) (v' : Lv (t + 1) → Ex) (φ : Lv (t + 1) → Lv t × Dx)
    (ε : Lv (t + 1) → ZMod 2) : Prop :=
  ∀ r r', |∑ y, sgn (ε y) * crossSign v v' φ r r' y| < aq (t + 1) ^ 3

/-- Good column signs exist on all levels `t + 1` with `t ≥ 16`. -/
lemma exists_isCrossGood {t : ℕ} (ht : 16 ≤ t) (v : Lv t → Ex) (v' : Lv (t + 1) → Ex)
    (φ : Lv (t + 1) → Lv t × Dx) : ∃ ε, IsCrossGood v v' φ ε := by
  have hexp : (aq (t + 1) ^ 3) ^ 2 / (2 * (Fintype.card (Lv (t + 1)) : ℝ)) = 2 ^ t := by
    have h3 : (aq (t + 1) ^ 3) ^ 2 = (aq (t + 1) ^ 2) ^ 3 := by ring
    rw [card_lv, h3, aq_sq]
    push_cast
    rw [four_pow_eq, pow_succ]
    field_simp
    ring
  obtain ⟨ε, hε⟩ := exists_forall_abs_sum_lt (ι := Lv (t + 1)) (E := ZMod 2)
    (κ := Row (t + 1) × Row t)
    (fun k y e => sgn e * crossSign v v' φ k.1 k.2 y)
    (fun k y e => by
      have h1 := had_mul_self k.1 (colp v' y)
      have h2 := had_mul_self k.2 (colq v (φ y))
      have h3 := sgn_mul_self e
      refine mul_self_eq_one_iff.mp ?_
      simp only [crossSign]
      linear_combination
        (had k.1 (colp v' y) * had k.1 (colp v' y) *
          (had k.2 (colq v (φ y)) * had k.2 (colq v (φ y)))) * h3 +
        (had k.2 (colq v (φ y)) * had k.2 (colq v (φ y))) * h1 + h2)
    (fun k y => by
      rw [← Finset.sum_mul, univ_zmod_two, Finset.sum_pair (by decide)]
      simp)
    (a := aq (t + 1) ^ 3) (by have := aq_pos (t + 1); positivity)
    (by rw [card_lv]; positivity)
    (by
      rw [hexp, Fintype.card_prod, card_row, card_row]
      push_cast
      rw [pow_succ, four_pow_eq, ← sq, mul_comm (((2 : ℝ) ^ t) ^ 2) 4]
      exact num_cross (two_pow_ge ht))
  exact ⟨ε, fun r r' => hε (r, r')⟩

/-- The rows of `P` on level `t + 1` are almost orthogonal to the rows of `Q` on level `t`. -/
lemma abs_sum_P_mul_Q_le {t : ℕ} {v : Lv t → Ex} {v' : Lv (t + 1) → Ex}
    {φ : Lv (t + 1) → Lv t × Dx} {ε : Lv (t + 1) → ZMod 2} (hε : IsCrossGood v v' φ ε)
    (r : Row (t + 1)) (r' : Row t) :
    |∑ y, P v' ε r y * Q v r' (φ y)| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  have h : ∀ y, P v' ε r y * Q v r' (φ y) =
      sgn (ε y) * crossSign v v' φ r r' y / 4 ^ (t + 1) := by
    intro y; rw [P, Q, crossSign, four_pow_eq]; ring
  simp only [h, ← Finset.sum_div]
  rw [rpow_four_pow_neg_quarter, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (t + 1)),
    div_le_iff₀ (by positivity), ← aq_pow_four]
  have h1 := (hε r r').le
  have h2 := aq_pos (t + 1)
  calc _ ≤ aq (t + 1) ^ 3 := h1
    _ = (aq (t + 1))⁻¹ * aq (t + 1) ^ 4 := by field_simp

end Walsh

end NormAttainment
