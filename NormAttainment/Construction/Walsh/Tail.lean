module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.BigOperators

/-!
# A Rademacher tail bound by counting

For finite types `ι` and `E` and a family `f i : E → ℝ` of balanced `±1` functions, the number of
`v : ι → E` with `|∑ i, f i (v i)| ≥ a` is at most `2 |E|^|ι| exp (-a² / (2 |ι|))`: the
exponential moment of `f i` under the uniform measure on `E` is `cosh θ ≤ exp (θ² / 2)`, and
Markov's inequality gives the bound (Chernoff's method on the finite uniform measure).

A union bound then gives a `v` for which all sums of a finite family are small
(`exists_forall_abs_sum_lt`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment

namespace Walsh

open Finset Real

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- The exponential moment of a balanced `±1` function under the uniform measure. -/
lemma sum_exp_mul_eq (g : E → ℝ) (hg : ∀ e, g e = 1 ∨ g e = -1) (hg0 : ∑ e, g e = 0)
    (θ : ℝ) : ∑ e, exp (θ * g e) = Fintype.card E * cosh θ := by
  have h : ∀ e, exp (θ * g e) = cosh θ + g e * sinh θ := by
    intro e
    rcases hg e with h | h <;> rw [h]
    · simp [cosh_add_sinh]
    · rw [mul_neg_one, ← cosh_sub_sinh]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hg0, zero_mul, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_exp_mul_le (g : E → ℝ) (hg : ∀ e, g e = 1 ∨ g e = -1) (hg0 : ∑ e, g e = 0)
    (θ : ℝ) : ∑ e, exp (θ * g e) ≤ Fintype.card E * exp (θ ^ 2 / 2) := by
  rw [sum_exp_mul_eq g hg hg0]
  exact mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq θ) (Nat.cast_nonneg _)

/-- **Upper Rademacher tail**, counting version. -/
theorem card_upper_tail_le (f : ι → E → ℝ) (hf : ∀ i e, f i e = 1 ∨ f i e = -1)
    (hf0 : ∀ i, ∑ e, f i e = 0) {a : ℝ} (ha : 0 ≤ a) (hι : 0 < Fintype.card ι) :
    ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) ≤
      (Fintype.card E : ℝ) ^ Fintype.card ι * exp (-(a ^ 2 / (2 * Fintype.card ι))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  set θ := a / Fintype.card ι with hθdef
  have hθ : 0 ≤ θ := div_nonneg ha hn.le
  -- Markov's inequality for `exp (θ (S - a))`
  have h1 : ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) ≤
      ∑ v : ι → E, exp (θ * (∑ i, f i (v i) - a)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · rw [Nat.cast_one]
      exact one_le_exp (mul_nonneg hθ (sub_nonneg.mpr h))
    · rw [Nat.cast_zero]
      exact (exp_pos _).le
  -- the exponential moment factorizes
  have h2 : ∑ v : ι → E, exp (θ * (∑ i, f i (v i) - a)) =
      exp (-(θ * a)) * ∏ i, ∑ e, exp (θ * f i e) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← exp_sum, ← exp_add, mul_sub, Finset.mul_sum]
    ring_nf
  have h3 : ∏ i, ∑ e, exp (θ * f i e) ≤
      ((Fintype.card E : ℝ) * exp (θ ^ 2 / 2)) ^ Fintype.card ι := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i _
      exact Finset.sum_nonneg fun e _ => (exp_pos _).le
    · intro i _
      exact sum_exp_mul_le (f i) (hf i) (hf0 i) θ
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ exp (-(θ * a)) * ((Fintype.card E : ℝ) * exp (θ ^ 2 / 2)) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = (Fintype.card E : ℝ) ^ Fintype.card ι *
          exp (Fintype.card ι * (θ ^ 2 / 2) + -(θ * a)) := by
        rw [mul_pow, ← exp_natCast_mul, exp_add]
        ring
    _ = _ := by
        congr 2
        rw [hθdef]
        field_simp
        ring

/-- **Rademacher tail bound**, counting version: few `v` have a large sum. -/
theorem card_tail_le (f : ι → E → ℝ) (hf : ∀ i e, f i e = 1 ∨ f i e = -1)
    (hf0 : ∀ i, ∑ e, f i e = 0) {a : ℝ} (ha : 0 ≤ a) (hι : 0 < Fintype.card ι) :
    ((univ.filter fun v : ι → E => a ≤ |∑ i, f i (v i)|).card : ℝ) ≤
      2 * (Fintype.card E : ℝ) ^ Fintype.card ι * exp (-(a ^ 2 / (2 * Fintype.card ι))) := by
  classical
  have hsub : (univ.filter fun v : ι → E => a ≤ |∑ i, f i (v i)|) ⊆
      (univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)) ∪
        (univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i)) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_union, Finset.sum_neg_distrib] at hv ⊢
    rcases le_total 0 (∑ i, f i (v i)) with h | h
    · left; rwa [abs_of_nonneg h] at hv
    · right; rwa [abs_of_nonpos h] at hv
  have h1 := card_upper_tail_le f hf hf0 ha hι
  have h2 := card_upper_tail_le (fun i e => -f i e)
    (fun i e => by rcases hf i e with h | h <;> simp [h])
    (fun i => by simp [Finset.sum_neg_distrib, hf0 i]) ha hι
  calc _ ≤ (((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)) ∪
        (univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i))).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) +
        ((univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i)).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith

/-- **Union bound**: if a finite family of Rademacher sums each exceed `a` rarely enough, some
`v` keeps all of them below `a`. -/
theorem exists_forall_abs_sum_lt {κ : Type*} [Fintype κ] [Nonempty E] (F : κ → ι → E → ℝ)
    (hF : ∀ k i e, F k i e = 1 ∨ F k i e = -1) (hF0 : ∀ k i, ∑ e, F k i e = 0) {a : ℝ}
    (ha : 0 ≤ a) (hι : 0 < Fintype.card ι)
    (hsmall : 2 * Fintype.card κ * exp (-(a ^ 2 / (2 * Fintype.card ι))) < 1) :
    ∃ v : ι → E, ∀ k, |∑ i, F k i (v i)| < a := by
  classical
  by_contra! h
  have hcover : (univ : Finset (ι → E)) ⊆
      univ.biUnion fun k => univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)| := by
    intro v _
    obtain ⟨k, hk⟩ := h v
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨k, hk⟩
  have hle : ((Fintype.card E : ℝ) ^ Fintype.card ι) ≤
      ∑ k, ((univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)|).card : ℝ) := by
    have := (card_le_card hcover).trans card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fun] at this
    exact_mod_cast this
  have hsum : ∑ k, ((univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)|).card : ℝ) ≤
      ∑ _k : κ, 2 * (Fintype.card E : ℝ) ^ Fintype.card ι *
        exp (-(a ^ 2 / (2 * Fintype.card ι))) :=
    Finset.sum_le_sum fun k _ => card_tail_le (F k) (hF k) (hF0 k) ha hι
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) ^ Fintype.card ι := by
    have : 0 < Fintype.card E := Fintype.card_pos
    positivity
  nlinarith

end Walsh

end NormAttainment
