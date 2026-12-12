module

public import NormAttainment.Nuclear.Defs

/-!
# Operators on `ℓ₂ⁿ`

Elementary facts about operators `U : ℓ₂ⁿ → Z` used in Lemmas `repdual` and `mixed`
(blueprint `blueprint/Nuclear.md`, §2.4 and §4.1).

* `U a = ∑ᵢ aᵢ U eᵢ`, so operators are determined by their columns (`clm_ext_uvec`).
* For a functional `φ` on `ℓ₂ⁿ`, `∑ᵢ φ(eᵢ)² ≤ ‖φ‖²`: with `a = (φ(eᵢ))ᵢ` we have
  `‖a‖² = φ(a) ≤ ‖φ‖ ‖a‖`. Applied to `f ∘ U` this gives `∑ᵢ f(U eᵢ)² ≤ ‖f‖² ‖U‖²`, and with
  Cauchy–Schwarz `|∑ᵢ f(U eᵢ) h(V eᵢ)| ≤ ‖f‖ ‖U‖ ‖h‖ ‖V‖` (`abs_sum_pairing_le`).
* `ofCols v`: the operator `ℓ₂ᵐ → Z` with columns `v`.
* `coordMap U : x ↦ ((U eᵢ)(x))ᵢ` for `U : ℓ₂ⁿ → X*`, of norm at most `‖U‖`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma uvec_apply {n : ℕ} (i j : Fin n) :
    (uvec i : EuclideanSpace ℝ (Fin n)) j = if j = i then 1 else 0 := by
  simp [uvec]

lemma euclid_eq_sum {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) : a = ∑ i, a i • uvec i := by
  have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr a
  simpa using this.symm

lemma clm_apply_eq_sum {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] Z)
    (a : EuclideanSpace ℝ (Fin n)) : U a = ∑ i, a i • U (uvec i) := by
  conv_lhs => rw [euclid_eq_sum a]
  simp only [map_sum, map_smul]

lemma clm_ext_uvec {n : ℕ} {U U' : EuclideanSpace ℝ (Fin n) →L[ℝ] Z}
    (h : ∀ i, U (uvec i) = U' (uvec i)) : U = U' := by
  ext a
  rw [clm_apply_eq_sum U, clm_apply_eq_sum U']
  simp only [h]

/-- The coefficients of a functional on `ℓ₂ⁿ` have square sum at most its squared norm. -/
lemma sum_sq_apply_uvec_le {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ∑ i, φ (uvec i) ^ 2 ≤ ‖φ‖ ^ 2 := by
  set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => φ (uvec i)) with ha_def
  have ha : ‖a‖ ^ 2 = ∑ i, φ (uvec i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hφa : φ a = ∑ i, φ (uvec i) ^ 2 := by
    rw [clm_apply_eq_sum φ a]
    simp [a, sq]
  have h1 : ‖a‖ ^ 2 ≤ ‖φ‖ * ‖a‖ := by
    rw [ha, ← hφa]
    exact (le_abs_self _).trans (φ.le_opNorm a)
  rw [← ha]
  nlinarith [sq_nonneg (‖φ‖ - ‖a‖), norm_nonneg a, norm_nonneg φ]

lemma sum_sq_le_of_clm {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] Z) (f : StrongDual ℝ Z) :
    ∑ i, f (U (uvec i)) ^ 2 ≤ (‖f‖ * ‖U‖) ^ 2 :=
  (sum_sq_apply_uvec_le (f.comp U)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (f.opNorm_comp_le U) 2)

/-- Cauchy–Schwarz for the pairing of two operators on `ℓ₂ⁿ` tested on functionals. -/
lemma abs_sum_pairing_le {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] Z)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] W) (f : StrongDual ℝ Z) (h : StrongDual ℝ W) :
    |∑ i, f (U (uvec i)) * h (V (uvec i))| ≤ ‖f‖ * ‖U‖ * (‖h‖ * ‖V‖) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc (∑ i, f (U (uvec i)) * h (V (uvec i))) ^ 2
      ≤ (∑ i, f (U (uvec i)) ^ 2) * ∑ i, h (V (uvec i)) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (‖f‖ * ‖U‖) ^ 2 * (‖h‖ * ‖V‖) ^ 2 :=
        mul_le_mul (sum_sq_le_of_clm U f) (sum_sq_le_of_clm V h) (by positivity) (by positivity)
    _ = (‖f‖ * ‖U‖ * (‖h‖ * ‖V‖)) ^ 2 := by ring

/-- The operator `ℓ₂ᵐ → Z` with columns `v`. -/
def ofCols {m : ℕ} (v : Fin m → Z) : EuclideanSpace ℝ (Fin m) →L[ℝ] Z :=
  ∑ i, (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin m))).smulRight (v i)

lemma ofCols_apply {m : ℕ} (v : Fin m → Z) (a : EuclideanSpace ℝ (Fin m)) :
    ofCols v a = ∑ i, a i • v i := by
  simp [ofCols]

lemma ofCols_uvec {m : ℕ} (v : Fin m → Z) (j : Fin m) : ofCols v (uvec j) = v j := by
  rw [ofCols_apply]
  simp

section Coord

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `x ↦ ((U eᵢ)(x))ᵢ` for `U : ℓ₂ⁿ → X*`. -/
def coordMap {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ X) :
    X →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => U (uvec i))

lemma coordMap_apply {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ X) (x : X)
    (i : Fin n) : coordMap U x i = U (uvec i) x := rfl

lemma norm_coordMap_le {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ X) :
    ‖coordMap U‖ ≤ ‖U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun x => ?_
  let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ x).comp U
  have hφ : ‖φ‖ ≤ ‖U‖ * ‖x‖ := by
    calc ‖φ‖ ≤ ‖ContinuousLinearMap.apply ℝ ℝ x‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖x‖ * ‖U‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => by
            simpa [mul_comm] using f.le_opNorm x
      _ = ‖U‖ * ‖x‖ := mul_comm _ _
  have h2 : ‖coordMap U x‖ ^ 2 ≤ (‖U‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (coordMap U x i) ^ 2 = ∑ i, φ (uvec i) ^ 2 := rfl
      _ ≤ ‖φ‖ ^ 2 := sum_sq_apply_uvec_le φ
      _ ≤ (‖U‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

end Coord

end NormAttainment.Nuclear
