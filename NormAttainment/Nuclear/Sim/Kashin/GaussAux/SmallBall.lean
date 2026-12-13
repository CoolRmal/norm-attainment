module

public import Mathlib

/-!
# Comparison, moment and tail estimates for Gaussian measures

Helpers for `Sim/Kashin/Gaussian.lean` and `Sim/Kashin/OpNorm.lean`.

* `pi_le_pi`: `Measure.pi` is monotone in its factors. *Proof.* For `Fin n`, induction on `n`:
  `Measure.pi μ` is the image of `μ 0 ⊗ Measure.pi (μ ∘ succ)` under a measurable equivalence
  (`measurePreserving_piFinSuccAbove`), and products and images of measures are monotone
  (`Measure.prod_mono`, `Measure.map_mono`). A general finite index type is reindexed by
  `Fintype.equivFin` (`Measure.pi_map_piCongrLeft`).
* `gaussianReal_le_volume`: `N(0, 1) ≤ λ` (Lebesgue measure), since its density
  `(2π)^{-1/2} e^{-x²/2}` is at most `1` (`withDensity_mono`).
* `integral_exp_neg_mul_sq_gaussianReal`: `𝔼 e^{-b g²} = (1 + 2bs)^{-1/2}` for `g ~ N(0, s)`,
  `s > 0`, `b ≥ 0`. *Proof.* The integrand against Lebesgue measure is
  `(2πs)^{-1/2} e^{-(b + 1/(2s)) x²}`, and `∫ e^{-a x²} dx = (π/a)^{1/2}` (`integral_gaussian`);
  finally `(2πs)^{-1/2} (π/(b + 1/(2s)))^{1/2} = (1 + 2bs)^{-1/2}`.
* `gaussianReal_abs_ge_le_of_nonneg`: `Pr(|g| ≥ t) ≤ 2 e^{-t²/(2s)}` for `g ~ N(0, s)` and
  `t ≥ 0`. *Proof.* `g` and `-g` have sub-Gaussian moment generating functions with parameter
  `s` (`mgf_id_gaussianReal`), so each of `Pr(g ≥ t)`, `Pr(-g ≥ t)` is at most `e^{-t²/(2s)}`
  (Chernoff, `HasSubgaussianMGF.measure_ge_le`), and `{|g| ≥ t} = {g ≥ t} ∪ {-g ≥ t}`.
* `not_forall_gaussianReal_abs_ge_le`: the hypothesis `t ≥ 0` cannot be dropped: for `s = 1` and
  `t = -2` the event `{|g| ≥ t}` is everything while `2 e^{-t²/(2s)} = 2 e^{-2} < 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.GaussAux

/-- Monotonicity of `Measure.pi` over `Fin n`. -/
theorem pi_le_pi_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1, μ, ν, _, _, h => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
    exact Measure.map_mono (Measure.prod_mono (h 0) (pi_le_pi_fin n _ _ fun i => h _))
      (MeasurableEquiv.measurable _)

/-- Monotonicity of `Measure.pi` in its factors. -/
theorem pi_le_pi {ι : Type*} [Fintype ι] (μ ν : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e μ, ← Measure.pi_map_piCongrLeft e ν]
  exact Measure.map_mono (pi_le_pi_fin _ _ _ fun i => h _) (MeasurableEquiv.measurable _)

/-- The standard Gaussian measure on `ℝ` is at most Lebesgue measure. -/
theorem gaussianReal_le_volume : gaussianReal 0 1 ≤ volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  conv_rhs => rw [← withDensity_one (μ := (volume : Measure ℝ))]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDF, Pi.one_apply]
  rw [ENNReal.ofReal_le_one, gaussianPDFReal]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi * (1 : NNReal)) := by
    rw [Real.one_le_sqrt]; push_cast; nlinarith [Real.pi_gt_three]
  calc (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : NNReal)))
      ≤ 1 * 1 := by
        gcongr
        · exact inv_le_one_of_one_le₀ h1
        · rw [Real.exp_le_one_iff]; push_cast
          have := sq_nonneg (x - 0); linarith [this]
    _ = 1 := one_mul 1

/-- `𝔼 e^{-b g²} = (1 + 2bs)^{-1/2}` for `g ~ N(0, s)`. -/
theorem integral_exp_neg_mul_sq_gaussianReal {s : NNReal} (hs : 0 < s) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x, Real.exp (-b * x ^ 2) ∂(gaussianReal 0 s) = (Real.sqrt (1 + 2 * b * s))⁻¹ := by
  have hs' : (0 : ℝ) < s := hs
  rw [integral_gaussianReal_eq_integral_smul hs.ne']
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero]
  have key : ∀ x : ℝ, (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-x ^ 2 / (2 * s)) *
      Real.exp (-b * x ^ 2) =
      (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(b + (2 * (s : ℝ))⁻¹) * x ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_gaussian]
  have h1 : Real.pi / (b + (2 * (s : ℝ))⁻¹) = (2 * Real.pi * s) / (1 + 2 * b * s) := by
    field_simp
    ring
  rw [h1, Real.sqrt_div (by positivity)]
  have h2 : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < Real.sqrt (1 + 2 * b * s) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- **Gaussian tail.** `Pr(|g| ≥ t) ≤ 2 e^{-t²/(2s)}` for `g ~ N(0, s)` and `t ≥ 0`. -/
theorem gaussianReal_abs_ge_le_of_nonneg {s : NNReal} {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 s {g | t ≤ |g|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) := by
  have hX : HasSubgaussianMGF id s (gaussianReal 0 s) :=
    ⟨fun u => integrable_exp_mul_gaussianReal u, fun u => by simp [mgf_id_gaussianReal]⟩
  have h1 := hX.measure_ge_le ht
  have h2 := hX.neg.measure_ge_le ht
  have hsub : {g : ℝ | t ≤ |g|} ⊆ {g | t ≤ id g} ∪ {g | t ≤ (-id) g} := by
    intro g hg
    simpa [le_abs] using hg
  calc gaussianReal 0 s {g | t ≤ |g|}
      ≤ gaussianReal 0 s ({g | t ≤ id g} ∪ {g | t ≤ (-id) g}) := measure_mono hsub
    _ ≤ gaussianReal 0 s {g | t ≤ id g} + gaussianReal 0 s {g | t ≤ (-id) g} :=
        measure_union_le _ _
    _ = ENNReal.ofReal ((gaussianReal 0 s).real {g | t ≤ id g}) +
          ENNReal.ofReal ((gaussianReal 0 s).real {g | t ≤ (-id) g}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * s))) +
          ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * s))) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        ring_nf

/-- The tail bound needs `t ≥ 0`: the statement of `Kashin.gaussianReal_abs_ge_le`, which has
no sign condition on `t`, fails for `s = 1`, `t = -2`. -/
theorem not_forall_gaussianReal_abs_ge_le :
    ¬ ∀ (s : NNReal), 0 < s → ∀ t : ℝ,
      gaussianReal 0 s {g | t ≤ |g|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) := by
  intro h
  have h1 := h 1 one_pos (-2)
  have huniv : {g : ℝ | (-2 : ℝ) ≤ |g|} = Set.univ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    linarith [abs_nonneg g]
  rw [huniv, measure_univ] at h1
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h3 : -(-2 : ℝ) ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -2 := by norm_num
  rw [h3, Real.exp_neg, ← div_eq_mul_inv] at h1
  have h4 : 2 / Real.exp 2 < 1 := (div_lt_one (Real.exp_pos 2)).2 (by linarith)
  exact absurd h1 (not_le.2 (ENNReal.ofReal_lt_one.2 h4))

end NormAttainment.Nuclear.Sim.GaussAux
