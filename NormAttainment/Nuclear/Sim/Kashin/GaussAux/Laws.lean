module

public import Mathlib

/-!
# Laws of linear images of standard Gaussian vectors (helper for `Sim/Kashin/Gaussian.lean`)

Write `γ_ι = ⊗_{i ∈ ι} N(0, 1)` for the standard Gaussian measure on `ι → ℝ`.

* `map_sum_mul_pi_gaussianReal`: under `γ_ι`, `g ↦ ∑ᵢ cᵢ gᵢ` has law `N(0, ∑ᵢ cᵢ²)`.

  *Proof.* The image of `γ_ι` in `EuclideanSpace ℝ ι` is `stdGaussian`
  (`map_pi_eq_stdGaussian`), which is `multivariateGaussian 0 1`; under it `⟪c, ·⟫` has law
  `N(⟪c, 0⟫, c ⬝ᵥ 1 c) = N(0, ∑ᵢ cᵢ²)` (`measurePreserving_inner_multivariateGaussian`).

* `map_eq_pi_gaussianReal`: let `F : (ι → ℝ) → (κ → ℝ)` be measurable and suppose that for
  every `t : κ → ℝ` there is `c(t) : ι → ℝ` with `∑ₖ (F g)ₖ tₖ = ∑ᵢ c(t)ᵢ gᵢ` for all `g` and
  `∑ᵢ c(t)ᵢ² = s ∑ₖ tₖ²`. Then `F` pushes `γ_ι` forward to `⊗_κ N(0, s)`.

  *Proof.* By the first item, `g ↦ ∑ₖ (F g)ₖ tₖ` has law `N(0, s ∑ₖ tₖ²)`, so the
  characteristic function of the image measure at `t` is
  `exp(-s ∑ₖ tₖ²/2) = ∏ₖ exp(-s tₖ²/2)`, the characteristic function of `⊗_κ N(0, s)` at `t`;
  characteristic functions determine measures on `ℝ^κ` (`charFun_eq_pi_iff`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.GaussAux

/-- Under the standard Gaussian measure on `ι → ℝ`, `g ↦ ∑ᵢ cᵢ gᵢ` is `N(0, ∑ᵢ cᵢ²)`. -/
theorem map_sum_mul_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun g => ∑ i, c i * g i) =
      gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  classical
  have h := (measurePreserving_inner_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
    (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (WithLp.toLp 2 c)).map_eq
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  convert h using 2
  · ext g
    simp [PiLp.inner_apply, mul_comm]
  · simp
  · simp [dotProduct, sq]

/-- A measurable map `F : ℝ^ι → ℝ^κ` whose "transpose" `c` multiplies squared norms by `s`
pushes the standard Gaussian measure on `ℝ^ι` forward to `⊗_κ N(0, s)`. -/
theorem map_eq_pi_gaussianReal {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : (ι → ℝ) → (κ → ℝ)} (hF : Measurable F) (s : NNReal) (c : (κ → ℝ) → ι → ℝ)
    (hc : ∀ t g, ∑ k, F g k * t k = ∑ i, c t i * g i)
    (hcs : ∀ t, ∑ i, c t i ^ 2 = s * ∑ k, t k ^ 2) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map F =
      Measure.pi (fun _ : κ => gaussianReal 0 s) := by
  rw [← charFun_eq_pi_iff]
  intro t
  rw [charFun_map_eq_charFun_map_inner_one (by fun_prop), Measure.map_map (by fun_prop) hF]
  have : (fun x => inner ℝ (WithLp.toLp 2 x) t) ∘ F =
      fun g => ∑ i, c (WithLp.ofLp t) i * g i := by
    ext g
    rw [← hc]
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [this, map_sum_mul_pi_gaussianReal, charFun_gaussianReal]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _), hcs]
  push_cast
  simp [Finset.sum_div, Finset.mul_sum]

end NormAttainment.Nuclear.Sim.GaussAux
