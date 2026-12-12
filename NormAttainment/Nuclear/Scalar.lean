module

public import NormAttainment.Nuclear.Defs

/-!
# Proposition `scalar`: extracting a single scalar

Blueprint `blueprint/Nuclear.md`, §6.2. Write `T Jₘ = Jₘ Aₘ + Dₘ` with `ℓ(Dₘ) ≤ M` (closest points
in `ran Jₘ`), so `‖Aₘ‖ ≤ √3 (1 + M)`; let `λ` be a limit point of `tr(Aₘ)/m`. For a contraction
`U` with columns in a stage `E m₀` and `W = U + Jₘ R` (`R` a signed permutation),
`dist(x, ran W) ≥ ‖x‖/√3` on `E m`; (dist) gives `ℓ(Bₘ - U R⁻¹AₘR) ≤ √3 (3M + o(1))`, and averaging
over signed permutations (`𝔼 R⁻¹ A R = (tr A / m) I`) gives `ℓ(T U - λ U) ≤ 3 √3 M`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Proposition `scalar`.** Every contraction is a scalar plus a `2`-summing operator. -/
theorem exists_scalar {M : ℝ} (hM : 0 ≤ M) (hd : HasDistBound X M) {E : ℕ → Submodule ℝ X}
    (hmono : Monotone E) (hdense : Dense (⋃ m, (E m : Set X)))
    {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hJ : ∀ m h, ‖h‖ / Real.sqrt 3 ≤ ‖J m h‖ ∧ ‖J m h‖ ≤ ‖h‖)
    (hsum : ∀ m, ∀ x ∈ E m, ∀ h, ‖x + J m h‖ = ‖x‖ + ‖J m h‖) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) :
    ∃ c : ℝ, |c| ≤ Real.sqrt 3 * (1 + M) ∧
      HasPi2Bound (T - c • ContinuousLinearMap.id ℝ X) (3 * Real.sqrt 3 * M) := by
  sorry

end NormAttainment.Nuclear
