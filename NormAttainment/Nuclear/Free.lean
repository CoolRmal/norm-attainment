module

public import NormAttainment.Nuclear.Defs

/-!
# Consequences of the free summands

Blueprint `blueprint/Nuclear.md`, §8 and §10. The maps `J m : ℓ₂ᵐ → X` onto the coordinate signs
of the free summands `L₁({±1}ᵐ)` give biorthogonal systems whose projections have norm
`≤ √3 √m` (extend the coordinate functionals of `ran J m`, of norm `≤ √3`, by Hahn–Banach), and,
taking `J (m+1) e₀` from successive rounds, an isometric copy of `ℓ₁`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bad projections from the free summands. -/
theorem hasBadProjections_of_free {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hJ : ∀ m h, ‖h‖ / Real.sqrt 3 ≤ ‖J m h‖ ∧ ‖J m h‖ ≤ ‖h‖) :
    HasBadProjections ℝ X (Real.sqrt 3) := by
  sorry

/-- An isometric copy of `ℓ₁` from one unit vector of each free summand. -/
theorem nonempty_l1_of_free [CompleteSpace X] {E : ℕ → Submodule ℝ X} (hmono : Monotone E)
    {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X} (hmem : ∀ m h, J m h ∈ E (m + 1))
    (hsum : ∀ m, ∀ x ∈ E m, ∀ h, ‖x + J m h‖ = ‖x‖ + ‖J m h‖)
    (hunit : ∀ m (hm : 0 < m), ‖J m (uvec ⟨0, hm⟩)‖ = 1) :
    Nonempty (lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) := by
  sorry

end NormAttainment.Nuclear
