module

public import NormAttainment.Nuclear.Defs

/-!
# The limit pair: (target), (rep) and `g` for `X`

Blueprint `blueprint/Nuclear.md`, §5.4 (Lemma `limit` of the draft). From the round-by-round
properties recorded in `IsConstruction`:

* (target) with the constant `M` of the certificates: approximate an annihilating pair by
  annihilating pairs with columns in the stages (correcting columns of `V` by combinations of
  fixed `y₁, …, yₖ ∈ ⋃ F m` with `(b(xᵢ, yⱼ))` invertible), then by centres of the nets;
* (rep) with constant `2L`: approximate `U` within `‖U‖/2` by `‖U‖` times a centre and iterate
  on the residuals (geometric series of coefficient functions; uses completeness);
* `g(X) ≤ G`: test finite lists in a stage and restrict the operator, then approximate.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : X →L[ℝ] Y →L[ℝ] ℝ}
  {E : ℕ → Submodule ℝ X} {F : ℕ → Submodule ℝ Y} {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X}
  {G M L η : ℝ}

/-- Estimate (target) for the limit pair. -/
theorem IsConstruction.hasTarget (hC : IsConstruction b E F J G M L η) : HasTarget b M := by
  sorry

/-- Property (rep) for `X` with constant `2L` (`4/α` in the draft). -/
theorem IsConstruction.hasRep [CompleteSpace X] (hC : IsConstruction b E F J G M L η)
    (hL : 0 ≤ L) : HasRep X (2 * L) := by
  sorry

/-- `g(X) ≤ G`. -/
theorem IsConstruction.hasG_of_stages (hC : IsConstruction b E F J G M L η) : HasG X G := by
  sorry

end NormAttainment.Nuclear
