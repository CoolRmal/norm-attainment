module

public import NormAttainment.Nuclear.Defs

/-!
# Pietsch factorization through `ℓ²`

Blueprint `blueprint/Nuclear.md`, §7.1. If `π₂(S) ≤ L` on a separable Banach space then
`S = B A` with `A : X → ℓ²`, `‖A‖ ≤ 1`, `‖B‖ ≤ L`. Concretely: a positive semidefinite form `a`
with `a(x, x) ≤ ‖x‖²` and `‖S x‖² ≤ L² a(x, x)` (finite convex combinations of `f ⊗ f` on initial
segments of a dense sequence, then a pointwise limit), and Gram–Schmidt for `a` on the dense
sequence gives `A x = (a(x, uₖ))ₖ`, `B eₖ = S uₖ`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Pietsch factorization.** -/
theorem exists_factor [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (S : X →L[ℝ] X)
    {L : ℝ} (hL : 0 ≤ L) (h : HasPi2Bound S L) :
    ∃ (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ L ∧ S = B.comp A := by
  sorry

end NormAttainment.Nuclear
