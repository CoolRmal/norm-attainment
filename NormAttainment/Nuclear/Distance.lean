module

public import NormAttainment.Nuclear.Defs

/-!
# Lemma `distance`: (target) and norming give (dist)

Blueprint `blueprint/Nuclear.md`, §6.1. On the finite-dimensional span `L` of `ran W` and
`ran T W`, the restrictions `b(·, y)|_L`, `‖y‖ ≤ 1`, form a convex set dense in `B_{L*}` (by
norming), hence containing its interior; this gives `yᵢ ∈ B_Y` annihilating `ran W` with
`b(T W eᵢ, yᵢ) ≥ (1 - ε) dist(T W eᵢ, ran W)`. Apply (target) to `W`, `V eᵢ = aᵢ yᵢ`
(`∑ aᵢ² ≤ 1`) and the form `b(T ·, ·)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Lemma `distance`.** -/
theorem hasDistBound {b : X →L[ℝ] Y →L[ℝ] ℝ} (hb : ∀ x y, |b x y| ≤ ‖x‖ * ‖y‖)
    (hn : Norms b) {M : ℝ} (hM : 0 ≤ M) (ht : HasTarget b M) : HasDistBound X M := by
  sorry

end NormAttainment.Nuclear
