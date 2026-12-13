module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Volumetric nets (for Lemma `split`, blueprint §4.4)

`exists_finset_net` (leaf): a subset of the ball of radius `ρ` in a `d`-dimensional real normed
space has a `δ`-net, contained in it, of at most `(1 + 2ρ/δ)^d` points.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim.Kashin

/-- **Volumetric net bound.**

*Proof.* Take a maximal `δ`-separated subset `T` of `A` (separated sets are finite with
bounded size, by the volume argument below, so a maximal one exists); it is a `δ`-net. The
balls `ball(t, δ/2)`, `t ∈ T`, are disjoint and contained in `ball(0, ρ + δ/2)`; comparing
Haar measures (`Measure.addHaar_ball`: `μ(ball(x, r)) = r^d μ(ball(0, 1))`) gives
`|T| (δ/2)^d ≤ (ρ + δ/2)^d`. -/
theorem exists_finset_net {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {A : Set X} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hA : A ⊆ Metric.closedBall 0 ρ) :
    ∃ T : Finset X, (↑T : Set X) ⊆ A ∧ (T.card : ℝ) ≤ (1 + 2 * ρ / δ) ^ Module.finrank ℝ X ∧
      ∀ a ∈ A, ∃ t ∈ T, dist a t ≤ δ := by
  sorry

end NormAttainment.Nuclear.Sim.Kashin
