module

public import Mathlib

/-!
# Separated sets in a ball (helper for `Sim/Kashin/Net.lean`)

`card_le_of_pairwise_lt_dist`: a finite subset `T` of the closed ball of radius `ρ` in a
`d`-dimensional real normed space whose points are pairwise at distance `> δ` has at most
`(1 + 2ρ/δ)^d` points.

*Proof.* Equip the space with its Borel σ-algebra and an additive Haar measure `μ`. The open
balls `ball(t, δ/2)`, `t ∈ T`, are pairwise disjoint (their centres are more than `δ` apart) and
lie in `ball(0, ρ + δ/2)`. Since `μ(ball(x, r)) = r^d μ(ball(0, 1))` for `r > 0`
(`Measure.addHaar_ball_of_pos`) and `0 < μ(ball(0, 1)) < ∞`, comparing measures gives
`|T| (δ/2)^d ≤ (ρ + δ/2)^d`, that is, `|T| ≤ ((ρ + δ/2)/(δ/2))^d = (1 + 2ρ/δ)^d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NormAttainment.Nuclear.Sim.GaussAux

/-- **Volume bound for separated sets.** A finite set in the closed ball of radius `ρ` of a
`d`-dimensional real normed space, with pairwise distances `> δ`, has at most `(1 + 2ρ/δ)^d`
points. -/
theorem card_le_of_pairwise_lt_dist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (T : Finset X)
    (hT : ∀ t ∈ T, ‖t‖ ≤ ρ) (hsep : (T : Set X).Pairwise fun a b => δ < dist a b) :
    (T.card : ℝ) ≤ (1 + 2 * ρ / δ) ^ Module.finrank ℝ X := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  set μ : Measure X := Measure.addHaar
  set d := Module.finrank ℝ X
  have hdisj : (T : Set X).PairwiseDisjoint fun t => Metric.ball t (δ / 2) := by
    intro a ha b hb hab
    exact Metric.ball_disjoint_ball (by linarith [hsep ha hb hab])
  have hsub : (⋃ t ∈ T, Metric.ball t (δ / 2)) ⊆ Metric.ball 0 (ρ + δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, ht, hx⟩ := hx
    rw [Metric.mem_ball] at hx ⊢
    have := hT t ht
    calc dist x 0 ≤ dist x t + dist t 0 := dist_triangle _ _ _
      _ < δ / 2 + ρ := by rw [dist_zero_right]; linarith
      _ = ρ + δ / 2 := add_comm _ _
  have h1 : μ (⋃ t ∈ T, Metric.ball t (δ / 2)) =
      T.card * (ENNReal.ofReal ((δ / 2) ^ d) * μ (Metric.ball 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun t _ => Metric.isOpen_ball.measurableSet)]
    simp_rw [Measure.addHaar_ball_of_pos μ _ (half_pos hδ)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : μ (Metric.ball (0 : X) (ρ + δ / 2)) =
      ENNReal.ofReal ((ρ + δ / 2) ^ d) * μ (Metric.ball 0 1) :=
    Measure.addHaar_ball_of_pos μ _ (by positivity)
  have hle := measure_mono (μ := μ) hsub
  rw [h1, h2, ← mul_assoc] at hle
  have hpos : μ (Metric.ball (0 : X) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hfin : μ (Metric.ball (0 : X) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h3 := (ENNReal.mul_le_mul_iff_left hpos hfin).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hq : 1 + 2 * ρ / δ = (ρ + δ / 2) / (δ / 2) := by field_simp; ring
  rw [hq, div_pow, le_div_iff₀ (by positivity)]
  exact h3

end NormAttainment.Nuclear.Sim.GaussAux
