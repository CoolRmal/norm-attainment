module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Sim.Kashin.GaussAux.Separated

/-!
# Volumetric nets (for Lemma `split`, blueprint §4.4)

`exists_finset_net` (leaf): a subset of the ball of radius `ρ` in a `d`-dimensional real normed
space has a `δ`-net, contained in it, of at most `(1 + 2ρ/δ)^d` points.

The volume bound for separated sets is `GaussAux.card_le_of_pairwise_lt_dist`
(`Sim/Kashin/GaussAux/Separated.lean`). A separated subset of `A` of maximal cardinality
(`Nat.findGreatest`, the cardinalities being bounded by `⌊(1 + 2ρ/δ)^d⌋`) is a `δ`-net: a point
of `A` at distance `> δ` from all of its points could be added to it.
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
  classical
  have hcard : ∀ T : Finset X, (↑T : Set X) ⊆ A →
      (T : Set X).Pairwise (fun a b => δ < dist a b) →
      (T.card : ℝ) ≤ (1 + 2 * ρ / δ) ^ Module.finrank ℝ X := fun T hTA hTsep =>
    GaussAux.card_le_of_pairwise_lt_dist hρ hδ T
      (fun t ht => mem_closedBall_zero_iff.1 (hA (hTA ht))) hTsep
  set K := ⌊(1 + 2 * ρ / δ) ^ Module.finrank ℝ X⌋₊
  -- `P n`: some `δ`-separated subset of `A` has exactly `n` points.
  let P : ℕ → Prop := fun n => ∃ T : Finset X, (↑T : Set X) ⊆ A ∧
    (T : Set X).Pairwise (fun a b => δ < dist a b) ∧ T.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hPK : ∀ n, P n → n ≤ K := by
    rintro n ⟨T, hTA, hTsep, rfl⟩
    exact Nat.le_floor (hcard T hTA hTsep)
  obtain ⟨T, hTA, hTsep, hTn⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le K) hP0
  refine ⟨T, hTA, hcard T hTA hTsep, fun a ha => ?_⟩
  by_contra! hfar
  have haT : a ∉ T := fun h => by have := hfar a h; rw [dist_self] at this; linarith
  have hP' : P (Nat.findGreatest P K + 1) := by
    refine ⟨insert a T, ?_, ?_, by rw [Finset.card_insert_of_notMem haT, hTn]⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset ha hTA
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hTsep, fun b hb _ => ⟨hfar b hb, ?_⟩⟩
      rw [dist_comm]
      exact hfar b hb
  have := Nat.le_findGreatest (hPK _ hP') hP'
  omega

end NormAttainment.Nuclear.Sim.Kashin
