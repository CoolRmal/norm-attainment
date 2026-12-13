module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net

/-!
# The range side of the Kashin splitting (for Lemma `split`, blueprint §4.4)

`range_bad_le` (leaf): for `m ≤ N/4`, with probability `≥ 3/4` either `‖Γ‖ > R √N` or every
unit `y` has `dist_{L₁}(Γ y, W) ≥ c₁`, for a fixed subspace `W` of dimension `≤ k` and
`N ≥ N₀(k)`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.Kashin

/-- **Range side.** (`l1Norm` and `l2Norm` are normalized: mass `1/N` at each point.)

*Proof.* Let `δ = c₁/R` and `T` a `δ`-net of the unit sphere of `ℓ₂ᵐ`
(`|T| ≤ (1 + 2R/c₁)ᵐ`). On the bad event, with `y, w` as in the event and `y₀ ∈ T` near `y`,
`‖Γ(y - y₀)‖_{L₁} ≤ ‖Γ(y - y₀)‖_{L₂} ≤ R δ = c₁`, so `‖Γ y₀ - w‖_{L₁} < 2c₁`; also
`‖Γ y₀‖_{L₁} ≤ R`, so `w` lies in `W ∩ {‖·‖_{L₁} ≤ R + 2c₁}`, which has a `c₁`-net `T_W` (in
`‖·‖_{L₁}`) of size `≤ (5 + 2R/c₁)ᵏ`. Hence the bad event is contained in the union over
`y₀ ∈ T`, `w₀ ∈ T_W` of `{‖Γ y₀ - w₀‖_{L₁} < 3c₁}`. As `Γ y₀` is standard Gaussian
(`map_gApply_gaussMat`; bound the preimage by a closed, measurable ball), each has probability
`≤ (6c₁N)^N / N! ≤ (6e c₁)^N` (`pi_gaussianReal_l1Ball_le`, `N! ≥ (N/e)^N`). With `m ≤ N/4`
the union bound is `≤ (5 + 2R/c₁)ᵏ ((1 + 2R/c₁)^{1/4} 6e c₁)^N`; choose `c₁` with
`(1 + 2R/c₁)^{1/4} 6e c₁ ≤ 1/2`, then `N₀` with `(5 + 2R/c₁)ᵏ 2^{-N₀} ≤ 1/4`. -/
theorem range_bad_le {R : ℝ} (hR : 0 < R) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, ∃ N₀ : ℕ,
    ∀ (Ω : Type) [Fintype Ω], N₀ ≤ Fintype.card Ω → ∀ m : ℕ, 4 * m ≤ Fintype.card Ω →
      ∀ W : Submodule ℝ (Ω → ℝ), Module.finrank ℝ W ≤ k →
        gaussMat Ω m {Γ | OpNormLe R Γ ∧ ∃ y : Fin m → ℝ, ∑ j, y j ^ 2 = 1 ∧
          ∃ w ∈ W, l1Norm (gApply Γ y - w) < c₁} ≤ 1 / 4 := by
  sorry

end NormAttainment.Nuclear.Sim.Kashin
