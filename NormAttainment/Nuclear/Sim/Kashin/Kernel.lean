module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net

/-!
# The kernel side of the Kashin splitting (for Lemma `split`, blueprint §4.4)

`kernel_bad_le` (leaf): for `m ≥ ρ N`, with probability `≥ 3/4` either `‖Γ‖ > R √N` or no
`u` with `‖u‖_{L₂} = 1` and `Γᵀ u = 0` is `L₁`-closer than `c₂` to a fixed subspace `W` of
dimension `≤ k`, for `N ≥ N₀(k)`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.Kashin

/-- **Kernel side.** (`l1Norm`, `l2Norm` normalized; `‖·‖₂` below is unnormalized.)

*Proof.* Let `u` be bad, `r = u - w`, `‖r‖_{L₁} < c₂`. With `τ = c₂/c'` the set
`S = {|r| > τ}` has `|S| < c' N` (Markov), and `r_small = r 1_{Sᶜ}` has
`‖r_small‖_{L₂}² ≤ τ ‖r‖_{L₁} ≤ c₂²/c'`. So `u` is within `c₂/√c'` (in `L₂`) of the subspace
`W + ℝ^S` (dimension `≤ k + c'N`), in its ball of radius `2`. Take `θ`-nets of these balls for
all `S` with `|S| ≤ c'N`: at most `(e/c')^{c'N} (1 + 4/θ)^{k + c'N}` points. With
`c₂ = θ √c'`, a bad `u` has a net point `u₀` with `‖u - u₀‖_{L₂} ≤ 2θ`, hence
`‖u₀‖_{L₂} ≥ 1/2` and `‖Γᵀ u₀‖₂ = ‖Γᵀ(u₀ - u)‖₂ ≤ R √N · √N · 2θ`. As `Γᵀ u₀` has independent
`N(0, ‖u₀‖₂²)` coordinates with `‖u₀‖₂² ≥ N/4` (`map_gApplyT_gaussMat`), this has probability
`≤ (8Rθ/√ρ)ᵐ ≤ (8Rθ/√ρ)^{ρN}` (`pi_gaussianReal_l2Ball_le`). Choose `θ` with
`(8Rθ/√ρ)^ρ ≤ 1/4`, then `c'` with `((5e)/(θ c'))^{c'} ≤ 2`, then `N₀`. -/
theorem kernel_bad_le {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : ℕ,
    ∃ N₀ : ℕ, ∀ (Ω : Type) [Fintype Ω], N₀ ≤ Fintype.card Ω → ∀ m : ℕ,
      ρ * Fintype.card Ω ≤ m → ∀ W : Submodule ℝ (Ω → ℝ), Module.finrank ℝ W ≤ k →
        gaussMat Ω m {Γ | OpNormLe R Γ ∧ ∃ u : Ω → ℝ, l2Norm u = 1 ∧ gApplyT Γ u = 0 ∧
          ∃ w ∈ W, l1Norm (u - w) < c₂} ≤ 1 / 4 := by
  sorry

end NormAttainment.Nuclear.Sim.Kashin
