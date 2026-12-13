module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net
public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Kernel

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
  obtain ⟨p, θ, q, hp, hpρ, hθ, hθ2, hq, hqθ, hq4, hBq⟩ := KashinAux.exists_kernel_const hR hρ
  refine ⟨θ / (2 * p), by positivity, fun k => ?_⟩
  set B : ℝ := 1 + 4 / θ with hBdef
  have hB : 1 ≤ B := by
    have : 0 ≤ 4 / θ := by positivity
    linarith
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (4 * B ^ k) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N₀ + 1, fun Ω _ hN m hm W hW => ?_⟩
  have hNpos : 0 < Fintype.card Ω := by omega
  refine (KashinAux.kernel_measure_le hR hρ hp hpρ hθ hθ2 hq hqθ hq4 hBq hNpos hm W).trans ?_
  rw [show (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  apply ENNReal.ofReal_le_ofReal
  set N := Fintype.card Ω with hNdef
  have h2 : B ^ Module.finrank ℝ W ≤ B ^ k := pow_le_pow_right₀ hB hW
  have h3 : 4 * B ^ k < 2 ^ N :=
    hN₀.trans_le (pow_le_pow_right₀ one_le_two (by omega))
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have e : (2 : ℝ) ^ N * (1 / 4) ^ N = (1 / 2) ^ N := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ N * B ^ Module.finrank ℝ W * (1 / 4) ^ N
      = B ^ Module.finrank ℝ W * ((2 : ℝ) ^ N * (1 / 4) ^ N) := by ring
    _ = B ^ Module.finrank ℝ W * (1 / 2) ^ N := by rw [e]
    _ ≤ B ^ k * (1 / 2) ^ N := by gcongr
    _ = B ^ k / 2 ^ N := by rw [div_pow, one_pow]; ring
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ h2N (by norm_num)]
        linarith

end NormAttainment.Nuclear.Sim.Kashin
