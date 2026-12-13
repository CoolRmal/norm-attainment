module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net
public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Range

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
  obtain ⟨c₁, hc₁, hc₁2, habc⟩ := KashinAux.exists_range_const hR
  refine ⟨c₁, hc₁, fun k => ?_⟩
  set B : ℝ := 5 + 2 * R / c₁ with hBdef
  have hB : 1 ≤ B := by
    have : 0 ≤ 2 * R / c₁ := by positivity
    linarith
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (4 * B ^ k) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N₀ + 1, fun Ω _ hN m hm W hW => ?_⟩
  have hNpos : 0 < Fintype.card Ω := by omega
  refine (KashinAux.range_measure_le hR hc₁ hNpos W).trans ?_
  rw [show (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  apply ENNReal.ofReal_le_ofReal
  set N := Fintype.card Ω with hNdef
  have h1 : (1 + 2 * R / c₁) ^ m * (18 * c₁) ^ N ≤ (1 / 2) ^ N :=
    KashinAux.pow_mul_pow_le_half_pow (by positivity) (by positivity) hc₁2 habc hm
  have h2 : B ^ Module.finrank ℝ W ≤ B ^ k := pow_le_pow_right₀ hB hW
  have h3 : 4 * B ^ k < 2 ^ N :=
    hN₀.trans_le (pow_le_pow_right₀ one_le_two (by omega))
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  calc (1 + 2 * R / c₁) ^ m * B ^ Module.finrank ℝ W * (18 * c₁) ^ N
      = B ^ Module.finrank ℝ W * ((1 + 2 * R / c₁) ^ m * (18 * c₁) ^ N) := by ring
    _ ≤ B ^ k * (1 / 2) ^ N := by gcongr
    _ = B ^ k / 2 ^ N := by rw [div_pow, one_pow]; ring
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ h2N (by norm_num)]
        linarith

end NormAttainment.Nuclear.Sim.Kashin
