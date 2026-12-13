module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net

/-!
# The norm of a Gaussian matrix (for Lemma `split`, blueprint §4.4)

`exists_opNormLe` (leaf): there is an absolute `R` with `Pr(‖Γ‖ > R √N) ≤ 1/4` for Gaussian
`N × m` matrices with `m ≤ N`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.Kashin

/-- **Norm of a Gaussian matrix.**

*Proof.* Take `1/4`-nets `T₁` of the unit sphere of `ℓ₂^Ω` and `T₂` of that of `ℓ₂ᵐ`
(`exists_finset_net`, sizes `≤ 9^N`, `9^m`). If `|⟨x, Γ y⟩| ≤ R √N / 2` on `T₁ × T₂`, then
`‖Γ‖ ≤ R √N` (the usual approximation: `‖Γ‖ ≤ sup_{T₁ × T₂} + (1/4 + 1/4 + 1/16) ‖Γ‖`). Each
`⟨x, Γ y⟩` is `N(0, 1)` for unit `x, y` (`map_inner_gApply_gaussMat`), so by the Gaussian tail
and the union bound the failure probability is `≤ 81^N · 2 exp(-R² N / 8) ≤ 1/4` for, e.g.,
`R = 8` (using `m ≤ N`, `N ≥ 1`). -/
theorem exists_opNormLe : ∃ R : ℝ, 0 < R ∧ ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (m : ℕ),
    m ≤ Fintype.card Ω → gaussMat Ω m {Γ | ¬ OpNormLe R Γ} ≤ 1 / 4 := by
  sorry

end NormAttainment.Nuclear.Sim.Kashin
