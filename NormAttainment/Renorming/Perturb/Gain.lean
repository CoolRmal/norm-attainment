module

public import NormAttainment.Renorming.Perturb.Scheme

/-!
# The gain and the comparison

Blueprint `blueprint/Perturb.md`, §10 and §11.6.

* `Families.gain` (leaf, §10): (renorm:gain), `|W(p)(T)| ≤ A(p)⁻² ‖T‖_{N'} + error` for
  `p ∈ 𝒫_ρ`, for any norm `N'` for which the lifts are admissible (`N' Y ≤ 1`, `N'* G ≤ 1`).
* `Families.compare` (leaf, §11.6): the expansion of `G_{ℓ'}(T Y_ℓ)` for two lifts in the same
  region.
* `tendsto_dual_comp_of_isCompactOperator` (leaf) and `Families.tendsto_K_terms`: the compact
  part of `T` annihilates residuals and codes of late regions.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A compact operator maps bounded weak-star null sequences of functionals, composed on the
right, to norm null ones (leaf): `K` maps `B` into a compact set, on which the equicontinuous
pointwise null sequence `g i` tends to zero uniformly. -/
theorem tendsto_dual_comp_of_isCompactOperator (N : EquivNorm 𝕜 X) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {g : ℕ → StrongDual 𝕜 X} {C : ℝ} (hg : ∀ i, N.dual (g i) ≤ C)
    (hg0 : WeakStarTendsto g 0) : Tendsto (fun i => N.dual ((g i).comp K)) atTop (𝓝 0) := by
  sorry

namespace Families

variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η) {θ s δ γ κ ξ : ℝ}

/-- Residuals and codes of late regions are annihilated by compact operators (from (R4), (C5)
and `tendsto_of_isCompactOperator_of_weakTendsto`, `tendsto_dual_comp_of_isCompactOperator`). -/
theorem tendsto_K_terms {K : X →L[𝕜] X} (hK : IsCompactOperator K) {ℓ : ℕ → Lift}
    (hℓ : ∀ i, F.Valid (ℓ i)) (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    Tendsto (fun i => N (K (F.u (ℓ i).n (ℓ i).k))) atTop (𝓝 0) ∧
      Tendsto (fun i => N (K (F.e (ℓ i).n (ℓ i).m (ℓ i).j))) atTop (𝓝 0) ∧
      Tendsto (fun i => N.dual ((F.v (ℓ i).n (ℓ i).k).comp K)) atTop (𝓝 0) ∧
      Tendsto (fun i => N.dual ((F.e' (ℓ i).n (ℓ i).m (ℓ i).j).comp K)) atTop (𝓝 0) := by
  sorry

/-- **The gain** (renorm:gain) (blueprint §10, leaf): averaging `G_ℓ(T Y_ℓ)` over the lifts of
the cell of `p` with weights `w_k ω_j / 2` gives `A(p̄)² (W(p̄)(T) + O(6 η / ρ))`, while each
`|G_ℓ(T Y_ℓ)| ≤ ‖T‖_{N'}`; then pass from the representative `p̄` to `p` (`D(p, p̄) < d`). -/
theorem gain (hC : Choice θ s ρ δ γ r κ d η ξ) (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T)
    (M' : EquivNorm 𝕜 X) (hY : ∀ ℓ, F.Valid ℓ → M' (F.Y δ γ ℓ) ≤ 1)
    (hG : ∀ ℓ, F.Valid ℓ → M'.dual (F.G δ γ ℓ) ≤ 1) {p : Param 𝕜 X} (hp : p.IsGood N ρ)
    (T : X →L[𝕜] X) :
    ‖p.W z T‖ ≤ (Param.A N δ p ^ 2)⁻¹ * M'.opNorm T +
      (6 * η / ρ + 3 * d) * (N.opNorm T + M'.opNorm T) := by
  sorry

/-- **The comparison** (blueprint §11.6, leaf): for valid lifts `ℓ, ℓ'` in the same region and
`p̄` the representative of the cell of `ℓ` or of `ℓ'`,
`G_{ℓ'}(T Y_ℓ) ≈ A A' ((1 - t) W(p̄)(T) + t f_{p̄}(T x_{p̄}))` with `1 - t = Lift.coef γ ℓ ℓ'`. -/
theorem compare (hC : Choice θ s ρ δ γ r κ d η ξ) (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hc : ‖c‖ ≤ 1) (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) {p : Param 𝕜 X}
    (hp : p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ)) -
        ((Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) : ℝ) : 𝕜) *
          (((ℓ.coef γ ℓ' : ℝ) : 𝕜) * p.W z (c • ContinuousLinearMap.id 𝕜 X + K) +
            ((1 - ℓ.coef γ ℓ' : ℝ) : 𝕜) * p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x))‖ ≤
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
          10 / ρ * (N (K (F.u ℓ.n ℓ.k)) + N (K (F.e ℓ.n ℓ.m ℓ.j)) +
            N.dual ((F.v ℓ'.n ℓ'.k).comp K) + N.dual ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K))) := by
  sorry

end Families

end NormAttainment
