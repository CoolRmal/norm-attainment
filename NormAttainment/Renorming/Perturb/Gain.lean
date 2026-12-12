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

/-- The dual norm is bounded by its supremum over the unit ball. -/
theorem EquivNorm.dual_le_of_forall_le (N : EquivNorm 𝕜 X) {f : StrongDual 𝕜 X} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, N x ≤ 1 → ‖f x‖ ≤ c) : N.dual f ≤ c := by
  refine N.dual_le hc fun x => ?_
  have := EquivNorm.apply_le_div_mul_of_forall_le ((normSeminorm 𝕜 𝕜).comp f.toLinearMap) N
    one_pos (fun x hx => by simpa using h x hx) x
  simpa using this

/-- A sequence whose norms are eventually below every `ε > 0` tends to zero. -/
theorem tendsto_zero_of_forall_eventually_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {a : ℕ → E} (h : ∀ ε > 0, ∀ᶠ i in atTop, ‖a i‖ ≤ ε) : Tendsto a atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  exact (h (a / 2) (by linarith)).mono fun i hi => by linarith

/-- A compact operator maps bounded weak-star null sequences of functionals, composed on the
right, to norm null ones: `K` maps the unit ball into a compact set, on which the
equi-Lipschitz pointwise null sequence `g i` tends to zero uniformly. -/
theorem tendsto_dual_comp_of_isCompactOperator (N : EquivNorm 𝕜 X) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {g : ℕ → StrongDual 𝕜 X} {C : ℝ} (hg : ∀ i, N.dual (g i) ≤ C)
    (hg0 : WeakStarTendsto g 0) : Tendsto (fun i => N.dual ((g i).comp K)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact N.lower⁻¹
  set B := N.dual.lower⁻¹ * C with hBdef
  have hgB : ∀ i, ‖g i‖ ≤ B := fun i => (N.dual.norm_le_mul _).trans
    (mul_le_mul_of_nonneg_left (hg i) (inv_nonneg.2 N.dual.lower_pos.le))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgB 0)
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  have he : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hL he
  have hev : ∀ᶠ i in atTop, ∀ y ∈ t, ‖g i y‖ ≤ ε / 2 := by
    refine (Filter.eventually_all_finite htf).2 fun y _ => ?_
    have h0 := (hg0 y).norm
    simp only [zero_apply, norm_zero] at h0
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).mono fun i hi => hi.le
  refine hev.mono fun i hi => ?_
  rw [Real.norm_of_nonneg (N.dual.nonneg _)]
  have hBe : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine N.dual_le_of_forall_le hε.le fun x hx => ?_
  have hxB : x ∈ Metric.closedBall (0 : X) N.lower⁻¹ := by
    rw [mem_closedBall_zero_iff]
    exact (N.norm_le_mul x).trans (by
      simpa using mul_le_mul_of_nonneg_left hx (inv_nonneg.2 N.lower_pos.le))
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover (hKL ⟨x, hxB, rfl⟩))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h1 : ‖g i (K x - y)‖ ≤ B * (ε / (2 * (B + 1))) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hgB i) hxy.le (norm_nonneg _) hB)
  have h2 : ‖g i (K x)‖ ≤ ‖g i y‖ + ‖g i (K x - y)‖ := by
    rw [map_sub]
    simpa using norm_le_insert' (g i (K x)) (g i y)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  linarith [hi y hy]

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
  have hk : ∀ i, (ℓ i).k ∈ F.R (ℓ i).n := fun i => F.Ra_subset _ _ (hℓ i).2.1
  have hb := fun n => (P.base_isParam n).bounds
  have hu : ∀ i, N (F.u (ℓ i).n (ℓ i).k) ≤ 2 := fun i => by
    have h := F.norm_base_add_u _ _ (hk i)
    have h' : N (F.u (ℓ i).n (ℓ i).k) ≤ N ((P.base (ℓ i).n).x + F.u (ℓ i).n (ℓ i).k) +
        N (P.base (ℓ i).n).x := by
      simpa using map_sub_le_add N ((P.base (ℓ i).n).x + F.u (ℓ i).n (ℓ i).k)
        (P.base (ℓ i).n).x
    linarith [(hb (ℓ i).n).1]
  have hv : ∀ i, N.dual (F.v (ℓ i).n (ℓ i).k) ≤ 2 := fun i => by
    have h := F.dual_base_add_v _ _ (hk i)
    have h' : N.dual (F.v (ℓ i).n (ℓ i).k) ≤ N.dual ((P.base (ℓ i).n).f + F.v (ℓ i).n (ℓ i).k) +
        N.dual (P.base (ℓ i).n).f := by
      simpa using map_sub_le_add N.dual ((P.base (ℓ i).n).f + F.v (ℓ i).n (ℓ i).k)
        (P.base (ℓ i).n).f
    linarith [(hb (ℓ i).n).2.1]
  have hev : ∀ n₀, ∀ᶠ i in atTop, n₀ ≤ (ℓ i).n := fun n₀ => hn.eventually_ge_atTop n₀
  have hwu : WeakTendsto 𝕜 (fun i => F.u (ℓ i).n (ℓ i).k) 0 := fun φ => by
    rw [map_zero]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.u_weak φ ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ (hk i)
  have hwe : WeakTendsto 𝕜 (fun i => F.e (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun φ => by
    rw [map_zero]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.e_weak φ ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
  have hwv : WeakStarTendsto (fun i => F.v (ℓ i).n (ℓ i).k) 0 := fun w => by
    rw [zero_apply]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.v_weakStar w ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ (hk i)
  have hwe' : WeakStarTendsto (fun i => F.e' (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun w => by
    rw [zero_apply]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.e'_weakStar w ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
  have hKu := tendsto_of_isCompactOperator_of_weakTendsto hK hwu
  have hKe := tendsto_of_isCompactOperator_of_weakTendsto hK hwe
  rw [map_zero] at hKu hKe
  exact ⟨N.tendsto_zero_of_tendsto_zero hKu, N.tendsto_zero_of_tendsto_zero hKe,
    tendsto_dual_comp_of_isCompactOperator N hK hv hwv,
    tendsto_dual_comp_of_isCompactOperator N hK (fun i => F.dual_e' _ _ _ (hℓ i).2.2) hwe'⟩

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
