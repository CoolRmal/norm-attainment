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

theorem norm_add₈_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g h : E) :
    ‖a + b + c + d + e + f + g + h‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := by
  have h1 := norm_add_le (a + b + c + d + e + f + g) h
  have h2 := norm_add_le (a + b + c + d + e + f) g
  have h3 := norm_add_le (a + b + c + d + e) f
  have h4 := norm_add_le (a + b + c + d) e
  have h5 := norm_add_le (a + b + c) d
  have h6 := norm_add_le (a + b) c
  have h7 := norm_add_le a b
  linarith

theorem Lift.sgn_mul_sgn {γ : ℝ} (hγ : 0 ≤ γ) (ℓ ℓ' : Lift) :
    ℓ.sgn γ * ℓ'.sgn γ = if ℓ.σ = ℓ'.σ then γ else -γ := by
  obtain ⟨_, _, _, _, _ | _⟩ := ℓ <;> obtain ⟨_, _, _, _, _ | _⟩ := ℓ' <;>
    simp [Lift.sgn, Real.mul_self_sqrt hγ]

theorem Lift.abs_coef_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ℓ ℓ' : Lift) :
    |ℓ.coef γ ℓ'| ≤ 1 := by
  unfold Lift.coef
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-! ### Convex combinations with real weights -/

theorem sum_ofReal_mul_const_add {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∑ j ∈ t, w j = 1) (C : 𝕜) (D : ι → 𝕜) :
    ∑ j ∈ t, ((w j : ℝ) : 𝕜) * (C + D j) = C + ∑ j ∈ t, ((w j : ℝ) : 𝕜) * D j := by
  have h : ∑ j ∈ t, ((w j : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  rw [Finset.sum_congr rfl fun j _ => mul_add (((w j : ℝ) : 𝕜)) C (D j),
    Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]

theorem sum_ofReal_mul_add_const {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∑ j ∈ t, w j = 1) (C : 𝕜) (D : ι → 𝕜) :
    ∑ j ∈ t, ((w j : ℝ) : 𝕜) * (D j + C) = ∑ j ∈ t, ((w j : ℝ) : 𝕜) * D j + C := by
  rw [Finset.sum_congr rfl fun j _ => by rw [add_comm (D j) C], sum_ofReal_mul_const_add t w hw,
    add_comm]

theorem norm_sum_ofReal_mul_le {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ j ∈ t, 0 ≤ w j) (hw : ∑ j ∈ t, w j = 1) (Z : ι → 𝕜) {B : ℝ}
    (hZ : ∀ j ∈ t, ‖Z j‖ ≤ B) : ‖∑ j ∈ t, ((w j : ℝ) : 𝕜) * Z j‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ t, ‖((w j : ℝ) : 𝕜) * Z j‖ ≤ ∑ j ∈ t, w j * B :=
        Finset.sum_le_sum fun j hj => by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 j hj)]
          exact mul_le_mul_of_nonneg_left (hZ j hj) (hw0 j hj)
    _ = B := by rw [← Finset.sum_mul, hw, one_mul]

/-- Averaging `(f + β v_k)(T (x + u_k))` (blueprint §10). -/
theorem sum_ofReal_mul_apply {ι : Type*} (t : Finset ι) (w : ι → ℝ) (hw : ∑ k ∈ t, w k = 1)
    (f : StrongDual 𝕜 X) (β : 𝕜) (v : ι → StrongDual 𝕜 X) (x : X) (u : ι → X)
    (T : X →L[𝕜] X) :
    ∑ k ∈ t, ((w k : ℝ) : 𝕜) * (f + β • v k) (T (x + u k)) =
      f (T x) + f (T (∑ k ∈ t, ((w k : ℝ) : 𝕜) • u k)) +
        β * (∑ k ∈ t, ((w k : ℝ) : 𝕜) • v k) (T x) +
        β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T (u k)) := by
  have h : ∑ k ∈ t, ((w k : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  calc ∑ k ∈ t, ((w k : ℝ) : 𝕜) * (f + β • v k) (T (x + u k))
      = ∑ k ∈ t, (((w k : ℝ) : 𝕜) * f (T x) + ((w k : ℝ) : 𝕜) * f (T (u k)) +
          β * (((w k : ℝ) : 𝕜) * v k (T x)) + β * (((w k : ℝ) : 𝕜) * v k (T (u k)))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [add_apply, smul_apply, map_add, smul_eq_mul]
        ring
    _ = (∑ k ∈ t, ((w k : ℝ) : 𝕜)) * f (T x) + ∑ k ∈ t, ((w k : ℝ) : 𝕜) * f (T (u k)) +
          β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T x) +
          β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T (u k)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
        rw [h, one_mul]
        simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]

variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η) {θ s δ γ κ ξ : ℝ}

/-- The expansion of a lifted evaluation `G_ℓ(T Y_ℓ)` in powers of the sign `s_σ`. -/
theorem G_apply_Y (δ γ : ℝ) (ℓ : Lift) (T : X →L[𝕜] X) :
    F.G δ γ ℓ (T (F.Y δ γ ℓ)) = ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) ^ 2 *
      (((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k) (T ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k)) +
        ((ℓ.sgn γ : ℝ) : 𝕜) * (((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k)
            (T (F.e ℓ.n ℓ.m ℓ.j)) +
          (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j (T ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k))) +
        ((ℓ.sgn γ : ℝ) : 𝕜) ^ 2 * ((P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j (T (F.e ℓ.n ℓ.m ℓ.j)))) := by
  simp only [Families.G, Families.Y, smul_apply, map_smul, map_add, add_apply, smul_eq_mul]
  ring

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
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hd := hC.d_pos
  have hη0 := hC.η_pos
  have hTN := N.opNorm_nonneg T
  have hTM := M'.opNorm_nonneg T
  obtain ⟨n, m, hact, hD⟩ := P.exists_active p hp
  have hqb := (P.rep_isParam n m).bounds
  have hpb := hp.isParam.bounds
  have hβ := P.norm_β_le_two hC hact
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hqb.1 hqb.2.1
  obtain ⟨hA1p, hAp⟩ := Param.A_mem hδ.le hpb.1 hpb.2.1
  -- each lifted evaluation is bounded by `‖T‖_{M'}`
  have hM : ∀ ℓ, F.Valid ℓ → ‖F.G δ γ ℓ (T (F.Y δ γ ℓ))‖ ≤ M'.opNorm T := fun ℓ hℓ =>
    (M'.norm_apply_le_dual_mul _ _).trans <| by
      calc M'.dual (F.G δ γ ℓ) * M' (T (F.Y δ γ ℓ)) ≤ 1 * (M'.opNorm T * 1) :=
            mul_le_mul (hG ℓ hℓ) ((M'.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (hY ℓ hℓ) hTM)) (M'.nonneg _) zero_le_one
        _ = _ := by ring
  -- abbreviations
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Param.A N δ (P.rep n m) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → 𝕜, ∀ k, g k =
      ((P.rep n m).f + P.β γ n m • F.v n k) (T ((P.rep n m).x + F.u n k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → 𝕜, ∀ j, Ψ j = F.e' n m j (T (F.e n m j)) := ⟨_, fun _ => rfl⟩
  -- the average over the sign
  have hpair : ∀ k j, F.G δ γ ⟨n, m, k, j, true⟩ (T (F.Y δ γ ⟨n, m, k, j, true⟩)) +
      F.G δ γ ⟨n, m, k, j, false⟩ (T (F.Y δ γ ⟨n, m, k, j, false⟩)) =
      2 * ((A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))) := by
    intro k j
    have h1 : ((Lift.sgn γ ⟨n, m, k, j, true⟩ : ℝ) : 𝕜) = ((Real.sqrt γ : ℝ) : 𝕜) := by
      simp [Lift.sgn]
    have h2 : ((Lift.sgn γ ⟨n, m, k, j, false⟩ : ℝ) : 𝕜) = -((Real.sqrt γ : ℝ) : 𝕜) := by
      simp [Lift.sgn]
    have hs : ((Real.sqrt γ : ℝ) : 𝕜) ^ 2 = (γ : 𝕜) := by
      rw [← RCLike.ofReal_pow, Real.sq_sqrt hγ0]
    rw [F.G_apply_Y, F.G_apply_Y, h1, h2, hg, hΨ, hAdef]
    linear_combination (2 * ((Param.A N δ (P.rep n m) : ℝ) : 𝕜) ^ 2 *
      ((P.rep n m).c * F.e' n m j (T (F.e n m j)))) * hs
  have hΦ : ∀ k ∈ F.Ra n m, ∀ j ∈ F.Q n m,
      ‖(A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))‖ ≤ M'.opNorm T := by
    intro k hk j hj
    have h1 := hM _ (show F.Valid ⟨n, m, k, j, true⟩ from ⟨hact, hk, hj⟩)
    have h2 := hM _ (show F.Valid ⟨n, m, k, j, false⟩ from ⟨hact, hk, hj⟩)
    have h3 : ‖(2 : 𝕜) * ((A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j)))‖
        ≤ 2 * M'.opNorm T := by
      rw [← hpair]
      exact (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, RCLike.norm_two] at h3
    linarith
  -- the double average
  have hSnorm : ‖∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * ∑ j ∈ F.Q n m,
      ((F.wc n m j : ℝ) : 𝕜) * ((A : 𝕜) ^ 2 * g k +
        (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j)))‖ ≤ M'.opNorm T :=
    norm_sum_ofReal_mul_le _ _ (fun k _ => F.wa_nonneg n m k) (F.wa_sum n m) _ fun k hk =>
      norm_sum_ofReal_mul_le _ _ (fun j _ => F.wc_nonneg n m j) (F.wc_sum n m) _ fun j hj =>
        hΦ k hk j hj
  have hSval : ∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * ∑ j ∈ F.Q n m,
      ((F.wc n m j : ℝ) : 𝕜) * ((A : 𝕜) ^ 2 * g k +
        (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))) =
      (A : 𝕜) ^ 2 * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * g k +
        (γ : 𝕜) * ((P.rep n m).c * ∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j)) := by
    simp only [sum_ofReal_mul_const_add _ _ (F.wc_sum n m)]
    rw [sum_ofReal_mul_add_const _ _ (F.wa_sum n m), mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hgsum := sum_ofReal_mul_apply (F.Ra n m) (F.wa n m) (F.wa_sum n m) (P.rep n m).f
    (P.β γ n m) (F.v n) (P.rep n m).x (F.u n) T
  simp only [← hg] at hgsum
  -- the four error terms
  have he1 : ‖(P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k))‖ ≤
      η * N.opNorm T :=
    calc _ ≤ N.dual (P.rep n m).f * N (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * (N.opNorm T * η) :=
          mul_le_mul hqb.2.1 ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (F.mazur_u n m) hTN)) (N.nonneg _) zero_le_one
      _ = _ := by ring
  have he2 : ‖P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k)
      (T (P.rep n m).x)‖ ≤ 2 * (η * N.opNorm T) := by
    rw [norm_mul]
    refine mul_le_mul hβ ?_ (norm_nonneg _) zero_le_two
    calc _ ≤ N.dual (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) * N (T (P.rep n m).x) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ η * (N.opNorm T * 1) :=
          mul_le_mul (F.mazur_v n m) ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hqb.1 hTN)) (N.nonneg _) hη0.le
      _ = _ := by ring
  have he3 : ‖P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
      (P.base n).c * z T)‖ ≤ 2 * (η * N.opNorm T) := by
    rw [norm_mul]
    exact mul_le_mul hβ (F.mazur_uv n m T) (norm_nonneg _) zero_le_two
  have he4 : ‖(γ : 𝕜) * ((P.rep n m).c *
      (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T))‖ ≤ γ * (2 * (η * N.opNorm T)) := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Param.norm_c_le_two (P.rep_isParam n m)) ?_
      (norm_nonneg _) zero_le_two) hγ0
    simp only [hΨ]
    exact F.code_mazur n m T
  -- the identity `Σ = A² (W(p̄)(T) + error)`
  have hβc := P.β_mul_base_c hρ γ hact
  push_cast at hβc
  have hid : (A : 𝕜) ^ 2 * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * g k +
      (γ : 𝕜) * ((P.rep n m).c * ∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j)) =
      (A : 𝕜) ^ 2 * ((P.rep n m).W z T +
        ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T)))) := by
    rw [hgsum, Param.W_apply]
    linear_combination ((A : 𝕜) ^ 2 * z T) * hβc
  rw [hSval, hid, norm_mul, norm_pow, RCLike.norm_ofReal] at hSnorm
  have hA0 : 0 < A := by rw [hAdef]; linarith
  rw [abs_of_pos hA0, ← le_inv_mul_iff₀ (by positivity)] at hSnorm
  -- `|W(p̄)(T)| ≤ A(p̄)⁻² ‖T‖_{M'} + 6 η ‖T‖_N`
  have hδ1 : δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hδρ1 : δ * ρ ≤ 1 * 1 := mul_le_mul hδ1 hρ1 hρ.le zero_le_one
  have hγ2 : γ * (2 * (η * N.opNorm T)) ≤ 1 / 2 * (2 * (η * N.opNorm T)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hWq : ‖(P.rep n m).W z T‖ ≤ (A ^ 2)⁻¹ * M'.opNorm T + 6 * (η * N.opNorm T) := by
    have h1 := norm_sub_le ((P.rep n m).W z T +
        ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T))))
      ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T)))
    rw [add_sub_cancel_right] at h1
    have h2 := (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl) |>.trans
      (add_le_add (add_le_add (add_le_add he1 he2) he3) he4)
    linarith
  -- from `p̄` to `p`
  have hWpq := Param.norm_W_sub_le hzN hpb.2.1 hqb.1 (p := p) (q := P.rep n m) T
  have hWpq' : ‖p.W z T - (P.rep n m).W z T‖ ≤ 2 * d * N.opNorm T :=
    hWpq.trans (mul_le_mul_of_nonneg_right (by linarith) hTN)
  have hsplit : ‖p.W z T‖ ≤ ‖(P.rep n m).W z T‖ + ‖p.W z T - (P.rep n m).W z T‖ := by
    simpa using norm_add_le ((P.rep n m).W z T) (p.W z T - (P.rep n m).W z T)
  have hinv : (A ^ 2)⁻¹ ≤ (Param.A N δ p ^ 2)⁻¹ + d := by
    have hab : |Param.A N δ p - A| ≤ δ * (d / 20) := by
      rw [hAdef, Param.A, Param.A, show 1 + δ * Param.H N p - (1 + δ * Param.H N (P.rep n m)) =
        δ * (Param.H N p - Param.H N (P.rep n m)) by ring, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left ((Param.abs_H_sub_le p _).trans (by linarith)) hδ.le
    have hA1' : 1 ≤ A := by rw [hAdef]; linarith
    have hAp1 : 1 ≤ Param.A N δ p := by linarith
    rw [← sub_le_iff_le_add', inv_sub_inv (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    have h1 := abs_le.1 hab
    have h2 : 1 ≤ A ^ 2 * Param.A N δ p ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1') (one_le_pow₀ hAp1)
    have h3 : Param.A N δ p ^ 2 - A ^ 2 ≤ δ * (d / 20) * (Param.A N δ p + A) := by
      have : Param.A N δ p ^ 2 - A ^ 2 = (Param.A N δ p - A) * (Param.A N δ p + A) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1.2 (by linarith)
    have h4 : δ * (d / 20) * (Param.A N δ p + A) ≤ 1 * (d / 20) * 4 := by
      have hA2 : A ≤ 1 + δ := by rw [hAdef]; exact hA
      exact mul_le_mul (mul_le_mul_of_nonneg_right hδ1 (by positivity)) (by linarith)
        (by linarith) (by positivity)
    exact (h3.trans (h4.trans (by linarith))).trans (le_mul_of_one_le_right hd.le h2)
  have h6 : 6 * η ≤ 6 * η / ρ := by
    rw [le_div_iff₀ hρ]
    exact mul_le_of_le_one_right (by positivity) hρ1
  have h7 := mul_le_mul_of_nonneg_right hinv hTM
  have h8 := mul_le_mul_of_nonneg_right h6 hTN
  have h9 : 0 ≤ 6 * η / ρ * M'.opNorm T := mul_nonneg (by positivity) hTM
  have h10 := mul_nonneg hd.le hTM
  have h11 := mul_nonneg hd.le hTN
  linarith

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
  obtain ⟨n, m, k, j, σ⟩ := ℓ
  obtain ⟨n', m', k', j', σ'⟩ := ℓ'
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hact', hk', hj'⟩ := hℓ'
  dsimp only at hn hact hk hj hact' hk' hj' hp ⊢
  subst hn
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hη0 := hC.η_pos.le
  have hr0 := hC.r_pos.le
  have hsq0 := Real.sqrt_nonneg γ
  have hδ1 : δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hδρ1 : δ * ρ ≤ 1 * 1 := mul_le_mul hδ1 hρ1 hρ.le zero_le_one
  have hsq1 : Real.sqrt γ ≤ 1 / 1000 := by linarith
  have hγ1 : γ ≤ 1 / 2 := by linarith
  have hkR := F.Ra_subset _ _ hk
  have hkR' := F.Ra_subset _ _ hk'
  have hu := F.norm_u_le hkR
  have hv' := F.dual_v_le hkR'
  have he := F.norm_e _ _ _ hj
  have he' := F.dual_e' _ _ _ hj'
  have hqb := (P.rep_isParam n m).bounds
  have hqb' := (P.rep_isParam n m').bounds
  have hc' := Param.norm_c_le_two (P.rep_isParam n m')
  have hβ' := P.norm_β_le_two hC hact'
  have key : ∀ (φ : StrongDual 𝕜 X) (y : X) {a b : ℝ}, N.dual φ ≤ a → N y ≤ b →
      ‖φ y‖ ≤ a * b := fun φ y a b ha hb => (N.norm_apply_le_dual_mul φ y).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hzT : z T = c := by
    rw [hTdef, map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
  have hTy : ∀ y, N (T y) ≤ 2 * N y := fun y =>
    (N.le_opNorm T y).trans (mul_le_mul_of_nonneg_right hT (N.nonneg _))
  -- abbreviations
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = Lift.coef γ ⟨n, m, k, j, σ⟩ ⟨n, m', k', j', σ'⟩ :=
    ⟨_, rfl⟩
  rw [← hκ₀]
  have hκabs : ‖((κ₀ : ℝ) : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, hκ₀]
    exact Lift.abs_coef_le hγ0 (by linarith) _ _
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : 𝕜, s₁ = ((Lift.sgn γ ⟨n, m, k, j, σ⟩ : ℝ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : 𝕜, s₂ = ((Lift.sgn γ ⟨n, m', k', j', σ'⟩ : ℝ) : 𝕜) := ⟨_, rfl⟩
  have hns₁ : ‖s₁‖ ≤ 1 / 1000 := by rw [hs₁, Lift.norm_sgn]; linarith
  have hns₂ : ‖s₂‖ ≤ 1 / 1000 := by rw [hs₂, Lift.norm_sgn]; linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = if m = m' then 0 else r := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hεdef]; split_ifs <;> linarith
  obtain ⟨E9, hE9⟩ : ∃ E9 : 𝕜, E9 = (P.rep n m').f (T (P.rep n m).x) +
      (κ₀ : 𝕜) * (P.rep n m').c * c - (p.f (T p.x) + (κ₀ : 𝕜) * p.c * c) := ⟨_, rfl⟩
  -- the bounds depending on whether the two cells coincide
  have hεb : ‖(P.rep n m').f (F.u n k)‖ ≤ η + 2 * ε ∧
      ‖(P.rep n m').f (F.e n m j)‖ ≤ η + 3 * ε ∧
      ‖F.v n k' (P.rep n m).x‖ ≤ η + 2 * ε ∧ ‖F.e' n m' j' (P.rep n m).x‖ ≤ η + 3 * ε ∧
      ‖E9‖ ≤ 6 * ε := by
    by_cases hm : m = m'
    · subst m'
      rw [ite_eq_left rfl] at hεdef
      subst ε
      refine ⟨by simpa using F.rep_f_u n m k hk, by simpa using (F.code_rep n m j hj).2,
        by simpa using F.v_rep_x n m k' hk', by simpa using (F.code_rep n m j' hj').1, ?_⟩
      rw [hE9]
      rcases hp with rfl | rfl <;> simp
    · rw [ite_eq_right hm] at hεdef
      subst ε
      obtain ⟨hx, hf, hc₀⟩ := P.rep_sub_base hact
      obtain ⟨hx', hf', hc₀'⟩ := P.rep_sub_base hact'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h1 := F.base_f_u n k hkR n le_rfl
        have h2 := key ((P.rep n m').f - (P.base n).f) (F.u n k) hf'.le hu
        have h3 : (P.rep n m').f (F.u n k) =
            (P.base n).f (F.u n k) + ((P.rep n m').f - (P.base n).f) (F.u n k) := by
          rw [sub_apply]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := (F.code_base n m j hj).2
        have h2 := key ((P.rep n m').f - (P.base n).f) (F.e n m j) hf'.le he
        have h3 : (P.rep n m').f (F.e n m j) =
            (P.base n).f (F.e n m j) + ((P.rep n m').f - (P.base n).f) (F.e n m j) := by
          rw [sub_apply]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := F.v_base_x n k' hkR' n le_rfl
        have h2 := key (F.v n k') ((P.rep n m).x - (P.base n).x) hv' hx.le
        have h3 : F.v n k' (P.rep n m).x =
            F.v n k' (P.base n).x + F.v n k' ((P.rep n m).x - (P.base n).x) := by
          rw [map_sub]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := (F.code_base n m' j' hj').1
        have h2 := key (F.e' n m' j') ((P.rep n m).x - (P.base n).x) he' hx.le
        have h3 : F.e' n m' j' (P.rep n m).x =
            F.e' n m' j' (P.base n).x + F.e' n m' j' ((P.rep n m).x - (P.base n).x) := by
          rw [map_sub]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · rw [hE9]
        rcases hp with rfl | rfl
        · have hff : N.dual ((P.rep n m').f - (P.rep n m).f) ≤ 2 * r := by
            have heq : (P.rep n m').f - (P.rep n m).f =
                ((P.rep n m').f - (P.base n).f) - ((P.rep n m).f - (P.base n).f) := by abel
            rw [heq]
            exact (map_sub_le_add _ _ _).trans (by linarith)
          have hcc : ‖(P.rep n m').c - (P.rep n m).c‖ ≤ 2 * r := by
            have heq : (P.rep n m').c - (P.rep n m).c =
                ((P.rep n m').c - (P.base n).c) - ((P.rep n m).c - (P.base n).c) := by abel
            rw [heq]
            exact (norm_sub_le _ _).trans (by linarith)
          have h1 := key _ (T (P.rep n m).x) hff ((hTy _).trans
            (by linarith [hqb.1] : 2 * N (P.rep n m).x ≤ 2 * 1))
          have heq : (P.rep n m').f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m').c * c -
              ((P.rep n m).f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m).c * c) =
              ((P.rep n m').f - (P.rep n m).f) (T (P.rep n m).x) +
                (κ₀ : 𝕜) * c * ((P.rep n m').c - (P.rep n m).c) := by
            rw [sub_apply]
            ring
          have h2 : ‖(κ₀ : 𝕜) * c * ((P.rep n m').c - (P.rep n m).c)‖ ≤ 1 * 1 * (2 * r) := by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul hκabs hc (norm_nonneg _) zero_le_one) hcc
              (norm_nonneg _) (by norm_num)
          rw [heq]
          refine (norm_add_le _ _).trans ?_
          linarith
        · have hxx : N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * r := by
            have heq : (P.rep n m).x - (P.rep n m').x =
                ((P.rep n m).x - (P.base n).x) - ((P.rep n m').x - (P.base n).x) := by abel
            rw [heq]
            exact (map_sub_le_add _ _ _).trans (by linarith)
          have heq : (P.rep n m').f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m').c * c -
              ((P.rep n m').f (T (P.rep n m').x) + (κ₀ : 𝕜) * (P.rep n m').c * c) =
              (P.rep n m').f (T ((P.rep n m).x - (P.rep n m').x)) := by
            rw [map_sub, map_sub]
            ring
          rw [heq]
          have h1 := key _ _ hqb'.2.1 ((hTy _).trans
            (by linarith : 2 * N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * (2 * r)))
          linarith
  -- the compact part
  obtain ⟨Ek, hEk⟩ : ∃ Ek : 𝕜, Ek =
      ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        (K (F.u n k)) +
      s₁ * ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        (K (F.e n m j)) +
      P.β γ n m' * ((F.v n k').comp K) (P.rep n m).x +
      s₂ * (P.rep n m').c * ((F.e' n m' j').comp K) (P.rep n m).x := ⟨_, rfl⟩
  have hg' : N.dual ((P.rep n m').f + P.β γ n m' • F.v n k' +
      (s₂ * (P.rep n m').c) • F.e' n m' j') ≤ 3 := by
    have h1 := F.dual_rep_add_β_le hact' hkR' γ
    have h2 := P.norm_β_sub_one_le_of_choice hC hact'
    have h3 : N.dual ((s₂ * (P.rep n m').c) • F.e' n m' j') ≤ 1 / 1000 * 2 * 3 := by
      rw [map_smul_eq_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hns₂ hc' (norm_nonneg _) (by norm_num)) he' (N.dual.nonneg _)
        (by norm_num)
    have h4 := map_add_le_add N.dual ((P.rep n m').f + P.β γ n m' • F.v n k')
      ((s₂ * (P.rep n m').c) • F.e' n m' j')
    have h5 : r ≤ 1 / 1000 := by nlinarith
    linarith
  have hEkb : ‖Ek‖ ≤ 3 * N (K (F.u n k)) + 3 * N (K (F.e n m j)) +
      2 * N.dual ((F.v n k').comp K) + 2 * N.dual ((F.e' n m' j').comp K) := by
    have h1 := key _ (K (F.u n k)) hg' le_rfl
    have h2 : ‖s₁ * ((P.rep n m').f + P.β γ n m' • F.v n k' +
        (s₂ * (P.rep n m').c) • F.e' n m' j') (K (F.e n m j))‖ ≤ 1 * (3 * N (K (F.e n m j))) := by
      rw [norm_mul]
      exact mul_le_mul (by linarith) (key _ _ hg' le_rfl) (norm_nonneg _) zero_le_one
    have h3 : ‖P.β γ n m' * ((F.v n k').comp K) (P.rep n m).x‖ ≤
        2 * (N.dual ((F.v n k').comp K) * 1) := by
      rw [norm_mul]
      exact mul_le_mul hβ' (key _ _ le_rfl hqb.1) (norm_nonneg _) zero_le_two
    have h4 : ‖s₂ * (P.rep n m').c * ((F.e' n m' j').comp K) (P.rep n m).x‖ ≤
        1 * 2 * (N.dual ((F.e' n m' j').comp K) * 1) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one)
        (key _ _ le_rfl hqb.1) (norm_nonneg _) (by norm_num)
    rw [hEk]
    refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
    linarith
  -- the primal part
  obtain ⟨Ep, hEp⟩ : ∃ Ep : 𝕜, Ep =
      ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        ((P.rep n m).x + F.u n k + s₁ • F.e n m j) -
      (P.rep n m').f (P.rep n m).x - (κ₀ : 𝕜) * (P.rep n m').c := ⟨_, rfl⟩
  have hκdec : (κ₀ : 𝕜) * (P.rep n m').c =
      (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0) +
        (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0) := by
    have hss := Lift.sgn_mul_sgn hγ0 ⟨n, m, k, j, σ⟩ ⟨n, m', k', j', σ'⟩
    dsimp only at hss
    rw [hκ₀, hs₁, hs₂, ← RCLike.ofReal_mul, hss]
    simp only [Lift.coef]
    split_ifs <;> push_cast <;> ring
  have hEpdec : Ep = (P.rep n m').f (F.u n k) + s₁ * (P.rep n m').f (F.e n m j) +
      P.β γ n m' * F.v n k' (P.rep n m).x +
      (P.β γ n m' * F.v n k' (F.u n k) -
        (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0)) +
      s₁ * (P.β γ n m' * F.v n k' (F.e n m j)) +
      s₂ * (P.rep n m').c * F.e' n m' j' (P.rep n m).x +
      s₂ * (P.rep n m').c * F.e' n m' j' (F.u n k) +
      (s₁ * s₂ * (P.rep n m').c * F.e' n m' j' (F.e n m j) -
        (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0)) := by
    rw [hEp, hκdec]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hD2 : ‖s₁ * (P.rep n m').f (F.e n m j)‖ ≤ 1 * (η + 3 * ε) := by
    rw [norm_mul]
    exact mul_le_mul (by linarith) hεb.2.1 (norm_nonneg _) zero_le_one
  have hD3 : ‖P.β γ n m' * F.v n k' (P.rep n m).x‖ ≤ 2 * (η + 2 * ε) := by
    rw [norm_mul]
    exact mul_le_mul hβ' hεb.2.2.1 (norm_nonneg _) zero_le_two
  have hD4 : ‖P.β γ n m' * F.v n k' (F.u n k) -
      (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0)‖ ≤ 2 * η := by
    by_cases hkk : k = k'
    · subst k'
      rw [ite_eq_left rfl, ← P.β_mul_base_c hρ γ hact', ← mul_sub, norm_mul]
      exact mul_le_mul hβ' (F.v_u_diag n k hkR) (norm_nonneg _) zero_le_two
    · rw [ite_eq_right hkk, sub_zero, norm_mul]
      exact mul_le_mul hβ' (F.v_u_ne n k hkR n k' hkR' (by simpa using hkk)) (norm_nonneg _)
        zero_le_two
  have hD5 : ‖s₁ * (P.β γ n m' * F.v n k' (F.e n m j))‖ ≤ 1 * (2 * η) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (by linarith) (mul_le_mul hβ' (F.code_res n m j hj k' hkR').2
      (norm_nonneg _) zero_le_two) (by positivity) zero_le_one
  have hD6 : ‖s₂ * (P.rep n m').c * F.e' n m' j' (P.rep n m).x‖ ≤ 1 * 2 * (η + 3 * ε) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one) hεb.2.2.2.1
      (norm_nonneg _) (by norm_num)
  have hD7 : ‖s₂ * (P.rep n m').c * F.e' n m' j' (F.u n k)‖ ≤ 1 * 2 * η := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one)
      (F.code_res n m' j' hj' k hkR).1 (norm_nonneg _) (by norm_num)
  have hD8 : ‖s₁ * s₂ * (P.rep n m').c * F.e' n m' j' (F.e n m j) -
      (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0)‖ ≤ 1 * 1 * 2 * η := by
    by_cases hmj : m = m' ∧ j = j'
    · rw [ite_eq_left hmj]
      obtain ⟨rfl, rfl⟩ := hmj
      rw [F.e'_e _ _ _ hj, mul_one, sub_self, norm_zero]
      positivity
    · rw [ite_eq_right hmj, sub_zero, norm_mul, norm_mul, norm_mul]
      have hne : (n, m, j) ≠ (n, m', j') := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hmj ⟨h.2.1, h.2.2⟩
      exact mul_le_mul (mul_le_mul (mul_le_mul (by linarith) (by linarith) (norm_nonneg _)
        zero_le_one) hc' (norm_nonneg _) (by norm_num)) (F.e'_e_ne n m j hj n m' j' hj' hne)
        (norm_nonneg _) (by norm_num)
  have hEpb : ‖Ep‖ ≤ 14 * η + 15 * ε := by
    rw [hEpdec]
    refine (norm_add₈_le _ _ _ _ _ _ _ _).trans ?_
    linarith [hεb.1]
  -- assembly
  have hA0 : 0 ≤ Param.A N δ (P.rep n m) := by
    linarith [(Param.A_mem hδ.le hqb.1 hqb.2.1).1]
  have hA0' : 0 ≤ Param.A N δ (P.rep n m') := by
    linarith [(Param.A_mem hδ.le hqb'.1 hqb'.2.1).1]
  calc _ = ‖((Param.A N δ (P.rep n m) * Param.A N δ (P.rep n m') : ℝ) : 𝕜) *
        (c * Ep + Ek + E9)‖ := by
        congr 1
        rw [hEp, hEk, hE9, Param.W_apply, hzT, hs₁, hs₂]
        simp only [Families.G, Families.Y, hTdef, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul,
          ContinuousLinearMap.comp_apply]
        push_cast
        ring
    _ ≤ _ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hA0 hA0')]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA0 hA0')
        have h1 : ‖c * Ep‖ ≤ 14 * η + 15 * ε := by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hEpb
        have h2 : 14 * η ≤ 14 * η / ρ := by
          rw [le_div_iff₀ hρ]
          exact mul_le_of_le_one_right (by positivity) hρ1
        have h3 : 21 * ε ≤ if m = m' then 0 else 21 * r / ρ := by
          rw [hεdef]
          split_ifs
          · simp
          · rw [le_div_iff₀ hρ]
            exact mul_le_of_le_one_right (by positivity) hρ1
        have hKs : 0 ≤ N (K (F.u n k)) + N (K (F.e n m j)) +
            N.dual ((F.v n k').comp K) + N.dual ((F.e' n m' j').comp K) :=
          add_nonneg (add_nonneg (add_nonneg (N.nonneg _) (N.nonneg _)) (N.dual.nonneg _))
            (N.dual.nonneg _)
        have h4 : 3 ≤ 10 / ρ := by
          rw [le_div_iff₀ hρ]
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hKs
        have h6 := N.nonneg (K (F.u n k))
        have h7 := N.nonneg (K (F.e n m j))
        have h8 := N.dual.nonneg ((F.v n k').comp K)
        have h9 := N.dual.nonneg ((F.e' n m' j').comp K)
        refine norm_add₃_le.trans ?_
        linarith [hεb.2.2.2.2]

end Families

end NormAttainment
