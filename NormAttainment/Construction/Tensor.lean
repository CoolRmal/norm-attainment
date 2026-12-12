module

public import NormAttainment.Construction.Space
public import NormAttainment.Defs

/-!
# The tensor `z` (Section 2.6 of the draft)

`z_t = M^{-1} ∑_{j ∈ J_t} e_j ⊗ e_j^*` (`M = 4^t`), realised as the functional
`T ↦ M^{-1} ∑_{j ∈ J_t} e_j^*(T e_j)` on `𝓛(X)` (`zTensor`). By (low:walsh),
`(8M)^{-1} ∑_i u_{ti} ⊗ v_{ti} = M^{1/8} (z_t - z_{t+1})`, so `‖z_t - z_{t+1}‖ ≤ M^{-1/8}` since
`u_{ti}` and `v_{ti}` lie in the unit balls. Hence `z = lim_t z_t` exists in the closed span of
the elementary tensors, `z(I) = 1`, and `z` vanishes on compact operators because the coordinate
functionals tend weak-star to zero, uniformly on norm-compact sets. Reflexivity is not needed.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The tensor `z_t = M^{-1} ∑_{j ∈ J_t} e_j ⊗ e_j^*`, `M = 4^t`. -/
def zTensor (t : ℕ) : StrongDual 𝕜 (Space 𝕜 S →L[𝕜] Space 𝕜 S) :=
  ((4 ^ t : ℕ) : 𝕜)⁻¹ • ∑ j ∈ (LevelInterval.single t).coords S.t₀,
    ev (ι 𝕜 S (Finsupp.single j 1)) (coordFun 𝕜 S j)

/-- The matrix coefficient `e_j^*(T e_{j'})`. -/
def opCoef (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (j j' : ℕ) : 𝕜 :=
  coordFun 𝕜 S j (T (ι 𝕜 S (Finsupp.single j' 1)))

theorem zTensor_apply (t : ℕ) (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) :
    zTensor S t T = ((4 ^ t : ℕ) : 𝕜)⁻¹ *
      ∑ j ∈ (LevelInterval.single t).coords S.t₀, opCoef S T j j := by
  simp [zTensor, ev, opCoef]

theorem sum_coords_single {M : Type*} [AddCommMonoid M] {t : ℕ} (ht : S.t₀ ≤ t) (F : ℕ → M) :
    ∑ j ∈ (LevelInterval.single t).coords S.t₀, F j =
      ∑ c : Fin (4 ^ t), F (levelStart S.t₀ t + c) := by
  rw [LevelInterval.coords]
  simp only [LevelInterval.single]
  rw [levelStart_succ ht, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun c => F (levelStart S.t₀ t + c))]

theorem card_coords_single {t : ℕ} (ht : S.t₀ ≤ t) :
    ((LevelInterval.single t).coords S.t₀).card = 4 ^ t := by
  rw [LevelInterval.coords]
  simp only [LevelInterval.single]
  rw [levelStart_succ ht, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem zTensor_id {t : ℕ} (ht : S.t₀ ≤ t) :
    zTensor S t (ContinuousLinearMap.id 𝕜 (Space 𝕜 S)) = 1 := by
  rw [zTensor_apply]
  simp only [opCoef, ContinuousLinearMap.id_apply, coordFun_ι, Finsupp.single_eq_same,
    Finset.sum_const, card_coords_single S ht, nsmul_eq_mul, mul_one]
  have : ((4 ^ t : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 4) t).ne'
  rw [inv_mul_cancel₀ this]

theorem zTensor_mem_projTensor (t : ℕ) : zTensor S t ∈ projTensor 𝕜 (Space 𝕜 S) := by
  refine Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_))
  intro j _
  exact Submodule.subset_span ⟨(_, _), rfl⟩

/-- Expansion of `f(T x)` for rows placed on levels. -/
theorem toDual_placeRow_apply (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (t t' : ℕ)
    (a : Fin (4 ^ t) → ℝ) (b : Fin (4 ^ t') → ℝ) :
    toDual 𝕜 S (placeRow S.t₀ t a) (T (ι 𝕜 S (placeRow S.t₀ t' b))) =
      ∑ c, ∑ c', ((a c * b c' : ℝ) : 𝕜) *
        opCoef S T (levelStart S.t₀ t + c) (levelStart S.t₀ t' + c') := by
  simp only [placeRow, map_sum, sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finsupp.smul_single_one (b := ((b c' : ℝ) : 𝕜)),
    ← Finsupp.smul_single_one (b := ((a c : ℝ) : 𝕜))]
  simp only [map_smul, smul_apply, ← coordFun_eq_toDual, opCoef, smul_eq_mul, RCLike.ofReal_mul]
  ring

/-- Sums over the rows of two families of placed rows. -/
theorem sum_toDual_placeRow_apply (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) {t t' m : ℕ}
    (a : Fin m → Fin (4 ^ t) → ℝ) (b : Fin m → Fin (4 ^ t') → ℝ) :
    ∑ i, toDual 𝕜 S (placeRow S.t₀ t (a i)) (T (ι 𝕜 S (placeRow S.t₀ t' (b i)))) =
      ∑ c, ∑ c', ((∑ i, a i c * b i c' : ℝ) : 𝕜) *
        opCoef S T (levelStart S.t₀ t + c) (levelStart S.t₀ t' + c') := by
  simp_rw [toDual_placeRow_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [RCLike.ofReal_sum, Finset.sum_mul]

theorem sum_diag {n : ℕ} (r : ℝ) (G : Fin n → Fin n → 𝕜) :
    ∑ c, ∑ c', (((if c = c' then r else 0 : ℝ)) : 𝕜) * G c c' = (r : 𝕜) * ∑ c, G c c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [ite_eq_right (Ne.symm hc')]; simp)
    (by simp)]
  simp

/-- **(low:walsh)**: `∑_i v_{ti}(T u_{ti}) = 8 M^{1 + 1/8} (z_t(T) - z_{t+1}(T))`. -/
theorem sum_walsh_apply {t : ℕ} (ht : S.t₀ ≤ t) (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) :
    ∑ i, toDual 𝕜 S (walshFun S t i) (T (ι 𝕜 S (walshVec S t i))) =
      ((walshScale t ^ 2 * (8 * 4 ^ t) : ℝ) : 𝕜) * (zTensor S t T - zTensor S (t + 1) T) := by
  have hexp : ∀ i, toDual 𝕜 S (walshFun S t i) (T (ι 𝕜 S (walshVec S t i))) =
      ((walshScale t ^ 2 : ℝ) : 𝕜) *
        (toDual 𝕜 S (walshP S t i) (T (ι 𝕜 S (walshP S t i))) +
          toDual 𝕜 S (walshP S t i) (T (ι 𝕜 S (walshQ S t i))) -
          toDual 𝕜 S (walshQ S t i) (T (ι 𝕜 S (walshP S t i))) -
          toDual 𝕜 S (walshQ S t i) (T (ι 𝕜 S (walshQ S t i)))) := by
    intro i
    simp only [walshFun, walshVec, map_smul, map_sub, map_add, smul_apply, sub_apply,
      smul_eq_mul]
    push_cast; ring
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, walshP, walshQ,
    sum_toDual_placeRow_apply, S.W.col_pp, S.W.col_qq, S.W.col_pq]
  have hqp : ∀ c c', ∑ i, S.W.q t i c * S.W.p t i c' = 0 := fun c c' => by
    rw [← S.W.col_pq t c' c]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [hqp, sum_diag, RCLike.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero]
  rw [zTensor_apply, zTensor_apply, sum_coords_single S ht, sum_coords_single S (Nat.le_succ_of_le ht)]
  simp only [opCoef]
  have h4 : ((4 : ℕ) : 𝕜) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by norm_num : (4 : ℕ) ≠ 0))
  push_cast
  field_simp
  ring

theorem norm_toDual_walshFun_le_one {t : ℕ} (ht : S.t₀ ≤ t) (i : Fin (8 * 4 ^ t)) :
    ‖toDual 𝕜 S (walshFun S t i)‖ ≤ 1 :=
  norm_toDual_le_one (a := walshAtom 𝕜 S t i) (walshAtom_mem_V ht i)

theorem norm_zTensor_sub_le {t : ℕ} (ht : S.t₀ ≤ t) :
    ‖(zTensor S t - zTensor S (t + 1) : StrongDual 𝕜 (Space 𝕜 S →L[𝕜] Space 𝕜 S))‖ ≤
      (walshScale t ^ 2)⁻¹ := by
  have hs : 0 < walshScale t ^ 2 := pow_pos (walshScale_pos t) 2
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hs.le) fun T => ?_
  have h1 : ‖∑ i, toDual 𝕜 S (walshFun S t i) (T (ι 𝕜 S (walshVec S t i)))‖ ≤
      (8 * 4 ^ t) * ‖T‖ := by
    calc _ ≤ ∑ i, ‖toDual 𝕜 S (walshFun S t i) (T (ι 𝕜 S (walshVec S t i)))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (8 * 4 ^ t), ‖T‖ := Finset.sum_le_sum fun i _ => by
          calc _ ≤ ‖toDual 𝕜 S (walshFun S t i)‖ * ‖T (ι 𝕜 S (walshVec S t i))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * (‖T‖ * 1) := mul_le_mul (norm_toDual_walshFun_le_one S ht i)
                (T.le_opNorm_of_le (norm_ι_walshVec_le_one ht i)) (norm_nonneg _) zero_le_one
            _ = ‖T‖ := by ring
      _ = (8 * 4 ^ t) * ‖T‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  rw [sum_walsh_apply S ht T, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (by positivity)] at h1
  rw [sub_apply, inv_mul_eq_div, le_div_iff₀ hs]
  have h2 : (8 * 4 ^ t : ℝ) * (‖zTensor S t T - zTensor S (t + 1) T‖ * walshScale t ^ 2) ≤
      (8 * 4 ^ t) * ‖T‖ := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem inv_walshScale_sq_le {t n : ℕ} (h : n ≤ t) :
    (walshScale t ^ 2)⁻¹ ≤ 1 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
  rw [walshScale_eq, one_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) n,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ ((t : ℝ) / 8)) 2,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (n : ℝ) ≤ t := by exact_mod_cast h
  push_cast; linarith

/-- The coordinate functionals tend weak-star to zero. -/
theorem tendsto_coordFun (y : Space 𝕜 S) :
    Tendsto (fun j => coordFun 𝕜 S j y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx⟩ := denseRange_ι.exists_dist_lt y (half_pos hε)
  refine ⟨x.support.sup id + 1, fun j hj => ?_⟩
  have hxj : x j = 0 := by
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    simp only [id] at this
    omega
  rw [dist_zero_right]
  calc ‖coordFun 𝕜 S j y‖ = ‖coordFun 𝕜 S j (y - ι 𝕜 S x)‖ := by
        rw [map_sub, coordFun_ι, hxj, sub_zero]
    _ ≤ ‖coordFun 𝕜 S j‖ * ‖y - ι 𝕜 S x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖y - ι 𝕜 S x‖ := mul_le_mul_of_nonneg_right (norm_atomEval_le _) (norm_nonneg _)
    _ < ε := by rw [one_mul, ← dist_eq_norm]; linarith

/-- The coordinate functionals tend to zero uniformly on compact sets. -/
theorem eventually_norm_coordFun_le {C : Set (Space 𝕜 S)} (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ y ∈ C, ‖coordFun 𝕜 S j y‖ ≤ ε := by
  obtain ⟨t, -, htfin, hcover⟩ := finite_cover_balls_of_compact hC (half_pos hε)
  have hev : ∀ᶠ j in atTop, ∀ x ∈ t, ‖coordFun 𝕜 S j x‖ < ε / 2 :=
    (Filter.eventually_all_finite htfin).2 fun x _ => by
      have := (tendsto_coordFun S x).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
      simpa only [Metric.mem_ball, dist_zero_right] using this
  filter_upwards [hev] with j hj y hy
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hcover hy)
  have h1 := hj x hxt
  have h2 : ‖coordFun 𝕜 S j (y - x)‖ ≤ ‖y - x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_atomEval_le _))
  rw [Metric.mem_ball, dist_eq_norm] at hyx
  rw [map_sub] at h2
  calc ‖coordFun 𝕜 S j y‖ = ‖coordFun 𝕜 S j x + (coordFun 𝕜 S j y - coordFun 𝕜 S j x)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖coordFun 𝕜 S j x‖ + ‖coordFun 𝕜 S j y - coordFun 𝕜 S j x‖ := norm_add_le _ _
    _ ≤ ε := by linarith

/-- `z_t(K) → 0` for compact operators `K`. -/
theorem tendsto_zTensor_compact {K : Space 𝕜 S →L[𝕜] Space 𝕜 S} (hK : IsCompactOperator K) :
    Tendsto (fun n => zTensor S (S.t₀ + n) K) atTop (𝓝 0) := by
  obtain ⟨C, hC, hKC⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (K : Space 𝕜 S →ₗ[𝕜] Space 𝕜 S)) hK 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 (eventually_norm_coordFun_le S hC (half_pos hε))
  refine ⟨j₀, fun n hn => ?_⟩
  have ht : S.t₀ ≤ S.t₀ + n := Nat.le_add_right _ _
  have hterm : ∀ j ∈ (LevelInterval.single (S.t₀ + n)).coords S.t₀,
      ‖opCoef S K j j‖ ≤ ε / 2 := by
    intro j hj
    have hjn : j₀ ≤ j := by
      have h1 := sub_le_levelStart S.t₀ (S.t₀ + n)
      rw [LevelInterval.coords, Finset.mem_Ico] at hj
      simp only [LevelInterval.single] at hj
      omega
    refine hj₀ j hjn _ (hKC ⟨ι 𝕜 S (Finsupp.single j 1), ?_, rfl⟩)
    rw [mem_closedBall_zero_iff, norm_ι_single]
  rw [dist_zero_right, zTensor_apply, norm_mul, norm_inv, RCLike.norm_natCast]
  have hpos : (0 : ℝ) < ((4 ^ (S.t₀ + n) : ℕ) : ℝ) := by positivity
  calc ((4 ^ (S.t₀ + n) : ℕ) : ℝ)⁻¹ *
        ‖∑ j ∈ (LevelInterval.single (S.t₀ + n)).coords S.t₀, opCoef S K j j‖
      ≤ ((4 ^ (S.t₀ + n) : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ (LevelInterval.single (S.t₀ + n)).coords S.t₀, ε / 2 :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (inv_nonneg.2 hpos.le)
    _ = ε / 2 := by
        rw [Finset.sum_const, card_coords_single S ht, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
    _ < ε := half_lt_self hε

/-- **The tensor `z`**: some `z` in the closed span of the elementary tensors has `z(I) = 1` and
vanishes on compact operators. -/
theorem hasScalarTrace_space : HasScalarTrace 𝕜 (Space 𝕜 S) := by
  set z' : ℕ → StrongDual 𝕜 (Space 𝕜 S →L[𝕜] Space 𝕜 S) := fun n => zTensor S (S.t₀ + n)
  have hr : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hcauchy : CauchySeq z' := cauchySeq_of_le_geometric (f := z') _ 1 hr fun n => by
    refine (dist_eq_norm (z' n) (z' (n + 1))).trans_le ?_
    exact (norm_zTensor_sub_le S (Nat.le_add_right _ _)).trans
      (inv_walshScale_sq_le (Nat.le_add_left _ _))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have happ : ∀ T : Space 𝕜 S →L[𝕜] Space 𝕜 S, Tendsto (fun n => z' n T) atTop (𝓝 (z T)) :=
    fun T => ((ContinuousLinearMap.apply 𝕜 𝕜 T).continuous.tendsto z).comp hz
  refine ⟨z, ?_, ?_, fun K hK => tendsto_nhds_unique (happ K) (tendsto_zTensor_compact S hK)⟩
  · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hz
      (Eventually.of_forall fun n => zTensor_mem_projTensor S _)
  · have h1 := happ (ContinuousLinearMap.id 𝕜 (Space 𝕜 S))
    have h2 : (fun n => z' n (ContinuousLinearMap.id 𝕜 (Space 𝕜 S))) = fun _ => 1 :=
      funext fun n => zTensor_id S (Nat.le_add_right _ _)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

end NormAttainment.Construction
