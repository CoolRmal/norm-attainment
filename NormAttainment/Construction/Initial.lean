module

public import NormAttainment.Construction.Atoms

/-!
# The initial vectors and functionals (Section 2.1 of the draft)

The rows of the Walsh data are placed on the levels by `placeRow`. This file computes

* the coordinates of the placed rows (`placeRow_apply_add`, `placeRow_apply_eq_zero`), their
  supports, and their pairings (`pair_placeRow_same`, `pair_placeRow_of_ne`);
* the bounds `|v(u)| ≤ 1` for all initial vectors `u ∈ U₀` (coordinate vectors and `u_{ti}`) and
  initial functionals `v ∈ V₀` (coordinate functionals and `v_{ti}`), from the bounds of
  `WalshData` and `t₀ ≥ 4` (`norm_pair_initial_coord_le_one`, `norm_pair_initial_walshVec_le_one`).

For the level `t` we use `M^{1/16} = 2^{t/8}` (`walshScale_eq`) and `|p_{tic}| = 2^{-t}`,
`|q_{tic}| = 2^{-t-1}` (`abs_p`, `abs_q`).
-/

@[expose] public section

noncomputable section

open Real

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Placed rows -/

theorem placeRow_apply (t₀ t : ℕ) (row : Fin (4 ^ t) → ℝ) (j : ℕ) :
    (placeRow t₀ t row : ℕ →₀ 𝕜) j =
      ∑ c : Fin (4 ^ t), if levelStart t₀ t + c = j then ((row c : ℝ) : 𝕜) else 0 := by
  simp [placeRow, Finsupp.single_apply]

theorem placeRow_apply_add (t₀ t : ℕ) (row : Fin (4 ^ t) → ℝ) (c : Fin (4 ^ t)) :
    (placeRow t₀ t row : ℕ →₀ 𝕜) (levelStart t₀ t + c) = ((row c : ℝ) : 𝕜) := by
  rw [placeRow_apply, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [ite_eq_right]
    intro h
    exact hc' (Fin.ext (by omega))
  · simp

/-- A placed row has at most one nonzero coordinate equal to `row c` at each `j`. -/
theorem placeRow_apply_eq_zero_or (t₀ t : ℕ) (row : Fin (4 ^ t) → ℝ) (j : ℕ) :
    (placeRow t₀ t row : ℕ →₀ 𝕜) j = 0 ∨ ∃ c, (placeRow t₀ t row : ℕ →₀ 𝕜) j = ((row c : ℝ) : 𝕜) := by
  by_cases h : ∃ c : Fin (4 ^ t), levelStart t₀ t + c = j
  · obtain ⟨c, rfl⟩ := h
    exact Or.inr ⟨c, placeRow_apply_add t₀ t row c⟩
  · push Not at h
    left
    rw [placeRow_apply]
    exact Finset.sum_eq_zero fun c _ => ite_eq_right (h c)

theorem placeRow_apply_eq_zero {t₀ t : ℕ} (ht : t₀ ≤ t) (row : Fin (4 ^ t) → ℝ) {j : ℕ}
    (hj : j ∉ (LevelInterval.single t).coords t₀) : (placeRow t₀ t row : ℕ →₀ 𝕜) j = 0 := by
  rw [placeRow_apply]
  refine Finset.sum_eq_zero fun c _ => ite_eq_right ?_
  rintro rfl
  apply hj
  rw [LevelInterval.coords, Finset.mem_Ico]
  simp only [LevelInterval.single]
  rw [levelStart_succ ht]
  exact ⟨Nat.le_add_right _ _, by have := c.2; omega⟩

theorem support_placeRow_subset {t₀ t : ℕ} (ht : t₀ ≤ t) (row : Fin (4 ^ t) → ℝ) :
    (placeRow t₀ t row : ℕ →₀ 𝕜).support ⊆ (LevelInterval.single t).coords t₀ := by
  intro j hj
  by_contra h
  exact (Finsupp.mem_support_iff.1 hj) (placeRow_apply_eq_zero ht row h)

/-- Two rows placed on the same level pair to their inner product. -/
theorem pair_placeRow_same (t₀ t : ℕ) (a b : Fin (4 ^ t) → ℝ) :
    pair (placeRow t₀ t a : ℕ →₀ 𝕜) (placeRow t₀ t b) = ((∑ c, a c * b c : ℝ) : 𝕜) := by
  have hb : (placeRow t₀ t b : ℕ →₀ 𝕜) =
      ∑ c : Fin (4 ^ t), Finsupp.single (levelStart t₀ t + c) ((b c : ℝ) : 𝕜) := rfl
  rw [hb, pair_sum_right]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pair_single_right, placeRow_apply_add]

/-- Rows placed on different levels pair to zero. -/
theorem pair_placeRow_of_ne {t₀ t t' : ℕ} (ht : t₀ ≤ t) (ht' : t₀ ≤ t') (hne : t ≠ t')
    (a : Fin (4 ^ t) → ℝ) (b : Fin (4 ^ t') → ℝ) :
    pair (placeRow t₀ t a : ℕ →₀ 𝕜) (placeRow t₀ t' b) = 0 := by
  apply pair_eq_zero_of_disjoint
  refine Finset.disjoint_of_subset_left (support_placeRow_subset ht a)
    (Finset.disjoint_of_subset_right (support_placeRow_subset ht' b) ?_)
  apply LevelInterval.disjoint_coords
  intro h
  simp only [LevelInterval.Meets, LevelInterval.single] at h
  omega

/-! ### Sizes of the entries -/

theorem walshScale_eq (t : ℕ) : walshScale t = (2 : ℝ) ^ ((t : ℝ) / 8) := by
  rw [walshScale, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem abs_eq_of_sq_eq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : |x| = y := by
  have := (sq_eq_sq₀ (abs_nonneg x) hy).1 (by rw [sq_abs, h])
  exact this

theorem abs_p {t₀ : ℕ} (W : WalshData t₀) (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) :
    |W.p t i c| = (2 : ℝ) ^ (-(t : ℝ)) := by
  apply abs_eq_of_sq_eq (by positivity)
  rw [W.p_sq, Real.rpow_neg (by norm_num), inv_pow, Real.rpow_natCast, ← pow_mul,
    one_div, show (4 : ℝ) ^ t = 2 ^ (t * 2) by rw [pow_mul']; norm_num]

theorem abs_q {t₀ : ℕ} (W : WalshData t₀) (t : ℕ) (i : Fin (8 * 4 ^ t))
    (c : Fin (4 ^ (t + 1))) : |W.q t i c| = (2 : ℝ) ^ (-((t : ℝ) + 1)) := by
  apply abs_eq_of_sq_eq (by positivity)
  rw [W.q_sq, show ((t : ℝ) + 1) = ((t + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), inv_pow, Real.rpow_natCast, ← pow_mul,
    one_div, show (4 : ℝ) ^ (t + 1) = 2 ^ ((t + 1) * 2) by rw [pow_mul']; norm_num]

/-- `(4^t)^{-1/4} = 2^{-t/2}`. -/
theorem four_pow_rpow_neg_quarter (t : ℕ) :
    ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-((t : ℝ) / 2)) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1; ring

variable (S : Setup)

theorem walshFun_apply (t : ℕ) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    (walshFun S t i : ℕ →₀ 𝕜) j = ((walshScale t : ℝ) : 𝕜) *
      ((placeRow S.t₀ t (S.W.p t i) : ℕ →₀ 𝕜) j - (placeRow S.t₀ (t + 1) (S.W.q t i)) j) := by
  simp only [walshFun, walshP, walshQ, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]

theorem walshVec_apply (t : ℕ) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    (walshVec S t i : ℕ →₀ 𝕜) j = ((walshScale t : ℝ) : 𝕜) *
      ((placeRow S.t₀ t (S.W.p t i) : ℕ →₀ 𝕜) j + (placeRow S.t₀ (t + 1) (S.W.q t i)) j) := by
  simp only [walshVec, walshP, walshQ, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]

/-- `|M^{1/16} p_{tic}|, |M^{1/16} q_{tic}| ≤ 1/2` for `t ≥ 2`, so the coordinates of `u_{ti}`
and `v_{ti}` are at most `1` in modulus. -/
theorem norm_scale_mul_placeRow_le {t : ℕ} (ht : 2 ≤ t) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    ‖((walshScale t : ℝ) : 𝕜)‖ * ‖(placeRow S.t₀ t (S.W.p t i) : ℕ →₀ 𝕜) j‖ ≤ 1 / 2 ∧
    ‖((walshScale t : ℝ) : 𝕜)‖ * ‖(placeRow S.t₀ (t + 1) (S.W.q t i) : ℕ →₀ 𝕜) j‖ ≤ 1 / 2 := by
  have hs : ‖((walshScale t : ℝ) : 𝕜)‖ = (2 : ℝ) ^ ((t : ℝ) / 8) := by
    rw [RCLike.norm_ofReal, abs_of_pos (walshScale_pos t), walshScale_eq]
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have key : (2 : ℝ) ^ ((t : ℝ) / 8) * (2 : ℝ) ^ (-(t : ℝ)) ≤ 1 / 2 := by
    rw [← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ ((t : ℝ) / 8 + -(t : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  constructor
  · rcases placeRow_apply_eq_zero_or (𝕜 := 𝕜) S.t₀ t (S.W.p t i) j with h | ⟨c, h⟩
    · rw [h, norm_zero, mul_zero]; norm_num
    · rw [h, hs, RCLike.norm_ofReal, abs_p]; exact key
  · rcases placeRow_apply_eq_zero_or (𝕜 := 𝕜) S.t₀ (t + 1) (S.W.q t i) j with h | ⟨c, h⟩
    · rw [h, norm_zero, mul_zero]; norm_num
    · rw [h, hs, RCLike.norm_ofReal, abs_q]
      refine le_trans ?_ key
      gcongr
      · norm_num
      · linarith

theorem norm_walshFun_apply_le {t : ℕ} (ht : 2 ≤ t) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    ‖(walshFun S t i : ℕ →₀ 𝕜) j‖ ≤ 1 := by
  rw [walshFun_apply, norm_mul]
  obtain ⟨h1, h2⟩ := norm_scale_mul_placeRow_le (𝕜 := 𝕜) S ht i j
  calc _ ≤ ‖((walshScale t : ℝ) : 𝕜)‖ * (‖(placeRow S.t₀ t (S.W.p t i) : ℕ →₀ 𝕜) j‖ +
        ‖(placeRow S.t₀ (t + 1) (S.W.q t i) : ℕ →₀ 𝕜) j‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 1 := by rw [mul_add]; linarith

theorem norm_walshVec_apply_le {t : ℕ} (ht : 2 ≤ t) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    ‖(walshVec S t i : ℕ →₀ 𝕜) j‖ ≤ 1 := by
  rw [walshVec_apply, norm_mul]
  obtain ⟨h1, h2⟩ := norm_scale_mul_placeRow_le (𝕜 := 𝕜) S ht i j
  calc _ ≤ ‖((walshScale t : ℝ) : 𝕜)‖ * (‖(placeRow S.t₀ t (S.W.p t i) : ℕ →₀ 𝕜) j‖ +
        ‖(placeRow S.t₀ (t + 1) (S.W.q t i) : ℕ →₀ 𝕜) j‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ 1 := by rw [mul_add]; linarith

theorem walshFun_apply_mem_F₀ (t : ℕ) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    (walshFun S t i : ℕ →₀ 𝕜) j ∈ F₀ 𝕜 S := by
  rw [walshFun_apply, mul_sub, placeRow_apply, placeRow_apply, Finset.mul_sum, Finset.mul_sum]
  refine sub_mem (sum_mem fun c _ => ?_) (sum_mem fun c _ => ?_)
  · split_ifs
    · rw [← RCLike.ofReal_mul]; exact walshScale_mul_p_mem_F₀ S t i c
    · rw [mul_zero]; exact zero_mem _
  · split_ifs
    · rw [← RCLike.ofReal_mul]; exact walshScale_mul_q_mem_F₀ S t i c
    · rw [mul_zero]; exact zero_mem _

theorem walshVec_apply_mem_F₀ (t : ℕ) (i : Fin (8 * 4 ^ t)) (j : ℕ) :
    (walshVec S t i : ℕ →₀ 𝕜) j ∈ F₀ 𝕜 S := by
  rw [walshVec_apply, mul_add, placeRow_apply, placeRow_apply, Finset.mul_sum, Finset.mul_sum]
  refine add_mem (sum_mem fun c _ => ?_) (sum_mem fun c _ => ?_)
  · split_ifs
    · rw [← RCLike.ofReal_mul]; exact walshScale_mul_p_mem_F₀ S t i c
    · rw [mul_zero]; exact zero_mem _
  · split_ifs
    · rw [← RCLike.ofReal_mul]; exact walshScale_mul_q_mem_F₀ S t i c
    · rw [mul_zero]; exact zero_mem _

theorem support_walshFun_subset {t : ℕ} (ht : S.t₀ ≤ t) (i : Fin (8 * 4 ^ t)) :
    (walshFun S t i : ℕ →₀ 𝕜).support ⊆ (LevelInterval.pairOf t).coords S.t₀ := by
  intro j hj
  by_contra h
  apply Finsupp.mem_support_iff.1 hj
  have h1 : j ∉ (LevelInterval.single t).coords S.t₀ := fun h' =>
    h (LevelInterval.coords_mono (I := .single t) (J := .pairOf t)
      ⟨le_rfl, Nat.le_succ t⟩ h')
  have h2 : j ∉ (LevelInterval.single (t + 1)).coords S.t₀ := fun h' =>
    h (LevelInterval.coords_mono (I := .single (t + 1)) (J := .pairOf t)
      ⟨Nat.le_succ t, le_rfl⟩ h')
  rw [walshFun_apply, placeRow_apply_eq_zero ht _ h1,
    placeRow_apply_eq_zero (Nat.le_succ_of_le ht) _ h2, sub_zero, mul_zero]

theorem support_walshVec_subset {t : ℕ} (ht : S.t₀ ≤ t) (i : Fin (8 * 4 ^ t)) :
    (walshVec S t i : ℕ →₀ 𝕜).support ⊆ (LevelInterval.pairOf t).coords S.t₀ := by
  intro j hj
  by_contra h
  apply Finsupp.mem_support_iff.1 hj
  have h1 : j ∉ (LevelInterval.single t).coords S.t₀ := fun h' =>
    h (LevelInterval.coords_mono (I := .single t) (J := .pairOf t)
      ⟨le_rfl, Nat.le_succ t⟩ h')
  have h2 : j ∉ (LevelInterval.single (t + 1)).coords S.t₀ := fun h' =>
    h (LevelInterval.coords_mono (I := .single (t + 1)) (J := .pairOf t)
      ⟨Nat.le_succ t, le_rfl⟩ h')
  rw [walshVec_apply, placeRow_apply_eq_zero ht _ h1,
    placeRow_apply_eq_zero (Nat.le_succ_of_le ht) _ h2, add_zero, mul_zero]

/-! ### The pairings of the initial data -/

theorem pair_walshFun_walshVec (t t' : ℕ) (i : Fin (8 * 4 ^ t)) (i' : Fin (8 * 4 ^ t')) :
    pair (walshFun S t' i' : ℕ →₀ 𝕜) (walshVec S t i) =
      ((walshScale t' : ℝ) : 𝕜) * ((walshScale t : ℝ) : 𝕜) *
        (pair (walshP S t' i') (walshP S t i) + pair (walshP S t' i') (walshQ S t i) -
          pair (walshQ S t' i') (walshP S t i) - pair (walshQ S t' i') (walshQ S t i)) := by
  rw [walshFun, walshVec, pair_smul_left, pair_smul_right, pair_sub_left, pair_add_right,
    pair_add_right]
  ring

/-- `|v_{t'i'}(u_{ti})| ≤ 1`: the cross pairings of the initial data (Section 2.1), from the
bounds of `WalshData` and `t₀ ≥ 4`. Equal indices give `0`. -/
theorem norm_pair_walshFun_walshVec_le {t t' : ℕ} (ht : S.t₀ ≤ t) (ht' : S.t₀ ≤ t')
    (i : Fin (8 * 4 ^ t)) (i' : Fin (8 * 4 ^ t')) :
    ‖pair (walshFun S t' i' : ℕ →₀ 𝕜) (walshVec S t i)‖ ≤ 1 := by
  have h4 := S.four_le_t₀
  have hsc : ∀ s : ℕ, ‖((walshScale s : ℝ) : 𝕜)‖ = (2 : ℝ) ^ ((s : ℝ) / 8) := fun s => by
    rw [RCLike.norm_ofReal, abs_of_pos (walshScale_pos s), walshScale_eq]
  rw [pair_walshFun_walshVec]
  simp only [walshP, walshQ]
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · rcases Nat.lt_or_ge (t' + 1) t with hlt2 | hge
    · -- `t' + 1 < t`: disjoint levels
      rw [pair_placeRow_of_ne ht' ht (by omega), pair_placeRow_of_ne ht' (by omega) (by omega),
        pair_placeRow_of_ne (by omega) ht (by omega),
        pair_placeRow_of_ne (by omega) (by omega) (by omega)]
      simp
    · -- `t = t' + 1`
      obtain rfl : t = t' + 1 := by omega
      rw [pair_placeRow_of_ne ht' ht (by omega), pair_placeRow_of_ne ht' (by omega) (by omega),
        pair_placeRow_same, pair_placeRow_of_ne (by omega) (by omega) (by omega)]
      simp only [zero_add, zero_sub, sub_zero, norm_mul, norm_neg, hsc, RCLike.norm_ofReal]
      have hcross := S.W.cross t' ht' i i'
      have hcomm : ∑ c, S.W.q t' i' c * S.W.p (t' + 1) i c =
          ∑ c, S.W.p (t' + 1) i c * S.W.q t' i' c :=
        Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hcomm]
      calc (2 : ℝ) ^ ((t' : ℝ) / 8) * (2 : ℝ) ^ (((t' + 1 : ℕ) : ℝ) / 8) *
            |∑ c, S.W.p (t' + 1) i c * S.W.q t' i' c|
          ≤ (2 : ℝ) ^ ((t' : ℝ) / 8) * (2 : ℝ) ^ (((t' + 1 : ℕ) : ℝ) / 8) *
            ((4 : ℝ) ^ (t' + 1)) ^ (-(1 / 4 : ℝ)) := by gcongr
        _ ≤ 1 := by
          rw [four_pow_rpow_neg_quarter, ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          have := (Nat.cast_nonneg t' : (0 : ℝ) ≤ t')
          push_cast; linarith
  · -- `t = t'`
    rw [pair_placeRow_same, pair_placeRow_of_ne ht' (by omega) (by omega),
      pair_placeRow_of_ne (by omega) ht' (by omega), pair_placeRow_same]
    simp only [add_zero, sub_zero, norm_mul, hsc]
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
    by_cases hii : i = i'
    · subst hii
      have hp : ∑ c, S.W.p t' i c * S.W.p t' i c = 1 := by
        simp_rw [← sq, S.W.p_sq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      have hq : ∑ c, S.W.q t' i c * S.W.q t' i c = 1 := by
        simp_rw [← sq, S.W.q_sq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      rw [hp, hq, sub_self, abs_zero, mul_zero]; norm_num
    · have hpp := S.W.row_pp t' ht' i' i (Ne.symm hii)
      have hqq := S.W.row_qq t' ht' i' i (Ne.symm hii)
      have h2 : ((4 : ℝ) ^ (t' + 1)) ^ (-(1 / 4 : ℝ)) ≤ ((4 : ℝ) ^ t') ^ (-(1 / 4 : ℝ)) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ t')
      calc (2 : ℝ) ^ ((t' : ℝ) / 8) * (2 : ℝ) ^ ((t' : ℝ) / 8) *
            |∑ c, S.W.p t' i' c * S.W.p t' i c - ∑ c, S.W.q t' i' c * S.W.q t' i c|
          ≤ (2 : ℝ) ^ ((t' : ℝ) / 8) * (2 : ℝ) ^ ((t' : ℝ) / 8) *
            (((4 : ℝ) ^ t') ^ (-(1 / 4 : ℝ)) + ((4 : ℝ) ^ t') ^ (-(1 / 4 : ℝ))) := by
            gcongr
            exact le_trans (abs_sub _ _) (add_le_add hpp (le_trans hqq h2))
        _ = 2 * (2 : ℝ) ^ ((t' : ℝ) / 8 + (t' : ℝ) / 8 + -((t' : ℝ) / 2)) := by
            rw [four_pow_rpow_neg_quarter, Real.rpow_add (by norm_num),
              Real.rpow_add (by norm_num)]
            ring
        _ ≤ 2 * (2 : ℝ) ^ (-1 : ℝ) := by
            gcongr
            · norm_num
            · have : (4 : ℝ) ≤ t' := by exact_mod_cast le_trans h4 ht'
              linarith
        _ = 1 := by norm_num
  · rcases Nat.lt_or_ge (t + 1) t' with hlt2 | hge
    · -- `t + 1 < t'`: disjoint levels
      rw [pair_placeRow_of_ne ht' ht (by omega), pair_placeRow_of_ne ht' (by omega) (by omega),
        pair_placeRow_of_ne (by omega) ht (by omega),
        pair_placeRow_of_ne (by omega) (by omega) (by omega)]
      simp
    · -- `t' = t + 1`
      obtain rfl : t' = t + 1 := by omega
      rw [pair_placeRow_of_ne ht' ht (by omega), pair_placeRow_same,
        pair_placeRow_of_ne (by omega) ht (by omega),
        pair_placeRow_of_ne (by omega) (by omega) (by omega)]
      simp only [zero_add, sub_zero, norm_mul, hsc, RCLike.norm_ofReal]
      have hcross := S.W.cross t ht i' i
      calc (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) / 8) * (2 : ℝ) ^ ((t : ℝ) / 8) *
            |∑ c, S.W.p (t + 1) i' c * S.W.q t i c|
          ≤ (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) / 8) * (2 : ℝ) ^ ((t : ℝ) / 8) *
            ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by gcongr
        _ ≤ 1 := by
          rw [four_pow_rpow_neg_quarter, ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
          push_cast; linarith

/-- Every initial functional `w` has `|w(e_j)| ≤ 1`. -/
theorem norm_pair_initial_coord_le_one {w : Atom 𝕜} (hw : w ∈ initialAtoms 𝕜 S) (j : ℕ) :
    ‖pair w.f (Finsupp.single j 1)‖ ≤ 1 := by
  rw [pair_single_right, mul_one]
  rcases hw with ((⟨k, rfl⟩ | ⟨t, i, ht, rfl⟩) | ⟨hf, -⟩)
  · simp only [coordAtom, Finsupp.single_apply]
    split_ifs <;> simp
  · exact norm_walshFun_apply_le S (by have := S.four_le_t₀; omega) i j
  · rw [hf]; simp

/-- Every initial functional `w` has `|w(u_{ti})| ≤ 1`. -/
theorem norm_pair_initial_walshVec_le_one {w : Atom 𝕜} (hw : w ∈ initialAtoms 𝕜 S) {t : ℕ}
    (ht : S.t₀ ≤ t) (i : Fin (8 * 4 ^ t)) : ‖pair w.f (walshVec S t i)‖ ≤ 1 := by
  rcases hw with ((⟨k, rfl⟩ | ⟨t', i', ht', rfl⟩) | ⟨hf, -⟩)
  · simp only [coordAtom, pair_single_left, one_mul]
    exact norm_walshVec_apply_le S (by have := S.four_le_t₀; omega) i k
  · exact norm_pair_walshFun_walshVec_le S ht ht' i i'
  · rw [hf]; simp

end NormAttainment.Construction
