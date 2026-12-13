module

public import NormAttainment.Nuclear.Defs

/-!
# Gram–Schmidt for a semidefinite form and the factorization through `ℓ²`

Blueprint `blueprint/Nuclear.md`, §7.1 (draft, Section 7.1), second half. Let `β` be a symmetric
bilinear form on `X` with `0 ≤ β(x, x) ≤ ‖x‖²`, and `S : X → X` bounded with
`‖S x‖² ≤ L² β(x, x)`. If `X` is separable and complete, then `S = B A` with `A : X → ℓ²`,
`‖A‖ ≤ 1`, and `B : ℓ² → X`, `‖B‖ ≤ L` (`exists_factor_of_form`).

* Gram–Schmidt (`gsVec`): for a dense sequence `u`, put `w_k = u_k - ∑_{j<k} β(u_k, v_j) v_j` and
  `v_k = β(w_k, w_k)^{-1/2} w_k`; when `β(w_k, w_k) = 0` this is `v_k = 0`, because `(√0)⁻¹ = 0`.
  By strong induction the `v_k` are `β`-orthogonal, and each is `0` or `β`-normalized
  (`gsVec_orth`, `gsVec_eq_zero_or`).
* The remainder `r_k = u_k - ∑_{j ≤ k} β(u_k, v_j) v_j` is `β`-null (`gs_res_null`): it is `w_k`
  if `v_k = 0`, and `0` otherwise since then `β(u_k, v_k) v_k = β(w_k, v_k) v_k = w_k`. Hence,
  by Cauchy–Schwarz, `β(u_k, v_j) = 0` for `j > k` (`gs_coeff_eq_zero`), and `S r_k = 0`.
* `A x = (β(x, v_k))_k`: Bessel's inequality `∑_k β(x, v_k)² ≤ β(x, x) ≤ ‖x‖²` (expand
  `β(x - z, x - z) ≥ 0` for `z = ∑ β(x, v_k) v_k`) gives `A x ∈ ℓ²` and `‖A‖ ≤ 1`.
* `B c = ∑_k c_k S v_k`: by orthogonality `‖∑_{k ∈ t} c_k S v_k‖ ≤ L (∑_{k ∈ t} c_k²)^{1/2}`
  for finite `t`, so the series converges (Cauchy criterion) and `‖B‖ ≤ L`.
* `B A u_k = ∑_{j ≤ k} β(u_k, v_j) S v_j = S(u_k - r_k) = S u_k`; both sides are continuous and
  `u` is dense, so `S = B A`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Gram–Schmidt for the bilinear form `β` on the sequence `u`: the `k`-th vector normalizes the
remainder of `u k` against the earlier vectors (a null remainder gives `0`, as `(√0)⁻¹ = 0`). -/
def gsVec (β : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (u : ℕ → X) (k : ℕ) : X :=
  let w := u k - ∑ j : Fin k, β (u k) (gsVec β u j) • gsVec β u j
  (√(β w w))⁻¹ • w
termination_by k
decreasing_by exact j.isLt

/-- The remainder of `u k` against the first `k` Gram–Schmidt vectors. -/
def gsRes (β : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (u : ℕ → X) (k : ℕ) : X :=
  u k - ∑ j ∈ range k, β (u k) (gsVec β u j) • gsVec β u j

lemma gsVec_eq (β : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (u : ℕ → X) (k : ℕ) :
    gsVec β u k = (√(β (gsRes β u k) (gsRes β u k)))⁻¹ • gsRes β u k := by
  rw [gsVec, gsRes, ← Fin.sum_univ_eq_sum_range (fun j => β (u k) (gsVec β u j) • gsVec β u j)]

variable {β : X →ₗ[ℝ] X →ₗ[ℝ] ℝ}

/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
lemma bilin_sq_le (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (x y : X) :
    β x y ^ 2 ≤ β x x * β y y := by
  have h : ∀ s : ℝ, 0 ≤ β y y * (s * s) + (-2 * β x y) * s + β x x := by
    intro s
    have h0 := hpos (x - s • y)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm y x] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

lemma bilin_eq_zero_of_self (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) {x : X}
    (hx : β x x = 0) (y : X) : β x y = 0 := by
  have := bilin_sq_le hsymm hpos x y
  rw [hx, zero_mul] at this
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (sq_nonneg _))

lemma gsVec_eq_zero_or (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X) (k : ℕ) :
    gsVec β u k = 0 ∨ β (gsVec β u k) (gsVec β u k) = 1 := by
  rw [gsVec_eq]
  set w := gsRes β u k
  rcases (hpos w).eq_or_lt with h | h
  · left
    rw [← h, Real.sqrt_zero, inv_zero, zero_smul]
  · right
    have h2 : √(β w w) ^ 2 = β w w := Real.sq_sqrt h.le
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, h2, inv_mul_cancel₀ h.ne']

lemma gsVec_self_le (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X) (k : ℕ) :
    β (gsVec β u k) (gsVec β u k) ≤ 1 := by
  rcases gsVec_eq_zero_or hpos u k with h | h
  · rw [h]
    simp
  · rw [h]

lemma gsVec_orth_lt (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X) :
    ∀ k, ∀ i < k, β (gsVec β u i) (gsVec β u k) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hik
  have horth : ∀ j < k, j ≠ i → β (gsVec β u i) (gsVec β u j) = 0 := by
    intro j hjk hji
    rcases lt_or_gt_of_ne hji with hji' | hji'
    · rw [hsymm]
      exact ih i hik j hji'
    · exact ih j hjk i hji'
  rw [gsVec_eq β u k, map_smul, smul_eq_mul]
  apply mul_eq_zero_of_right
  rw [gsRes, map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j hj hji => by rw [horth j (mem_range.1 hj) hji, mul_zero])
    (fun hi => absurd (mem_range.2 hik) hi)]
  rcases gsVec_eq_zero_or hpos u i with h0 | h1
  · rw [h0]
    simp
  · rw [h1, mul_one, hsymm]
    exact sub_self _

lemma gsVec_orth (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X)
    {i j : ℕ} (hij : i ≠ j) : β (gsVec β u i) (gsVec β u j) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact gsVec_orth_lt hsymm hpos u j i h
  · rw [hsymm]
    exact gsVec_orth_lt hsymm hpos u i j h

lemma bilin_sum_gsVec (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X)
    (t : Finset ℕ) (c : ℕ → ℝ) :
    β (∑ k ∈ t, c k • gsVec β u k) (∑ k ∈ t, c k • gsVec β u k) =
      ∑ k ∈ t, c k ^ 2 * β (gsVec β u k) (gsVec β u k) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum, Finset.sum_eq_single k
    (fun j _ hjk => by rw [gsVec_orth hsymm hpos u hjk]; ring)
    (fun h => absurd hk h)]
  ring

lemma gs_sum_sq_le (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X)
    (t : Finset ℕ) (c : ℕ → ℝ) :
    β (∑ k ∈ t, c k • gsVec β u k) (∑ k ∈ t, c k • gsVec β u k) ≤ ∑ k ∈ t, c k ^ 2 := by
  rw [bilin_sum_gsVec hsymm hpos u t c]
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (gsVec_self_le hpos u k)

/-- Bessel's inequality. -/
lemma gs_bessel (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X) (x : X)
    (t : Finset ℕ) : ∑ k ∈ t, β x (gsVec β u k) ^ 2 ≤ β x x := by
  set z := ∑ k ∈ t, β x (gsVec β u k) • gsVec β u k with hz
  have h1 : β x z = ∑ k ∈ t, β x (gsVec β u k) ^ 2 := by
    rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun k _ => by ring
  have h2 : β z z ≤ ∑ k ∈ t, β x (gsVec β u k) ^ 2 := gs_sum_sq_le hsymm hpos u t _
  have h3 := hpos (x - z)
  simp only [map_sub, LinearMap.sub_apply] at h3
  rw [hsymm z x, h1] at h3
  linarith

/-- The remainder `u k - ∑_{j ≤ k} β(u k, v j) v j` is `β`-null. -/
lemma gs_res_null (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X) (k : ℕ) :
    β (u k - ∑ j ∈ range (k + 1), β (u k) (gsVec β u j) • gsVec β u j)
      (u k - ∑ j ∈ range (k + 1), β (u k) (gsVec β u j) • gsVec β u j) = 0 := by
  have hw : u k - ∑ j ∈ range (k + 1), β (u k) (gsVec β u j) • gsVec β u j =
      gsRes β u k - β (u k) (gsVec β u k) • gsVec β u k := by
    rw [sum_range_succ, gsRes]
    abel
  have hsplit : β (u k) (gsVec β u k) = β (gsRes β u k) (gsVec β u k) +
      ∑ j ∈ range k, β (u k) (gsVec β u j) * β (gsVec β u j) (gsVec β u k) := by
    rw [gsRes]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hzero : ∑ j ∈ range k, β (u k) (gsVec β u j) * β (gsVec β u j) (gsVec β u k) = 0 :=
    sum_eq_zero fun j hj => by rw [gsVec_orth_lt hsymm hpos u k j (mem_range.1 hj), mul_zero]
  rw [hw, hsplit, hzero, add_zero]
  set w := gsRes β u k with hwdef
  rcases (hpos w).eq_or_lt with h | h
  · have hv : gsVec β u k = 0 := by
      rw [gsVec_eq, ← hwdef, ← h, Real.sqrt_zero, inv_zero, zero_smul]
    rw [hv, smul_zero, sub_zero]
    exact h.symm
  · have hv : gsVec β u k = (√(β w w))⁻¹ • w := by rw [gsVec_eq, ← hwdef]
    have h2 : √(β w w) ^ 2 = β w w := Real.sq_sqrt h.le
    have hc : (√(β w w))⁻¹ * β w w * (√(β w w))⁻¹ = 1 := by
      rw [mul_comm, ← mul_assoc, ← sq, inv_pow, h2, inv_mul_cancel₀ h.ne']
    have : β w (gsVec β u k) • gsVec β u k = w := by
      rw [hv, map_smul, smul_eq_mul, smul_smul, hc, one_smul]
    rw [this, sub_self]
    simp

/-- `β(u k, v j) = 0` for `j > k`. -/
lemma gs_coeff_eq_zero (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x) (u : ℕ → X)
    {k j : ℕ} (hkj : k < j) : β (u k) (gsVec β u j) = 0 := by
  have h1 := bilin_eq_zero_of_self hsymm hpos (gs_res_null hsymm hpos u k) (gsVec β u j)
  have h2 : β (u k) (gsVec β u j) =
      β (u k - ∑ i ∈ range (k + 1), β (u k) (gsVec β u i) • gsVec β u i) (gsVec β u j) +
        ∑ i ∈ range (k + 1), β (u k) (gsVec β u i) * β (gsVec β u i) (gsVec β u j) := by
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h2, h1, zero_add]
  exact sum_eq_zero fun i hi => by
    rw [gsVec_orth_lt hsymm hpos u j i (by have := mem_range.1 hi; omega), mul_zero]

lemma rpow_toReal_two (r : ℝ) : r ^ (2 : ENNReal).toReal = r ^ 2 := by
  rw [ENNReal.toReal_ofNat, Real.rpow_two]

lemma norm_rpow_toReal_two (r : ℝ) : ‖r‖ ^ (2 : ENNReal).toReal = r ^ 2 := by
  rw [rpow_toReal_two, Real.norm_eq_abs, sq_abs]

lemma summable_sq_of_lp (c : lp (fun _ : ℕ => ℝ) 2) : Summable fun k => (c : ℕ → ℝ) k ^ 2 := by
  have := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).1 (lp.memℓp c)
  simpa only [norm_rpow_toReal_two] using this

lemma tsum_sq_of_lp (c : lp (fun _ : ℕ => ℝ) 2) : ∑' k, (c : ℕ → ℝ) k ^ 2 = ‖c‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) c
  simp only [rpow_toReal_two, Real.norm_eq_abs, sq_abs] at this
  exact this.symm

/-- `A x = (β(x, v_k))_k`, of norm `≤ 1`. -/
theorem exists_gsA (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x)
    (hle : ∀ x, β x x ≤ ‖x‖ ^ 2) (u : ℕ → X) :
    ∃ A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2, ‖A‖ ≤ 1 ∧
      ∀ x k, (A x : ℕ → ℝ) k = β x (gsVec β u k) := by
  have hsum : ∀ x, Summable fun k => β x (gsVec β u k) ^ 2 := fun x =>
    summable_of_sum_range_le (fun k => sq_nonneg _) fun n => gs_bessel hsymm hpos u x (range n)
  have hmem : ∀ x, Memℓp (fun k => β x (gsVec β u k)) 2 := fun x =>
    memℓp_gen (by simpa only [norm_rpow_toReal_two] using hsum x)
  let A₀ : X →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
    { toFun := fun x => ⟨fun k => β x (gsVec β u k), hmem x⟩
      map_add' := fun x y => by
        ext k
        change β (x + y) (gsVec β u k) = β x (gsVec β u k) + β y (gsVec β u k)
        simp
      map_smul' := fun c x => by
        ext k
        change β (c • x) (gsVec β u k) = c • β x (gsVec β u k)
        simp }
  refine ⟨A₀.mkContinuous 1 fun x => ?_, LinearMap.mkContinuous_norm_le _ zero_le_one _,
    fun x k => rfl⟩
  rw [one_mul]
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
  simp only [rpow_toReal_two, Real.norm_eq_abs, sq_abs]
  exact (hsum x).tsum_le_of_sum_range_le fun n =>
    (gs_bessel hsymm hpos u x (range n)).trans (hle x)

/-- `B c = ∑_k c_k S v_k`, of norm `≤ L`. -/
theorem exists_gsB [CompleteSpace X] (hsymm : ∀ x y, β x y = β y x) (hpos : ∀ x, 0 ≤ β x x)
    (u : ℕ → X) (S : X →L[ℝ] X) {L : ℝ} (hL : 0 ≤ L) (hS : ∀ x, ‖S x‖ ^ 2 ≤ L ^ 2 * β x x) :
    ∃ B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X, ‖B‖ ≤ L ∧
      ∀ c : lp (fun _ : ℕ => ℝ) 2, HasSum (fun k => (c : ℕ → ℝ) k • S (gsVec β u k)) (B c) := by
  have hest : ∀ (t : Finset ℕ) (c : ℕ → ℝ),
      ‖∑ k ∈ t, c k • S (gsVec β u k)‖ ≤ L * √(∑ k ∈ t, c k ^ 2) := by
    intro t c
    have h1 : ∑ k ∈ t, c k • S (gsVec β u k) = S (∑ k ∈ t, c k • gsVec β u k) := by
      simp only [map_sum, map_smul]
    rw [h1]
    have h2 := hS (∑ k ∈ t, c k • gsVec β u k)
    have h3 := gs_sum_sq_le hsymm hpos u t c
    calc ‖S (∑ k ∈ t, c k • gsVec β u k)‖
        = √(‖S (∑ k ∈ t, c k • gsVec β u k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(L ^ 2 * ∑ k ∈ t, c k ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg L)))
      _ = L * √(∑ k ∈ t, c k ^ 2) := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
  have hsumm : ∀ c : lp (fun _ : ℕ => ℝ) 2,
      Summable fun k => (c : ℕ → ℝ) k • S (gsVec β u k) := by
    intro c
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hδ : 0 < ε / (L + 1) := by positivity
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (summable_sq_of_lp c) ((ε / (L + 1)) ^ 2)
      (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (sum_nonneg fun k _ => sq_nonneg _)] at h1
    have h2 : √(∑ k ∈ t, (c : ℕ → ℝ) k ^ 2) < ε / (L + 1) := (Real.sqrt_lt' hδ).2 h1
    calc ‖∑ k ∈ t, (c : ℕ → ℝ) k • S (gsVec β u k)‖
        ≤ L * √(∑ k ∈ t, (c : ℕ → ℝ) k ^ 2) := hest t _
      _ ≤ (L + 1) * √(∑ k ∈ t, (c : ℕ → ℝ) k ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε := by field_simp
  let B₀ : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] X :=
    { toFun := fun c => ∑' k, (c : ℕ → ℝ) k • S (gsVec β u k)
      map_add' := fun c d => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsumm c).tsum_add (hsumm d)
      map_smul' := fun r c => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsumm c).tsum_const_smul r }
  refine ⟨B₀.mkContinuous L fun c => ?_, LinearMap.mkContinuous_norm_le _ hL _,
    fun c => (hsumm c).hasSum⟩
  refine le_of_tendsto' ((hsumm c).hasSum.tendsto_sum_nat.norm) fun n => ?_
  calc ‖∑ k ∈ range n, (c : ℕ → ℝ) k • S (gsVec β u k)‖
      ≤ L * √(∑ k ∈ range n, (c : ℕ → ℝ) k ^ 2) := hest _ _
    _ ≤ L * √(‖c‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hL
        rw [← tsum_sq_of_lp c]
        exact (summable_sq_of_lp c).sum_le_tsum _ fun k _ => sq_nonneg _
    _ = L * ‖c‖ := by rw [Real.sqrt_sq (norm_nonneg c)]

/-- **Factorization through `ℓ²`** of an operator dominated by a semidefinite form. -/
theorem exists_factor_of_form [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : X →L[ℝ] X) {L : ℝ} (hL : 0 ≤ L) (hsymm : ∀ x y, β x y = β y x)
    (hpos : ∀ x, 0 ≤ β x x) (hle : ∀ x, β x x ≤ ‖x‖ ^ 2) (hS : ∀ x, ‖S x‖ ^ 2 ≤ L ^ 2 * β x x) :
    ∃ (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ L ∧ S = B.comp A := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨A, hA1, hA⟩ := exists_gsA hsymm hpos hle u
  obtain ⟨B, hB1, hB⟩ := exists_gsB hsymm hpos u S hL hS
  refine ⟨A, B, hA1, hB1, ?_⟩
  have heq : ⇑S ∘ u = ⇑(B.comp A) ∘ u := by
    funext k
    have h1 := hB (A (u k))
    simp only [hA] at h1
    have hr : S (u k - ∑ j ∈ range (k + 1), β (u k) (gsVec β u j) • gsVec β u j) = 0 := by
      have h0 := hS (u k - ∑ j ∈ range (k + 1), β (u k) (gsVec β u j) • gsVec β u j)
      rw [gs_res_null hsymm hpos u k, mul_zero] at h0
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h0 (sq_nonneg _)))
    have h3 : S (u k) = ∑ j ∈ range (k + 1), β (u k) (gsVec β u j) • S (gsVec β u j) := by
      rw [map_sub, sub_eq_zero, map_sum] at hr
      simpa only [map_smul] using hr
    have h2 : HasSum (fun j => β (u k) (gsVec β u j) • S (gsVec β u j)) (S (u k)) := by
      rw [h3]
      exact hasSum_sum_of_ne_finset_zero fun j hj => by
        rw [gs_coeff_eq_zero hsymm hpos u (by rw [mem_range] at hj; omega), zero_smul]
    exact h2.unique h1
  exact DFunLike.coe_injective (hu.equalizer S.continuous (B.comp A).continuous heq)

end NormAttainment.Nuclear
