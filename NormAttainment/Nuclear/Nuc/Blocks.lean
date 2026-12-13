module

public import NormAttainment.Nuclear.Nuc.Euclid

/-!
# Blocks of `ℓ²(ℕ)` and the Schur property

Blueprint `blueprint/Nuclear.md`, §7.2 (draft, Section 7.2), first half. Here
`ℓ² = lp (fun _ : ℕ => ℝ) 2` with unit vectors `evec k`.

* `tail_small`: if `X` has the Schur property and `B : ℓ² → X` is bounded, then for every
  `ε > 0` there is `N` with `‖B g‖ ≤ ε ‖g‖` whenever `g` vanishes on `[0, N)`. Otherwise there
  are unit vectors `h_N` vanishing on `[0, N)` with `‖B h_N‖ > ε`. They are weakly null: by the
  Riesz representation `f ∘ B = ⟪ψ, ·⟫`, and `⟪ψ, h_N⟫ = ⟪ψ - P_N ψ, h_N⟫` is at most
  `‖ψ - P_N ψ‖ → 0`, where `P_N ψ = ∑_{k<N} ψ_k e_k`. So `B h_N` is weakly null, hence norm null
  by the Schur property, a contradiction.
* `exists_blocks`: indices `0 = n₀ ≤ n₁ ≤ ⋯` with `n_j ≥ j` and `‖B g‖ ≤ 2⁻ʲ ‖B‖ ‖g‖` for `g`
  vanishing on `[0, n_j)` (take `n_j = j + ∑_{i<j} N_{i+1}`, `N_i` from `tail_small` for
  `ε = 2⁻ⁱ ‖B‖`; for `j = 0` the bound is `‖B g‖ ≤ ‖B‖ ‖g‖`).
* The blocks `[a, a + m)`: `blockU B a m : eᵢ ↦ B e_{a+i}` has norm at most the tail bound at `a`
  (the vectors `e_{a+i}` are orthonormal, so `c ↦ ∑ cᵢ e_{a+i}` is an isometry into the vectors
  vanishing on `[0, a)`); `blockV A a m : eᵢ ↦ (x ↦ (A x)_{a+i})` has
  `(blockV c)(x) = ⟪∑ cᵢ e_{a+i}, A x⟫`, so `‖blockV A a m‖ ≤ ‖A‖`; and
  `∑ᵢ f(blockU eᵢ) (blockV eᵢ)(x) = f(B P_{[a, a+m)} A x)` (`sum_blockU_blockV`).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace NormAttainment.Nuclear

/-- The unit vectors of `ℓ²(ℕ)`. -/
abbrev evec (k : ℕ) : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 k (1 : ℝ)

lemma evec_apply (k j : ℕ) : (evec k : ℕ → ℝ) j = if j = k then 1 else 0 := by
  simp [evec, lp.single_apply, Pi.single_apply]

lemma inner_evec_left (k : ℕ) (g : lp (fun _ : ℕ => ℝ) 2) :
    inner ℝ (evec k) g = (g : ℕ → ℝ) k := by
  simp [evec, lp.inner_single_left]

lemma single_eq_smul_evec (k : ℕ) (r : ℝ) : lp.single 2 k r = r • evec k := by
  rw [evec, ← lp.single_smul, smul_eq_mul, mul_one]

lemma orthonormal_evec_block (a m : ℕ) : Orthonormal ℝ (fun i : Fin m => evec (a + i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_evec_left, evec_apply]
  by_cases h : i = j
  · subst h
    simp
  · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp [h, this]

lemma norm_ofCols_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    {v : Fin m → H} (hv : Orthonormal ℝ v) (c : EuclideanSpace ℝ (Fin m)) :
    ‖ofCols v c‖ = ‖c‖ := by
  have h1 : ‖ofCols v c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ofCols_apply, hv.inner_sum, EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [← Real.sqrt_sq (norm_nonneg (ofCols v c)), h1, Real.sqrt_sq (norm_nonneg c)]

lemma ofCols_evec_apply_of_lt (a m : ℕ) (c : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k < a) :
    (ofCols (fun i : Fin m => evec (a + i)) c : ℕ → ℝ) k = 0 := by
  rw [← inner_evec_left, ofCols_apply, inner_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right, inner_evec_left, evec_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]
  omega

lemma ofCols_map {Z Z' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
    [NormedSpace ℝ Z'] {m : ℕ} (T : Z →L[ℝ] Z') (v : Fin m → Z) :
    ofCols (fun i => T (v i)) = T.comp (ofCols v) :=
  clm_ext_uvec fun i => by simp [ofCols_uvec]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The block `[a, a + m)` of `B`: `eᵢ ↦ B e_{a+i}`. -/
def blockU (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X) (a m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] X :=
  ofCols fun i => B (evec (a + i))

/-- The block `[a, a + m)` of `A*`: `eᵢ ↦ (x ↦ (A x)_{a+i})`. -/
def blockV (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (a m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] StrongDual ℝ X :=
  ofCols fun i => (innerSL ℝ (evec (a + i))).comp A

/-- The coordinate projection of `ℓ²` onto `[a, b)`. -/
def blockProj (a b : ℕ) (g : lp (fun _ : ℕ => ℝ) 2) : lp (fun _ : ℕ => ℝ) 2 :=
  ∑ k ∈ Ico a b, lp.single 2 k ((g : ℕ → ℝ) k)

lemma blockV_apply (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (a m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) (x : X) :
    blockV A a m c x = inner ℝ (ofCols (fun i : Fin m => evec (a + i)) c) (A x) := by
  rw [blockV, ofCols_apply, ofCols_apply, sum_inner]
  simp [real_inner_smul_left]

lemma norm_blockU_le (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X) (a m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : lp (fun _ : ℕ => ℝ) 2, (∀ k < a, (g : ℕ → ℝ) k = 0) → ‖B g‖ ≤ C * ‖g‖) :
    ‖blockU B a m‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun c => ?_
  have h1 : blockU B a m c = B (ofCols (fun i : Fin m => evec (a + i)) c) := by
    rw [blockU, ofCols_map]
    rfl
  rw [h1, ← norm_ofCols_orthonormal (orthonormal_evec_block a m) c]
  exact h _ fun k hk => ofCols_evec_apply_of_lt a m c hk

lemma norm_blockV_le (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (a m : ℕ) : ‖blockV A a m‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [blockV_apply, Real.norm_eq_abs]
  calc |inner ℝ (ofCols (fun i : Fin m => evec (a + i)) c) (A x)|
      ≤ ‖ofCols (fun i : Fin m => evec (a + i)) c‖ * ‖A x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖c‖ * (‖A‖ * ‖x‖) := by
        rw [norm_ofCols_orthonormal (orthonormal_evec_block a m)]
        exact mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = ‖A‖ * ‖c‖ * ‖x‖ := by ring

lemma sum_blockU_blockV (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X)
    (a m : ℕ) (f : StrongDual ℝ X) (x : X) :
    ∑ i : Fin m, f (blockU B a m (uvec i)) * blockV A a m (uvec i) x =
      f (B (blockProj a (a + m) (A x))) := by
  rw [blockProj, map_sum, map_sum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range
      (fun k => f (B (lp.single 2 (a + k) ((A x : ℕ → ℝ) (a + k))))) m]
  refine sum_congr rfl fun i _ => ?_
  rw [blockU, blockV, ofCols_uvec, ofCols_uvec, single_eq_smul_evec, map_smul, map_smul,
    smul_eq_mul]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
    inner_evec_left]
  ring

/-- Partial sums of the block projections. -/
lemma sum_blockProj (n : ℕ → ℕ) (hn0 : n 0 = 0) (hmono : ∀ j, n j ≤ n (j + 1))
    (g : lp (fun _ : ℕ => ℝ) 2) (J : ℕ) :
    ∑ j ∈ range J, blockProj (n j) (n (j + 1)) g =
      ∑ k ∈ range (n J), lp.single 2 k ((g : ℕ → ℝ) k) := by
  induction J with
  | zero => simp [hn0]
  | succ J ih => rw [sum_range_succ, ih, blockProj, sum_range_add_sum_Ico _ (hmono J)]

/-- **Tails are small** for an operator from `ℓ²` into a Schur space. -/
theorem tail_small [CompleteSpace X] (hS : HasSchur ℝ X) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ g : lp (fun _ : ℕ => ℝ) 2, (∀ k < N, (g : ℕ → ℝ) k = 0) → ‖B g‖ ≤ ε * ‖g‖ := by
  by_contra hcon
  push Not at hcon
  choose g hg0 hgB using hcon
  have hgne : ∀ N, ‖g N‖ ≠ 0 := by
    intro N h
    have := hgB N
    rw [norm_eq_zero.1 h] at this
    simp at this
  set h : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun N => ‖g N‖⁻¹ • g N with hdef
  have hnorm : ∀ N, ‖h N‖ = 1 := fun N => by
    simp only [hdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hgne N)]
  have hsupp : ∀ N, ∀ k < N, (h N : ℕ → ℝ) k = 0 := fun N k hk => by
    simp only [hdef, lp.coeFn_smul, Pi.smul_apply, hg0 N k hk, smul_zero]
  have hBh : ∀ N, ε < ‖B (h N)‖ := fun N => by
    have h2 : 0 < ‖g N‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hgne N))
    simp only [hdef, map_smul, norm_smul, norm_inv, norm_norm]
    rw [lt_inv_mul_iff₀ h2]
    linarith [hgB N]
  have hweak : ∀ f : StrongDual ℝ X, Tendsto (fun N => f (B (h N))) atTop (𝓝 (f 0)) := by
    intro f
    rw [map_zero]
    set ψ : lp (fun _ : ℕ => ℝ) 2 :=
      (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ => ℝ) 2)).symm (f.comp B) with hψdef
    have hψ : ∀ g, f (B g) = inner ℝ ψ g := fun g => by
      rw [hψdef, InnerProductSpace.toDual_symm_apply]
      rfl
    have htail : Tendsto (fun N => ψ - ∑ k ∈ range N, lp.single 2 k ((ψ : ℕ → ℝ) k)) atTop
        (𝓝 0) := by
      have := (lp.hasSum_single (by norm_num) ψ).tendsto_sum_nat
      simpa using (tendsto_const_nhds (x := ψ)).sub this
    have hbound : ∀ N, ‖f (B (h N))‖ ≤ ‖ψ - ∑ k ∈ range N, lp.single 2 k ((ψ : ℕ → ℝ) k)‖ := by
      intro N
      rw [hψ, Real.norm_eq_abs]
      have : inner ℝ ψ (h N) =
          inner ℝ (ψ - ∑ k ∈ range N, lp.single 2 k ((ψ : ℕ → ℝ) k)) (h N) := by
        rw [inner_sub_left, sum_inner, sum_eq_zero fun k hk => by
          rw [lp.inner_single_left, hsupp N k (mem_range.1 hk), inner_zero_right], sub_zero]
      rw [this]
      calc |inner ℝ (ψ - ∑ k ∈ range N, lp.single 2 k ((ψ : ℕ → ℝ) k)) (h N)|
          ≤ ‖ψ - ∑ k ∈ range N, lp.single 2 k ((ψ : ℕ → ℝ) k)‖ * ‖h N‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖ψ - ∑ k ∈ range N, lp.single 2 k ((ψ : ℕ → ℝ) k)‖ := by rw [hnorm, mul_one]
    exact squeeze_zero_norm hbound (by simpa using htail.norm)
  have hlim := (hS (fun N => B (h N)) 0 hweak).norm
  rw [norm_zero] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact lt_asymm hN (hBh N)

/-- **Blocks**: `0 = n₀ ≤ n₁ ≤ ⋯`, `n_j ≥ j`, with tail bounds `2⁻ʲ ‖B‖` at `n_j`. -/
theorem exists_blocks [CompleteSpace X] (hS : HasSchur ℝ X) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X) :
    ∃ n : ℕ → ℕ, n 0 = 0 ∧ (∀ j, j ≤ n j) ∧ (∀ j, n j ≤ n (j + 1)) ∧
      ∀ j (g : lp (fun _ : ℕ => ℝ) 2), (∀ k < n j, (g : ℕ → ℝ) k = 0) →
        ‖B g‖ ≤ (1 / 2) ^ j * ‖B‖ * ‖g‖ := by
  have hN : ∀ j : ℕ, ∃ N : ℕ, ∀ g : lp (fun _ : ℕ => ℝ) 2, (∀ k < N, (g : ℕ → ℝ) k = 0) →
      ‖B g‖ ≤ (1 / 2) ^ j * ‖B‖ * ‖g‖ := by
    intro j
    rcases (norm_nonneg B).eq_or_lt with h0 | h0
    · refine ⟨0, fun g _ => ?_⟩
      have := B.le_opNorm g
      rw [← h0, zero_mul] at this
      rw [← h0, mul_zero, zero_mul]
      exact this
    · exact tail_small hS B (by positivity)
  choose N hN using hN
  refine ⟨fun j => j + ∑ i ∈ range j, N (i + 1), by simp, fun j => Nat.le_add_right _ _,
    fun j => ?_, fun j g hg => ?_⟩
  · simp only [sum_range_succ]
    omega
  · rcases j with _ | j
    · simpa using B.le_opNorm g
    · refine hN (j + 1) g fun k hk => hg k ?_
      have : N (j + 1) ≤ ∑ i ∈ range (j + 1), N (i + 1) :=
        single_le_sum (f := fun i => N (i + 1)) (fun i _ => Nat.zero_le _)
          (mem_range.2 (Nat.lt_succ_self j))
      show k < (j + 1) + ∑ i ∈ range (j + 1), N (i + 1)
      omega

end NormAttainment.Nuclear
