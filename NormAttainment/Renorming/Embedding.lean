module

public import NormAttainment.Defs

/-!
# A compact injective operator into `ℓ²`

Section 3 of the draft fixes "a compact injective operator `J : X → ℓ₂`, obtained from a
countable separating family scaled by summable weights". For a separable normed space `X` we
construct `Emb.emb f : X →L[𝕜] ℓ²(ℕ, 𝕜)`, `x ↦ (2⁻ⁿ f n x)ₙ`, from a separating sequence of
functionals `f n` of norm at most one.

* `L2 𝕜`: the Hilbert space `ℓ²(ℕ, 𝕜)` (`lp (fun _ : ℕ => 𝕜) 2`).
* `exists_separating_seq`: a separating sequence of functionals of norm at most one.
* `Emb.emb f = ∑' n, Emb.term f n` with `Emb.term f n x = 2⁻ⁿ f n x • eₙ`;
  `Emb.isCompactOperator_emb`, `Emb.emb_apply_coord`, `Emb.injective_emb`.
* `exists_compact_injective_l2`: the packaged statement.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The Hilbert space `ℓ²(ℕ, 𝕜)`. -/
abbrev L2 (𝕜 : Type*) [RCLike 𝕜] : Type _ := lp (fun _ : ℕ => 𝕜) 2

variable (𝕜 X) in
/-- A separable normed space has a separating sequence of functionals of norm at most one. -/
theorem exists_separating_seq [TopologicalSpace.SeparableSpace X] :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ ∀ x, (∀ n, f n x = 0) → x = 0 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose f hf1 hfu using fun n => exists_dual_vector'' 𝕜 (u n)
  refine ⟨f, hf1, fun x hx => ?_⟩
  by_contra hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨n, hn⟩ := hu.exists_dist_lt x (show 0 < ‖x‖ / 3 by positivity)
  rw [dist_eq_norm] at hn
  have h1 : ‖f n (u n)‖ = ‖u n‖ := by rw [hfu n, RCLike.norm_ofReal, abs_norm]
  have h2 : ‖f n (x - u n)‖ ≤ ‖x - u n‖ := by
    calc ‖f n (x - u n)‖ ≤ ‖f n‖ * ‖x - u n‖ := (f n).le_opNorm _
      _ ≤ 1 * ‖x - u n‖ := mul_le_mul_of_nonneg_right (hf1 n) (norm_nonneg _)
      _ = ‖x - u n‖ := one_mul _
  have h3 : f n (u n) = -f n (x - u n) := by rw [map_sub, hx n]; ring
  have h4 : ‖u n‖ ≤ ‖x - u n‖ := by rw [← h1, h3, norm_neg]; exact h2
  have h5 : ‖x‖ ≤ ‖x - u n‖ + ‖u n‖ := by
    calc ‖x‖ = ‖(x - u n) + u n‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - u n‖ + ‖u n‖ := norm_add_le _ _
  linarith

namespace Emb

variable (f : ℕ → StrongDual 𝕜 X)

/-- The `n`-th term `x ↦ 2⁻ⁿ f n x • eₙ` of `emb f`. -/
def term (n : ℕ) : X →L[𝕜] L2 𝕜 :=
  (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) •
    (ContinuousLinearMap.toSpanSingleton 𝕜 (lp.single 2 n (1 : 𝕜))).comp (f n)

theorem term_apply (n : ℕ) (x : X) :
    term f n x = ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * f n x) • lp.single 2 n (1 : 𝕜) := by
  rw [term, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul]

theorem norm_term_le (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) : ‖term f n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : ‖ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))‖ = 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, lp.norm_single (by norm_num), norm_one]
  have h2 : ‖(ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))).comp (f n)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [h1, one_mul]; exact hf n)
  rw [term, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h2

theorem summable_term (hf : ∀ n, ‖f n‖ ≤ 1) : Summable (term f) :=
  Summable.of_norm_bounded summable_geometric_two (norm_term_le f hf)

theorem isCompactOperator_term (n : ℕ) : IsCompactOperator (term f n) := by
  have h : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))) ∘ (f n)) :=
    (isCompactOperator_of_locallyCompactSpace_dom (f n)).clm_comp _
  exact h.smul ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜))

/-- The compact injective operator `x ↦ (2⁻ⁿ f n x)ₙ`. -/
def emb : X →L[𝕜] L2 𝕜 := ∑' n, term f n

theorem isCompactOperator_emb (hf : ∀ n, ‖f n‖ ≤ 1) : IsCompactOperator (emb f) := by
  refine isCompactOperator_of_tendsto (summable_term f hf).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => ?_)
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact isCompactOperator_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (isCompactOperator_term f N)

theorem emb_apply_coord (hf : ∀ n, ‖f n‖ ≤ 1) (x : X) (m : ℕ) :
    (emb f x : ℕ → 𝕜) m = (((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x := by
  set Φ : (X →L[𝕜] L2 𝕜) →L[𝕜] 𝕜 :=
    (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 m).comp (ContinuousLinearMap.apply 𝕜 (L2 𝕜) x) with hΦ
  have hΦapp : ∀ A : X →L[𝕜] L2 𝕜, Φ A = (A x : ℕ → 𝕜) m := fun A => rfl
  have h1 := Φ.hasSum (summable_term f hf).hasSum
  have h2 : HasSum (fun n => Φ (term f n)) ((((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x) := by
    convert hasSum_ite_eq m ((((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x) using 1
    funext n
    rw [hΦapp, term_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    rcases eq_or_ne n m with rfl | h
    · simp
    · simp [h, Ne.symm h]
  rw [← hΦapp]
  exact h1.unique h2

theorem injective_emb (hf : ∀ n, ‖f n‖ ≤ 1) (hsep : ∀ x, (∀ n, f n x = 0) → x = 0) :
    Function.Injective (emb f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hsep x fun n => ?_
  have h := emb_apply_coord f hf x n
  rw [hx] at h
  have h0 : ((0 : L2 𝕜) : ℕ → 𝕜) n = 0 := rfl
  rw [h0] at h
  have hc : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) ≠ 0 := by
    rw [Ne, RCLike.ofReal_eq_zero]
    positivity
  exact (mul_eq_zero.1 h.symm).resolve_left hc

end Emb

variable (𝕜 X) in
/-- A separable normed space admits a compact injective operator into `ℓ²(ℕ, 𝕜)`. -/
theorem exists_compact_injective_l2 [TopologicalSpace.SeparableSpace X] :
    ∃ J : X →L[𝕜] L2 𝕜, IsCompactOperator J ∧ Function.Injective J := by
  obtain ⟨f, hf, hsep⟩ := exists_separating_seq 𝕜 X
  exact ⟨Emb.emb f, Emb.isCompactOperator_emb f hf, Emb.injective_emb f hf hsep⟩

example : InnerProductSpace 𝕜 (L2 𝕜) := inferInstance

end NormAttainment
