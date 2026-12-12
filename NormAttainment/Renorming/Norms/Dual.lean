module

public import NormAttainment.Renorming.Norms.Metric

/-!
# Dual norms and operator norms of an equivalent norm

For an equivalent norm `N` on `E`:

* `N.dual : EquivNorm 𝕜 (StrongDual 𝕜 E)` is the dual norm `N* f = sup_{N x ≤ 1} ‖f x‖`
  (defined as the operator norm of `f` on `N.Space`). API: `norm_apply_le_dual_mul`
  (`‖f x‖ ≤ N* f * N x`), `dual_le` and `dual_le_iff` (`N* f ≤ c` iff `‖f x‖ ≤ c * N x` for all
  `x`), `exists_dual_le_one` and `exists_dual_eq_one` (Hahn–Banach: some `f` with `N* f ≤ 1`,
  resp. `= 1`, and `f x = N x`), `dual_dual_apply` (`N** (ι x) = N x`), `dual_le_of_le`
  (monotonicity), and `dist_dual` (`N ↦ N*` is an isometry for the metric `d`).
* `Q.predual` for an equivalent norm `Q` on `E*`: `x ↦ Q* (ι x)`. Always `N.dual.predual = N`
  (`dual_predual`); for reflexive `E` also `Q.predual.dual = Q` (`predual_dual`), so
  dualization is a bijective isometry (`dual_surjective`, `dist_predual`).
* `N.opNorm T` for `T : E →L[𝕜] E`: the operator norm of `T` for `N` (the norm of
  `N.conj T : N.Space →L[𝕜] N.Space`, where `N.conj` is conjugation by `N.equiv`, an algebra
  isomorphism). API: `le_opNorm` (`N (T x) ≤ ‖T‖_N * N x`), `opNorm_le` and `opNorm_le_iff`,
  `opNorm_nonneg`, `opNorm_mul_le`, `opNorm_add_le`, `opNorm_smul`, `opNorm_one_le`,
  `opNorm_pow_le_one`, `exists_lt_apply` (almost norming vectors),
  `dual_comp_le` (`N* (f ∘ T) ≤ N* f * ‖T‖_N`), `exists_dual_comp_gt` (almost norming
  functionals for the adjoint), comparison with the original operator norm
  (`norm_le_opNorm_mul`, `opNorm_le_norm_mul`), and `isCompactOperator_conj`.
* `N.IsAttaining T`: `T` attains its `N`-operator norm.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace NormAttainment

namespace EquivNorm

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (N : EquivNorm 𝕜 E)

/-! ### The dual norm -/

/-- Functionals on `E` as functionals on `N.Space`. -/
def dualEquiv : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 N.Space :=
  N.equiv.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)

@[simp] theorem dualEquiv_apply (f : StrongDual 𝕜 E) (y : N.Space) :
    N.dualEquiv f y = f (N.equiv.symm y) := rfl

theorem norm_dualEquiv_le (f : StrongDual 𝕜 E) : ‖N.dualEquiv f‖ ≤ N.lower⁻¹ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.2 N.lower_pos.le) (norm_nonneg f)) fun y => ?_
  show ‖f (N.equiv.symm y)‖ ≤ _
  calc ‖f (N.equiv.symm y)‖ ≤ ‖f‖ * ‖N.equiv.symm y‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (N.lower⁻¹ * N (N.equiv.symm y)) :=
      mul_le_mul_of_nonneg_left (N.norm_le_mul _) (norm_nonneg _)
    _ = N.lower⁻¹ * ‖f‖ * ‖y‖ := by rw [apply_equiv_symm]; ring

theorem norm_apply_le_norm_dualEquiv_mul (f : StrongDual 𝕜 E) (x : E) :
    ‖f x‖ ≤ ‖N.dualEquiv f‖ * N x := by
  have := (N.dualEquiv f).le_opNorm (N.equiv x)
  simpa using this

theorem inv_upper_mul_le_norm_dualEquiv (f : StrongDual 𝕜 E) :
    N.upper⁻¹ * ‖f‖ ≤ ‖N.dualEquiv f‖ := by
  rw [inv_mul_le_iff₀ N.upper_pos]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := N.upper_pos; positivity) fun x => ?_
  calc ‖f x‖ ≤ ‖N.dualEquiv f‖ * N x := N.norm_apply_le_norm_dualEquiv_mul f x
    _ ≤ ‖N.dualEquiv f‖ * (N.upper * ‖x‖) :=
      mul_le_mul_of_nonneg_left (N.le_upper_mul x) (norm_nonneg _)
    _ = N.upper * ‖N.dualEquiv f‖ * ‖x‖ := by ring

/-- The dual norm `N* f = sup_{N x ≤ 1} ‖f x‖`. -/
def dual : EquivNorm 𝕜 (StrongDual 𝕜 E) :=
  ofBounds ((normSeminorm 𝕜 (StrongDual 𝕜 N.Space)).comp N.dualEquiv.toLinearMap)
    N.upper⁻¹ N.lower⁻¹ (inv_pos.2 N.upper_pos)
    (fun f => N.inv_upper_mul_le_norm_dualEquiv f) (fun f => N.norm_dualEquiv_le f)

theorem dual_apply (f : StrongDual 𝕜 E) : N.dual f = ‖N.dualEquiv f‖ := rfl

theorem norm_apply_le_dual_mul (f : StrongDual 𝕜 E) (x : E) : ‖f x‖ ≤ N.dual f * N x :=
  N.norm_apply_le_norm_dualEquiv_mul f x

theorem dual_le {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c * N x) :
    N.dual f ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun y => by
    show ‖f (N.equiv.symm y)‖ ≤ _
    simpa using h (N.equiv.symm y)

theorem dual_le_iff {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    N.dual f ≤ c ↔ ∀ x, ‖f x‖ ≤ c * N x :=
  ⟨fun h x => (N.norm_apply_le_dual_mul f x).trans
    (mul_le_mul_of_nonneg_right h (N.nonneg x)), N.dual_le hc⟩

/-- **Hahn–Banach** for an equivalent norm. -/
theorem exists_dual_le_one (x : E) : ∃ f : StrongDual 𝕜 E, N.dual f ≤ 1 ∧ f x = N x := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 (N.equiv x)
  refine ⟨N.dualEquiv.symm g, ?_, ?_⟩
  · rw [dual_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hg
  · rw [norm_equiv] at hgx
    exact hgx

/-- **Hahn–Banach** for an equivalent norm, normalized version. -/
theorem exists_dual_eq_one {x : E} (hx : x ≠ 0) :
    ∃ f : StrongDual 𝕜 E, N.dual f = 1 ∧ f x = N x := by
  obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one x
  refine ⟨f, le_antisymm hf ?_, hfx⟩
  have h := N.norm_apply_le_dual_mul f x
  rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at h
  have hpos := N.pos_of_ne_zero hx
  nlinarith

theorem dual_dual_apply (x : E) :
    N.dual.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) = N x := by
  apply le_antisymm
  · refine N.dual.dual_le (N.nonneg x) fun f => ?_
    rw [NormedSpace.dual_def, mul_comm]
    exact N.norm_apply_le_dual_mul f x
  · obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one x
    have h := N.dual.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) f
    rw [NormedSpace.dual_def, hfx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at h
    calc N x ≤ N.dual.dual _ * N.dual f := h
      _ ≤ N.dual.dual _ * 1 := mul_le_mul_of_nonneg_left hf (apply_nonneg _ _)
      _ = _ := mul_one _

/-- Monotonicity of dualization: `N ≤ K M` implies `M* ≤ K N*`. -/
theorem dual_le_of_le {N M : EquivNorm 𝕜 E} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, N x ≤ K * M x)
    (f : StrongDual 𝕜 E) : M.dual f ≤ K * N.dual f :=
  M.dual_le (mul_nonneg hK (apply_nonneg _ _)) fun x =>
    calc ‖f x‖ ≤ N.dual f * N x := N.norm_apply_le_dual_mul f x
      _ ≤ N.dual f * (K * M x) := mul_le_mul_of_nonneg_left (h x) (apply_nonneg _ _)
      _ = K * N.dual f * M x := by ring

theorem dist_dual_le (N M : EquivNorm 𝕜 E) : dist N.dual M.dual ≤ dist N M := by
  rw [dist_le_iff dist_nonneg]
  intro f
  exact ⟨dual_le_of_le (exp_pos _).le (fun x => le_exp_mul_of_dist_le' le_rfl x) f,
    dual_le_of_le (exp_pos _).le (fun x => le_exp_mul_of_dist_le le_rfl x) f⟩

/-- Dualization is an isometry for the metric `d`. -/
theorem dist_dual (N M : EquivNorm 𝕜 E) : dist N.dual M.dual = dist N M := by
  refine le_antisymm (dist_dual_le N M) ?_
  have h := dist_dual_le N.dual M.dual
  rw [dist_le_iff dist_nonneg]
  intro x
  have h1 := le_exp_mul_of_dist_le h (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  have h2 := le_exp_mul_of_dist_le' h (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  rw [dual_dual_apply, dual_dual_apply] at h1 h2
  exact ⟨h1, h2⟩

/-! ### The predual norm -/

/-- The norm `x ↦ Q* (ι x)` on `E` induced by an equivalent norm `Q` on `E*`. -/
def predual (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) : EquivNorm 𝕜 E :=
  ofBounds (Q.dual.toSeminorm.comp (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap)
    Q.dual.lower Q.dual.upper Q.dual.lower_pos
    (fun x => by
      have h := Q.dual.lower_mul_le (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      have h' : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      rw [h'] at h
      exact h)
    (fun x => by
      have h := Q.dual.le_upper_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      have h' : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      rw [h'] at h
      exact h)

theorem predual_apply (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) (x : E) :
    Q.predual x = Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) := rfl

@[simp] theorem dual_predual : N.dual.predual = N := by
  ext x
  rw [predual_apply, dual_dual_apply]

/-- On a reflexive space every equivalent norm on the dual is a dual norm. -/
theorem predual_dual (hE : IsReflexive 𝕜 E) (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) :
    Q.predual.dual = Q := by
  ext f
  apply le_antisymm
  · refine Q.predual.dual_le (Q.nonneg f) fun x => ?_
    rw [predual_apply, mul_comm]
    have h := Q.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) f
    rw [NormedSpace.dual_def] at h
    exact h
  · obtain ⟨Φ, hΦ, hΦf⟩ := Q.exists_dual_le_one f
    obtain ⟨x, rfl⟩ := hE Φ
    have h := Q.predual.norm_apply_le_dual_mul f x
    rw [← NormedSpace.dual_def 𝕜 E x f, hΦf, RCLike.norm_ofReal, abs_of_nonneg (Q.nonneg f)] at h
    calc Q f ≤ Q.predual.dual f * Q.predual x := h
      _ ≤ Q.predual.dual f * 1 :=
        mul_le_mul_of_nonneg_left (by rw [predual_apply]; exact hΦ) (apply_nonneg _ _)
      _ = _ := mul_one _

theorem dual_surjective (hE : IsReflexive 𝕜 E) :
    Function.Surjective (dual : EquivNorm 𝕜 E → EquivNorm 𝕜 (StrongDual 𝕜 E)) :=
  fun Q => ⟨Q.predual, predual_dual hE Q⟩

/-- On a reflexive space, passing to the predual norm is an isometry. -/
theorem dist_predual (hE : IsReflexive 𝕜 E) (Q Q' : EquivNorm 𝕜 (StrongDual 𝕜 E)) :
    dist Q.predual Q'.predual = dist Q Q' := by
  rw [← dist_dual, predual_dual hE, predual_dual hE]

/-! ### Operator norms -/

/-- Conjugation by `N.equiv`: operators on `E` as operators on `N.Space`. -/
def conj : (E →L[𝕜] E) ≃A[𝕜] (N.Space →L[𝕜] N.Space) :=
  N.equiv.conjContinuousAlgEquiv

@[simp] theorem conj_apply_apply (T : E →L[𝕜] E) (y : N.Space) :
    N.conj T y = N.equiv (T (N.equiv.symm y)) := rfl

theorem conj_apply_equiv (T : E →L[𝕜] E) (x : E) : N.conj T (N.equiv x) = N.equiv (T x) := rfl

/-- The operator norm of `T` for the norm `N`. -/
def opNorm (T : E →L[𝕜] E) : ℝ := ‖N.conj T‖

theorem opNorm_def (T : E →L[𝕜] E) : N.opNorm T = ‖N.conj T‖ := rfl

theorem opNorm_nonneg (T : E →L[𝕜] E) : 0 ≤ N.opNorm T := norm_nonneg _

theorem le_opNorm (T : E →L[𝕜] E) (x : E) : N (T x) ≤ N.opNorm T * N x :=
  (N.conj T).le_opNorm (N.equiv x)

theorem opNorm_le {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, N (T x) ≤ c * N x) :
    N.opNorm T ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun y => h (N.equiv.symm y)

theorem opNorm_le_iff {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) :
    N.opNorm T ≤ c ↔ ∀ x, N (T x) ≤ c * N x :=
  ⟨fun h x => (N.le_opNorm T x).trans (mul_le_mul_of_nonneg_right h (N.nonneg x)),
    N.opNorm_le hc⟩

theorem opNorm_mul_le (S T : E →L[𝕜] E) : N.opNorm (S * T) ≤ N.opNorm S * N.opNorm T := by
  rw [opNorm_def, map_mul]
  exact norm_mul_le _ _

theorem opNorm_comp_le (S T : E →L[𝕜] E) : N.opNorm (S.comp T) ≤ N.opNorm S * N.opNorm T :=
  N.opNorm_mul_le S T

theorem opNorm_add_le (S T : E →L[𝕜] E) : N.opNorm (S + T) ≤ N.opNorm S + N.opNorm T := by
  rw [opNorm_def, map_add]
  exact norm_add_le _ _

theorem opNorm_sub_le (S T : E →L[𝕜] E) : N.opNorm (S - T) ≤ N.opNorm S + N.opNorm T := by
  rw [opNorm_def, map_sub]
  exact norm_sub_le _ _

theorem opNorm_smul (c : 𝕜) (T : E →L[𝕜] E) : N.opNorm (c • T) = ‖c‖ * N.opNorm T := by
  rw [opNorm_def, map_smul, norm_smul]
  rfl

theorem opNorm_one_le : N.opNorm (1 : E →L[𝕜] E) ≤ 1 := by
  rw [opNorm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem opNorm_pow_le_one {T : E →L[𝕜] E} (hT : N.opNorm T ≤ 1) (n : ℕ) :
    N.opNorm (T ^ n) ≤ 1 := by
  induction n with
  | zero => simpa using N.opNorm_one_le
  | succ n ih =>
    rw [pow_succ]
    calc N.opNorm (T ^ n * T) ≤ N.opNorm (T ^ n) * N.opNorm T := N.opNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hT (N.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Comparison of `‖T‖_N` with the original operator norm. -/
theorem norm_le_opNorm_mul (T : E →L[𝕜] E) : ‖T‖ ≤ N.upper * N.lower⁻¹ * N.opNorm T := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (by have := N.upper_pos; have := N.lower_pos; have := N.opNorm_nonneg T; positivity)
    fun x => ?_
  calc ‖T x‖ ≤ N.lower⁻¹ * N (T x) := N.norm_le_mul _
    _ ≤ N.lower⁻¹ * (N.opNorm T * N x) :=
      mul_le_mul_of_nonneg_left (N.le_opNorm T x) (inv_nonneg.2 N.lower_pos.le)
    _ ≤ N.lower⁻¹ * (N.opNorm T * (N.upper * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.le_upper_mul x)
        (N.opNorm_nonneg T)) (inv_nonneg.2 N.lower_pos.le)
    _ = N.upper * N.lower⁻¹ * N.opNorm T * ‖x‖ := by ring

theorem opNorm_le_norm_mul (T : E →L[𝕜] E) : N.opNorm T ≤ N.upper * N.lower⁻¹ * ‖T‖ := by
  refine N.opNorm_le
    (by have := N.upper_pos; have := N.lower_pos; positivity) fun x => ?_
  calc N (T x) ≤ N.upper * ‖T x‖ := N.le_upper_mul _
    _ ≤ N.upper * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) N.upper_pos.le
    _ ≤ N.upper * (‖T‖ * (N.lower⁻¹ * N x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.norm_le_mul x) (norm_nonneg T))
        N.upper_pos.le
    _ = N.upper * N.lower⁻¹ * ‖T‖ * N x := by ring

/-- Almost norming vectors for `‖T‖_N`. -/
theorem exists_lt_apply {T : E →L[𝕜] E} {r : ℝ} (hr : r < N.opNorm T) :
    ∃ x, N x ≤ 1 ∧ r < N (T x) := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have hr0 : 0 ≤ r := by
    have := h 0 (by simp)
    simpa using this
  refine absurd (N.opNorm_le hr0 fun x => ?_) (not_le.2 hr)
  by_cases hx : x = 0
  · simp [hx]
  have hpos := N.pos_of_ne_zero hx
  have := h ((((N x)⁻¹ : ℝ) : 𝕜) • x) (by
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos),
      inv_mul_cancel₀ hpos.ne'])
  rw [map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos)] at this
  rw [inv_mul_le_iff₀ hpos] at this
  linarith

/-- `N* (f ∘ T) ≤ N* f * ‖T‖_N`. -/
theorem dual_comp_le (f : StrongDual 𝕜 E) (T : E →L[𝕜] E) :
    N.dual (f.comp T) ≤ N.dual f * N.opNorm T :=
  N.dual_le (mul_nonneg (apply_nonneg _ _) (N.opNorm_nonneg T)) fun x =>
    calc ‖f (T x)‖ ≤ N.dual f * N (T x) := N.norm_apply_le_dual_mul f (T x)
      _ ≤ N.dual f * (N.opNorm T * N x) :=
        mul_le_mul_of_nonneg_left (N.le_opNorm T x) (apply_nonneg _ _)
      _ = N.dual f * N.opNorm T * N x := by ring

/-- Almost norming functionals for the adjoint: `‖T‖_N = sup_{N* f ≤ 1} N* (f ∘ T)`. -/
theorem exists_dual_comp_gt {T : E →L[𝕜] E} {r : ℝ} (hr : r < N.opNorm T) :
    ∃ f : StrongDual 𝕜 E, N.dual f ≤ 1 ∧ r < N.dual (f.comp T) := by
  obtain ⟨x, hx, hTx⟩ := N.exists_lt_apply hr
  obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one (T x)
  refine ⟨f, hf, lt_of_lt_of_le hTx ?_⟩
  have h := N.norm_apply_le_dual_mul (f.comp T) x
  rw [ContinuousLinearMap.comp_apply, hfx, RCLike.norm_ofReal,
    abs_of_nonneg (N.nonneg _)] at h
  calc N (T x) ≤ N.dual (f.comp T) * N x := h
    _ ≤ N.dual (f.comp T) * 1 := mul_le_mul_of_nonneg_left hx (apply_nonneg _ _)
    _ = _ := mul_one _

/-- `T` attains its `N`-operator norm. -/
def IsAttaining (T : E →L[𝕜] E) : Prop := ∃ x, N x = 1 ∧ N (T x) = N.opNorm T

theorem isCompactOperator_conj {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    IsCompactOperator (N.conj K) := by
  have : ⇑(N.conj K) = ⇑(N.equiv : E →L[𝕜] N.Space) ∘ (K ∘ ⇑(N.equiv.symm :
      N.Space →L[𝕜] E)) := rfl
  rw [this]
  exact (hK.comp_clm _).clm_comp _

theorem conj_symm_apply_apply (T : N.Space →L[𝕜] N.Space) (x : E) :
    N.conj.symm T x = N.equiv.symm (T (N.equiv x)) := rfl

theorem opNorm_conj_symm (T : N.Space →L[𝕜] N.Space) : N.opNorm (N.conj.symm T) = ‖T‖ := by
  rw [opNorm_def]
  simp

/-! ### Weak-star lower semicontinuity and attainment of dual norms -/

/-- Weak-star lower semicontinuity of a dual norm. -/
theorem dual_le_of_weakStarTendsto {u : ℕ → StrongDual 𝕜 E} {f : StrongDual 𝕜 E}
    (h : WeakStarTendsto u f) {C : ℝ} (hC : ∀ᶠ n in atTop, N.dual (u n) ≤ C) :
    N.dual f ≤ C := by
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    exact (apply_nonneg _ _).trans hn
  refine N.dual_le hC0 fun x => ?_
  have h1 : Tendsto (fun n => ‖u n x‖) atTop (𝓝 ‖f x‖) := (h x).norm
  refine le_of_tendsto h1 (hC.mono fun n hn => ?_)
  exact (N.norm_apply_le_dual_mul (u n) x).trans (mul_le_mul_of_nonneg_right hn (N.nonneg x))

/-- Weak-star lower semicontinuity of a dual norm, limit form. -/
theorem dual_le_of_weakStarTendsto_of_tendsto {u : ℕ → StrongDual 𝕜 E} {f : StrongDual 𝕜 E}
    (h : WeakStarTendsto u f) {a : ℝ} (ha : Tendsto (fun n => N.dual (u n)) atTop (𝓝 a)) :
    N.dual f ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have : N.dual f ≤ a + ε / 2 :=
    N.dual_le_of_weakStarTendsto h
      ((ha.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))).mono fun _ h => h.le)
  linarith

/-- On a reflexive space every functional attains its dual norm. -/
theorem exists_apply_eq_dual (hE : IsReflexive 𝕜 E) (f : StrongDual 𝕜 E) :
    ∃ x, N x ≤ 1 ∧ f x = N.dual f := by
  obtain ⟨Φ, hΦ, hΦf⟩ := N.dual.exists_dual_le_one f
  obtain ⟨x, rfl⟩ := hE Φ
  refine ⟨x, ?_, ?_⟩
  · rw [← dual_dual_apply]
    exact hΦ
  · rw [← NormedSpace.dual_def 𝕜 E x f]
    exact hΦf

end EquivNorm

end NormAttainment
