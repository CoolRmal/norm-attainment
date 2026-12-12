module

public import NormAttainment.Renorming.Generic.Main
public import NormAttainment.Renorming.MeanErgodic

/-!
# The operators to be excluded

Subsection "The operators to be excluded" of the draft. Throughout, the reference norm
`‖·‖₀` of the draft is the given norm `‖·‖` of `X`, and weak convergence in `X*` is replaced by
weak-star convergence (they agree on reflexive spaces, and the dual uniform Kadec–Klee property
is stated for weak-star convergence).

* `EquivNorm.IsBadFor J b a₀ M c K`: the operator `T = c • 1 + K` witnesses that `M` is bad at
  `(b, a₀)`: conditions (renorm:class), (renorm:sep) and (renorm:bad).
* `EquivNorm.IsBad J b a₀ M`: `M` is bad at `(b, a₀)`, i.e. `IsBadFor` holds for some `c`, `K`.
* `EquivNorm.isAttaining_of_forall_not_isBad`: if `N*` is uniformly Kadec–Klee (weak-star),
  `J` is compact and injective, and `N` is not bad at any `(1 / (j + 11), 1 / (k + 1))`, then
  every operator attains its `N`-norm. This is the reduction "This will suffice" of the draft.

Auxiliary attainment criteria: `isAttaining_of_apply_eq_smul` (eigenvectors for unimodular
eigenvalues), `isAttaining_of_dual_comp` (attainment by the adjoint, reflexive case),
`IsAttaining.of_smul` (positive rescaling).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

theorem exists_ne_zero_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ x : E, x ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have : Subsingleton E := ⟨fun a b => (h a).trans (h b).symm⟩
  exact hinf inferInstance

namespace EquivNorm

/-- The operator `T = c • 1 + K` witnesses that the norm `M` is *bad at `(b, a₀)`*
(subsection "The operators to be excluded"):

* (renorm:class) `K` is compact, `‖T‖_M = 1` and `|c| ≤ 1 - 4 b`;
* (renorm:sep) `‖J ((T - t) y)‖ ≥ a₀` whenever `|t| = 1`, `‖y‖ ≤ 4` and `‖K y‖ ≥ b`
  (`‖·‖` is the given norm of `X`, the reference norm `‖·‖₀` of the draft);
* (renorm:bad) there are `f i` in the unit ball of `M*` converging weak-star to some `f₀` with
  `M*(f₀) ≤ 1 - b` and `M*(T* (f i)) → 1`. -/
structure IsBadFor (J : E →L[𝕜] H) (b a₀ : ℝ) (M : EquivNorm 𝕜 E) (c : 𝕜) (K : E →L[𝕜] E) :
    Prop where
  isCompactOperator : IsCompactOperator K
  opNorm_eq : M.opNorm (c • ContinuousLinearMap.id 𝕜 E + K) = 1
  norm_le : ‖c‖ ≤ 1 - 4 * b
  sep : ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : E, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
    a₀ ≤ ‖J ((c • ContinuousLinearMap.id 𝕜 E + K) y - t • y)‖
  bad : ∃ (f : ℕ → StrongDual 𝕜 E) (f₀ : StrongDual 𝕜 E), (∀ i, M.dual (f i) ≤ 1) ∧
    WeakStarTendsto f f₀ ∧ M.dual f₀ ≤ 1 - b ∧
    Tendsto (fun i => M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 E + K))) atTop (𝓝 1)

/-- The norm `M` is *bad at `(b, a₀)`*: some operator `c • 1 + K` satisfies (renorm:class),
(renorm:sep) and (renorm:bad); see `IsBadFor`. -/
def IsBad (J : E →L[𝕜] H) (b a₀ : ℝ) (M : EquivNorm 𝕜 E) : Prop :=
  ∃ (c : 𝕜) (K : E →L[𝕜] E), M.IsBadFor J b a₀ c K

variable (N : EquivNorm 𝕜 E)

/-! ### Attainment criteria -/

theorem isAttaining_of_apply_eq_smul {T : E →L[𝕜] E} (hT : N.opNorm T = 1) {y : E} {t : 𝕜}
    (hy : y ≠ 0) (ht : ‖t‖ = 1) (hTy : T y = t • y) : N.IsAttaining T := by
  have hNy : 0 < N y := N.pos_of_ne_zero hy
  have hinv : (0 : ℝ) ≤ (N y)⁻¹ := inv_nonneg.2 hNy.le
  refine ⟨(((N y)⁻¹ : ℝ) : 𝕜) • y, ?_, ?_⟩
  · rw [N.apply_ofReal_smul hinv, inv_mul_cancel₀ hNy.ne']
  · rw [map_smul, hTy, smul_comm, map_smul_eq_mul, N.apply_ofReal_smul hinv, ht, one_mul,
      inv_mul_cancel₀ hNy.ne', hT]

theorem isAttaining_of_dual_comp (hE : IsReflexive 𝕜 E) {T : E →L[𝕜] E} (hT : N.opNorm T = 1)
    {g : StrongDual 𝕜 E} (hg : N.dual g ≤ 1) (hgT : 1 ≤ N.dual (g.comp T)) :
    N.IsAttaining T := by
  obtain ⟨x, hx, hgx⟩ := N.exists_apply_eq_dual hE (g.comp T)
  have h1 : 1 ≤ N (T x) := by
    have h := N.norm_apply_le_dual_mul g (T x)
    have e : g (T x) = (g.comp T) x := rfl
    rw [e, hgx, RCLike.norm_ofReal, abs_of_nonneg (N.dual.nonneg _)] at h
    nlinarith [N.nonneg (T x)]
  have h2 : N (T x) ≤ N x := by
    have := N.le_opNorm T x
    rwa [hT, one_mul] at this
  refine ⟨x, le_antisymm hx (h1.trans h2), ?_⟩
  rw [hT]
  exact le_antisymm (h2.trans hx) h1

theorem IsAttaining.of_smul {N : EquivNorm 𝕜 E} {T : E →L[𝕜] E} {r : ℝ} (hr : 0 < r)
    (h : N.IsAttaining ((r : 𝕜) • T)) : N.IsAttaining T := by
  obtain ⟨x, hx, hTx⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [N.opNorm_smul, RCLike.norm_ofReal, abs_of_pos hr, smul_apply,
    N.apply_ofReal_smul hr.le] at hTx
  exact mul_left_cancel₀ hr.ne' hTx

/-! ### The weak-star limit of a maximizing sequence of a non-attaining operator -/

/-- If `T` does not attain its norm, the weak-star limit of a maximizing sequence for `T*` has
dual norm strictly less than one (dual uniform Kadec–Klee property; attainment by `T*` implies
attainment by `T` on a reflexive space). -/
theorem dual_lt_one_of_not_isAttaining (hE : IsReflexive 𝕜 E)
    (hN : IsUKK N.dual WeakStarTendsto) {T : E →L[𝕜] E} (hT : N.opNorm T = 1)
    (hna : ¬ N.IsAttaining T) {g : ℕ → StrongDual 𝕜 E} {g₀ : StrongDual 𝕜 E}
    (hg : ∀ n, N.dual (g n) ≤ 1) (hgT : Tendsto (fun n => N.dual ((g n).comp T)) atTop (𝓝 1))
    (hconv : WeakStarTendsto g g₀) : N.dual g₀ < 1 := by
  have hg₀ : N.dual g₀ ≤ 1 := N.dual_le_of_weakStarTendsto hconv (Eventually.of_forall hg)
  by_contra hlt
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, N.dual (g k - g₀) < 1 / (n + 1) := by
    intro n
    obtain ⟨ρ, hρ, hU⟩ := hN (1 / (n + 1)) Nat.one_div_pos_of_nat
    rw [Filter.frequently_atTop]
    intro k₀
    by_contra hk
    simp only [not_exists, not_and, not_lt] at hk
    have := hU (fun k => g (k + k₀)) g₀ (hconv.shift k₀) (fun k => hg _)
      (fun k => hk _ (Nat.le_add_left _ _))
    linarith
  obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_forall_of_frequently hfreq
  have hlim : 1 ≤ N.dual (g₀.comp T) := by
    have hA : Tendsto (fun n => N.dual ((g (φ n)).comp T)) atTop (𝓝 1) :=
      hgT.comp hφ.tendsto_atTop
    have hB : Tendsto (fun n : ℕ => N.dual (g₀.comp T) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (N.dual (g₀.comp T))) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto_of_tendsto' hA hB fun n => ?_
    have e : (g (φ n)).comp T = g₀.comp T + (g (φ n) - g₀).comp T := by
      ext x
      simp
    have h1 := N.dual_comp_le (g (φ n) - g₀) T
    rw [hT, mul_one] at h1
    calc N.dual ((g (φ n)).comp T) ≤ N.dual (g₀.comp T) + N.dual ((g (φ n) - g₀).comp T) := by
          rw [e]; exact map_add_le_add _ _ _
      _ ≤ N.dual (g₀.comp T) + 1 / (n + 1) := by linarith [hφg n]
  exact hna (N.isAttaining_of_dual_comp hE hT hg₀ hlim)

/-! ### The separation condition -/

/-- For a non-attaining `T` of norm one and a compact `K`, `‖J ((T - t) y)‖` is bounded below on
`{|t| = 1, ‖y‖ ≤ 4, ‖K y‖ ≥ b}` (compactness of `J`, `K`, injectivity of `J`, absence of
unimodular eigenvalues). -/
theorem exists_sep [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {J : E →L[𝕜] H} (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    {T K : E →L[𝕜] E} (hK : IsCompactOperator K) (hT : N.opNorm T = 1)
    (hna : ¬ N.IsAttaining T) {b : ℝ} (hb : 0 < b) :
    ∃ a₀ > 0, ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : E, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
      a₀ ≤ ‖J (T y - t • y)‖ := by
  by_contra hcon
  have h : ∀ n : ℕ, ∃ t : 𝕜, ‖t‖ = 1 ∧ ∃ y : E, ‖y‖ ≤ 4 ∧ b ≤ ‖K y‖ ∧
      ‖J (T y - t • y)‖ < 1 / (n + 1) := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 / (n + 1), Nat.one_div_pos_of_nat, fun t ht y hy hKy => ?_⟩
    by_contra hlt
    exact hn ⟨t, ht, y, hy, hKy, lt_of_not_ge hlt⟩
  choose t ht y hy hKy hJ using h
  obtain ⟨φ₁, y₀, hφ₁, hy₀, -⟩ := exists_weakTendsto_subseq hE hy
  obtain ⟨t₀, ht₀mem, φ₂, hφ₂, ht₀⟩ := tendsto_subseq_of_bounded (x := t ∘ φ₁)
    (Metric.isBounded_sphere (x := (0 : 𝕜)) (r := 1)) (fun n => by simp [ht])
  set ψ := φ₁ ∘ φ₂ with hψdef
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hyψ : WeakTendsto 𝕜 (fun n => y (ψ n)) y₀ := hy₀.comp_strictMono hφ₂
  have htψ : Tendsto (fun n => t (ψ n)) atTop (𝓝 t₀) := ht₀
  have ht₀1 : ‖t₀‖ = 1 := by
    rw [Metric.isClosed_sphere.closure_eq] at ht₀mem
    simpa using ht₀mem
  have hKy₀ : b ≤ ‖K y₀‖ :=
    ge_of_tendsto (tendsto_of_isCompactOperator_of_weakTendsto hK hyψ).norm
      (Eventually.of_forall fun n => hKy _)
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hKy₀
    linarith
  have hw : WeakTendsto 𝕜 (fun n => T (y (ψ n)) - t (ψ n) • y (ψ n)) (T y₀ - t₀ • y₀) :=
    (hyψ.map T).sub (hyψ.smul htψ)
  have hJlim := tendsto_of_isCompactOperator_of_weakTendsto hJc hw
  have hJ0 : Tendsto (fun n => J (T (y (ψ n)) - t (ψ n) • y (ψ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hJ (ψ n)).le.trans (Nat.one_div_le_one_div (hψ.id_le n)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : J (T y₀ - t₀ • y₀) = 0 := tendsto_nhds_unique hJlim hJ0
  have hTy₀ : T y₀ = t₀ • y₀ := sub_eq_zero.1 (hJi (h0.trans (map_zero J).symm))
  exact hna (N.isAttaining_of_apply_eq_smul hT hy₀0 ht₀1 hTy₀)

/-! ### The reduction to bad norms -/

section Reduction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- The main case of the reduction: `T = c • 1 + K` of norm one. -/
theorem isAttaining_of_forall_not_isBad_aux (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) {J : X →L[𝕜] H}
    (hJc : IsCompactOperator J) (hJi : Function.Injective J) (N : EquivNorm 𝕜 X)
    (hN : IsUKK N.dual WeakStarTendsto)
    (hbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / (j + 11)) (1 / (k + 1))) {c : 𝕜} {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) (h1 : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) = 1) :
    N.IsAttaining (c • ContinuousLinearMap.id 𝕜 X + K) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hc1 : ‖c‖ ≤ 1 := h1 ▸ norm_le_opNorm hX hinf N c hK
  by_contra hna
  -- `|c| < 1`: a unimodular `c` gives an eigenvector (mean ergodic theorem)
  have hc1' : ‖c‖ < 1 := by
    rcases hc1.lt_or_eq with h | h
    · exact h
    exfalso
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨x, hx0, hx⟩ := exists_eigenvector_of_opNorm_le hX hz N hc0 hK (by rw [h1, h])
    exact hna (N.isAttaining_of_apply_eq_smul h1 hx0 h hx)
  -- a maximizing sequence for `T*`
  have hmax : ∀ n : ℕ, ∃ g : StrongDual 𝕜 X, N.dual g ≤ 1 ∧
      1 - 1 / ((n : ℝ) + 1) < N.dual (g.comp T) := fun n =>
    N.exists_dual_comp_gt (by rw [h1]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  choose g hg1 hgT using hmax
  have hgT' : Tendsto (fun n => N.dual ((g n).comp T)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hgT n).le) fun n => ?_
    have := N.dual_comp_le (g n) T
    rw [h1, mul_one] at this
    exact this.trans (hg1 n)
  have hgb : ∀ n, ‖g n‖ ≤ N.dual.lower⁻¹ := fun n => by
    have h := N.dual.norm_le_mul (g n)
    have h' : N.dual.lower⁻¹ * N.dual (g n) ≤ N.dual.lower⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.2 N.dual.lower_pos.le) (hg1 n)
    exact h.trans h'
  obtain ⟨φ, g₀, hφ, hconv, -⟩ := exists_weakStarTendsto_subseq hgb
  have hf1 : ∀ i, N.dual ((g ∘ φ) i) ≤ 1 := fun i => hg1 _
  have hfT : Tendsto (fun i => N.dual (((g ∘ φ) i).comp T)) atTop (𝓝 1) :=
    hgT'.comp hφ.tendsto_atTop
  have hg₀ : N.dual g₀ < 1 := N.dual_lt_one_of_not_isAttaining hX hN h1 hna hf1 hfT hconv
  -- the choice of `b`
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt
    (show 0 < min ((1 - ‖c‖) / 4) (1 - N.dual g₀) from lt_min (by linarith) (by linarith))
  have hbj : (1 : ℝ) / ((j : ℝ) + 11) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hb0 : (0 : ℝ) < 1 / ((j : ℝ) + 11) := by positivity
  have hb1 : (1 : ℝ) / ((j : ℝ) + 11) < (1 - ‖c‖) / 4 :=
    hbj.trans_lt (hj.trans_le (min_le_left _ _))
  have hb2 : (1 : ℝ) / ((j : ℝ) + 11) < 1 - N.dual g₀ :=
    hbj.trans_lt (hj.trans_le (min_le_right _ _))
  -- the choice of `a₀`
  obtain ⟨a₀, ha₀, hsep⟩ := N.exists_sep hX hJc hJi hK h1 hna hb0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha₀
  refine hbad j k ⟨c, K, ⟨hK, h1, by linarith, fun t ht y hy hKy => ?_, ?_⟩⟩
  · exact hk.le.trans (hsep t ht y hy hKy)
  · exact ⟨g ∘ φ, g₀, hf1, hconv, by linarith, hfT⟩

/-- **Reduction to bad norms** ("This will suffice" in subsection "The operators to be
excluded"): if `N*` is uniformly Kadec–Klee (weak-star), `J` is compact and injective and `N` is
not bad at any `(1 / (j + 11), 1 / (k + 1))`, then every operator on `X` attains its `N`-norm. -/
theorem isAttaining_of_forall_not_isBad (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {J : X →L[𝕜] H} (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    (N : EquivNorm 𝕜 X) (hN : IsUKK N.dual WeakStarTendsto)
    (hbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / (j + 11)) (1 / (k + 1))) (T : X →L[𝕜] X) :
    N.IsAttaining T := by
  rcases (N.opNorm_nonneg T).lt_or_eq with hr | hr
  · set r := N.opNorm T with hrdef
    set S : X →L[𝕜] X := ((r⁻¹ : ℝ) : 𝕜) • T with hS
    have hS1 : N.opNorm S = 1 := by
      rw [hS, N.opNorm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    obtain ⟨c, K, hK, hSK⟩ := hT S
    have hSa : N.IsAttaining S := by
      rw [hSK] at hS1 ⊢
      exact N.isAttaining_of_forall_not_isBad_aux hinf hX hz hJc hJi hN hbad hK hS1
    refine IsAttaining.of_smul (inv_pos.2 hr) hSa
  · obtain ⟨x, hx⟩ := exists_ne_zero_of_not_finiteDimensional hinf
    have hNx : 0 < N x := N.pos_of_ne_zero hx
    have hinv : (0 : ℝ) ≤ (N x)⁻¹ := inv_nonneg.2 hNx.le
    refine ⟨(((N x)⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
    · rw [N.apply_ofReal_smul hinv, inv_mul_cancel₀ hNx.ne']
    · refine le_antisymm ?_ (hr ▸ N.nonneg _)
      have := N.le_opNorm T ((((N x)⁻¹ : ℝ) : 𝕜) • x)
      rw [← hr, zero_mul] at this
      rw [← hr]
      exact this

end Reduction

end EquivNorm

end NormAttainment
