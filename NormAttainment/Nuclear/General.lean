module

public import NormAttainment.Nuclear.Defs
public import NormAttainment.Basic.Transfer

/-!
# General facts: from `IsGood` to the clauses of Theorem 2

Blueprint `blueprint/Nuclear.md`, §1 (N0 of `PLAN.md`). Over any `RCLike 𝕜`:

* finite-rank operators are compact, norm limits of finite-rank operators are compact
  (`isCompactOperator_of_mem_closure`), nuclear operators are such limits
  (`IsNuclearRep.mem_closure`);
* under the approximation property the trace of a nuclear representation of a finite-rank
  operator is the trace of the operator (`trace_eq_of_approx`, Grothendieck);
* biorthogonal systems of every length force infinite dimension.

From these, `IsGood.challenge` proves every clause of `ChallengeNuclear.lean` except the copy of `ℓ₁`:
uniqueness of the decomposition (nuclear operators are compact, the identity is not), compact
`=` approximable `=` nuclear (a compact `T = c I + S` has `c = 0`), and the failure of the
approximation property (the projections of `HasBadProjections` have trace `m` but nuclear cost
`≤ C K √m`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### Leaves -/

/-- A continuous linear map with finite-dimensional range is compact. -/
theorem isCompactOperator_of_finiteDimensional_range (F : X →L[𝕜] X)
    (hF : FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))) : IsCompactOperator F := by
  set R := LinearMap.range (F : X →ₗ[𝕜] X)
  have : ProperSpace R := FiniteDimensional.proper 𝕜 R
  let G : X →L[𝕜] R := F.codRestrict R (fun x => LinearMap.mem_range_self (F : X →ₗ[𝕜] X) x)
  have hG : IsCompactOperator G := isCompactOperator_of_locallyCompactSpace_dom G
  have hFG : (F : X → X) = R.subtypeL ∘ G := by ext x; rfl
  rw [hFG]
  exact hG.continuous_comp R.subtypeL.continuous

/-- Norm limits of finite-rank operators are compact. -/
theorem isCompactOperator_of_mem_closure [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : T ∈ closure {F : X →L[𝕜] X | FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))}) :
    IsCompactOperator T := by
  have hsub : {F : X →L[𝕜] X | FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))} ⊆
      {f : X →L[𝕜] X | IsCompactOperator f} :=
    fun F hF => isCompactOperator_of_finiteDimensional_range F hF
  exact (closure_minimal hsub isClosed_setOfPred_isCompactOperator) hT

/-- A nuclear operator is the norm limit of the partial sums of its representation. -/
theorem IsNuclearRep.mem_closure {f : ℕ → StrongDual 𝕜 X} {y : ℕ → X} {S : X →L[𝕜] X}
    (h : IsNuclearRep f y S) :
    S ∈ closure {F : X →L[𝕜] X | FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))} := by
  obtain ⟨hs, hsum⟩ := h
  let P : ℕ → X →L[𝕜] X := fun N => ∑ j ∈ Finset.range N, (f j).smulRight (y j)
  have hPx : ∀ N x, P N x = ∑ j ∈ Finset.range N, f j x • y j := by
    intro N x; simp [P]
  have hP : ∀ N, P N ∈ {F : X →L[𝕜] X | FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))} := by
    intro N
    have hle : LinearMap.range (P N : X →ₗ[𝕜] X) ≤
        Submodule.span 𝕜 (y '' (Finset.range N : Set ℕ)) := by
      rintro _ ⟨x, rfl⟩
      change P N x ∈ _
      rw [hPx]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (y '' (Finset.range N : Set ℕ))) :=
      FiniteDimensional.span_of_finite 𝕜 ((Finset.range N).finite_toSet.image y)
    exact Submodule.finiteDimensional_of_le hle
  refine mem_closure_of_tendsto (f := P) (b := atTop) ?_ (Filter.Eventually.of_forall hP)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    (tendsto_sum_nat_add (fun j => ‖f j‖ * ‖y j‖))
  apply ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun k => by positivity)
  intro x
  have htail : HasSum (fun k => f (k + N) x • y (k + N))
      (S x - ∑ j ∈ Finset.range N, f j x • y j) := (hasSum_nat_add_iff' N).2 (hsum x)
  have hg : HasSum (fun k => ‖f (k + N)‖ * ‖y (k + N)‖ * ‖x‖)
      ((∑' k, ‖f (k + N)‖ * ‖y (k + N)‖) * ‖x‖) :=
    ((summable_nat_add_iff N).2 hs).hasSum.mul_right ‖x‖
  have hle := htail.norm_le_of_bounded hg (fun k => by
    rw [norm_smul]
    have := (f (k + N)).le_opNorm x
    nlinarith [norm_nonneg (y (k + N))])
  calc ‖(P N - S) x‖ = ‖S x - ∑ j ∈ Finset.range N, f j x • y j‖ := by
        rw [sub_apply, hPx, norm_sub_rev]
    _ ≤ _ := hle

/-- The tail sums of a summable sequence satisfy `rⱼ = cⱼ + rⱼ₊₁`. -/
theorem tsum_nat_add_eq_add_tsum {c : ℕ → ℝ} (hc : Summable c) (j : ℕ) :
    ∑' i, c (i + j) = c j + ∑' i, c (i + (j + 1)) := by
  have hs : Summable (fun i => c (i + j)) := (summable_nat_add_iff j).2 hc
  rw [hs.tsum_eq_zero_add, zero_add]
  congr 1
  exact tsum_congr fun i => by congr 1; ring

/-- If `c ≥ 0` is summable with tails `rⱼ`, then `cⱼ / √rⱼ` is still summable
(`cⱼ/√rⱼ ≤ 2(√rⱼ - √rⱼ₊₁)`). -/
theorem summable_div_sqrt_tsum_nat_add {c : ℕ → ℝ} (hc0 : ∀ j, 0 ≤ c j) (hc : Summable c) :
    Summable (fun j => c j / Real.sqrt (∑' i, c (i + j))) := by
  set r : ℕ → ℝ := fun j => ∑' i, c (i + j) with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => tsum_nonneg fun i => hc0 _
  have hrs : ∀ j, r j = c j + r (j + 1) := fun j => tsum_nat_add_eq_add_tsum hc j
  have key : ∀ j, c j / Real.sqrt (r j) ≤ 2 * (Real.sqrt (r j) - Real.sqrt (r (j + 1))) := by
    intro j
    have h1 := hrs j
    rcases (hr0 j).eq_or_lt with h0 | hpos
    · have h2 : r (j + 1) = 0 := by linarith [hr0 (j + 1), hc0 j]
      rw [← h0, h2]; simp
    · have hsa := Real.sqrt_pos.2 hpos
      have hb : Real.sqrt (r (j + 1)) ≤ Real.sqrt (r j) :=
        Real.sqrt_le_sqrt (by linarith [hc0 j])
      rw [div_le_iff₀ hsa]
      have e1 : c j = Real.sqrt (r j) ^ 2 - Real.sqrt (r (j + 1)) ^ 2 := by
        rw [Real.sq_sqrt (hr0 _), Real.sq_sqrt (hr0 _)]; linarith
      rw [e1]
      nlinarith [Real.sqrt_nonneg (r (j + 1)), sq_nonneg (Real.sqrt (r j) - Real.sqrt (r (j + 1)))]
  have hpart : ∀ n, ∑ j ∈ Finset.range n, c j / Real.sqrt (r j) ≤
      2 * (Real.sqrt (r 0) - Real.sqrt (r n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [key n]
  exact summable_of_sum_range_le (fun j => div_nonneg (hc0 j) (Real.sqrt_nonneg _))
    (c := 2 * Real.sqrt (r 0)) fun n => by linarith [hpart n, Real.sqrt_nonneg (r n)]

/-- Both traces agree after composing with a finite-rank operator (no approximation needed). -/
theorem hasSum_trace_comp_finiteRank {m : ℕ} (f₀ : Fin m → StrongDual 𝕜 X) (y₀ : Fin m → X)
    {f : ℕ → StrongDual 𝕜 X} {y : ℕ → X}
    (h : ∀ x, HasSum (fun j => f j x • y j) (∑ i, f₀ i x • y₀ i)) (F : X →L[𝕜] X)
    (hF : FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))) :
    HasSum (fun j => f j (F (y j))) (∑ i, f₀ i (F (y₀ i))) := by
  set R := LinearMap.range (F : X →ₗ[𝕜] X)
  let b := Module.finBasis 𝕜 R
  let G : X →L[𝕜] R := F.codRestrict R (fun x => LinearMap.mem_range_self (F : X →ₗ[𝕜] X) x)
  let g : Fin (Module.finrank 𝕜 R) → StrongDual 𝕜 X := fun k =>
    (LinearMap.toContinuousLinearMap (b.coord k)).comp G
  have hFx : ∀ x, F x = ∑ k, g k x • (b k : X) := by
    intro x
    have h1 : (G x : X) = F x := rfl
    have h2 := congrArg (fun v : R => (v : X)) (b.sum_repr (G x))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h1, ← h2]
    simp [g]
  have hterm : ∀ (φ : StrongDual 𝕜 X) (v : X), φ (F v) = ∑ k, φ (b k) * g k v := by
    intro φ v; rw [hFx, map_sum]; simp [map_smul, mul_comm]
  have hk : ∀ k, HasSum (fun j => f j (b k) * g k (y j)) (∑ i, f₀ i (b k) * g k (y₀ i)) := by
    intro k
    have := (h (b k)).map (g k) (g k).continuous
    simpa [Function.comp_def, map_sum, map_smul, smul_eq_mul] using this
  have hsum := hasSum_sum (s := Finset.univ) (fun k _ => hk k)
  convert hsum using 1
  · ext j; exact hterm (f j) (y j)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hterm (f₀ i) (y₀ i)

/-- **Grothendieck.** Under the approximation property (in the compact-set form of
`ChallengeNuclear.lean`), a nuclear representation of a finite-rank operator `∑ᵢ f₀ᵢ(·) y₀ᵢ` has the
same trace. (Write `yⱼ = aⱼ zⱼ` with `zⱼ → 0`, `∑ ‖fⱼ‖ ‖yⱼ‖ ... < ∞` and `aⱼ‖...‖` still summable,
approximate the identity on `{zⱼ} ∪ {0} ∪ {y₀ᵢ}` by a finite-rank `F`, and use that both traces
agree for `F ∘ (·)`.) -/
theorem trace_eq_of_approx
    (hAP : ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ F : X →L[𝕜] X,
      FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X)) ∧ ∀ x ∈ K, ‖F x - x‖ < ε)
    {m : ℕ} (f₀ : Fin m → StrongDual 𝕜 X) (y₀ : Fin m → X) {f : ℕ → StrongDual 𝕜 X}
    {y : ℕ → X} (hs : Summable (fun j => ‖f j‖ * ‖y j‖))
    (h : ∀ x, HasSum (fun j => f j x • y j) (∑ i, f₀ i x • y₀ i)) :
    ∑ i, f₀ i (y₀ i) = ∑' j, f j (y j) := by
  set c : ℕ → ℝ := fun j => ‖f j‖ * ‖y j‖ with hcdef
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  set r : ℕ → ℝ := fun j => ∑' i, c (i + j) with hrdef
  have hr0 : ∀ j, 0 ≤ r j := fun j => tsum_nonneg fun i => hc0 _
  have hcr : ∀ j, c j ≤ r j := by
    intro j
    have := tsum_nat_add_eq_add_tsum hs j
    have h0 : 0 ≤ ∑' i, c (i + (j + 1)) := tsum_nonneg fun i => hc0 _
    simp only [hrdef]
    linarith
  have hW : Summable (fun j => c j / Real.sqrt (r j)) := summable_div_sqrt_tsum_nat_add hc0 hs
  have hr_tend : Tendsto r atTop (𝓝 0) := tendsto_sum_nat_add c
  set z : ℕ → X := fun j => ((Real.sqrt (r j) / ‖y j‖ : ℝ) : 𝕜) • y j with hzdef
  have hzn : ∀ j, ‖z j‖ ≤ Real.sqrt (r j) := by
    intro j
    simp only [hzdef]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    by_cases hy : ‖y j‖ = 0
    · simp [hy]
    · rw [div_mul_cancel₀ _ hy]
  have hz : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) hzn ?_
    have := (Real.continuous_sqrt.tendsto 0).comp hr_tend
    simpa [Function.comp_def] using this
  have hK : IsCompact (insert 0 (Set.range z) ∪ Set.range y₀) :=
    hz.isCompact_insert_range.union (Set.finite_range y₀).isCompact
  set T₀ := ∑ i, f₀ i (y₀ i)
  set T := ∑' j, f j (y j)
  set Q : ℝ := ∑' j, c j / Real.sqrt (r j) + ∑ i, ‖f₀ i‖
  have hQ : 0 ≤ Q := add_nonneg (tsum_nonneg fun j => div_nonneg (hc0 j) (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hbound : ∀ ε > 0, ‖T₀ - T‖ ≤ ε * Q := by
    intro ε hε
    obtain ⟨F, hF, hFK⟩ := hAP _ hK ε hε
    have hid := hasSum_trace_comp_finiteRank f₀ y₀ h F hF
    have hsy : Summable (fun j => f j (y j)) :=
      Summable.of_norm_bounded hs (fun j => (f j).le_opNorm _)
    have hdiff : HasSum (fun j => f j (y j - F (y j))) (T - ∑ i, f₀ i (F (y₀ i))) := by
      have := hsy.hasSum.sub hid
      simpa [map_sub] using this
    have hterm : ∀ j, ‖f j (y j - F (y j))‖ ≤ ε * (c j / Real.sqrt (r j)) := by
      intro j
      have hnn : 0 ≤ ε * (c j / Real.sqrt (r j)) :=
        mul_nonneg hε.le (div_nonneg (hc0 j) (Real.sqrt_nonneg _))
      by_cases hy : y j = 0
      · simpa [hy] using hnn
      by_cases hr : r j = 0
      · have hcj : c j = 0 := le_antisymm (hr ▸ hcr j) (hc0 j)
        have hfj : f j = 0 := by
          have h1 : ‖f j‖ * ‖y j‖ = 0 := hcj
          rcases mul_eq_zero.1 h1 with h2 | h2
          · exact norm_eq_zero.1 h2
          · exact absurd (norm_eq_zero.1 h2) hy
        simpa [hfj] using hnn
      have hsr : 0 < Real.sqrt (r j) := Real.sqrt_pos.2 (lt_of_le_of_ne (hr0 j) (Ne.symm hr))
      have hyn : 0 < ‖y j‖ := norm_pos_iff.2 hy
      have hzF : ‖F (z j) - z j‖ < ε :=
        hFK _ (Or.inl (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
      have hyz : y j = ((‖y j‖ / Real.sqrt (r j) : ℝ) : 𝕜) • z j := by
        simp only [hzdef, smul_smul, ← RCLike.ofReal_mul]
        rw [show ‖y j‖ / Real.sqrt (r j) * (Real.sqrt (r j) / ‖y j‖) = 1 by
          field_simp]
        simp
      have hsub : y j - F (y j) = ((‖y j‖ / Real.sqrt (r j) : ℝ) : 𝕜) • (z j - F (z j)) := by
        conv_lhs => rw [hyz]
        rw [map_smul, smul_sub]
      rw [hsub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      have h3 : ‖f j (z j - F (z j))‖ ≤ ‖f j‖ * ε := by
        refine ((f j).le_opNorm _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hzF.le (norm_nonneg _)
      calc ‖y j‖ / Real.sqrt (r j) * ‖f j (z j - F (z j))‖
          ≤ ‖y j‖ / Real.sqrt (r j) * (‖f j‖ * ε) := by gcongr
        _ = ε * (c j / Real.sqrt (r j)) := by simp only [hcdef]; ring
    have h1 : ‖T - ∑ i, f₀ i (F (y₀ i))‖ ≤ ε * ∑' j, c j / Real.sqrt (r j) :=
      hdiff.norm_le_of_bounded (hW.hasSum.mul_left ε) hterm
    have h2 : ‖T₀ - ∑ i, f₀ i (F (y₀ i))‖ ≤ ε * ∑ i, ‖f₀ i‖ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← map_sub]
      refine ((f₀ i).le_opNorm _).trans ?_
      have h4 : ‖F (y₀ i) - y₀ i‖ < ε := hFK _ (Or.inr ⟨i, rfl⟩)
      rw [norm_sub_rev] at h4
      nlinarith [norm_nonneg (f₀ i)]
    calc ‖T₀ - T‖ = ‖(T₀ - ∑ i, f₀ i (F (y₀ i))) - (T - ∑ i, f₀ i (F (y₀ i)))‖ := by
          congr 1; ring
      _ ≤ ‖T₀ - ∑ i, f₀ i (F (y₀ i))‖ + ‖T - ∑ i, f₀ i (F (y₀ i))‖ := norm_sub_le _ _
      _ ≤ ε * Q := by simp only [Q]; linarith
  have hzero : ‖T₀ - T‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖T₀ - T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hb := hbound (‖T₀ - T‖ / (Q + 1)) (div_pos hpos (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hb
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hzero)

/-- Biorthogonal systems of every length force infinite dimension. -/
theorem not_finiteDimensional_of_hasBadProjections {K : ℝ} (h : HasBadProjections 𝕜 X K) :
    ¬ FiniteDimensional 𝕜 X := by
  intro hfin
  obtain ⟨f, y, hbi, -⟩ := h (Module.finrank 𝕜 X + 1)
  have hli : LinearIndependent 𝕜 y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (f i) hg
    simpa [map_sum, map_smul, hbi] using this
  have := hli.fintype_card_le_finrank
  simp at this

/-! ### Consequences -/

/-- Nuclear operators are compact. -/
theorem IsNuclearRep.isCompactOperator [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X} {y : ℕ → X}
    {S : X →L[𝕜] X} (h : IsNuclearRep f y S) : IsCompactOperator S :=
  isCompactOperator_of_mem_closure h.mem_closure

/-- On an infinite-dimensional space a compact multiple of the identity is zero. -/
theorem eq_zero_of_isCompactOperator_smul_id (hinf : ¬ FiniteDimensional 𝕜 X) {c : 𝕜}
    (h : IsCompactOperator (c • ContinuousLinearMap.id 𝕜 X)) : c = 0 := by
  have h0 : IsCompactOperator ((0 : X →L[𝕜] X) : X → X) := by
    have h00 : ((0 : X →L[𝕜] X) : X → X) = 0 := by ext; simp
    rw [h00]; exact isCompactOperator_zero
  exact (scalarPlusCompact_unique hinf h0 h (by simp)).1

/-- If `T` is compact and `T - c I` has a nuclear representation then `c = 0`. -/
theorem scalar_eq_zero_of_isCompactOperator [CompleteSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    {T : X →L[𝕜] X} (hT : IsCompactOperator T) {c : 𝕜} {f : ℕ → StrongDual 𝕜 X} {y : ℕ → X}
    (hs : Summable (fun j => ‖f j‖ * ‖y j‖))
    (hsum : ∀ x, HasSum (fun j => f j x • y j) (T x - c • x)) : c = 0 := by
  have hS : IsNuclearRep f y (⇑(T - c • ContinuousLinearMap.id 𝕜 X) : X → X) :=
    ⟨hs, fun x => by simpa using hsum x⟩
  apply eq_zero_of_isCompactOperator_smul_id hinf
  have h1 := hT.sub hS.isCompactOperator
  have h2 : (⇑T - ⇑(T - c • ContinuousLinearMap.id 𝕜 X)) =
      ⇑(c • ContinuousLinearMap.id 𝕜 X) := by
    ext x; simp
  rwa [h2] at h1

/-- **Assembly.** Every clause of Theorem 2 except separability, infinite dimension, completeness
(fields of `IsGood`) and the copy of `ℓ₁`, in the words of `ChallengeNuclear.lean`. -/
theorem IsGood.challenge (hX : IsGood 𝕜 X) :
    (∀ (u : ℕ → X) (x : X),
        (∀ f : StrongDual 𝕜 X, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) →
          Filter.Tendsto u Filter.atTop (nhds x)) ∧
      (∃ C : ℝ, ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X),
        Summable (fun j => ‖f j‖ * ‖y j‖) ∧
        (∀ x, HasSum (fun j => f j x • y j) (T x - c • x)) ∧
        ‖c‖ + ∑' j, ‖f j‖ * ‖y j‖ ≤ C * ‖T‖) ∧
      (∀ T : X →L[𝕜] X, ∃! p : 𝕜 × (X →L[𝕜] X),
        (∃ (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X), Summable (fun j => ‖f j‖ * ‖y j‖) ∧
          ∀ x, HasSum (fun j => f j x • y j) (p.2 x)) ∧
        T = p.1 • ContinuousLinearMap.id 𝕜 X + p.2) ∧
      (∀ T : X →L[𝕜] X,
        (IsCompactOperator T ↔
          T ∈ closure {F : X →L[𝕜] X |
            FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))}) ∧
        (IsCompactOperator T ↔ ∃ (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X),
          Summable (fun j => ‖f j‖ * ‖y j‖) ∧ ∀ x, HasSum (fun j => f j x • y j) (T x))) ∧
      ¬ (∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ F : X →L[𝕜] X,
          FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X)) ∧ ∀ x ∈ K, ‖F x - x‖ < ε) := by
  have := hX.complete
  obtain ⟨C, hC⟩ := hX.uniform
  obtain ⟨K, hK⟩ := hX.bad
  -- a compact operator is nuclear
  have key : ∀ T : X →L[𝕜] X, IsCompactOperator T →
      ∃ (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X), IsNuclearRep f y T := by
    intro T hT
    obtain ⟨c, f, y, hs, hsum, -⟩ := hC T
    have hc := scalar_eq_zero_of_isCompactOperator hX.infinite hT hs hsum
    exact ⟨f, y, hs, fun x => by simpa [hc] using hsum x⟩
  refine ⟨hX.schur, ⟨C, hC⟩, ?_, ?_, ?_⟩
  · -- existence and uniqueness of the decomposition
    intro T
    obtain ⟨c, f, y, hs, hsum, -⟩ := hC T
    have hN : IsNuclearRep f y (⇑(T - c • ContinuousLinearMap.id 𝕜 X) : X → X) :=
      ⟨hs, fun x => by simpa using hsum x⟩
    refine ⟨(c, T - c • ContinuousLinearMap.id 𝕜 X), ⟨⟨f, y, hN⟩, by simp⟩, ?_⟩
    rintro ⟨c', S'⟩ ⟨⟨f', y', hs', hsum'⟩, hT⟩
    have hS' : IsCompactOperator S' := IsNuclearRep.isCompactOperator (f := f') (y := y')
      ⟨hs', hsum'⟩
    have hu := scalarPlusCompact_unique hX.infinite hS' hN.isCompactOperator
      (c := c') (c' := c) (by simp only at hT; rw [← hT]; simp)
    simp only [Prod.mk.injEq]
    exact ⟨hu.1, hu.2⟩
  · -- compact = approximable = nuclear
    intro T
    have h1 : IsCompactOperator T → T ∈ closure {F : X →L[𝕜] X |
        FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))} := fun hT => by
      obtain ⟨f, y, h⟩ := key T hT
      exact h.mem_closure
    refine ⟨⟨h1, isCompactOperator_of_mem_closure⟩, ⟨fun hT => ?_, ?_⟩⟩
    · obtain ⟨f, y, hs, hsum⟩ := key T hT
      exact ⟨f, y, hs, hsum⟩
    · rintro ⟨f, y, hs, hsum⟩
      exact IsNuclearRep.isCompactOperator (f := f) (y := y) ⟨hs, hsum⟩
  · -- failure of the approximation property
    intro hAP
    set A : ℝ := max C 0 * max K 0 with hA
    have hA0 : 0 ≤ A := by positivity
    set m : ℕ := ⌊A ^ 2⌋₊ + 1 with hm
    obtain ⟨f₀, y₀, hbi, hnorm⟩ := hK m
    let P : X →L[𝕜] X := ∑ i, (f₀ i).smulRight (y₀ i)
    have hPx : ∀ x, P x = ∑ i, f₀ i x • y₀ i := by
      intro x; simp [P]
    have hPnorm : ‖P‖ ≤ max K 0 * Real.sqrt m := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      rw [hPx]
      refine (hnorm x).trans ?_
      gcongr
      exact le_max_left _ _
    have hPrange : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := by
      have hle : LinearMap.range (P : X →ₗ[𝕜] X) ≤ Submodule.span 𝕜 (Set.range y₀) := by
        rintro _ ⟨x, rfl⟩
        change P x ∈ _
        rw [hPx]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range y₀)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y₀)
      exact Submodule.finiteDimensional_of_le hle
    have hPc : IsCompactOperator P := isCompactOperator_of_finiteDimensional_range P hPrange
    obtain ⟨c, f, y, hs, hsum, hcost⟩ := hC P
    have hc := scalar_eq_zero_of_isCompactOperator hX.infinite hPc hs hsum
    have hsum' : ∀ x, HasSum (fun j => f j x • y j) (∑ i, f₀ i x • y₀ i) := by
      intro x; simpa [hc, hPx] using hsum x
    have htr := trace_eq_of_approx hAP f₀ y₀ hs hsum'
    have hL : ∑ i, f₀ i (y₀ i) = (m : 𝕜) := by simp [hbi]
    have hsn : Summable (fun j => ‖f j (y j)‖) :=
      Summable.of_nonneg_of_le (fun j => norm_nonneg _)
        (fun j => (f j).le_opNorm (y j)) hs
    have hR : ‖∑' j, f j (y j)‖ ≤ ∑' j, ‖f j‖ * ‖y j‖ :=
      (norm_tsum_le_tsum_norm hsn).trans
        (hsn.tsum_le_tsum (fun j => (f j).le_opNorm (y j)) hs)
    have hcost' : ∑' j, ‖f j‖ * ‖y j‖ ≤ A * Real.sqrt m := by
      have h0 : ∑' j, ‖f j‖ * ‖y j‖ ≤ C * ‖P‖ := by
        simpa [hc] using hcost
      calc ∑' j, ‖f j‖ * ‖y j‖ ≤ C * ‖P‖ := h0
        _ ≤ max C 0 * ‖P‖ := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (max K 0 * Real.sqrt m) := by gcongr
        _ = A * Real.sqrt m := by rw [hA]; ring
    have hmle : (m : ℝ) ≤ A * Real.sqrt m := by
      have hm' : (m : ℝ) = ‖∑' j, f j (y j)‖ := by rw [← htr, hL]; simp
      calc (m : ℝ) = ‖∑' j, f j (y j)‖ := hm'
        _ ≤ A * Real.sqrt m := hR.trans hcost'
    have hsq : Real.sqrt m ≤ A := by
      have hpos : 0 < Real.sqrt m := Real.sqrt_pos.2 (by positivity)
      have h1 : Real.sqrt m * Real.sqrt m ≤ A * Real.sqrt m := by
        rw [Real.mul_self_sqrt (by positivity)]; exact hmle
      exact le_of_mul_le_mul_right h1 hpos
    have hmA : (m : ℝ) ≤ A ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hlt : A ^ 2 < (m : ℝ) := by
      rw [hm]; push_cast; exact Nat.lt_floor_add_one _
    linarith

end NormAttainment.Nuclear
