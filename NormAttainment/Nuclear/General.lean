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

From these, `IsGood.challenge` proves every clause of `Challenge.lean` except the copy of `ℓ₁`:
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
  sorry

/-- Norm limits of finite-rank operators are compact. -/
theorem isCompactOperator_of_mem_closure [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : T ∈ closure {F : X →L[𝕜] X | FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))}) :
    IsCompactOperator T := by
  sorry

/-- A nuclear operator is the norm limit of the partial sums of its representation. -/
theorem IsNuclearRep.mem_closure {f : ℕ → StrongDual 𝕜 X} {y : ℕ → X} {S : X →L[𝕜] X}
    (h : IsNuclearRep f y S) :
    S ∈ closure {F : X →L[𝕜] X | FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))} := by
  sorry

/-- **Grothendieck.** Under the approximation property (in the compact-set form of
`Challenge.lean`), a nuclear representation of a finite-rank operator `∑ᵢ f₀ᵢ(·) y₀ᵢ` has the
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
  sorry

/-- Biorthogonal systems of every length force infinite dimension. -/
theorem not_finiteDimensional_of_hasBadProjections {K : ℝ} (h : HasBadProjections 𝕜 X K) :
    ¬ FiniteDimensional 𝕜 X := by
  sorry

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
(fields of `IsGood`) and the copy of `ℓ₁`, in the words of `Challenge.lean`. -/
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
