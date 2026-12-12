module

public import NormAttainment.Renorming.Embedding
public import NormAttainment.Renorming.Perturb.Statement

/-!
# Renorming so that every operator attains its norm (Section 3 of the draft)

Let `X` be a separable, infinite-dimensional, reflexive Banach space on which every operator is a
scalar plus a compact operator, with a tensor `z` as in `HasScalarTrace`, such that `X` and `X*`
admit equivalent uniformly Kadec–Klee norms (for weak, respectively weak-star, convergence of
sequences). Then some equivalent norm on `X` makes every bounded operator attain its norm.

The draft proves that a residual set of equivalent norms has this property (Theorem 3.1); one
such norm suffices here. The renormed space is returned as a type `Y` with a linear
homeomorphism `X ≃L[𝕜] Y`. See `PLAN.md` for the decomposition of the proof.

## Proof

* `exists_compact_injective_l2`: a compact injective `J : X → ℓ²`.
* `exists_generic`: the preliminary norms (`N`, `N*` uniformly Kadec–Klee, (renorm:rot)) contain a
  dense `G_δ` of the complete metric space `EquivNorm 𝕜 X`.
* `exists_near_not_isBad` (interface, `Renorming/Perturb/Statement.lean`): near every
  preliminary norm in the ball `𝒰` of radius `log 2` about the given norm there is a norm with a
  neighbourhood free of norms bad at `(b, a₀)`. Hence the sets
  `interior {M | ¬ M.IsBad J b a₀} ∪ (closure 𝒰)ᶜ` are open and dense (`dense_notBad`).
* Baire category: some norm `N ∈ 𝒰` lies in all these open dense sets; it is not bad at any
  `(1 / (j + 11), 1 / (k + 1))`, so every operator attains its `N`-norm
  (`EquivNorm.isAttaining_of_forall_not_isBad`). The renormed space is `N.Space`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

universe u

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The ball of radius `log 2` about the given norm, in which the draft works locally. -/
abbrev localBall (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Set (EquivNorm 𝕜 X) :=
  Metric.ball (EquivNorm.ref 𝕜 X) (Real.log 2)

/-- The norms not bad at `(b, a₀)` (in the interior sense) together with the norms away from the
closure of `localBall`: an open dense set, by the perturbation theorem `exists_near_not_isBad`
applied to generic norms. -/
theorem dense_notBad {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (J : X →L[𝕜] H) (hJc : IsCompactOperator J)
    (hJi : Function.Injective J) {U : ℕ → Set (EquivNorm 𝕜 X)} (hUo : ∀ n, IsOpen (U n))
    (hUd : ∀ n, Dense (U n))
    (hU : ∀ N : EquivNorm 𝕜 X, (∀ n, N ∈ U n) →
      IsUKK N (WeakTendsto 𝕜) ∧ IsUKK N.dual WeakStarTendsto ∧ N.IsRotund J)
    {b : ℝ} (hb₀ : 0 < b) (hb : b < 1 / 10) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Dense (interior {M : EquivNorm 𝕜 X | ¬ M.IsBad J b a₀} ∪ (closure (localBall 𝕜 X))ᶜ) := by
  have hG : Dense (⋂ n, U n) := dense_iInter_of_isOpen_nat hUo hUd
  rw [Metric.dense_iff]
  intro N₀ r hr
  by_cases hN₀ : N₀ ∈ closure (localBall 𝕜 X)
  · obtain ⟨N₁, hN₁, hN₀₁⟩ := Metric.mem_closure_iff.1 hN₀ (r / 3) (by positivity)
    obtain ⟨N, ⟨hN𝒰, hNball⟩, hNG⟩ := hG.inter_open_nonempty _
      (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨N₁, hN₁, Metric.mem_ball_self (show 0 < r / 3 by positivity)⟩
    obtain ⟨hN1, hN2, hN3⟩ := hU N (Set.mem_iInter.1 hNG)
    obtain ⟨N', hN'N, ξ, hξ, hfree⟩ := exists_near_not_isBad hinf hX hT hz J hJc hJi N hN1 hN2 hN3
      hN𝒰 hb₀ hb ha₀ (show 0 < r / 3 by positivity)
    refine ⟨N', ?_, Or.inl ?_⟩
    · rw [Metric.mem_ball] at hNball ⊢
      have h1 := dist_triangle N' N N₁
      have h2 := dist_triangle N' N₁ N₀
      rw [dist_comm] at hN₀₁
      linarith
    · rw [mem_interior]
      exact ⟨Metric.ball N' ξ, fun M hM => hfree M (Metric.mem_ball.1 hM), Metric.isOpen_ball,
        Metric.mem_ball_self hξ⟩
  · exact ⟨N₀, Metric.mem_ball_self hr, Or.inr hN₀⟩

/-- **Theorem 3.1 of the draft (one norm).** -/
theorem exists_renorming_attaining {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : X ≃L[𝕜] Y),
      ∀ T : Y →L[𝕜] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖ := by
  obtain ⟨J, hJc, hJi⟩ := exists_compact_injective_l2 𝕜 X
  obtain ⟨U, hUo, hUd, hU⟩ := exists_generic hX h₁ h₂ J
  set V : ℕ × ℕ → Set (EquivNorm 𝕜 X) := fun jk =>
    interior {M : EquivNorm 𝕜 X | ¬ M.IsBad J (1 / ((jk.1 : ℝ) + 11)) (1 / ((jk.2 : ℝ) + 1))} ∪
      (closure (localBall 𝕜 X))ᶜ with hV
  have hVo : ∀ jk, IsOpen (V jk) := fun jk => isOpen_interior.union isClosed_closure.isOpen_compl
  have hVd : ∀ jk, Dense (V jk) := fun jk =>
    dense_notBad hinf hX hT hz J hJc hJi hUo hUd hU (by positivity)
      (one_div_lt_one_div_of_lt (by norm_num) (by linarith [(jk.1.cast_nonneg : (0 : ℝ) ≤ jk.1)]))
      (by positivity)
  -- Baire category
  set W : ℕ ⊕ (ℕ × ℕ) → Set (EquivNorm 𝕜 X) := Sum.elim U V with hW
  have hWo : ∀ i, IsOpen (W i) := fun i => by
    cases i with
    | inl n => exact hUo n
    | inr jk => exact hVo jk
  have hWd : ∀ i, Dense (W i) := fun i => by
    cases i with
    | inl n => exact hUd n
    | inr jk => exact hVd jk
  obtain ⟨N, hN𝒰, hNW⟩ := (dense_iInter_of_isOpen hWo hWd).inter_open_nonempty (localBall 𝕜 X)
    Metric.isOpen_ball ⟨_, Metric.mem_ball_self (Real.log_pos one_lt_two)⟩
  rw [Set.mem_iInter] at hNW
  obtain ⟨-, hN2, -⟩ := hU N fun n => hNW (Sum.inl n)
  have hnotbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / ((j : ℝ) + 11)) (1 / ((k : ℝ) + 1)) := by
    intro j k
    rcases hNW (Sum.inr (j, k)) with h | h
    · exact interior_subset h
    · exact absurd (subset_closure hN𝒰) h
  -- the renormed space
  refine ⟨N.Space, inferInstance, inferInstance, N.equiv, fun T => ?_⟩
  obtain ⟨x, hx, hTx⟩ :=
    EquivNorm.isAttaining_of_forall_not_isBad hinf hX hT hz hJc hJi N hN2 hnotbad (N.conj.symm T)
  refine ⟨N.equiv x, by rw [EquivNorm.norm_equiv, hx], ?_⟩
  have h : T (N.equiv x) = N.equiv (N.conj.symm T x) := by
    rw [EquivNorm.conj_symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [h, EquivNorm.norm_equiv, hTx, EquivNorm.opNorm_conj_symm]

end NormAttainment
