module

public import NormAttainment.Basic.ReflexiveCriterion.Closure
public import NormAttainment.Basic.ReflexiveCriterion.Measure

/-!
# A reflexivity criterion through a norming set of functionals

`isReflexive_of_norming_of_weakSeqCompact`: a separable Banach space `X` is reflexive as soon as
some countable set `V` of functionals of norm at most one norms `X` and every sequence in `V` has
a weakly convergent subsequence (in `X*`, i.e. tested against every element of `X**`).

This replaces the route of the draft (Lemma `low:escape` followed by the Eberlein–Šmulian and
Krein–Šmulian theorems and the bipolar theorem), none of which is in Mathlib. Proof:

0. Replace `V` by `V ∪ I • V` (`I` the imaginary unit of `𝕜`, zero for `𝕜 = ℝ`): the hypotheses
   are kept (bounded scalars have convergent subsequences), and the new set norms `X` through real
   parts, `‖x‖ ≤ 2 sup_v |Re v x|`, since `‖z‖ ≤ |Re z| + |Re (I z)|`.
1. Let `K` be the weak-star closure of `V` in the dual ball (compact and metrizable, `X`
   separable). Every `k ∈ K` is the weak-star limit of a sequence in `V`, hence (by the hypothesis
   and uniqueness of limits) its weak limit, so `K` lies in the norm-closed span of `V`, a
   separable subspace.
2. For `Φ ∈ X**` the function `k ↦ Φ k` is continuous on `K` for the weak-star topology: for
   `k₀ ∈ K` and `ε > 0`, the points `k ∈ K` with `‖Φ k - Φ k₀‖ ≥ ε` lie in the weak-star closure of
   `A = {v ∈ V | ‖Φ v - Φ k₀‖ ≥ ε / 2}` (step 1), and `k₀` does not (a sequence of `A` tending
   to `k₀` would tend to it weakly). These are `Closure.lean`.
3. For a finite measure `ν` on `K × Bool` the map `(k, s) ↦ ± k` is Bochner integrable into `X*`
   (strongly measurable since `K` is norm-separable and norm-closed balls are weak-star closed),
   and `Φ (∫ ± k dν) = ∫ ± Φ k dν`. Every functional on `X` is such an integral (positive
   extension and the Riesz–Markov–Kakutani theorem, `NormAttainment.Basic.RieszC`, applied to
   `x ↦ (k ↦ Re k x)`, an isomorphic embedding of `X` into `C(K, ℝ)`). So `Ψ ∈ X**` vanishes as
   soon as `Re Ψ = 0` on `K`.
4. The range of `x ↦ (k ↦ Re k x)` in `C(K, ℝ)` is closed. If `k ↦ Re Φ k` were not in it,
   Hahn–Banach in `C(K, ℝ)` and the Riesz representation would give `ν` with `∫ ± k dν = 0` in
   `X*` but `∫ ± Re Φ k dν ≠ 0`, contradicting step 3. So `Re Φ = Re J x` on `K` for some `x`,
   and `Φ = J x` by step 3. Steps 3 and 4 are `Measure.lean` (`isReflexive_of_isCompact`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Reflexivity criterion.** A separable Banach space is reflexive if a countable set `V` of
functionals of norm at most one norms it and every sequence in `V` has a subsequence converging
weakly in the dual. -/
theorem isReflexive_of_norming_of_weakSeqCompact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (V : Set (StrongDual 𝕜 X)) (hVc : V.Countable) (hV₁ : ∀ v ∈ V, ‖v‖ ≤ 1)
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖)
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f) :
    IsReflexive 𝕜 X := by
  -- the set `V ∪ I • V` and its weak-star closure `K`
  set V' := V ∪ ((RCLike.I : 𝕜) • ·) '' V
  have hV'₁ : ∀ v ∈ V', ‖v‖ ≤ 1 := by
    rintro _ (hv | ⟨v, hv, rfl⟩)
    · exact hV₁ _ hv
    · calc ‖(RCLike.I : 𝕜) • v‖ = ‖(RCLike.I : 𝕜)‖ * ‖v‖ := norm_smul _ _
        _ ≤ 1 * 1 := by gcongr; exacts [norm_I_le_one, hV₁ v hv]
        _ = 1 := one_mul 1
  have hV'seq := weakSeqCompact_union_smul hseq (RCLike.I : 𝕜)
  refine isReflexive_of_isCompact (K := closure (WeakDual.toStrongDual ⁻¹' V'))
    (isCompact_closure_preimage hV'₁) (fun k hk => norm_le_one_of_mem_closure hV'₁ hk)
    (isSeparable_image_closure hV'₁ hV'seq (hVc.union (hVc.image _)))
    (continuousOn_closure hV'₁ hV'seq) fun x ε hε => ?_
  obtain ⟨v, hv, hvx⟩ := exists_two_mul_abs_re_le hnorm x hε
  exact ⟨StrongDual.toWeakDual v, subset_closure hv, hvx⟩

end NormAttainment
