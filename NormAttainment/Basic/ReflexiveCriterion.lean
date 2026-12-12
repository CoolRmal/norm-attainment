module

public import NormAttainment.Defs

/-!
# A reflexivity criterion through a norming set of functionals

`isReflexive_of_norming_of_weakSeqCompact`: a separable Banach space `X` is reflexive as soon as
some countable set `V` of functionals of norm at most one norms `X` and every sequence in `V` has
a weakly convergent subsequence (in `X*`, i.e. tested against every element of `X**`).

This replaces the route of the draft (Lemma `low:escape` followed by the Eberlein–Šmulian and
Krein–Šmulian theorems and the bipolar theorem), none of which is in Mathlib. Proof plan:

1. Let `K` be the weak-star closure of `V` in the dual ball (compact and metrizable, `X`
   separable). Every `k ∈ K` is the weak-star limit of a sequence in `V`, hence (by the hypothesis
   and uniqueness of limits) its weak limit, so `K` lies in the norm-closed span of `V`, a
   separable subspace.
2. For `Φ ∈ X**` the function `k ↦ Φ k` is continuous on `K` for the weak-star topology: if
   `k_n → k`, choose `v_n ∈ V` weak-star close to `k_n` with `Φ v_n` close to `Φ k_n` (step 1 and
   the hypothesis give `Φ v → Φ k` along every sequence of `V` converging weak-star to `k`); then
   `v_n → k` weak-star, so `Φ v_n → Φ k`.
3. Every functional on `C(K)` is given by measures (`NormAttainment.Basic.RieszC`), and for a
   finite measure `μ` on `K` the weak-star integral `∫ k dμ` is a norm limit of finite sums
   `∑ μ(A_i) k_i` over countable Borel partitions of `K` into pieces of small norm diameter
   (step 1), so that `Φ (∫ k dμ) = ∫ Φ k dμ`.
4. If `k ↦ Φ k` were not a uniform limit on `K` of the functions `k ↦ k x`, `x ∈ X`, Hahn–Banach in
   `C(K)` would give a measure `μ` with `∫ k dμ = 0` in `X*` but `∫ Φ k dμ ≠ 0`, contradicting
   step 3. So `k x_n → Φ k` uniformly on `K` for some `x_n ∈ X`; since `V ⊆ K` norms `X`, `x_n` is
   Cauchy with a limit `x`, and `Φ = J x` on `K`, hence on its closed span, which is `X*` (by
   step 3 every functional of norm at most one is such an integral).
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
  sorry

end NormAttainment
