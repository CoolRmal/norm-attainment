module

public import Mathlib

/-!
# A Banach space on which every operator attains its norm: the statement

This file imports only Mathlib. It states Theorem 1 of the research draft
*An infinite-dimensional Banach space on which every bounded operator attains its norm*
(unpublished, 12 December 2026). The theorem has a deliberate proof hole; the proof is in
`Solution`, which does not import this file. (The second statement of the repository, on the
scalar-plus-nuclear property, is in `ChallengeNuclear.lean`, with its own Comparator
configuration; it is not part of this file.)

The draft proposes an affirmative answer to Problem 12.1 of M. I. Ostrovskii in
*Some open problems on functional analysis and function theory* (Extracta Math. 20 (2005)),
which asks whether some infinite-dimensional Banach space has the property that every bounded
linear operator on it attains its norm.

Theorem 1 asserts that, over `ℝ` and over `ℂ`, there is a separable infinite-dimensional
reflexive Banach space `X` such that

* `𝓛(X) = 𝕜 I ⊕ 𝓚(X)`: every bounded operator `T` on `X` is, in exactly one way, a scalar
  multiple of the identity plus a compact operator;
* the Banach space `𝓛(X)` of all bounded operators on `X`, with the operator norm, is reflexive;
* every bounded operator `T` on `X` attains its norm: `‖T x‖ = ‖T‖` for some unit vector `x`.

Reflexivity of a normed space `E` is the surjectivity of the canonical isometric embedding
`NormedSpace.inclusionInDoubleDual 𝕜 E : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` of `E` into
its double dual (Mathlib's `StrongDual 𝕜 E` is the space of continuous linear functionals on
`E` with the dual norm).
-/

@[expose] public section

noncomputable section

namespace NormAttainment

universe u

/-- **Theorem 1.** Over `𝕜 = ℝ` or `𝕜 = ℂ` there is a separable, infinite-dimensional, reflexive
Banach space `X` on which every bounded operator is, in exactly one way, a scalar multiple of the
identity plus a compact operator (`𝓛(X) = 𝕜 I ⊕ 𝓚(X)`), whose operator space `𝓛(X)` is reflexive,
and on which every bounded operator attains its norm. -/
theorem exists_reflexive_space_every_operator_attains_norm (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧
      ¬ FiniteDimensional 𝕜 X ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
      (∀ T : X →L[𝕜] X, ∃! p : 𝕜 × (X →L[𝕜] X),
        IsCompactOperator p.2 ∧ T = p.1 • ContinuousLinearMap.id 𝕜 X + p.2) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (X →L[𝕜] X)) ∧
      ∀ T : X →L[𝕜] X, ∃ x : X, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  sorry

end NormAttainment
