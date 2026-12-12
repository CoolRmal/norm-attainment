module

public import NormAttainment.Defs

/-!
# Reflexivity of the operator space

If `X` is separable and reflexive, every operator on `X` is a scalar plus a compact operator,
and some `z` in the closed span of the elementary tensors has `z I = 1` and vanishes on the
compact operators, then `𝓛(X)` is reflexive (draft, end of Section 2, "The operators and the
tensor").

The draft argues through the projective tensor product, Eberlein–Šmulian and Krein's theorem.
The planned proof instead shows that every functional on `𝓛(X)` lies in `projTensor 𝕜 X`:
write `φ = φ(I) z + χ` with `χ T = φ (T - z(T) I)`; represent `φ` on the compact operators by
a finite measure on `B_X × B_{X*} × {±1}` (weak and weak-star topologies, Riesz–Markov–Kakutani)
and approximate the resulting integral of elementary tensors in norm using Borel partitions of
the two balls into sets of small norm diameter. See `PLAN.md`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The operator space is reflexive.** -/
theorem isReflexive_opSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) :
    IsReflexive 𝕜 (X →L[𝕜] X) := by
  sorry

end NormAttainment
