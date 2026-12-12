module

public import NormAttainment.Defs

/-!
# Renorming so that every operator attains its norm (Section 3 of the draft)

Let `X` be a separable, infinite-dimensional, reflexive Banach space on which every operator is a
scalar plus a compact operator, with a tensor `z` as in `HasScalarTrace`, such that `X` and `X*`
admit equivalent uniformly Kadec–Klee norms (for weak, respectively weak-star, convergence of
sequences). Then some equivalent norm on `X` makes every bounded operator attain its norm.

The draft proves that a residual set of equivalent norms has this property (Theorem 3.1); one
such norm suffices here. The renormed space is returned as a type `Y` with a linear
homeomorphism `X ≃L[𝕜] Y`. See `PLAN.md` for the decomposition of the proof.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

universe u

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Theorem 3.1 of the draft (one norm).** -/
theorem exists_renorming_attaining {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : X ≃L[𝕜] Y),
      ∀ T : Y →L[𝕜] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖ := by
  sorry

end NormAttainment
