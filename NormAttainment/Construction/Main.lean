module

public import NormAttainment.Defs
public import NormAttainment.Construction.Walsh

/-!
# The space of Section 2 of the draft

Over `ℝ` and `ℂ` there is a separable infinite-dimensional reflexive Banach space `X` such that
every operator is a scalar plus a compact operator, some `z` in the closed span of the elementary
tensors has `z I = 1` and vanishes on compact operators, and both `X` and `X*` admit equivalent
uniformly Kadec–Klee norms (Theorem 2.1 of the draft together with Section 2.8, "Two uniformly
Kadec–Klee norms"). The Szlenk index statements of Theorem 2.1 are not needed.
See `PLAN.md` for the decomposition of the construction.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

universe u

/-- **Theorem 2.1 of the draft and the two uniformly Kadec–Klee norms of Section 2.8.** -/
theorem exists_concrete_space (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional 𝕜 X ∧
      IsReflexive 𝕜 X ∧ IsScalarPlusCompact 𝕜 X ∧ HasScalarTrace 𝕜 X ∧
      HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜) ∧
      HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto := by
  sorry

end NormAttainment
