module

public import NormAttainment.Defs

/-!
# Transfer along linear homeomorphisms

Reflexivity, the scalar-plus-compact property and its uniqueness clause pass along a linear
homeomorphism `X ≃L[𝕜] Y` (an equivalent renorming), and the identity of an
infinite-dimensional normed space is not compact.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Reflexivity is invariant under linear homeomorphisms. -/
theorem IsReflexive.of_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (h : IsReflexive 𝕜 E) :
    IsReflexive 𝕜 F := by
  sorry

/-- The scalar-plus-compact property is invariant under linear homeomorphisms. -/
theorem IsScalarPlusCompact.of_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (h : IsScalarPlusCompact 𝕜 E) :
    IsScalarPlusCompact 𝕜 F := by
  sorry

/-- On an infinite-dimensional normed space a scalar multiple of the identity is compact only
for the scalar `0`; hence the decomposition `T = c I + K` is unique. -/
theorem scalarPlusCompact_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {c c' : 𝕜} {K K' : E →L[𝕜] E}
    (hK : IsCompactOperator K) (hK' : IsCompactOperator K')
    (h : c • ContinuousLinearMap.id 𝕜 E + K = c' • ContinuousLinearMap.id 𝕜 E + K') :
    c = c' ∧ K = K' := by
  sorry

end NormAttainment
