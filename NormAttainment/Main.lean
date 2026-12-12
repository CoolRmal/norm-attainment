module

public import NormAttainment.Defs
public import NormAttainment.Basic.Transfer
public import NormAttainment.Basic.Weak
public import NormAttainment.OperatorSpace.Reflexive
public import NormAttainment.Renorming.Main
public import NormAttainment.Construction.Main
public import NormAttainment.Nuclear.Main

/-!
# The main theorem

The statement is that of `Challenge.lean`, verbatim. The space of Section 2 of the draft
(`exists_concrete_space`) is renormed by Section 3 (`exists_renorming_attaining`); reflexivity of
the operator space (`isReflexive_opSpace`) and the remaining properties pass to the renormed
space along the linear homeomorphism.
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
  obtain ⟨X, i₁, i₂, hc, hs, hinf, hX, hT, hz, h₁, h₂⟩ := exists_concrete_space 𝕜
  have hL : IsReflexive 𝕜 (X →L[𝕜] X) := isReflexive_opSpace hX hT hz
  obtain ⟨Y, j₁, j₂, e, hatt⟩ := exists_renorming_attaining hinf hX hT hz h₁ h₂
  have hcY : CompleteSpace Y :=
    (completeSpace_congr (e := e.toEquiv)
      (e.antilipschitzWith.isUniformEmbedding e.toContinuousLinearMap.lipschitzWith.uniformContinuous)).mp hc
  have hsY : TopologicalSpace.SeparableSpace Y :=
    e.surjective.denseRange.separableSpace e.continuous
  have hinfY : ¬ FiniteDimensional 𝕜 Y := fun h =>
    hinf (LinearEquiv.finiteDimensional e.symm.toLinearEquiv)
  have hTY : IsScalarPlusCompact 𝕜 Y := hT.of_equiv e
  refine ⟨Y, j₁, j₂, hcY, hsY, hinfY, hX.of_equiv e, ?_, hL.of_equiv (e.arrowCongr e), hatt⟩
  intro T
  obtain ⟨c, K, hK, rfl⟩ := hTY T
  refine ⟨(c, K), ⟨hK, rfl⟩, ?_⟩
  rintro ⟨c', K'⟩ ⟨hK', h⟩
  obtain ⟨h1, h2⟩ := scalarPlusCompact_unique hinfY hK' hK h.symm
  exact Prod.ext h1 h2

end NormAttainment
