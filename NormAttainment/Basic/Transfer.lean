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
  intro Φ
  -- precomposition with `e⁻¹`, from `E*` to `F*`
  let pre : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F :=
    (ContinuousLinearMap.compL 𝕜 F E 𝕜).flip (e.symm : F →L[𝕜] E)
  obtain ⟨x, hx⟩ := h (Φ.comp pre)
  refine ⟨e x, ?_⟩
  ext g
  have hg : pre (g.comp (e : E →L[𝕜] F)) = g := by
    ext y
    simp [pre]
  calc NormedSpace.inclusionInDoubleDual 𝕜 F (e x) g
      = NormedSpace.inclusionInDoubleDual 𝕜 E x (g.comp (e : E →L[𝕜] F)) := rfl
    _ = Φ g := by rw [hx, ContinuousLinearMap.comp_apply, hg]

/-- The scalar-plus-compact property is invariant under linear homeomorphisms. -/
theorem IsScalarPlusCompact.of_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (h : IsScalarPlusCompact 𝕜 E) :
    IsScalarPlusCompact 𝕜 F := by
  intro T
  obtain ⟨c, K, hK, hT⟩ := h ((e.symm : F →L[𝕜] E).comp (T.comp (e : E →L[𝕜] F)))
  refine ⟨c, (e : E →L[𝕜] F).comp (K.comp (e.symm : F →L[𝕜] E)),
    (hK.comp_clm (e.symm : F →L[𝕜] E)).clm_comp (e : E →L[𝕜] F), ?_⟩
  ext y
  have hy := congr($hT (e.symm y))
  simp at hy ⊢
  rw [← e.apply_symm_apply (T y), hy, map_add, map_smul, e.apply_symm_apply]

/-- On an infinite-dimensional normed space a scalar multiple of the identity is compact only
for the scalar `0`; hence the decomposition `T = c I + K` is unique. -/
theorem scalarPlusCompact_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {c c' : 𝕜} {K K' : E →L[𝕜] E}
    (hK : IsCompactOperator K) (hK' : IsCompactOperator K')
    (h : c • ContinuousLinearMap.id 𝕜 E + K = c' • ContinuousLinearMap.id 𝕜 E + K') :
    c = c' ∧ K = K' := by
  have hcc : c = c' := by
    by_contra hne
    have hsub : (c - c') • ContinuousLinearMap.id 𝕜 E = K' - K := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
    -- the identity would be compact
    have hid : IsCompactOperator (id : E → E) := by
      have h1 := (hK'.sub hK).smul (c - c')⁻¹
      convert h1 using 1
      ext x
      have := congr($hsub x)
      simp at this
      simp [← this, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne)]
    have := LocallyCompactSpace.of_isCompactOperator_id hid
    exact hinf (FiniteDimensional.of_locallyCompactSpace 𝕜)
  subst hcc
  exact ⟨rfl, add_left_cancel h⟩

end NormAttainment
