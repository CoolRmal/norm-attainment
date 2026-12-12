module

public import NormAttainment.Nuclear.Defs

/-!
# Renorming to make a copy of `ℓ₁` isometric, and transfer along isomorphisms

Blueprint `blueprint/Nuclear.md`, §9. If `J : ℓ₁(𝕜) → Z` satisfies `c ‖a‖ ≤ ‖J a‖` then
`|z| = inf_a (‖a‖₁ + c⁻¹ ‖z - J a‖)` is an equivalent norm with `|J a| = ‖a‖₁`. Concretely
`(Z, |·|)` is the quotient of `ℓ₁(𝕜) ⊕₁ Z` by the closed graph `{(a, -c⁻¹ J a)}` (rescaled), and
`a ↦ [(a, 0)]` is the isometry. The properties in `IsGood` are invariant under isomorphism.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

universe u

/-- **Renorming.** An isomorphic copy of `ℓ₁(𝕜)` becomes isometric in an isomorphic space of the
same universe. -/
theorem exists_renorm_l1 {𝕜 : Type u} [RCLike 𝕜] {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ a, c * ‖a‖ ≤ ‖J a‖) :
    ∃ (Z' : Type u) (_ : NormedAddCommGroup Z') (_ : NormedSpace 𝕜 Z'),
      Nonempty (Z ≃L[𝕜] Z') ∧ Nonempty (lp (fun _ : ℕ => 𝕜) 1 →ₗᵢ[𝕜] Z') := by
  sorry

/-- **Transfer along an isomorphism** (constants of `UniformSPN` and `HasBadProjections`
multiplied by `‖e‖ ‖e⁻¹‖`). -/
theorem IsGood.of_equiv {𝕜 : Type*} [RCLike 𝕜] {Z Z' : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z'] (h : IsGood 𝕜 Z)
    (e : Z ≃L[𝕜] Z') : IsGood 𝕜 Z' := by
  sorry

end NormAttainment.Nuclear
