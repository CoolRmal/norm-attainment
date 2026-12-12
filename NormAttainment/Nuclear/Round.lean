module

public import NormAttainment.Nuclear.Defs

/-!
# One round of the iteration

Blueprint `blueprint/Nuclear.md`, §5.2. In round `m`: add the free summand `L₁({±1}ᵐ)` on each
side (maps `J, K` to the coordinate signs) and finite `ℓ₁` summands pairing with a
`(1 - 2⁻ᵐ)`-norming set of the other side (other new pairings zero; `g` of an `ℓ₁` sum is the
maximum, `g(L₁) ≤ √3 ≤ G`); take a finite `2⁻ᵐ`-net of the compact set of annihilating pairs of
contractions into the old stages; for each centre apply Proposition `sim` to the four pairs
`U_± = (U ± J)/2`, `V_± = (V ± K)/2` in succession. Then `∑ Ueᵢ ⊗ Veᵢ = ∑_{±,±} ∑ U_±eᵢ ⊗ V_±eᵢ`
gives the certificate with `M = 4 α⁻²`, and `p = (p₊ + p₋)/α` the coefficient function with
`L = 2/α`. All extensions are `η`-extensions, and these compose.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-- **One round** from Proposition `sim`. -/
theorem roundProperty_of_simProperty {G α η : ℝ} (hG : Real.sqrt 3 ≤ G) (hα : 0 < α)
    (hα1 : α ≤ 1) (hη : 0 ≤ η) (hη1 : η < 1) (h : SimProperty G α η) :
    RoundProperty G (4 * α⁻¹ ^ 2) (2 * α⁻¹) η := by
  sorry

end NormAttainment.Nuclear
