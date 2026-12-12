module

public import NormAttainment.Nuclear.Defs

/-!
# Lemma `mixed` and Lemma `repdual`

Blueprint `blueprint/Nuclear.md`, §2.2 and §3.3.

* `hasRep_dual`: `g(X) ≤ G` gives (rep) for `X*` with constant `G` (Hahn–Banach on the first
  Walsh chaos of `L₁({±1}ⁿ; X)`, whose dual is `L∞({±1}ⁿ; X*)`).
* `exists_mixed`: if `Z, W` satisfy (rep) with constants `L₁, L₂ ≥ 1` and `K = L₁ L₂`, then
  `∑ᵢ Ueᵢ ⊗ Veᵢ` is represented by a series `∑ⱼ zⱼ ⊗ wⱼ` of cost `≤ 4 K^{3/2} ‖U‖ ‖V‖` (coupled
  cubes with correlation `t = 1/(2√K)`, iteration on the higher odd Walsh levels). The iteration
  need not terminate and the residuals only tend to zero against products `f ⊗ h`
  (Cauchy–Schwarz), so the identity is stated for `f ∈ Z*`, `h ∈ W*` only, exactly as in the
  draft's (weakidentity); this is all that the nuclearity argument uses.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-- **Lemma `repdual`.** -/
theorem hasRep_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : ℝ}
    (hG : HasG X G) : HasRep (StrongDual ℝ X) G := by
  sorry

/-- **Lemma `mixed`.** -/
theorem exists_mixed {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {L₁ L₂ : ℝ} (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂)
    (hZ : HasRep Z L₁) (hW : HasRep W L₂) {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] Z)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] W) :
    ∃ (z : ℕ → Z) (w : ℕ → W), Summable (fun j => ‖z j‖ * ‖w j‖) ∧
      ∑' j, ‖z j‖ * ‖w j‖ ≤ 4 * (L₁ * L₂) * Real.sqrt (L₁ * L₂) * ‖U‖ * ‖V‖ ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        HasSum (fun j => f (z j) * h (w j)) (∑ i, f (U (uvec i)) * h (V (uvec i))) := by
  sorry

end NormAttainment.Nuclear
