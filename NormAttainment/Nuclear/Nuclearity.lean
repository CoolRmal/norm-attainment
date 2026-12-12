module

public import NormAttainment.Nuclear.Defs

/-!
# Nuclear expansions on successive Hilbert blocks

Blueprint `blueprint/Nuclear.md`, §7.2. For `S = B A` through `ℓ²`: the Schur property makes
`‖B (I - Pₙ)‖ → 0`; blocks `Dⱼ` with `∑ ‖B|_{Dⱼ}‖ ≤ 2 ‖B‖`; on each block Lemma `mixed`
(`Nuclear/Mixed.lean`) for `U = B|_{Dⱼ}` and `V = A*|_{Dⱼ}` gives a finite representation of
`B P_{Dⱼ} A` (take `β(z, φ) = f(z) φ(x)`, then separate points); enumerate all terms.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Nuclearity** of operators factoring through `ℓ²` on a Schur space with (rep) for `X` and
`X*`. -/
theorem exists_nuclear_of_factor [CompleteSpace X] (hS : HasSchur ℝ X) {L₁ L₂ : ℝ}
    (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂) (hX : HasRep X L₁) (hD : HasRep (StrongDual ℝ X) L₂)
    (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X) :
    ∃ (f : ℕ → StrongDual ℝ X) (y : ℕ → X), IsNuclearRep f y (B.comp A) ∧
      ∑' j, ‖f j‖ * ‖y j‖ ≤ 8 * (L₁ * L₂) * Real.sqrt (L₁ * L₂) * ‖A‖ * ‖B‖ := by
  sorry

end NormAttainment.Nuclear
