module

public import NormAttainment.Nuclear.Sim.Kashin

/-!
# Lemma `split` (blueprint §4.4, draft Lemma `split`)

`exists_split` (leaf): completing `H ⊕ P₀ ⊕ Q₀` to an orthogonal decomposition
`ℝ^Ω = H ⊕ P₁ ⊕ Q₁` with `P₁ ⊇ P₀`, `Q₁ ⊇ Q₀` and distortion `≤ C₂ D` on `H + P₁` and `H + Q₁`,
once `|Ω|` is large compared with `dim (H + P₀ + Q₀)` (the draft's replication is done by the
caller). The probabilistic part is `exists_kashin` (`Sim/Kashin.lean`, where the choice of a
Gaussian matrix instead of Haar measure on `O(N)` is explained); this step is deterministic.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Lemma `split`** (blueprint §4.4), with `C₂ = 1 + 2/c` for the constant `c` of
`exists_kashin` (the draft has `c = 2⁻¹⁷`, `C₂ = 2¹⁹`).

*Proof.* Apply `exists_kashin` to `W = H + P₀ + Q₀` and put `P₁ = P₀ + L`, `Q₁ = Q₀ + L'`; the
orthogonality relations and `H + P₁ + Q₁ = W + L + L' = ⊤` are immediate. For `v = x + u` with
`x ∈ H + P₀ ⊆ W` and `u ∈ L`: `‖u‖_{L₂} ≤ c⁻¹ ‖u + x‖_{L₁} = c⁻¹ ‖v‖_{L₁}` (take `w = -x`), and
`‖x‖_{L₂} ≤ D ‖x‖_{L₁} ≤ D (‖v‖_{L₁} + ‖u‖_{L₂})`; hence
`‖v‖_{L₂} ≤ (D (1 + 1/c) + 1/c) ‖v‖_{L₁} ≤ (1 + 2/c) D ‖v‖_{L₁}`. The case of `H + Q₁` is the
same with `L'`. -/
theorem exists_split : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ k : ℕ, ∃ N₀ : ℕ, ∀ (Ω : Type) [Fintype Ω],
    N₀ ≤ Fintype.card Ω → ∀ (H P₀ Q₀ : Submodule ℝ (Ω → ℝ)) (D : ℝ), 1 ≤ D →
      Module.finrank ℝ ↥(H ⊔ P₀ ⊔ Q₀) ≤ k → Orth H P₀ → Orth H Q₀ → Orth P₀ Q₀ →
      HasDistortion (H ⊔ P₀) D → HasDistortion (H ⊔ Q₀) D →
      ∃ P₁ Q₁ : Submodule ℝ (Ω → ℝ), P₀ ≤ P₁ ∧ Q₀ ≤ Q₁ ∧ Orth H P₁ ∧ Orth H Q₁ ∧
        Orth P₁ Q₁ ∧ H ⊔ P₁ ⊔ Q₁ = ⊤ ∧ HasDistortion (H ⊔ P₁) (C₂ * D) ∧
        HasDistortion (H ⊔ Q₁) (C₂ * D) := by
  sorry

end NormAttainment.Nuclear.Sim
