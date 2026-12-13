module

public import NormAttainment.Nuclear.Sim.Moments
public import NormAttainment.Nuclear.Sim.Split

/-!
# The data of Proposition `sim` (blueprint §4.5, first paragraph)

`exists_simData` (leaf): the probabilistic part of the proof of Proposition `sim`, producing
`SimData` with distortion `Cd G²` and a bound `La` depending only on `G`, assembled from
`exists_moments` (`Sim/Moments.lean`) and `exists_split` (`Sim/Split.lean`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **The data of Proposition `sim`** (blueprint §4.5, first paragraph; draft, proof of
Proposition `sim`). There are `Cd ≥ 1` and, for each `G ≥ 1`, a bound `La` such that every input
of `SimProperty` admits `SimData` with distortion `Cd G²` and bound `La`.

*Proof* (from `exists_moments` and `exists_split`; `Cd = C₂ Cm`, `La` from `exists_moments`).
Take `aF, dE` on `{±1}ⁿ × Ω₀` from `exists_moments`. With `H = signSpan n Ω₀` (orthonormal
basis `ξᵢ` for the averaged inner product, `sum_rad_mul_rad`) and `P_H f = ∑ᵢ 𝔼[ξᵢ f] ξᵢ`, let
`P₀ = range (I - P_H) ∘ aF` and `Q₀ = range (I - P_H) ∘ dE`. Then `H ⊥ P₀`, `H ⊥ Q₀`, and
`P₀ ⊥ Q₀` because the tensor identity says
`𝔼 dE(x) aF(y) = ∑ᵢ 𝔼[ξᵢ dE(x)] 𝔼[ξᵢ aF(y)] = 𝔼 P_H dE(x) · P_H aF(y)`; moreover
`H ⊔ P₀ = H ⊔ range aF` and `H ⊔ Q₀ = H ⊔ range dE`, so the distortion bounds carry over, and
`dim (H ⊔ P₀ ⊔ Q₀) ≤ n + dim F + dim E`. Replicate: `Ω₁ = Ω₀ × Fin R` with `R` so large that
`|{±1}ⁿ × Ω₁| ≥ N₀` of `exists_split`, pulling every function back along
`(ε, (ω, r)) ↦ (ε, ω)` (averages, `l1Norm`, `l2Norm`, `Orth` and `signSpan` are compatible with
this). `exists_split` gives `P₁ ⊇ P₀`, `Q₁ ⊇ Q₀` with distortion `C₂ Cm G²`. Finally
`aF y ∈ H ⊔ P₀ ⊆ H ⊔ P₁` is orthogonal to `Q₁` (`H ⊥ Q₁`, `P₁ ⊥ Q₁`), and likewise
`dE x ⊥ P₁`; the remaining fields of `SimData` are those of `exists_moments`. -/
theorem exists_simData : ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ G : ℝ, 1 ≤ G → ∃ La : ℝ, 0 < La ∧
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (b : E →L[ℝ] F →L[ℝ] ℝ), ‖b‖ ≤ 1 → HasG E G → HasG F G →
      ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F),
        ‖U‖ ≤ 1 → ‖V‖ ≤ 1 → (∀ h, ‖h‖ / 4 ≤ ‖U h‖) → (∀ h, ‖h‖ / 4 ≤ ‖V h‖) →
        (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
        ∃ (Ω₁ : Type) (_ : Fintype Ω₁) (_ : Nonempty Ω₁)
          (aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) (dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ))
          (P₁ Q₁ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ)),
          SimData b U V aF dE P₁ Q₁ (Cd * G ^ 2) La := by
  sorry

end NormAttainment.Nuclear.Sim
