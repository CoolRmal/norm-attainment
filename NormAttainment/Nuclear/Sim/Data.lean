module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# The data of Proposition `sim` (blueprint §4.5, first paragraph)

`exists_simData` (leaf): the probabilistic part of the proof of Proposition `sim`, producing
`SimData` with distortion `Cd G²` and a bound `La` depending only on `G`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **The data of Proposition `sim`** (blueprint §4.5, first paragraph; draft, proof of
Proposition `sim`). There are `Cd ≥ 1` and, for each `G ≥ 1`, a bound `La` such that every input
of `SimProperty` admits `SimData` with distortion `Cd G²` and bound `La`.

*Proof.* Let `P = F / V ℓ₂ⁿ` and `Q = E / U ℓ₂ⁿ` (closed, finite-dimensional ranges). The
lower bound `1/4` makes `V⁻¹ : V ℓ₂ⁿ → ℓ₂ⁿ` a Euclidean norm with distortion `4`, so
`LiftProperty (range V) (Cl √2)` (`exists_isLiftConst`) and `LiftProperty.hasG_quotient` give
`g(P), g(Q) ≤ G₀ = Cl √2 G`. Let `A : ℓ₂ⁿ → P*`, `eᵢ ↦ b(Ueᵢ, ·)` and `B : ℓ₂ⁿ → Q*`,
`eᵢ ↦ b(·, Veᵢ)` (well defined by annihilation, `‖A‖, ‖B‖ ≤ 1`).
1. `hasRep_dual` gives `a_*, d_*` on the cube with `‖a_*‖, ‖d_*‖ ≤ G₀`, `𝔼 εᵢ a_* = Aeᵢ` and
   `𝔼 εᵢ d_* = Beᵢ`.
2. `exists_mixed` (with `L₁ = L₂ = G₀`) represents `∑ Aeᵢ ⊗ Beᵢ` weakly by a series of cost
   `≤ 4 G₀³`; with `-𝔼 a_* ⊗ d_*` (cost `≤ G₀²`) the tensor `R = ∑ Aeᵢ ⊗ Beᵢ - 𝔼 a_* ⊗ d_*`
   is realized as `𝔼 m ⊗ l` on a finite uniform space (`exists_represent`) with
   `‖m‖, ‖l‖ ≤ (2(4G₀³ + G₀² + 1))^{1/2}`; evaluations at `z ∈ P`, `z' ∈ Q` suffice since `P`,
   `Q` are finite-dimensional.
3. With a fresh sign `σ`: `a₀ = a_* + σ m`, `d₀ = d_* + σ l`, so `𝔼 εᵢ a₀ = Aeᵢ`,
   `𝔼 εᵢ d₀ = Beᵢ`, `𝔼 a₀ ⊗ d₀ = ∑ Aeᵢ ⊗ Beᵢ`.
4. `exists_reg` on both sides (fresh independent factors, mean zero) gives `a = a₀ + w`,
   `d = d₀ + w'` with the same three identities and distortion `≤ C₁ G₀²` on
   `{ξ·v + a(z)}` and on `{ξ·v + d(z')}`.
5. `H = signSpan`, `P₀ = (I - P_H) a(P)`, `Q₀ = (I - P_H) d(Q)` are mutually orthogonal (the
   tensor identity says `⟨a(z), d(z')⟩ = ⟨P_H a(z), P_H d(z')⟩`), `H + P₀ = {ξ·v + a(z)}` and
   `H + Q₀ = {ξ·v + d(z')}`. After replication (`Ω₁ ↦ Ω₁ × Fin R`, which changes no norm,
   moment or inner product) `exists_split` gives `P₁ ⊇ P₀`, `Q₁ ⊇ Q₀` with distortion
   `C₂ C₁ G₀²`.
Set `aF y = a([y])`, `dE x = d([x])`, `Cd = 2 C₂ C₁ Cl²` and `La = 2(G₀ + (2(4G₀³+G₀²+1))^{1/2})`.
Then `a([y]) ∈ H + P₀ ⊥ Q₁` and `d([x]) ∈ H + Q₀ ⊥ P₁`. -/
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
