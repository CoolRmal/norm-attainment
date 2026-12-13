module

public import NormAttainment.Nuclear.Sim.Moments
public import NormAttainment.Nuclear.Sim.Split
public import NormAttainment.Nuclear.Sim.DataAux.Basic

/-!
# The data of Proposition `sim` (blueprint §4.5, first paragraph)

`exists_simData` (leaf): the probabilistic part of the proof of Proposition `sim`, producing
`SimData` with distortion `Cd G²` and a bound `La` depending only on `G`, assembled from
`exists_moments` (`Sim/Moments.lean`) and `exists_split` (`Sim/Split.lean`). The projection
away from the sign span, the tensor identity and the replication are in
`Sim/DataAux/Basic.lean`. The formal proof replicates first (`Ω₁ = Ω₀ × Fin (N₀ + 1)`, where
`N₀` is the size required by `exists_split` for dimension `n + dim F + dim E`) and then projects
away from `H` on `{±1}ⁿ × Ω₁`, so only averages, `l1Norm`, `l2Norm` and `signSpan` have to be
transported along the replication.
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
  obtain ⟨Cm, hCm, hmom⟩ := exists_moments
  obtain ⟨C₂, hC₂, hsplit⟩ := exists_split
  refine ⟨C₂ * Cm, one_le_mul_of_one_le_of_one_le hC₂ hCm, fun G hG => ?_⟩
  obtain ⟨La, hLa, hmomG⟩ := hmom G hG
  refine ⟨La, hLa, fun E F _ _ _ _ _ _ b hb hE hF n U V hU hV hUl hVl hUV => ?_⟩
  obtain ⟨Ω₀, _, _, aF, dE, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    hmomG E F b hb hE hF n U V hU hV hUl hVl hUV
  have hm : DataAux.MomentData b U V aF dE (Cm * G ^ 2) La :=
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  -- `exists_split` for subspaces of dimension `≤ n + dim F + dim E`, on `N₀` points or more
  obtain ⟨N₀, hN₀⟩ := hsplit (n + Module.finrank ℝ F + Module.finrank ℝ E)
  have hD : 1 ≤ Cm * G ^ 2 := one_le_mul_of_one_le_of_one_le hCm (one_le_pow₀ hG)
  -- replicate: `Ω₁ = Ω₀ × Fin (N₀ + 1)` has at least `N₀` points
  have hcard : N₀ ≤ Fintype.card ((Fin n → Bool) × (Ω₀ × Fin (N₀ + 1))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc N₀ ≤ N₀ + 1 := Nat.le_succ N₀
      _ ≤ Fintype.card Ω₀ * (N₀ + 1) := Nat.le_mul_of_pos_left _ Fintype.card_pos
      _ ≤ Fintype.card (Fin n → Bool) * (Fintype.card Ω₀ * (N₀ + 1)) :=
        Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨P₁, Q₁, hd⟩ := DataAux.exists_simData_of_split (C₂ := C₂)
    (hm.replicate (Ω₂ := Fin (N₀ + 1))) fun P₀ Q₀ => hN₀ _ hcard _ P₀ Q₀ _ hD
  rw [mul_assoc C₂ Cm (G ^ 2)]
  exact ⟨Ω₀ × Fin (N₀ + 1), inferInstance, inferInstance, _, _, P₁, Q₁, hd⟩

end NormAttainment.Nuclear.Sim
