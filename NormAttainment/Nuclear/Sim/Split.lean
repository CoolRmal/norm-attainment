module

public import NormAttainment.Nuclear.Sim.Kashin
public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Ortho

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
  obtain ⟨c, hc, hK⟩ := exists_kashin
  have h2c : 0 ≤ 2 / c := by positivity
  refine ⟨1 + 2 / c, by linarith, fun k => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hK k
  refine ⟨N₀, fun Ω _ hN H P₀ Q₀ D hD hk hHP hHQ hPQ hdP hdQ => ?_⟩
  obtain ⟨L, L', hWL, hWL', hLL', htop, hL, hL'⟩ := hN₀ Ω hN (H ⊔ P₀ ⊔ Q₀) hk
  have hH : H ≤ H ⊔ P₀ ⊔ Q₀ := le_sup_left.trans le_sup_left
  have hP : P₀ ≤ H ⊔ P₀ ⊔ Q₀ := le_sup_right.trans le_sup_left
  have hQ : Q₀ ≤ H ⊔ P₀ ⊔ Q₀ := le_sup_right
  refine ⟨P₀ ⊔ L, Q₀ ⊔ L', le_sup_left, le_sup_left,
    KashinAux.orth_sup_right hHP (KashinAux.orth_mono_left hH hWL),
    KashinAux.orth_sup_right hHQ (KashinAux.orth_mono_left hH hWL'),
    KashinAux.orth_sup_left
      (KashinAux.orth_sup_right hPQ (KashinAux.orth_mono_left hP hWL'))
      (KashinAux.orth_sup_right (KashinAux.orth_symm (KashinAux.orth_mono_left hQ hWL)) hLL'),
    ?_, ?_, ?_⟩
  · rw [eq_top_iff, ← htop]
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
    · exact le_sup_left.trans le_sup_left
    · exact (le_sup_left.trans le_sup_right).trans le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact (le_sup_right.trans le_sup_right).trans le_sup_left
    · exact le_sup_right.trans le_sup_right
  · rw [← sup_assoc]
    exact KashinAux.hasDistortion_sup hc hD (sup_le hH hP) hdP hL
  · rw [← sup_assoc]
    exact KashinAux.hasDistortion_sup hc hD (sup_le hH hQ) hdQ hL'

end NormAttainment.Nuclear.Sim
