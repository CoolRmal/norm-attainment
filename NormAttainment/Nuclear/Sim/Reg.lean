module

public import NormAttainment.Nuclear.Sim.Dom

/-!
# Lemma `reg` (blueprint §4.3, draft Lemma `reg`)

`exists_reg` (leaf): adding to `a₀` an independent, mean-zero perturbation `w` bounded by `L`
makes the subspace `{ξ · v + a(x)}` uniformly Euclidean: `‖·‖_{L₂} ≤ C₁ G² ‖·‖_{L₁}` on it
(the draft has `C₁ = 2¹⁰`). The original space is `{±1}ⁿ × Ω₀` with `ξᵢ(ε, ω) = εᵢ`; the new
one is `{±1}ⁿ × (Ω₀ × Ω₂)`, and `w` depends only on the `Ω₂` coordinate.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Lemma `reg`** (blueprint §4.3).

*Proof.* If `P = 0` take `w = 0`. Otherwise put `Z₀ = a₀/L` and choose recursively `Zⱼ`
(`j = 1, …, m`) on independent finite uniform factors by `exists_dom` applied to `Zⱼ₋₁`, the
first one mixed equally (a fair bit selects the factor) with the uniform law on a finite
`1/2`-norming set. Thus `‖Zⱼ₋₁(x)‖_{L₂} ≤ 64 G² 𝔼|Zⱼ(x)|` and `𝔼|Z₁(x)| ≥ d ‖x‖` for some
`d > 0` depending on `P`; stop at `m` with `2^{-m} ≤ d/2`, and put
`w = L ∑_{j ≤ m} 2^{-j} σⱼ Zⱼ` with fresh signs `σⱼ` (so `‖w‖ ≤ L` and `𝔼 w = 0`). For
`r = ξ·v + a(x)`, averaging over the fresh signs with the rest fixed and Khintchine give
`𝔼|r| ≥ 𝔼|w(x)| ≥ (L/√3)(∑ⱼ 4^{-j} (𝔼|Zⱼ(x)|)²)^{1/2}`; orthogonality and the domination
inequalities give `‖a(x)‖²_{L₂} = L² ∑_{j=0}^m 4^{-j} ‖Zⱼ(x)‖²_{L₂} ≤ 3 (4·64² G⁴ + 1)(𝔼|r|)²`
(for the last term use `2^{-m}‖x‖ ≤ 𝔼|Z₁(x)|/2`), and `‖ξ·v‖_{L₂} = ‖v‖₂ ≤ √3 𝔼|ξ·v|
≤ √3 (𝔼|r| + 𝔼|a(x)|)`. Altogether `‖r‖_{L₂} ≤ 2¹⁰ G² 𝔼|r|`. -/
theorem exists_reg : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (G L : ℝ), 1 ≤ G → 0 < L → HasG P G →
    ∀ (n : ℕ) (Ω₀ : Type) [Fintype Ω₀] [Nonempty Ω₀]
      (a₀ : (Fin n → Bool) × Ω₀ → StrongDual ℝ P), (∀ ω, ‖a₀ ω‖ ≤ L) →
      ∃ (Ω₂ : Type) (_ : Fintype Ω₂) (_ : Nonempty Ω₂) (w : Ω₂ → StrongDual ℝ P),
        (∀ ω₂, ‖w ω₂‖ ≤ L) ∧ avg w = 0 ∧
        ∀ (v : Fin n → ℝ) (x : P),
          l2Norm (fun ω : (Fin n → Bool) × (Ω₀ × Ω₂) =>
              ∑ i, v i * rad i ω.1 + (a₀ (ω.1, ω.2.1) + w ω.2.2) x) ≤
            C₁ * G ^ 2 * l1Norm (fun ω : (Fin n → Bool) × (Ω₀ × Ω₂) =>
              ∑ i, v i * rad i ω.1 + (a₀ (ω.1, ω.2.1) + w ω.2.2) x) := by
  sorry

end NormAttainment.Nuclear.Sim
