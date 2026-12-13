module

public import NormAttainment.Nuclear.Sim.Lift
public import NormAttainment.Nuclear.Sim.Reg
public import NormAttainment.Nuclear.Sim.Represent

/-!
# The regularized moment functions (blueprint §4.5, first paragraph up to Lemma `split`)

`exists_moments` (leaf): functions `aF y = a([y])` and `dE x = d([x])` on `{±1}ⁿ × Ω₀` with the
right first moments, the tensor identity `𝔼 d([x]) a([y]) = ∑ᵢ b(x, Veᵢ) b(Ueᵢ, y)`, and
distortion `≤ Cm G²` on `H + a(P)` and on `H + d(Q)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **The moment functions** (blueprint §4.5, steps 1–4 of the proof of `exists_simData`).

*Proof.* `P = F / V ℓ₂ⁿ`, `Q = E / U ℓ₂ⁿ` (ranges are closed: finite-dimensional). The lower
bound `1/4` gives `LiftProperty (range V) (Cl √2)` by `exists_isLiftConst` (Euclidean norm
`|V h| = ‖h‖`, distortion `4`), so `g(P), g(Q) ≤ G₀ = Cl √2 G` by
`LiftProperty.hasG_quotient`. Let `A : ℓ₂ⁿ → P*`, `eᵢ ↦ b(Ueᵢ, ·)` and `B : ℓ₂ⁿ → Q*`,
`eᵢ ↦ b(·, Veᵢ)` (`‖A‖, ‖B‖ ≤ 1`).
1. `hasRep_dual`: `a_*`, `d_*` on the cube, bounded by `G₀`, with `𝔼 εᵢ a_* = Aeᵢ`,
   `𝔼 εᵢ d_* = Beᵢ`.
2. `exists_mixed` (`L₁ = L₂ = G₀`) and `exists_represent` with the finite family
   `-2⁻ⁿ a_*(ε) ⊗ d_*(ε)`: `m, l` on a finite uniform `Ω_m`, bounded by
   `(2(4G₀³ + G₀² + 1))^{1/2}`, with `𝔼 m ⊗ l = ∑ Aeᵢ ⊗ Beᵢ - 𝔼 a_* ⊗ d_*` against
   evaluations at points of `P`, `Q` (elements of `P**`, `Q**`).
3. On `{±1}ⁿ × (Ω_m × Bool)`: `a₀ = a_* + σ m`, `d₀ = d_* + σ l` (`σ` the sign of the bit).
4. `exists_reg` for `a₀` (in `P*`) and for `d₀` (in `Q*`), with independent factors `Ω₂`,
   `Ω₂'`; on `Ω₀ = Ω_m × Bool × Ω₂ × Ω₂'` put `a = a₀ + w`, `d = d₀ + w'`. The means of `w, w'`
   vanish, so the first moments and `𝔼 a ⊗ d = ∑ Aeᵢ ⊗ Beᵢ` survive, and the distortion bounds
   pull back along the projections (`l1Norm`, `l2Norm` are unchanged by a factor on which the
   function does not depend).
Then `aF y ω = a(ω)([y])`, `dE x ω = d(ω)([x])`, `Cm = 2 C₁ Cl²` and
`La = 2 (G₀ + (2(4G₀³ + G₀² + 1))^{1/2})`; `aF (V h) = 0` since `[V h] = 0`. -/
theorem exists_moments : ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ G : ℝ, 1 ≤ G → ∃ La : ℝ, 0 < La ∧
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (b : E →L[ℝ] F →L[ℝ] ℝ), ‖b‖ ≤ 1 → HasG E G → HasG F G →
      ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F),
        ‖U‖ ≤ 1 → ‖V‖ ≤ 1 → (∀ h, ‖h‖ / 4 ≤ ‖U h‖) → (∀ h, ‖h‖ / 4 ≤ ‖V h‖) →
        (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
        ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : Nonempty Ω₀)
          (aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)) (dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)),
          (∀ y ω, |aF y ω| ≤ La * ‖y‖) ∧ (∀ x ω, |dE x ω| ≤ La * ‖x‖) ∧
          (∀ h, aF (V h) = 0) ∧ (∀ h, dE (U h) = 0) ∧
          (∀ i y, avg (fun ω => rad i ω.1 * aF y ω) = b (U (uvec i)) y) ∧
          (∀ i x, avg (fun ω => rad i ω.1 * dE x ω) = b x (V (uvec i))) ∧
          (∀ x y, avg (fun ω => dE x ω * aF y ω) =
            ∑ i, b x (V (uvec i)) * b (U (uvec i)) y) ∧
          HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range aF) (Cm * G ^ 2) ∧
          HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range dE) (Cm * G ^ 2) := by
  sorry

end NormAttainment.Nuclear.Sim
