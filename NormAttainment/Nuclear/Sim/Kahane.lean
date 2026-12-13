module

public import NormAttainment.Nuclear.Sim.Noise

/-!
# Kahane's inequality with constant `3` (blueprint §3.1)

* `avg_noise_pow_four_le` (leaf): Bonami's `(2,4)` hypercontractivity,
  `𝔼 (T_{1/√3} f)⁴ ≤ (𝔼 f²)²` for scalar `f`.
* `sqrt_avg_norm_sq_le` (leaf): `‖∑ εᵢ xᵢ‖_{L₂} ≤ 3 ‖∑ εᵢ xᵢ‖_{L₁}` in any normed space.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Bonami's inequality** `‖T_{1/√3} f‖₄ ≤ ‖f‖₂` for scalar functions on the cube.

*Proof.* Induction on `n`. Write `f = g + εₙ h` with `g, h` independent of `εₙ`; then
`T_ρ f = T_ρ g + ρ εₙ T_ρ h` (`ρ = 1/√3`) and, with `a = T_ρ g`, `b = T_ρ h`,
`𝔼(a + ρ εₙ b)⁴ = 𝔼 a⁴ + 6ρ² 𝔼 a²b² + ρ⁴ 𝔼 b⁴ ≤ (𝔼g²)² + 2 𝔼g² 𝔼h² + (𝔼h²)² = (𝔼 f²)²`
by Cauchy–Schwarz, the induction hypothesis, `6ρ² = 2` and `ρ⁴ ≤ 1`. -/
theorem avg_noise_pow_four_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    avg (fun ε => noise (1 / Real.sqrt 3) f ε ^ 4) ≤ (avg (fun ε => f ε ^ 2)) ^ 2 := by
  sorry

/-- **Kahane's inequality** with constant `3` (blueprint §3.1).

*Proof.* Let `r = ∑ εᵢ xᵢ`; its Walsh expansion has only first-level terms, so
`r = T_{1/√3}(√3 r)` and by positivity (`norm_noise_apply_le`)
`‖r(ε)‖ ≤ T_{1/√3}(√3 ‖r‖)(ε)`. Bonami gives `𝔼‖r‖⁴ ≤ 9 (𝔼‖r‖²)²`, and Hölder
`(𝔼‖r‖²)³ ≤ (𝔼‖r‖)² 𝔼‖r‖⁴` gives `𝔼‖r‖² ≤ 9 (𝔼‖r‖)²`. -/
theorem sqrt_avg_norm_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (x : Fin n → X) :
    Real.sqrt (avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2)) ≤ 3 * radNorm x := by
  sorry

end NormAttainment.Nuclear.Sim
