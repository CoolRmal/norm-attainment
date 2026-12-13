module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Scalar sign sums: orthogonality, Khintchine, `g(L₁) ≤ √3` (blueprint §2.1–§2.2)

* `sum_rad_mul_rad`, `avg_sum_mul_rad_sq` (leaves): the coordinate signs are orthonormal.
* `avg_sum_mul_rad_pow_four_le` (leaf): `𝔼(∑ rᵢ εᵢ)⁴ ≤ 3 ‖r‖₂⁴`.
* `sqrt_sum_sq_le_avg_abs` (leaf, Khintchine): `‖r‖₂ ≤ √3 𝔼|∑ rᵢ εᵢ|`.
* `hasG_piLp_one` (leaf): `g(L₁(Ω)) ≤ √3` for finite `Ω`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- Orthogonality of the coordinate signs on the cube: `∑_ε εᵢ εⱼ = 2ⁿ δᵢⱼ`.

*Proof.* For `i = j` every term is `1`. For `i ≠ j` the involution flipping the `i`-th
coordinate changes the sign of every term. -/
theorem sum_rad_mul_rad {n : ℕ} (i j : Fin n) :
    ∑ ε : Fin n → Bool, rad i ε * rad j ε = if i = j then (2 : ℝ) ^ n else 0 := by
  sorry

/-- Second moment of a scalar sign sum: `𝔼(∑ rᵢ εᵢ)² = ∑ rᵢ²` (expand and use
`sum_rad_mul_rad`). -/
theorem avg_sum_mul_rad_sq {n : ℕ} (r : Fin n → ℝ) :
    avg (fun ε : Fin n → Bool => (∑ i, r i * rad i ε) ^ 2) = ∑ i, r i ^ 2 := by
  sorry

/-- Fourth moment of a scalar sign sum: `𝔼(∑ rᵢ εᵢ)⁴ ≤ 3 (∑ rᵢ²)²`.

*Proof.* Expanding, `𝔼 εᵢεⱼεₖεₗ` is `1` when the indices pair up and `0` otherwise, so
`𝔼(∑ rᵢεᵢ)⁴ = 3(∑ rᵢ²)² - 2 ∑ rᵢ⁴`. Alternatively, by induction on `n`, writing the sum as
`X + rₙ εₙ` with `𝔼 X = 𝔼 X³ = 0`: `𝔼(X + rεₙ)⁴ = 𝔼X⁴ + 6 r² 𝔼X² + r⁴`. -/
theorem avg_sum_mul_rad_pow_four_le {n : ℕ} (r : Fin n → ℝ) :
    avg (fun ε : Fin n → Bool => (∑ i, r i * rad i ε) ^ 4) ≤ 3 * (∑ i, r i ^ 2) ^ 2 := by
  sorry

/-- **Khintchine's inequality** with the constant `√3` (blueprint §2.1):
`‖r‖₂ ≤ √3 𝔼|∑ rᵢ εᵢ|`.

*Proof.* Hölder between the moments `1, 2, 4`: `(𝔼X²)³ ≤ (𝔼|X|)² 𝔼X⁴` (Cauchy–Schwarz for
`X² = |X|^{1/2} |X|^{3/2}`), with `𝔼X² = ‖r‖²` and `𝔼X⁴ ≤ 3‖r‖⁴`. -/
theorem sqrt_sum_sq_le_avg_abs {n : ℕ} (r : Fin n → ℝ) :
    Real.sqrt (∑ i, r i ^ 2) ≤
      Real.sqrt 3 * avg (fun ε : Fin n → Bool => |∑ i, r i * rad i ε|) := by
  sorry

/-- **`g(L₁(Ω)) ≤ √3`** for a finite type `Ω` (blueprint §2.2), with `L₁(Ω) = PiLp 1`.

*Proof.* Write `xᵢ = ∑_ω xᵢ(ω) δ_ω`. Then
`|∑ᵢ ⟨A xᵢ, eᵢ⟩| = |∑_ω ∑ᵢ xᵢ(ω) (A δ_ω)ᵢ| ≤ ∑_ω ‖A δ_ω‖ ‖(xᵢ(ω))ᵢ‖₂` (Cauchy–Schwarz), and
`‖A δ_ω‖ ≤ ‖A‖`; by Khintchine at each `ω`,
`‖(xᵢ(ω))ᵢ‖₂ ≤ √3 𝔼|∑ εᵢ xᵢ(ω)|`, and summing over `ω` gives `√3 Rad(x)`. -/
theorem hasG_piLp_one (Ω : Type*) [Fintype Ω] :
    HasG (PiLp 1 (fun _ : Ω => ℝ)) (Real.sqrt 3) := by
  sorry

end NormAttainment.Nuclear.Sim
