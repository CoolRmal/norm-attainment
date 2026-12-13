module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Sim.Cube.Walsh
public import NormAttainment.Nuclear.Round.Sums

/-!
# Scalar sign sums: orthogonality, Khintchine, `g(L₁) ≤ √3` (blueprint §2.1–§2.2)

* `sum_rad_mul_rad`, `avg_sum_mul_rad_sq` (leaves): the coordinate signs are orthonormal.
* `avg_sum_mul_rad_pow_four_le` (leaf): `𝔼(∑ rᵢ εᵢ)⁴ ≤ 3 ‖r‖₂⁴`.
* `sqrt_sum_sq_le_avg_abs` (leaf, Khintchine): `‖r‖₂ ≤ √3 𝔼|∑ rᵢ εᵢ|`.
* `hasG_piLp_one` (leaf): `g(L₁(Ω)) ≤ √3` for finite `Ω`.

The moment computations, Khintchine's inequality and `g(L₁(Ω)) ≤ √3` are already proved in
`Round/Khintchine.lean` and `Round/Sums.lean` (`Round.sum_cube_sq`, `Round.sum_cube_pow_four_le`,
`Round.sqrt_sum_sq_le`, `Round.hasG_piLp_one`, with `rad i ε * r i` in place of `r i * rad i ε`);
the orthogonality of the signs is the case `A = {i}`, `B = {j}` of
`Cube.sum_prod_rad_mul_prod_rad` (`Sim/Cube/Walsh.lean`).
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
  have h := Cube.sum_prod_rad_mul_prod_rad ({i} : Finset (Fin n)) {j}
  simp only [Finset.prod_singleton, Finset.singleton_inj] at h
  exact h

/-- Second moment of a scalar sign sum: `𝔼(∑ rᵢ εᵢ)² = ∑ rᵢ²` (expand and use
`sum_rad_mul_rad`). -/
theorem avg_sum_mul_rad_sq {n : ℕ} (r : Fin n → ℝ) :
    avg (fun ε : Fin n → Bool => (∑ i, r i * rad i ε) ^ 2) = ∑ i, r i ^ 2 := by
  rw [Cube.avg_cube, smul_eq_mul]
  simp_rw [mul_comm (r _) (rad _ _)]
  rw [Round.sum_cube_sq, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Fourth moment of a scalar sign sum: `𝔼(∑ rᵢ εᵢ)⁴ ≤ 3 (∑ rᵢ²)²`.

*Proof.* Expanding, `𝔼 εᵢεⱼεₖεₗ` is `1` when the indices pair up and `0` otherwise, so
`𝔼(∑ rᵢεᵢ)⁴ = 3(∑ rᵢ²)² - 2 ∑ rᵢ⁴`. Alternatively, by induction on `n`, writing the sum as
`X + rₙ εₙ` with `𝔼 X = 𝔼 X³ = 0`: `𝔼(X + rεₙ)⁴ = 𝔼X⁴ + 6 r² 𝔼X² + r⁴`. -/
theorem avg_sum_mul_rad_pow_four_le {n : ℕ} (r : Fin n → ℝ) :
    avg (fun ε : Fin n → Bool => (∑ i, r i * rad i ε) ^ 4) ≤ 3 * (∑ i, r i ^ 2) ^ 2 := by
  rw [Cube.avg_cube, smul_eq_mul]
  simp_rw [mul_comm (r _) (rad _ _)]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, (∑ i, rad i ε * r i) ^ 4
      ≤ ((2 : ℝ) ^ n)⁻¹ * (3 * 2 ^ n * (∑ i, r i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Round.sum_cube_pow_four_le r) (by positivity)
    _ = 3 * (∑ i, r i ^ 2) ^ 2 := by
        field_simp

/-- **Khintchine's inequality** with the constant `√3` (blueprint §2.1):
`‖r‖₂ ≤ √3 𝔼|∑ rᵢ εᵢ|`.

*Proof.* Hölder between the moments `1, 2, 4`: `(𝔼X²)³ ≤ (𝔼|X|)² 𝔼X⁴` (Cauchy–Schwarz for
`X² = |X|^{1/2} |X|^{3/2}`), with `𝔼X² = ‖r‖²` and `𝔼X⁴ ≤ 3‖r‖⁴`. -/
theorem sqrt_sum_sq_le_avg_abs {n : ℕ} (r : Fin n → ℝ) :
    Real.sqrt (∑ i, r i ^ 2) ≤
      Real.sqrt 3 * avg (fun ε : Fin n → Bool => |∑ i, r i * rad i ε|) := by
  simp_rw [mul_comm (r _) (rad _ _)]
  exact Round.sqrt_sum_sq_le r

/-- **`g(L₁(Ω)) ≤ √3`** for a finite type `Ω` (blueprint §2.2), with `L₁(Ω) = PiLp 1`.

*Proof.* Write `xᵢ = ∑_ω xᵢ(ω) δ_ω`. Then
`|∑ᵢ ⟨A xᵢ, eᵢ⟩| = |∑_ω ∑ᵢ xᵢ(ω) (A δ_ω)ᵢ| ≤ ∑_ω ‖A δ_ω‖ ‖(xᵢ(ω))ᵢ‖₂` (Cauchy–Schwarz), and
`‖A δ_ω‖ ≤ ‖A‖`; by Khintchine at each `ω`,
`‖(xᵢ(ω))ᵢ‖₂ ≤ √3 𝔼|∑ εᵢ xᵢ(ω)|`, and summing over `ω` gives `√3 Rad(x)`. -/
theorem hasG_piLp_one (Ω : Type*) [Fintype Ω] :
    HasG (PiLp 1 (fun _ : Ω => ℝ)) (Real.sqrt 3) :=
  Round.hasG_piLp_one Ω

end NormAttainment.Nuclear.Sim
