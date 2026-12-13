module

public import NormAttainment.Nuclear.Sim.Noise
public import NormAttainment.Nuclear.Sim.Cube.NoiseSplit

/-!
# Kahane's inequality with constant `3` (blueprint §3.1)

* `avg_noise_pow_four_le` (leaf): Bonami's `(2,4)` hypercontractivity,
  `𝔼 (T_{1/√3} f)⁴ ≤ (𝔼 f²)²` for scalar `f`.
* `sqrt_avg_norm_sq_le` (leaf): `‖∑ εᵢ xᵢ‖_{L₂} ≤ 3 ‖∑ εᵢ xᵢ‖_{L₁}` in any normed space.

The induction step of Bonami's inequality splits the cube along the first coordinate
(`Cube.avg_cube_succ`, `Cube.noise_cons` and the linearity `Cube.noise_add_smul`, in
`Sim/Cube/NoiseSplit.lean`); the parameter `ρ = 1/√3` enters only through `ρ² = 1/3`. Kahane's
inequality uses `T_t r = t r` on the first Walsh level (`Cube.noise_sum_rad`), positivity
(`norm_noise_apply_le`) and Hölder between the moments `1, 2, 4` (`Cube.avg_sq_pow_three_le`).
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
  have hρ2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  generalize 1 / Real.sqrt 3 = ρ at hρ2 ⊢
  induction n with
  | zero =>
    have hu : ∀ g : (Fin 0 → Bool) → ℝ, avg g = g (fun i => i.elim0) := by
      intro g
      calc avg g = avg (fun _ : Fin 0 → Bool => g (fun i => i.elim0)) :=
            congrArg avg (funext fun ε => congrArg g (Subsingleton.elim _ _))
        _ = g (fun i => i.elim0) := Cube.avg_const _
    have hf : ∀ ε : Fin 0 → Bool, noise ρ f ε = f ε := by
      intro ε
      rw [noise_eq_avg, hu]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      exact congrArg f (Subsingleton.elim _ _)
    simp only [hf, hu]
    exact le_of_eq (by ring)
  | succ n ih =>
    -- the half sum and half difference of the two faces `ε₀ = ±1` of `f`
    obtain ⟨g, hg⟩ : ∃ g : (Fin n → Bool) → ℝ, g = fun δ =>
        (1 / 2 : ℝ) • f (Fin.cons true δ) + (1 / 2 : ℝ) • f (Fin.cons false δ) := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : (Fin n → Bool) → ℝ, h = fun δ =>
        (1 / 2 : ℝ) • f (Fin.cons true δ) + (-1 / 2 : ℝ) • f (Fin.cons false δ) := ⟨_, rfl⟩
    have hN1 : ∀ ε, noise ρ f (Fin.cons true ε) = noise ρ g ε + ρ * noise ρ h ε := by
      intro ε
      rw [Cube.noise_cons, hg, hh, Cube.noise_add_smul, Cube.noise_add_smul]
      simp only [Bool.not_true, smul_eq_mul]
      ring
    have hN0 : ∀ ε, noise ρ f (Fin.cons false ε) = noise ρ g ε - ρ * noise ρ h ε := by
      intro ε
      rw [Cube.noise_cons, hg, hh, Cube.noise_add_smul, Cube.noise_add_smul]
      simp only [Bool.not_false, smul_eq_mul]
      ring
    -- `𝔼(a ± ρ b)⁴` averaged over the sign is `𝔼 a⁴ + 6ρ² 𝔼 a²b² + ρ⁴ 𝔼 b⁴`
    have hL : avg (fun ε => noise ρ f ε ^ 4) = avg (fun ε => noise ρ g ε ^ 4 +
        2 * (noise ρ g ε ^ 2 * noise ρ h ε ^ 2) + 1 / 9 * noise ρ h ε ^ 4) := by
      rw [Cube.avg_cube_succ, ← Round.avg_add, ← Round.avg_smul]
      refine congrArg avg (funext fun ε => ?_)
      simp only [hN1, hN0, smul_eq_mul]
      linear_combination (6 * noise ρ g ε ^ 2 * noise ρ h ε ^ 2 +
        noise ρ h ε ^ 4 * (ρ ^ 2 + 1 / 3)) * hρ2
    -- `𝔼 f² = 𝔼 g² + 𝔼 h²`
    have hR : avg (fun ε => f ε ^ 2) = avg (fun ε => g ε ^ 2) + avg (fun ε => h ε ^ 2) := by
      rw [Cube.avg_cube_succ, ← Round.avg_add, ← Round.avg_add, ← Round.avg_smul]
      refine congrArg avg (funext fun ε => ?_)
      rw [hg, hh]
      simp only [smul_eq_mul]
      ring
    rw [hL, hR, Round.avg_add, Round.avg_add, Cube.avg_mul_left, Cube.avg_mul_left]
    have hA := ih g
    have hB := ih h
    have hG : 0 ≤ avg (fun ε => g ε ^ 2) := Round.avg_nonneg fun ε => sq_nonneg _
    have hH : 0 ≤ avg (fun ε => h ε ^ 2) := Round.avg_nonneg fun ε => sq_nonneg _
    have hAB0 : 0 ≤ avg (fun ε => noise ρ g ε ^ 2 * noise ρ h ε ^ 2) :=
      Round.avg_nonneg fun ε => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hB0 : 0 ≤ avg (fun ε => noise ρ h ε ^ 4) := Round.avg_nonneg fun ε => by positivity
    -- Cauchy–Schwarz: `𝔼 a²b² ≤ (𝔼 a⁴ 𝔼 b⁴)^{1/2} ≤ 𝔼 g² 𝔼 h²`
    have hcs := Cube.avg_mul_sq_le (fun ε => noise ρ g ε ^ 2) (fun ε => noise ρ h ε ^ 2)
    have e4 : ∀ u : (Fin n → Bool) → ℝ, avg (fun ε => (u ε ^ 2) ^ 2) = avg (fun ε => u ε ^ 4) :=
      fun u => congrArg avg (funext fun ε => by ring)
    rw [e4, e4] at hcs
    have hAB : avg (fun ε => noise ρ g ε ^ 2 * noise ρ h ε ^ 2) ≤
        avg (fun ε => g ε ^ 2) * avg (fun ε => h ε ^ 2) := by
      refine (sq_le_sq₀ hAB0 (mul_nonneg hG hH)).mp (hcs.trans ?_)
      rw [mul_pow]
      exact mul_le_mul hA hB hB0 (sq_nonneg _)
    nlinarith [hA, hB, hAB, sq_nonneg (avg (fun ε => h ε ^ 2))]

/-- **Kahane's inequality** with constant `3` (blueprint §3.1).

*Proof.* Let `r = ∑ εᵢ xᵢ`; its Walsh expansion has only first-level terms, so
`r = T_{1/√3}(√3 r)` and by positivity (`norm_noise_apply_le`)
`‖r(ε)‖ ≤ T_{1/√3}(√3 ‖r‖)(ε)`. Bonami gives `𝔼‖r‖⁴ ≤ 9 (𝔼‖r‖²)²`, and Hölder
`(𝔼‖r‖²)³ ≤ (𝔼‖r‖)² 𝔼‖r‖⁴` gives `𝔼‖r‖² ≤ 9 (𝔼‖r‖)²`. -/
theorem sqrt_avg_norm_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (x : Fin n → X) :
    Real.sqrt (avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2)) ≤ 3 * radNorm x := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hs1 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hρ : |1 / Real.sqrt 3| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one hs0]
    exact hs1
  -- `r = T_{1/√3} (√3 r)` for the first-level function `r(ε) = ∑ εᵢ xᵢ`
  have hsum : ∀ ε : Fin n → Bool,
      ∑ i, rad i ε • (Real.sqrt 3 • x i) = Real.sqrt 3 • ∑ i, rad i ε • x i := by
    intro ε
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hrep : ∀ ε : Fin n → Bool, ∑ i, rad i ε • x i =
      noise (1 / Real.sqrt 3) (fun δ => ∑ i, rad i δ • (Real.sqrt 3 • x i)) ε := by
    intro ε
    rw [Cube.noise_sum_rad, hsum, smul_smul, one_div_mul_cancel hs0.ne', one_smul]
  -- positivity: `‖r(ε)‖ ≤ T_{1/√3} φ (ε)` with `φ = √3 ‖r‖`
  have hpt : ∀ ε : Fin n → Bool, ‖∑ i, rad i ε • x i‖ ≤
      noise (1 / Real.sqrt 3) (fun δ => Real.sqrt 3 * ‖∑ i, rad i δ • x i‖) ε := by
    intro ε
    have h := norm_noise_apply_le hρ (fun δ => ∑ i, rad i δ • (Real.sqrt 3 • x i)) ε
    rw [← hrep ε] at h
    simpa only [hsum, norm_smul, Real.norm_of_nonneg hs0.le] using h
  -- Bonami: `𝔼‖r‖⁴ ≤ 9 (𝔼‖r‖²)²`
  have h4 : avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 4) ≤
      9 * avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2 := by
    calc avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 4)
        ≤ avg (fun ε => noise (1 / Real.sqrt 3)
            (fun δ => Real.sqrt 3 * ‖∑ i, rad i δ • x i‖) ε ^ 4) :=
          Cube.avg_le_avg fun ε => pow_le_pow_left₀ (norm_nonneg _) (hpt ε) 4
      _ ≤ avg (fun δ : Fin n → Bool => (Real.sqrt 3 * ‖∑ i, rad i δ • x i‖) ^ 2) ^ 2 :=
          avg_noise_pow_four_le _
      _ = 9 * avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2 := by
          have e : avg (fun δ : Fin n → Bool => (Real.sqrt 3 * ‖∑ i, rad i δ • x i‖) ^ 2) =
              3 * avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) := by
            rw [← Cube.avg_mul_left]
            refine congrArg avg (funext fun δ => ?_)
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
          rw [e]
          ring
  -- Hölder: `(𝔼‖r‖²)³ ≤ (𝔼‖r‖)² 𝔼‖r‖⁴`
  have hH := Cube.avg_sq_pow_three_le (ψ := fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖)
    fun ε => norm_nonneg _
  have hrad : radNorm x = avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖) := rfl
  rw [← hrad] at hH
  have hM1 : 0 ≤ radNorm x := Round.avg_nonneg fun ε => norm_nonneg _
  have hM2 : 0 ≤ avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) :=
    Round.avg_nonneg fun ε => sq_nonneg _
  have key : avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ≤ 9 * radNorm x ^ 2 := by
    rcases hM2.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · have h3 : avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2 *
          avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ≤
          avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2 * (9 * radNorm x ^ 2) := by
        calc avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2 *
              avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2)
            = avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 3 := by ring
          _ ≤ radNorm x ^ 2 * avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 4) := hH
          _ ≤ radNorm x ^ 2 * (9 * avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          _ = avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2) ^ 2 *
              (9 * radNorm x ^ 2) := by ring
      exact le_of_mul_le_mul_left h3 (by positivity)
  calc Real.sqrt (avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖ ^ 2))
      ≤ Real.sqrt (9 * radNorm x ^ 2) := Real.sqrt_le_sqrt key
    _ = 3 * radNorm x := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM1,
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end NormAttainment.Nuclear.Sim
