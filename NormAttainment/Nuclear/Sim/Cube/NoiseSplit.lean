module

public import NormAttainment.Nuclear.Sim.Noise

/-!
# Noise operators along one coordinate (helpers for `Sim/Kahane.lean`)

Functions on the cube `{±1}ⁿ = Fin n → Bool` with the uniform law, `T_t = noise t`.

* `noise_add_smul`: `T_t` is linear in `f` (from the averaging formula `noise_eq_avg`).
* `avg_cube_succ`: the average over `{±1}ⁿ⁺¹` is the mean of the averages over the two faces
  `ε₀ = ±1` (`Round.sum_cube_succ`).
* `noise_cons`: `T_t f(b, ε) = (1 + t)/2 · T_t f(b, ·)(ε) + (1 - t)/2 · T_t f(¬b, ·)(ε)`. In the
  averaging formula split `δ = (c, δ')`: the weight factors as `(1 + t c) ∏ᵢ (1 + t δ'ᵢ)` and
  `(b, ε)(c, δ') = (b c, ε δ')`; the face `c = +1` gives the first term, `c = -1` the second.
* `noise_sum_rad`: `T_t (∑ εᵢ yᵢ) = t ∑ εᵢ yᵢ`: the Walsh coefficients of `∑ εᵢ yᵢ` are
  `yᵢ` at `{i}` and `0` off the singletons (`avg_walsh_mul_walsh`).
* `avg_sq_pow_three_le`: Hölder between the moments `1, 2, 4` of `ψ ≥ 0`,
  `(𝔼ψ²)³ ≤ (𝔼ψ)² 𝔼ψ⁴`: Cauchy–Schwarz gives `(𝔼ψ²)² ≤ 𝔼ψ 𝔼ψ³` (weights `ψ`) and
  `(𝔼ψ³)² ≤ 𝔼ψ² 𝔼ψ⁴` (factors `ψ`, `ψ²`), so `(𝔼ψ²)⁴ ≤ (𝔼ψ)² 𝔼ψ² 𝔼ψ⁴`; divide by `𝔼ψ²`
  when it is positive.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.Cube

theorem avg_smul_const {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E] (c : Ω → ℝ)
    (v : E) : avg (fun ω => c ω • v) = avg c • v := by
  simp only [avg, ← sum_smul, smul_smul, smul_eq_mul]

/-- Hölder between the moments `1, 2, 4`: `(𝔼ψ²)³ ≤ (𝔼ψ)² 𝔼ψ⁴` for `ψ ≥ 0`. -/
theorem avg_sq_pow_three_le {Ω : Type*} [Fintype Ω] {ψ : Ω → ℝ} (hψ : ∀ ω, 0 ≤ ψ ω) :
    avg (fun ω => ψ ω ^ 2) ^ 3 ≤ avg ψ ^ 2 * avg (fun ω => ψ ω ^ 4) := by
  have hM1 : 0 ≤ avg ψ := Round.avg_nonneg hψ
  have hM2 : 0 ≤ avg (fun ω => ψ ω ^ 2) := Round.avg_nonneg fun ω => sq_nonneg _
  have hM3 : 0 ≤ avg (fun ω => ψ ω ^ 3) := Round.avg_nonneg fun ω => pow_nonneg (hψ ω) 3
  have hM4 : 0 ≤ avg (fun ω => ψ ω ^ 4) := Round.avg_nonneg fun ω => pow_nonneg (hψ ω) 4
  have e2 : avg (fun ω => ψ ω * ψ ω) = avg (fun ω => ψ ω ^ 2) :=
    congrArg avg (funext fun ω => by ring)
  have e3 : avg (fun ω => ψ ω * ψ ω ^ 2) = avg (fun ω => ψ ω ^ 3) :=
    congrArg avg (funext fun ω => by ring)
  have e4 : avg (fun ω => (ψ ω ^ 2) ^ 2) = avg (fun ω => ψ ω ^ 4) :=
    congrArg avg (funext fun ω => by ring)
  have h1 := avg_weight_mul_sq_le hψ ψ
  rw [e2, e3] at h1
  have h2 := avg_mul_sq_le ψ (fun ω => ψ ω ^ 2)
  rw [e3, e4] at h2
  rcases hM2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) hM4
  · have h4 : avg (fun ω => ψ ω ^ 2) * avg (fun ω => ψ ω ^ 2) ^ 3 ≤
        avg (fun ω => ψ ω ^ 2) * (avg ψ ^ 2 * avg (fun ω => ψ ω ^ 4)) := by
      calc avg (fun ω => ψ ω ^ 2) * avg (fun ω => ψ ω ^ 2) ^ 3
          = (avg (fun ω => ψ ω ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (avg ψ * avg (fun ω => ψ ω ^ 3)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = avg ψ ^ 2 * avg (fun ω => ψ ω ^ 3) ^ 2 := by ring
        _ ≤ avg ψ ^ 2 * (avg (fun ω => ψ ω ^ 2) * avg (fun ω => ψ ω ^ 4)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = avg (fun ω => ψ ω ^ 2) * (avg ψ ^ 2 * avg (fun ω => ψ ω ^ 4)) := by ring
    exact le_of_mul_le_mul_left h4 hpos

variable {n : ℕ}

/-- Linearity of the noise operator. -/
theorem noise_add_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (t a c : ℝ)
    (u v : (Fin n → Bool) → X) (ε : Fin n → Bool) :
    noise t (fun δ => a • u δ + c • v δ) ε = a • noise t u ε + c • noise t v ε := by
  simp only [noise_eq_avg, avg, smul_add, sum_add_distrib, smul_sum, smul_smul]
  congr 1 <;> refine sum_congr rfl fun δ _ => ?_ <;> congr 1 <;> ring

/-- The average over `{±1}ⁿ⁺¹` is the mean of the averages over the faces `ε₀ = ±1`. -/
theorem avg_cube_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : (Fin (n + 1) → Bool) → E) :
    avg F = (2 : ℝ)⁻¹ • (avg (fun δ : Fin n → Bool => F (Fin.cons true δ)) +
      avg (fun δ : Fin n → Bool => F (Fin.cons false δ))) := by
  rw [avg_cube, avg_cube, avg_cube, Round.sum_cube_succ, sum_add_distrib, ← smul_add, smul_smul]
  congr 1
  rw [pow_succ, mul_inv, mul_comm]

/-- The noise operator along the first coordinate. -/
theorem noise_cons {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ)
    (f : (Fin (n + 1) → Bool) → X) (b : Bool) (ε : Fin n → Bool) :
    noise t f (Fin.cons b ε) =
      ((1 + t) / 2) • noise t (fun δ => f (Fin.cons b δ)) ε +
        ((1 - t) / 2) • noise t (fun δ => f (Fin.cons (!b) δ)) ε := by
  have hc : ∀ (c : Bool) (δ : Fin n → Bool),
      (fun i => (Fin.cons b ε : Fin (n + 1) → Bool) i == (Fin.cons c δ : Fin (n + 1) → Bool) i) =
        (Fin.cons (b == c) (fun i => ε i == δ i) : Fin (n + 1) → Bool) := by
    intro c δ
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hp : ∀ (c : Bool) (δ : Fin n → Bool),
      ∏ i, (1 + t * rad i (Fin.cons c δ : Fin (n + 1) → Bool)) =
        (1 + t * sgn c) * ∏ i, (1 + t * rad i δ) := by
    intro c δ
    rw [Fin.prod_univ_succ]
    simp [rad]
  have key : ∀ c : Bool,
      avg (fun δ : Fin n → Bool => (∏ i, (1 + t * rad i (Fin.cons c δ : Fin (n + 1) → Bool))) •
        f (fun i => (Fin.cons b ε : Fin (n + 1) → Bool) i ==
          (Fin.cons c δ : Fin (n + 1) → Bool) i)) =
      (1 + t * sgn c) • noise t (fun δ => f (Fin.cons (b == c) δ)) ε := by
    intro c
    rw [noise_eq_avg, ← Round.avg_smul]
    refine congrArg avg (funext fun δ => ?_)
    rw [hp, hc, mul_smul]
  rw [noise_eq_avg]
  simp only [avg_cube_succ]
  rw [key true, key false]
  cases b <;> simp only [sgn, beq_true, beq_false, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true] <;> module

/-- The noise operator on the first Walsh level: `T_t (∑ εᵢ yᵢ) = t ∑ εᵢ yᵢ`. -/
theorem noise_sum_rad {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ) (y : Fin n → X)
    (ε : Fin n → Bool) :
    noise t (fun δ => ∑ i, rad i δ • y i) ε = t • ∑ i, rad i ε • y i := by
  have hc : ∀ A : Finset (Fin n), walshCoeff (fun δ => ∑ i, rad i δ • y i) A =
      ∑ i, (if A = {i} then (1 : ℝ) else 0) • y i := by
    intro A
    unfold walshCoeff
    simp_rw [smul_sum, smul_smul]
    rw [Round.avg_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [avg_smul_const, ← avg_walsh_mul_walsh A {i}]
    simp only [walsh, prod_singleton]
  unfold noise
  simp_rw [hc, smul_sum, smul_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, card_singleton, pow_one, walsh,
    prod_singleton]
