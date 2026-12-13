module

public import NormAttainment.Nuclear.Defs

/-!
# Khintchine's inequality with constant `√3` on the sign cube

Blueprint `blueprint/Nuclear.md`, 2.1. For real coefficients `r₁, …, rₙ` and the uniform signs
`εᵢ = rad i ε` on the cube `Fin n → Bool`, write `X = ∑ εᵢ rᵢ` and `S = ∑ rᵢ²`. Then
`√S ≤ √3 𝔼|X|` (`sqrt_sum_sq_le`) and `𝔼|X| ≤ √S` (`avg_abs_le_sqrt`).

*Proof.* Split the cube along the first sign, `X(±, ε') = ±r₀ + Y(ε')`. Averaging over the first
sign gives `𝔼 X² = r₀² + 𝔼 Y²` and `𝔼 X⁴ = 𝔼 Y⁴ + 6 r₀² 𝔼 Y² + r₀⁴`, so by induction on `n`
`𝔼 X² = S` and `𝔼 X⁴ ≤ 3 S²` (`sum_cube_sq`, `sum_cube_pow_four_le`). Cauchy–Schwarz twice gives
`(𝔼 X²)² ≤ 𝔼|X| 𝔼|X|³` (factors `√|X|` and `√|X| |X|`) and `(𝔼|X|³)² ≤ 𝔼 X² 𝔼 X⁴`, hence
`S⁴ ≤ (𝔼|X|)² S · 3S²`, i.e. `S ≤ 3 (𝔼|X|)²` when `S > 0`. The upper bound is Cauchy–Schwarz
against the constant `1`. The file also collects the elementary properties of `avg`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Round

/-! ### Averages -/

section Avg

variable {Ω E F : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem avg_add (f g : Ω → E) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, smul_add]

theorem avg_smul (c : ℝ) (f : Ω → E) : avg (fun ω => c • f ω) = c • avg f := by
  simp [avg, ← Finset.smul_sum, smul_comm c]

theorem avg_map (L : E →ₗ[ℝ] F) (f : Ω → E) : avg (fun ω => L (f ω)) = L (avg f) := by
  simp [avg, map_sum]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → E) :
    avg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, avg (f i) := by
  simp [avg, Finset.smul_sum, Finset.sum_comm (s := s)]

theorem avg_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ avg f := by
  simp only [avg, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ => hf ω)

theorem avg_cube {n : ℕ} (f : (Fin n → Bool) → ℝ) : avg f = (∑ ε, f ε) / 2 ^ n := by
  simp [avg, div_eq_inv_mul]

end Avg

/-! ### Moments of a scalar sign sum -/

/-- The cube splits along the first sign. -/
theorem sum_cube_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 1) → Bool) → M) :
    ∑ ε, f ε = ∑ ε : Fin n → Bool, (f (Fin.cons true ε) + f (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  rfl

theorem sum_rad_cons {n : ℕ} (r : Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    ∑ i, rad i (Fin.cons b ε : Fin (n + 1) → Bool) * r i =
      sgn b * r 0 + ∑ i : Fin n, rad i ε * r i.succ := by
  rw [Fin.sum_univ_succ]
  simp [rad]

/-- The second moment of a scalar sign sum: `∑_ε (∑ εᵢ rᵢ)² = 2ⁿ ∑ rᵢ²`. -/
theorem sum_cube_sq {n : ℕ} (r : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (∑ i, rad i ε * r i) ^ 2 = 2 ^ n * ∑ i, r i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := ih (fun i => r i.succ)
    rw [sum_cube_succ, Fin.sum_univ_succ (f := fun i => r i ^ 2)]
    simp only [sum_rad_cons, sgn, ite_true, Bool.false_eq_true, ite_false]
    have h : ∀ y : ℝ, (1 * r 0 + y) ^ 2 + (-1 * r 0 + y) ^ 2 = 2 * y ^ 2 + 2 * r 0 ^ 2 := by
      intro y; ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [h2]
    push_cast
    ring

/-- The fourth moment of a scalar sign sum: `∑_ε (∑ εᵢ rᵢ)⁴ ≤ 3 · 2ⁿ (∑ rᵢ²)²`. -/
theorem sum_cube_pow_four_le {n : ℕ} (r : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (∑ i, rad i ε * r i) ^ 4 ≤ 3 * 2 ^ n * (∑ i, r i ^ 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := sum_cube_sq (fun i : Fin n => r i.succ)
    have h4 := ih (fun i => r i.succ)
    rw [sum_cube_succ, Fin.sum_univ_succ (f := fun i => r i ^ 2)]
    simp only [sum_rad_cons, sgn, ite_true, Bool.false_eq_true, ite_false]
    have h : ∀ y : ℝ, (1 * r 0 + y) ^ 4 + (-1 * r 0 + y) ^ 4 =
        2 * y ^ 4 + 12 * r 0 ^ 2 * y ^ 2 + 2 * r 0 ^ 4 := by
      intro y; ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [h2]
    set S := ∑ i : Fin n, r i.succ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hr : 0 ≤ r 0 ^ 2 := sq_nonneg _
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    push_cast
    rw [show (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n]
    nlinarith [mul_nonneg hN.le (mul_nonneg hr hr), mul_nonneg hN.le (mul_nonneg hr hS)]

/-! ### Khintchine's inequality -/

/-- **Khintchine's inequality** with constant `√3`, squared: `∑ rᵢ² ≤ 3 (𝔼 |∑ εᵢ rᵢ|)²`. -/
theorem sum_sq_le_three_mul_avg_sq {n : ℕ} (r : Fin n → ℝ) :
    ∑ i, r i ^ 2 ≤ 3 * avg (fun ε : Fin n → Bool => |∑ i, rad i ε * r i|) ^ 2 := by
  set X : (Fin n → Bool) → ℝ := fun ε => ∑ i, rad i ε * r i
  set S := ∑ i, r i ^ 2
  set N : ℝ := 2 ^ n
  have hN : 0 < N := by positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set A := ∑ ε, |X ε|
  set B3 := ∑ ε, |X ε| ^ 3
  have hB2 : ∑ ε, X ε ^ 2 = N * S := sum_cube_sq r
  have hB4 : ∑ ε, X ε ^ 4 ≤ 3 * N * S ^ 2 := sum_cube_pow_four_le r
  -- Cauchy–Schwarz with the factors `√|X|` and `√|X| |X|`
  have cs1 : (N * S) ^ 2 ≤ A * B3 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ε => Real.sqrt |X ε|)
      (fun ε => Real.sqrt |X ε| * |X ε|)
    have e1 : ∀ ε, Real.sqrt |X ε| * (Real.sqrt |X ε| * |X ε|) = X ε ^ 2 := by
      intro ε
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul_abs_self, sq]
    have e2 : ∀ ε, Real.sqrt |X ε| ^ 2 = |X ε| := fun ε => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∀ ε, (Real.sqrt |X ε| * |X ε|) ^ 2 = |X ε| ^ 3 := by
      intro ε; rw [mul_pow, e2]; ring
    simp only [e1, e2, e3] at this
    rw [← hB2]
    exact this
  -- Cauchy–Schwarz with the factors `|X|` and `X²`
  have cs2 : B3 ^ 2 ≤ (N * S) * (3 * N * S ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ε => |X ε|) (fun ε => X ε ^ 2)
    have e1 : ∀ ε, |X ε| * X ε ^ 2 = |X ε| ^ 3 := by
      intro ε; rw [← sq_abs (X ε)]; ring
    have e2 : ∀ ε, |X ε| ^ 2 = X ε ^ 2 := fun ε => sq_abs _
    have e3 : ∀ ε, (X ε ^ 2) ^ 2 = X ε ^ 4 := fun ε => by ring
    simp only [e1, e2, e3] at this
    rw [hB2] at this
    calc B3 ^ 2 ≤ N * S * ∑ ε, X ε ^ 4 := this
      _ ≤ N * S * (3 * N * S ^ 2) := by gcongr
  have hA : 0 ≤ A := Finset.sum_nonneg fun ε _ => abs_nonneg _
  have havg : avg (fun ε : Fin n → Bool => |X ε|) = A / N := avg_cube _
  rw [havg]
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have key : (N * S) ^ 4 ≤ A ^ 2 * ((N * S) * (3 * N * S ^ 2)) := by
      calc (N * S) ^ 4 = ((N * S) ^ 2) ^ 2 := by ring
        _ ≤ (A * B3) ^ 2 := by gcongr
        _ = A ^ 2 * B3 ^ 2 := by ring
        _ ≤ A ^ 2 * ((N * S) * (3 * N * S ^ 2)) := by gcongr
    have hpos' : 0 < N ^ 2 * S ^ 3 := by positivity
    have : N ^ 2 * S ≤ 3 * A ^ 2 := by
      have e : (N * S) ^ 4 = (N ^ 2 * S ^ 3) * (N ^ 2 * S) := by ring
      have e' : A ^ 2 * ((N * S) * (3 * N * S ^ 2)) = (N ^ 2 * S ^ 3) * (3 * A ^ 2) := by ring
      rw [e, e'] at key
      exact le_of_mul_le_mul_left key hpos'
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith

/-- **Khintchine's inequality** with constant `√3` (blueprint 2.1):
`√(∑ rᵢ²) ≤ √3 𝔼 |∑ εᵢ rᵢ|`. -/
theorem sqrt_sum_sq_le {n : ℕ} (r : Fin n → ℝ) :
    Real.sqrt (∑ i, r i ^ 2) ≤
      Real.sqrt 3 * avg (fun ε : Fin n → Bool => |∑ i, rad i ε * r i|) := by
  have h := sum_sq_le_three_mul_avg_sq r
  have h0 : 0 ≤ avg (fun ε : Fin n → Bool => |∑ i, rad i ε * r i|) :=
    avg_nonneg fun ε => abs_nonneg _
  calc Real.sqrt (∑ i, r i ^ 2)
      ≤ Real.sqrt (3 * avg (fun ε : Fin n → Bool => |∑ i, rad i ε * r i|) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt 3 * avg (fun ε : Fin n → Bool => |∑ i, rad i ε * r i|) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq h0]

/-- The mean of a scalar sign sum is at most its `L₂` norm: `𝔼 |∑ εᵢ rᵢ| ≤ √(∑ rᵢ²)`. -/
theorem avg_abs_le_sqrt {n : ℕ} (r : Fin n → ℝ) :
    avg (fun ε : Fin n → Bool => |∑ i, rad i ε * r i|) ≤ Real.sqrt (∑ i, r i ^ 2) := by
  set X : (Fin n → Bool) → ℝ := fun ε => ∑ i, rad i ε * r i
  have hB2 : ∑ ε, X ε ^ 2 = 2 ^ n * ∑ i, r i ^ 2 := sum_cube_sq r
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ε => |X ε|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sq_abs] at cs
  rw [hB2] at cs
  rw [avg_cube]
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity)]
  push_cast at cs
  nlinarith [cs]

end NormAttainment.Nuclear.Round
