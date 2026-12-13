module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Sim.Cube.Walsh

/-!
# Walsh expansion and noise operators on the sign cube (for blueprint §3.1–§3.2)

Vector-valued functions on `{±1}ⁿ = Fin n → Bool` with the uniform law.

* `walsh A ε = ∏_{i ∈ A} εᵢ`, `walshCoeff f A = 𝔼 w_A f` (real definitions).
* `noise t f = ∑_A t^{|A|} f̂(A) w_A`, the noise operator `T_t` (real definition).
* Leaves: orthonormality of the Walsh functions, Walsh expansion, the averaging formula
  `T_t f(ε) = 𝔼_δ ∏ᵢ(1 + t δᵢ) f(εδ)`, pointwise positivity and `L₂` contractivity for
  `|t| ≤ 1`, and Parseval for functions with values in an inner product space.

The proofs go through the kernel form `T_t f(ε) = 𝔼_η ∏ᵢ (1 + t εᵢ ηᵢ) f(η)`
(`Cube.sum_smul_avg_eq_avg_kernel`, from `∑_A t^{|A|} w_A(ε) w_A(η) = ∏ᵢ (1 + t εᵢ ηᵢ)`). For
`t = 1` the kernel is `2ⁿ [ε = η]`, which is the Walsh expansion; the substitution `η = ε δ`
gives the averaging formula. Positivity is the triangle inequality for the nonnegative weights,
`L₂` contractivity is the weighted Cauchy–Schwarz inequality
`(𝔼_δ w(δ) ‖f(εδ)‖)² ≤ 𝔼_δ w(δ) ‖f(εδ)‖²` (`𝔼 w = 1`) followed by the translation invariance
of `𝔼_ε`, and Parseval pairs `f(ε)` with its Walsh expansion. The sign calculus is in
`Sim/Cube/Walsh.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

variable {n : ℕ}

/-- The Walsh function `w_A(ε) = ∏_{i ∈ A} εᵢ`. -/
def walsh (A : Finset (Fin n)) (ε : Fin n → Bool) : ℝ := ∏ i ∈ A, rad i ε

/-- The Walsh coefficient `f̂(A) = 𝔼 w_A f`. -/
def walshCoeff {X : Type*} [AddCommGroup X] [Module ℝ X] (f : (Fin n → Bool) → X)
    (A : Finset (Fin n)) : X :=
  avg (fun ε => walsh A ε • f ε)

/-- The noise operator `T_t f = ∑_A t^{|A|} f̂(A) w_A`. -/
def noise {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ) (f : (Fin n → Bool) → X)
    (ε : Fin n → Bool) : X :=
  ∑ A : Finset (Fin n), (t ^ A.card * walsh A ε) • walshCoeff f A

/-- Orthonormality of the Walsh functions: `𝔼 w_A w_B = δ_{AB}` (the product `w_A w_B` is
`w_{A Δ B}`, which has mean zero unless `A Δ B = ∅`). -/
theorem avg_walsh_mul_walsh (A B : Finset (Fin n)) :
    avg (fun ε => walsh A ε * walsh B ε) = if A = B then 1 else 0 := by
  rw [Cube.avg_cube, smul_eq_mul]
  simp only [walsh]
  rw [Cube.sum_prod_rad_mul_prod_rad]
  split_ifs
  · exact inv_mul_cancel₀ (by positivity)
  · exact mul_zero _

/-- Walsh expansion: `f = ∑_A f̂(A) w_A` (the `2ⁿ` Walsh functions are an orthonormal basis of
the `2ⁿ`-dimensional space of functions on the cube; equivalently
`∑_A w_A(ε) w_A(δ) = 2ⁿ [ε = δ]`). -/
theorem walsh_expansion {X : Type*} [AddCommGroup X] [Module ℝ X] (f : (Fin n → Bool) → X)
    (ε : Fin n → Bool) : f ε = ∑ A : Finset (Fin n), walsh A ε • walshCoeff f A := by
  have h := Cube.sum_smul_avg_eq_avg_kernel 1 f ε
  simp only [one_pow, one_mul] at h
  change f ε = ∑ A : Finset (Fin n), (∏ i ∈ A, rad i ε) •
    avg (fun η : Fin n → Bool => (∏ i ∈ A, rad i η) • f η)
  rw [h, Cube.avg_cube]
  simp_rw [Cube.prod_one_add_rad_mul_rad, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The averaging formula for the noise operator:
`T_t f(ε) = 𝔼_δ ∏ᵢ (1 + t δᵢ) f(ε δ)`, where `(ε δ)ᵢ = εᵢ δᵢ` (`ε i == δ i` on bits).

*Proof.* `∏ᵢ (1 + t δᵢ) = ∑_A t^{|A|} w_A(δ)` and `w_A(ε δ) = w_A(ε) w_A(δ)`; substitute the
Walsh expansion of `f` and use orthonormality. -/
theorem noise_eq_avg {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ)
    (f : (Fin n → Bool) → X) (ε : Fin n → Bool) :
    noise t f ε = avg (fun δ : Fin n → Bool =>
      (∏ i, (1 + t * rad i δ)) • f (fun i => ε i == δ i)) := by
  have hk : noise t f ε = avg (fun η : Fin n → Bool => (∏ i, (1 + t * rad i ε * rad i η)) • f η) :=
    Cube.sum_smul_avg_eq_avg_kernel t f ε
  rw [hk, ← Cube.avg_beq ε (fun η : Fin n → Bool => (∏ i, (1 + t * rad i ε * rad i η)) • f η)]
  congr 1
  funext δ
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Cube.rad_beq]
  linear_combination (t * rad i δ) * Cube.rad_mul_self i ε

/-- Positivity: for `|t| ≤ 1` the weights `∏ᵢ (1 + t δᵢ)` are nonnegative with average `1`, so
`‖T_t f(ε)‖ ≤ T_t ‖f‖ (ε)` (from `noise_eq_avg` and the triangle inequality). -/
theorem norm_noise_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
    (ht : |t| ≤ 1) (f : (Fin n → Bool) → X) (ε : Fin n → Bool) :
    ‖noise t f ε‖ ≤ noise t (fun δ => ‖f δ‖) ε := by
  rw [noise_eq_avg, noise_eq_avg]
  refine (Cube.norm_avg_le _).trans (le_of_eq ?_)
  congr 1
  funext δ
  rw [norm_smul, Real.norm_of_nonneg (Cube.prod_one_add_mul_rad_nonneg ht δ), smul_eq_mul]

/-- `L₂` contractivity for `|t| ≤ 1`: `𝔼 ‖T_t f‖² ≤ 𝔼 ‖f‖²` (Jensen for the probability
weights of `noise_eq_avg`, then the translation invariance of the uniform law). -/
theorem avg_norm_noise_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
    (ht : |t| ≤ 1) (f : (Fin n → Bool) → X) :
    avg (fun ε => ‖noise t f ε‖ ^ 2) ≤ avg (fun ε => ‖f ε‖ ^ 2) := by
  have hw : ∀ δ : Fin n → Bool, 0 ≤ ∏ i, (1 + t * rad i δ) :=
    Cube.prod_one_add_mul_rad_nonneg ht
  have hw1 : avg (fun δ : Fin n → Bool => ∏ i, (1 + t * rad i δ)) = 1 :=
    Cube.avg_prod_one_add_mul_rad t
  have hpt : ∀ ε, ‖noise t f ε‖ ^ 2 ≤
      avg (fun δ => (∏ i, (1 + t * rad i δ)) * ‖f (fun i => ε i == δ i)‖ ^ 2) := by
    intro ε
    have h1 := norm_noise_apply_le ht f ε
    rw [noise_eq_avg t (fun δ => ‖f δ‖) ε] at h1
    simp only [smul_eq_mul] at h1
    have h2 := Cube.avg_weight_mul_sq_le hw (fun δ => ‖f (fun i => ε i == δ i)‖)
    rw [hw1, one_mul] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc avg (fun ε => ‖noise t f ε‖ ^ 2)
      ≤ avg (fun ε => avg (fun δ : Fin n → Bool =>
          (∏ i, (1 + t * rad i δ)) * ‖f (fun i => ε i == δ i)‖ ^ 2)) :=
        Cube.avg_le_avg hpt
    _ = avg (fun δ : Fin n → Bool => avg (fun ε : Fin n → Bool =>
          (∏ i, (1 + t * rad i δ)) * ‖f (fun i => ε i == δ i)‖ ^ 2)) :=
        Cube.avg_comm (fun (ε δ : Fin n → Bool) =>
          (∏ i, (1 + t * rad i δ)) * ‖f (fun i => ε i == δ i)‖ ^ 2)
    _ = avg (fun δ : Fin n → Bool => (∏ i, (1 + t * rad i δ)) * avg (fun ε => ‖f ε‖ ^ 2)) := by
        refine congrArg avg (funext fun δ => ?_)
        rw [Cube.avg_mul_left, Cube.avg_beq' δ (fun ε => ‖f ε‖ ^ 2)]
    _ = avg (fun ε => ‖f ε‖ ^ 2) := by
        rw [Cube.avg_mul_right, hw1, one_mul]

/-- Parseval for functions with values in a real inner product space:
`𝔼 ‖f‖² = ∑_A ‖f̂(A)‖²` (expand `‖∑_A w_A f̂(A)‖²` and use orthonormality). -/
theorem avg_norm_sq_eq_sum_walshCoeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : (Fin n → Bool) → H) :
    avg (fun ε => ‖f ε‖ ^ 2) = ∑ A : Finset (Fin n), ‖walshCoeff f A‖ ^ 2 := by
  have h1 : ∀ ε, ‖f ε‖ ^ 2 = ∑ A : Finset (Fin n), walsh A ε * inner ℝ (f ε) (walshCoeff f A) := by
    intro ε
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [walsh_expansion f ε]
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
  have h2 : ∀ (A : Finset (Fin n)) (v : H),
      avg (fun ε => walsh A ε * inner ℝ (f ε) v) = inner ℝ (walshCoeff f A) v := by
    intro A v
    simp only [walshCoeff, avg, real_inner_smul_left, sum_inner, smul_eq_mul]
  simp_rw [h1]
  rw [Round.avg_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [h2, real_inner_self_eq_norm_sq]

end NormAttainment.Nuclear.Sim
