module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Walsh expansion and noise operators on the sign cube (for blueprint §3.1–§3.2)

Vector-valued functions on `{±1}ⁿ = Fin n → Bool` with the uniform law.

* `walsh A ε = ∏_{i ∈ A} εᵢ`, `walshCoeff f A = 𝔼 w_A f` (real definitions).
* `noise t f = ∑_A t^{|A|} f̂(A) w_A`, the noise operator `T_t` (real definition).
* Leaves: orthonormality of the Walsh functions, Walsh expansion, the averaging formula
  `T_t f(ε) = 𝔼_δ ∏ᵢ(1 + t δᵢ) f(εδ)`, pointwise positivity and `L₂` contractivity for
  `|t| ≤ 1`, and Parseval for functions with values in an inner product space.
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
  sorry

/-- Walsh expansion: `f = ∑_A f̂(A) w_A` (the `2ⁿ` Walsh functions are an orthonormal basis of
the `2ⁿ`-dimensional space of functions on the cube; equivalently
`∑_A w_A(ε) w_A(δ) = 2ⁿ [ε = δ]`). -/
theorem walsh_expansion {X : Type*} [AddCommGroup X] [Module ℝ X] (f : (Fin n → Bool) → X)
    (ε : Fin n → Bool) : f ε = ∑ A : Finset (Fin n), walsh A ε • walshCoeff f A := by
  sorry

/-- The averaging formula for the noise operator:
`T_t f(ε) = 𝔼_δ ∏ᵢ (1 + t δᵢ) f(ε δ)`, where `(ε δ)ᵢ = εᵢ δᵢ` (`ε i == δ i` on bits).

*Proof.* `∏ᵢ (1 + t δᵢ) = ∑_A t^{|A|} w_A(δ)` and `w_A(ε δ) = w_A(ε) w_A(δ)`; substitute the
Walsh expansion of `f` and use orthonormality. -/
theorem noise_eq_avg {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ)
    (f : (Fin n → Bool) → X) (ε : Fin n → Bool) :
    noise t f ε = avg (fun δ : Fin n → Bool =>
      (∏ i, (1 + t * rad i δ)) • f (fun i => ε i == δ i)) := by
  sorry

/-- Positivity: for `|t| ≤ 1` the weights `∏ᵢ (1 + t δᵢ)` are nonnegative with average `1`, so
`‖T_t f(ε)‖ ≤ T_t ‖f‖ (ε)` (from `noise_eq_avg` and the triangle inequality). -/
theorem norm_noise_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
    (ht : |t| ≤ 1) (f : (Fin n → Bool) → X) (ε : Fin n → Bool) :
    ‖noise t f ε‖ ≤ noise t (fun δ => ‖f δ‖) ε := by
  sorry

/-- `L₂` contractivity for `|t| ≤ 1`: `𝔼 ‖T_t f‖² ≤ 𝔼 ‖f‖²` (Jensen for the probability
weights of `noise_eq_avg`, then the translation invariance of the uniform law). -/
theorem avg_norm_noise_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
    (ht : |t| ≤ 1) (f : (Fin n → Bool) → X) :
    avg (fun ε => ‖noise t f ε‖ ^ 2) ≤ avg (fun ε => ‖f ε‖ ^ 2) := by
  sorry

/-- Parseval for functions with values in a real inner product space:
`𝔼 ‖f‖² = ∑_A ‖f̂(A)‖²` (expand `‖∑_A w_A f̂(A)‖²` and use orthonormality). -/
theorem avg_norm_sq_eq_sum_walshCoeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : (Fin n → Bool) → H) :
    avg (fun ε => ‖f ε‖ ^ 2) = ∑ A : Finset (Fin n), ‖walshCoeff f A‖ ^ 2 := by
  sorry

end NormAttainment.Nuclear.Sim
