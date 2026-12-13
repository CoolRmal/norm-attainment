module

public import NormAttainment.Nuclear.Sim.PushAux.Avg

/-!
# First coefficients along an orthogonal family (helpers for `Sim/Assembly.lean`)

Let `ξ₁, …, ξₙ` be functions on a finite type `Ω` with `∑_ω ξᵢ(ω) ξⱼ(ω) = |Ω| δᵢⱼ` (the
coordinate signs), and write `⟪f, g⟫ = ∑_ω f(ω) g(ω)`.

* `coef ξ f = (⟪f, ξᵢ⟫)ᵢ ∈ ℓ₂ⁿ`, with `coef_eq_sum`, `coef_self` (`coef ξ ξᵢ = |Ω| eᵢ`) and
  `coef_eq_zero` (on functions orthogonal to every `ξᵢ`).
* `sum_coef_sq_le` (Bessel's inequality): `∑ᵢ ⟪f, ξᵢ⟫² ≤ |Ω| ⟪f, f⟫`. With
  `g = ∑ᵢ ⟪f, ξᵢ⟫ ξᵢ` and `T = ∑ᵢ ⟪f, ξᵢ⟫²` one has `⟪f, g⟫ = T`, `⟪g, g⟫ = |Ω| T`, so
  `0 ≤ ⟪|Ω| f - g, |Ω| f - g⟫ = |Ω| (|Ω| ⟪f, f⟫ - T)`. Hence `‖coef ξ f‖ ≤ |Ω| ‖f‖_{L₂}`
  (`norm_coef_le`, `‖f‖_{L₂}` for the uniform law).
* `l1Norm_ofLp`: `‖s‖_{L₁} = |Ω|⁻¹ ‖s‖` for `s ∈ PiLp 1` (norm `∑_ω |s(ω)|`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Sim.PushAux

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The first coefficients `(∑_ω f(ω) ξᵢ(ω))ᵢ` as a vector of `ℓ₂ⁿ`. -/
def coef (ξ : Fin n → Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun f := WithLp.toLp 2 (fun i => ∑ ω, f ω * ξ i ω)
  map_add' f g := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp [mul_assoc, Finset.mul_sum]

theorem coef_apply (ξ : Fin n → Ω → ℝ) (f : Ω → ℝ) (i : Fin n) :
    coef ξ f i = ∑ ω, f ω * ξ i ω := rfl

theorem coef_eq_sum (ξ : Fin n → Ω → ℝ) (f : Ω → ℝ) :
    coef ξ f = ∑ i, (∑ ω, f ω * ξ i ω) • uvec i := by
  ext j
  simp [coef_apply, Pi.single_apply]

theorem coef_eq_zero (ξ : Fin n → Ω → ℝ) {f : Ω → ℝ} (hf : ∀ i, ∑ ω, ξ i ω * f ω = 0) :
    coef ξ f = 0 := by
  ext i
  rw [coef_apply, WithLp.ofLp_zero, Pi.zero_apply, ← hf i]
  exact Finset.sum_congr rfl fun ω _ => mul_comm _ _

theorem coef_self {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0) (i : Fin n) :
    coef ξ (ξ i) = (Fintype.card Ω : ℝ) • uvec i := by
  ext j
  rw [coef_apply, hξ]
  simp [PiLp.single_apply, eq_comm]

/-- **Bessel's inequality** for the orthogonal family `ξ`. -/
theorem sum_coef_sq_le [Nonempty Ω] {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0)
    (f : Ω → ℝ) :
    ∑ i, (∑ ω, f ω * ξ i ω) ^ 2 ≤ (Fintype.card Ω : ℝ) * ∑ ω, f ω ^ 2 := by
  set N : ℝ := ((Fintype.card Ω : ℕ) : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set t : Fin n → ℝ := fun i => ∑ ω, f ω * ξ i ω with ht
  set g : Ω → ℝ := fun ω => ∑ i, t i * ξ i ω with hg
  have hfg : ∑ ω, f ω * g ω = ∑ i, t i ^ 2 := by
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hgg : ∑ ω, g ω * g ω = N * ∑ i, t i ^ 2 := by
    calc ∑ ω, g ω * g ω = ∑ ω, ∑ i, ∑ j, t i * t j * (ξ i ω * ξ j ω) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [hg, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ ω, ∑ j, t i * t j * (ξ i ω * ξ j ω) := Finset.sum_comm
      _ = ∑ i, ∑ j, t i * t j * ∑ ω, ξ i ω * ξ j ω := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = N * ∑ i, t i ^ 2 := by
          simp only [hξ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ ∑ ω, (N * f ω - g ω) ^ 2 := Finset.sum_nonneg fun ω _ => sq_nonneg _
  have hexp : ∑ ω, (N * f ω - g ω) ^ 2 =
      N ^ 2 * ∑ ω, f ω ^ 2 - 2 * N * ∑ ω, f ω * g ω + ∑ ω, g ω * g ω := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hexp, hfg, hgg] at h0
  have : N * (∑ i, t i ^ 2) ≤ N * (N * ∑ ω, f ω ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hN0

/-- `‖coef ξ f‖ ≤ |Ω| ‖f‖_{L₂}` (Bessel's inequality). -/
theorem norm_coef_le [Nonempty Ω] {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0)
    (f : Ω → ℝ) : ‖coef ξ f‖ ≤ (Fintype.card Ω : ℝ) * l2Norm f := by
  have hN0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have havg : 0 ≤ avg (fun ω => f ω ^ 2) := avg_nonneg fun ω => sq_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by unfold l2Norm; positivity)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, l2Norm, Real.sq_sqrt havg]
  simp only [coef_apply]
  refine (sum_coef_sq_le hξ f).trans_eq ?_
  simp only [avg, smul_eq_mul]
  field_simp

/-- `‖s‖_{L₁} = |Ω|⁻¹ ‖s‖` for `s ∈ PiLp 1`. -/
theorem l1Norm_ofLp (s : PiLp 1 (fun _ : Ω => ℝ)) :
    l1Norm (WithLp.ofLp s) = (Fintype.card Ω : ℝ)⁻¹ * ‖s‖ := by
  rw [PiLp.norm_eq_of_L1, l1Norm, avg, smul_eq_mul]
  rfl

end NormAttainment.Nuclear.Sim.PushAux
