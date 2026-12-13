module

public import NormAttainment.Nuclear.Sim.RegAux.Uniform
public import NormAttainment.Nuclear.Round.Khintchine
public import NormAttainment.Nuclear.Nuc.Cube

/-!
# Fresh signs: symmetrization, Khintchine and orthogonality (proof of Lemma `reg`)

Let `σ` be uniform on `{±1}ᵐ`, independent of the other coordinates, and
`X = ∑ⱼ σⱼ sⱼ` a sign sum whose coefficients `sⱼ(γ)` depend on another factor `Γ`.

* Flipping all signs (`flipAll`) changes the sign of `X`, so `𝔼_σ X = 0` and, for every `c`
  not depending on `σ`, `𝔼_σ |c + X| ≥ 𝔼_σ |X|` (average `|c + X|` and `|c - X|`;
  `avg_abs_sign_sum_le`).
* Khintchine (`Round.sqrt_sum_sq_le`): `(∑ sⱼ²)^{1/2} ≤ √3 𝔼_σ |X|`; then the triangle
  inequality in `ℓ₂ᵐ` (`norm_avg_le` for `γ ↦ (|sⱼ(γ)|)ⱼ`) gives
  `(∑ⱼ (𝔼|sⱼ|)²)^{1/2} ≤ 𝔼_γ (∑ⱼ sⱼ(γ)²)^{1/2} ≤ √3 ‖c + X‖_{L₁}`
  (`sqrt_sum_sq_avg_le_l1Norm`).
* Orthogonality (`Round.sum_cube_sq`): `‖X‖_{L₂}² = ∑ⱼ ‖sⱼ‖_{L₂}²` (`l2Norm_sign_sum`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

/-- Flipping all signs of the cube `{±1}ᵐ`. -/
def flipAll (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun σ i := !σ i
  invFun σ i := !σ i
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem rad_flipAll {m : ℕ} (j : Fin m) (σ : Fin m → Bool) :
    rad j (flipAll m σ) = -rad j σ := by
  simp only [rad, flipAll, Equiv.coe_fn_mk]
  cases σ j <;> simp [sgn]

/-- A sign sum with coefficients in a module has mean zero. -/
theorem avg_sign_sum_smul {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (x : Fin m → E) :
    avg (fun σ : Fin m → Bool => ∑ j, rad j σ • x j) = 0 := by
  have h := avg_comp_equiv (flipAll m) (fun σ => ∑ j, rad j σ • x j)
  simp only [rad_flipAll, neg_smul, sum_neg_distrib] at h
  rw [avg_neg'] at h
  have h2 : (2 : ℝ) • avg (fun σ : Fin m → Bool => ∑ j, rad j σ • x j) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Symmetrization: `𝔼_σ |∑ σⱼ sⱼ| ≤ 𝔼_σ |c + ∑ σⱼ sⱼ|`. -/
theorem avg_abs_sign_sum_le {m : ℕ} (c : ℝ) (s : Fin m → ℝ) :
    avg (fun σ : Fin m → Bool => |∑ j, rad j σ * s j|) ≤
      avg (fun σ : Fin m → Bool => |c + ∑ j, rad j σ * s j|) := by
  set X : (Fin m → Bool) → ℝ := fun σ => ∑ j, rad j σ * s j with hX_def
  have hX : ∀ σ, X (flipAll m σ) = -X σ := by
    intro σ
    simp [X, rad_flipAll, sum_neg_distrib]
  have h1 : avg (fun σ => |c - X σ|) = avg (fun σ => |c + X σ|) := by
    rw [← avg_comp_equiv (flipAll m) (fun σ => |c + X σ|)]
    simp only [hX, sub_eq_add_neg]
  have h2 : avg (fun σ => 2 * |X σ|) ≤ avg (fun σ => |c + X σ| + |c - X σ|) := by
    refine avg_mono fun σ => ?_
    have h := abs_sub (c + X σ) (c - X σ)
    have e : c + X σ - (c - X σ) = 2 * X σ := by ring
    rw [e, abs_mul, abs_two] at h
    exact h
  rw [avg_mul_left, avg_add', h1] at h2
  change avg (fun σ => |X σ|) ≤ avg (fun σ => |c + X σ|)
  linarith

/-- Second moment of a scalar sign sum: `𝔼_σ (∑ σⱼ sⱼ)² = ∑ sⱼ²`. -/
theorem avg_sign_sum_sq {m : ℕ} (s : Fin m → ℝ) :
    avg (fun σ : Fin m → Bool => (∑ j, rad j σ * s j) ^ 2) = ∑ j, s j ^ 2 := by
  rw [avg_cube, Round.sum_cube_sq, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

/-- Convexity of the Euclidean norm: `(∑ⱼ (𝔼|sⱼ|)²)^{1/2} ≤ 𝔼 (∑ⱼ sⱼ²)^{1/2}`. -/
theorem sqrt_sum_sq_avg_le {Γ : Type*} [Fintype Γ] {m : ℕ} (s : Fin m → Γ → ℝ) :
    Real.sqrt (∑ j, avg (fun γ => |s j γ|) ^ 2) ≤
      avg (fun γ => Real.sqrt (∑ j, s j γ ^ 2)) := by
  let u : Γ → EuclideanSpace ℝ (Fin m) := fun γ => WithLp.toLp 2 (fun j => |s j γ|)
  have h1 : ∀ γ, ‖u γ‖ = Real.sqrt (∑ j, s j γ ^ 2) := by
    intro γ
    rw [EuclideanSpace.norm_eq]
    simp [u, Real.norm_eq_abs, sq_abs]
  have h2 : ‖avg u‖ = Real.sqrt (∑ j, avg (fun γ => |s j γ|) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have e : (avg u) j = avg (fun γ => |s j γ|) := by
      have := map_avg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) j) u
      simpa [u] using this
    rw [Real.norm_eq_abs, sq_abs, e]
  rw [← h2]
  calc ‖avg u‖ ≤ avg (fun γ => ‖u γ‖) := norm_avg_le u
    _ = avg (fun γ => Real.sqrt (∑ j, s j γ ^ 2)) := by simp only [h1]

/-- **The `L₁` lower bound** of Lemma `reg`: on `A × ({±1}ᵐ × Γ)`,
`(∑ⱼ (𝔼|sⱼ|)²)^{1/2} ≤ √3 ‖c + ∑ σⱼ sⱼ‖_{L₁}` for every `c` depending only on `A`. -/
theorem sqrt_sum_sq_avg_le_l1Norm {A Γ : Type*} [Fintype A] [Nonempty A] [Fintype Γ] {m : ℕ}
    (c : A → ℝ) (s : Fin m → Γ → ℝ) :
    Real.sqrt (∑ j, avg (fun γ => |s j γ|) ^ 2) ≤
      Real.sqrt 3 * l1Norm (fun p : A × ((Fin m → Bool) × Γ) =>
        c p.1 + ∑ j, rad j p.2.1 * s j p.2.2) := by
  have key : ∀ a, avg (fun γ => Real.sqrt (∑ j, s j γ ^ 2)) ≤
      Real.sqrt 3 * avg (fun q : (Fin m → Bool) × Γ => |c a + ∑ j, rad j q.1 * s j q.2|) := by
    intro a
    rw [avg_prod_swap, ← avg_mul_left]
    refine avg_mono fun γ => ?_
    calc Real.sqrt (∑ j, s j γ ^ 2)
        ≤ Real.sqrt 3 * avg (fun σ : Fin m → Bool => |∑ j, rad j σ * s j γ|) :=
          Round.sqrt_sum_sq_le (fun j => s j γ)
      _ ≤ Real.sqrt 3 * avg (fun σ : Fin m → Bool => |c a + ∑ j, rad j σ * s j γ|) :=
          mul_le_mul_of_nonneg_left (avg_abs_sign_sum_le _ _) (Real.sqrt_nonneg _)
  calc Real.sqrt (∑ j, avg (fun γ => |s j γ|) ^ 2)
      ≤ avg (fun γ => Real.sqrt (∑ j, s j γ ^ 2)) := sqrt_sum_sq_avg_le s
    _ = avg (fun _ : A => avg (fun γ => Real.sqrt (∑ j, s j γ ^ 2))) := (avg_const _).symm
    _ ≤ avg (fun a => Real.sqrt 3 *
          avg (fun q : (Fin m → Bool) × Γ => |c a + ∑ j, rad j q.1 * s j q.2|)) :=
        avg_mono key
    _ = Real.sqrt 3 * l1Norm (fun p : A × ((Fin m → Bool) × Γ) =>
          c p.1 + ∑ j, rad j p.2.1 * s j p.2.2) := by
        rw [avg_mul_left, l1Norm, avg_prod]

/-- **Orthogonality**: `‖∑ σⱼ sⱼ‖_{L₂}² = ∑ⱼ ‖sⱼ‖_{L₂}²` on `{±1}ᵐ × Γ`. -/
theorem l2Norm_sign_sum_sq {Γ : Type*} [Fintype Γ] {m : ℕ} (s : Fin m → Γ → ℝ) :
    l2Norm (fun q : (Fin m → Bool) × Γ => ∑ j, rad j q.1 * s j q.2) ^ 2 =
      ∑ j, l2Norm (s j) ^ 2 := by
  rw [l2Norm_sq, avg_prod_swap]
  simp_rw [avg_sign_sum_sq, l2Norm_sq]
  exact avg_sum' _ _

end NormAttainment.Nuclear.Sim.RegAux
