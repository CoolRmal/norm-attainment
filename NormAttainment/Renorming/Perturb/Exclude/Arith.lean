module

public import NormAttainment.Renorming.Perturb.Scheme

/-!
# Arithmetic of the scales in the exclusion step

Blueprint `blueprint/Perturb.md`, §5 and §11. The numerical consequences of `Choice` used in the
exclusion of large evaluations (`NormAttainment.Renorming.Perturb.Exclude`). Throughout,
`C = 1 + 1.1 δ` bounds the `N`-sizes of the lifts, `τ = C² e^{2ξ}` bounds `‖T‖_N` and `e^{2ξ}`
bounds `‖T‖_{N'}` for the bad operator `T`; every upper estimate of an evaluation is compared
with `e^{-2ξ}`, the lower bound of the large evaluations (renorm:large).

* Elementary consequences of `Choice`: `δ ≤ ρ / 1000`, `δ ≤ s / 1000`, `δ ≤ θ / 1000`,
  `√γ ≤ δ / 1000`, `γ ≤ √γ`, `r ≤ δ / 10⁶`, `r / ρ ≤ γ ρ / 1000`, `η, d, ξ ≤ δ / 10⁶`,
  `η / ρ ≤ δ / 10⁶`, and the bounds `e^{2ξ} ≤ 1 + 4 ξ`, `1 - 2 ξ ≤ e^{-2ξ}`.
* One inequality for each step of §11: `selection_*` (§11.1), `old_*` (§11.2), `bdd_lt`
  (§11.4), `lt_lt`, `gt_lt` (§11.5), `ne_lt`, `pos_lt`, `zero_*` (§11.7).

All statements are in the namespace `NormAttainment.Exclusion`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

namespace Exclusion

variable {θ s ρ δ γ r κ d η ξ : ℝ}

theorem exp_neg_ge (ξ : ℝ) : 1 - 2 * ξ ≤ Real.exp (-(2 * ξ)) := by
  linarith [Real.add_one_le_exp (-(2 * ξ))]

section Basic

variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC

theorem ρ_le_eighth : ρ ≤ 1 / 8 := by linarith [hC.ρ_le, hC.θ_le]

theorem s_le_sixteenth : s ≤ 1 / 16 := by linarith [hC.s_le, hC.θ_le]

theorem δ_le_ρ : δ ≤ ρ / 1000 := by
  have h1 : θ * s ≤ 1 := by nlinarith [hC.θ_pos, hC.s_pos, hC.θ_le, hC.s_le]
  have h2 : ρ * θ * s ≤ ρ := by nlinarith [hC.ρ_pos]
  linarith [hC.δ_le]

theorem δ_le_s : δ ≤ s / 1000 := by
  have hρ := ρ_le_eighth hC
  have h1 : ρ * θ ≤ 1 := by nlinarith [hC.θ_pos, hC.ρ_pos, hC.θ_le]
  have h2 : ρ * θ * s ≤ s := by nlinarith [hC.s_pos]
  linarith [hC.δ_le]

theorem δ_le_θ : δ ≤ θ / 1000 := by
  have hρ := ρ_le_eighth hC
  have hs := s_le_sixteenth hC
  have h1 : ρ * s ≤ 1 := by nlinarith [hC.s_pos, hC.ρ_pos]
  have h2 : ρ * θ * s ≤ θ := by nlinarith [hC.θ_pos]
  linarith [hC.δ_le]

theorem δ_le : δ ≤ 1 / 1000 := by
  have := δ_le_ρ hC
  have := ρ_le_eighth hC
  linarith

theorem sqrt_γ_le : Real.sqrt γ ≤ δ / 1000 := by
  have := hC.sqrt_γ_le
  have := ρ_le_eighth hC
  nlinarith [hC.δ_pos, hC.ρ_pos]

theorem sqrt_γ_div_le : Real.sqrt γ / ρ ≤ δ / 1000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  linarith [hC.sqrt_γ_le]

theorem γ_le_sqrt : γ ≤ Real.sqrt γ := by
  have h1 := Real.sq_sqrt hC.γ_pos.le
  have h2 : Real.sqrt γ ≤ 1 := by linarith [sqrt_γ_le hC, δ_le hC]
  nlinarith [Real.sqrt_nonneg γ]

theorem γ_le : γ ≤ δ / 1000 := (γ_le_sqrt hC).trans (sqrt_γ_le hC)

theorem r_div_le : r / ρ ≤ γ * ρ / 1000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  have := hC.r_le
  nlinarith

theorem r_le : r ≤ δ / 10 ^ 6 := by
  have h1 := hC.r_le
  have h2 := γ_le hC
  have h3 := ρ_le_eighth hC
  have h5 : ρ ^ 2 ≤ 1 := by nlinarith [hC.ρ_pos]
  have h4 : γ * ρ ^ 2 ≤ γ := mul_le_of_le_one_right hC.γ_pos.le h5
  linarith

/-- The common bound `δ κ γ ρ² / 10⁴` of `d`, `η`, `ξ` is at most `δ / 10⁶`. -/
theorem bound_le : δ * κ * γ * ρ ^ 2 / 10000 ≤ δ / 10 ^ 6 := by
  have h1 := hC.κ_le
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ^ 2 ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have h5 : κ * (γ * ρ ^ 2) ≤ 1 / 100 := by nlinarith [hC.κ_pos, hC.γ_pos, hC.ρ_pos]
  have h6 : δ * (κ * (γ * ρ ^ 2)) ≤ δ / 100 := by nlinarith [hC.δ_pos]
  have : δ * κ * γ * ρ ^ 2 = δ * (κ * (γ * ρ ^ 2)) := by ring
  rw [this]
  linarith

theorem ξ_le : ξ ≤ δ / 10 ^ 6 := hC.ξ_le.trans (bound_le hC)

theorem η_le : η ≤ δ / 10 ^ 6 := hC.η_le.trans (bound_le hC)

theorem d_le : d ≤ δ / 10 ^ 6 := hC.d_le.trans (bound_le hC)

theorem η_div_le : η / ρ ≤ δ * κ * γ * ρ / 10000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  have := hC.η_le
  nlinarith

theorem η_div_le' : η / ρ ≤ δ / 10 ^ 6 := by
  refine (η_div_le hC).trans ?_
  have h1 := hC.κ_le
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have h5 : κ * (γ * ρ) ≤ 1 / 100 := by nlinarith [hC.κ_pos, hC.γ_pos, hC.ρ_pos]
  have h6 : δ * (κ * (γ * ρ)) ≤ δ / 100 := by nlinarith [hC.δ_pos]
  have : δ * κ * γ * ρ = δ * (κ * (γ * ρ)) := by ring
  rw [this]
  linarith

theorem exp_le : Real.exp (2 * ξ) ≤ 1 + 4 * ξ := by
  have hξ := hC.ξ_pos
  have hξ' : ξ ≤ 1 / 8 := by linarith [ξ_le hC, δ_le hC]
  have h1 := exp_neg_ge ξ
  have h2 : Real.exp (2 * ξ) * Real.exp (-(2 * ξ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : 0 < Real.exp (2 * ξ) := Real.exp_pos _
  have h4 : Real.exp (2 * ξ) * (1 - 2 * ξ) ≤ 1 := by nlinarith
  nlinarith

theorem one_le_exp : 1 ≤ Real.exp (2 * ξ) := by
  have := Real.add_one_le_exp (2 * ξ)
  linarith [hC.ξ_pos]

theorem exp_neg_le_one : Real.exp (-(2 * ξ)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [hC.ξ_pos]

/-- `C² ≤ 1 + 3 δ`. -/
theorem C_sq_le : (1 + 11 / 10 * δ) ^ 2 ≤ 1 + 3 * δ := by
  have := δ_le hC
  nlinarith [hC.δ_pos]

/-- `τ = C² e^{2ξ} ≤ 1 + 4 δ`. -/
theorem τ_le : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 1 + 4 * δ := by
  have h1 := C_sq_le hC
  have h2 := exp_le hC
  have h3 := ξ_le hC
  have h4 := δ_le hC
  have h5 := hC.δ_pos
  have h6 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ (1 + 3 * δ) * (1 + 4 * ξ) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
  nlinarith [hC.ξ_pos]

theorem one_le_τ : 1 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) := by
  have h1 : 1 ≤ (1 + 11 / 10 * δ) ^ 2 := by nlinarith [hC.δ_pos]
  have h2 := one_le_exp hC
  nlinarith

/-- `C τ ≤ 1 + 6 δ`. -/
theorem C_mul_τ_le :
    (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤ 1 + 6 * δ := by
  have h1 := τ_le hC
  have h4 := δ_le hC
  have h5 := hC.δ_pos
  have h6 : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤
      (1 + 11 / 10 * δ) * (1 + 4 * δ) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

end Basic

/-! ### The selection (§11.1) and one lifted side (§11.2) -/

section Old

variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC

/-- `τ = C² e^{2ξ} ≤ 1 + s`, so `‖T‖_N ≤ 1 + s`. -/
theorem τ_le_one_add : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 1 + s := by
  linarith [τ_le hC, δ_le_s hC, hC.s_pos]

theorem selection_lt : (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s) < Real.exp (-ξ) := by
  have h1 := C_sq_le hC
  have h2 := exp_neg_ge ξ
  have h3 := δ_le_s hC
  have h4 := ξ_le hC
  have hs := s_le_sixteenth hC
  have h5 : (1 + 11 / 10 * δ) ^ 2 * (1 - s) < Real.exp (-(2 * ξ)) := by
    have : (1 + 11 / 10 * δ) ^ 2 * (1 - s) ≤ (1 + 3 * δ) * (1 - s) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith [hC.s_pos, hC.δ_pos, hC.ξ_pos]
  calc (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s)
      = (1 + 11 / 10 * δ) ^ 2 * (1 - s) * Real.exp ξ := by ring
    _ < Real.exp (-(2 * ξ)) * Real.exp ξ := mul_lt_mul_of_pos_right h5 (Real.exp_pos ξ)
    _ = Real.exp (-ξ) := by rw [← Real.exp_add]; ring_nf

theorem selection_le : (1 + 11 / 10 * δ) * (1 - 4 * θ) ≤ 1 - 3 * θ := by
  have := δ_le_θ hC
  nlinarith [hC.δ_pos, hC.θ_le, hC.θ_pos]

theorem old_le : 1 - s ≤ (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) := by
  rw [le_inv_mul_iff₀ (by linarith [hC.δ_pos])]
  have := exp_neg_ge ξ
  have := δ_le_s hC
  have := ξ_le hC
  nlinarith [hC.δ_pos, hC.s_pos]

theorem old_lt :
    ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) +
        (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) <
      (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) := by
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hE := exp_le hC
  have he := exp_neg_ge ξ
  have hξ := ξ_le hC
  have hξ0 := hC.ξ_pos
  have hsq : δ ^ 2 ≤ δ / 1000 := by nlinarith
  have hcube : δ ^ 3 ≤ δ / 10 ^ 6 := by nlinarith
  have hinv1 : ((1 + 9 / 10 * δ) ^ 2)⁻¹ ≤ 1 - 17 / 10 * δ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 - 17 / 10 * δ) * (1 + 9 / 10 * δ) ^ 2 =
        1 + δ / 10 - 9 / 4 * δ ^ 2 - 1377 / 1000 * δ ^ 3 := by ring
    rw [this]
    linarith
  have hinv2 : 1 - 11 / 10 * δ ≤ (1 + 11 / 10 * δ)⁻¹ := by
    have := (le_inv_mul_iff₀ (show (0 : ℝ) < 1 + 11 / 10 * δ by linarith)
      (a := 1 - 11 / 10 * δ) (b := 1)).2 (by nlinarith)
    rwa [mul_one] at this
  have h1 : ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) ≤ (1 - 17 / 10 * δ) * (1 + 4 * ξ) :=
    mul_le_mul hinv1 hE (Real.exp_pos _).le (by linarith)
  have h2 : (1 - 11 / 10 * δ) * (1 - 2 * ξ) ≤ (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) :=
    mul_le_mul hinv2 he (by linarith) (inv_nonneg.2 (by linarith))
  have h3 : 6 * η / ρ + 3 * d ≤ 9 * δ / 10 ^ 6 := by
    have := η_div_le' hC
    have := d_le hC
    have : 6 * η / ρ = 6 * (η / ρ) := by ring
    linarith
  have h4 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    linarith [τ_le hC]
  have h5 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have h6 : (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) ≤ 9 * δ / 10 ^ 6 * 3 :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith

end Old

/-! ### Both sides lifted (§11.4–§11.7) -/

section New

variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC

theorem bound_le_γρ : δ * κ * γ * ρ ^ 2 / 10000 ≤ γ * ρ / 10 ^ 8 := by
  have h1 := hC.κ_le
  have h2 := δ_le hC
  have h3 := ρ_le_eighth hC
  have h4 : δ * κ * ρ ≤ 1 / 10 ^ 4 := by
    have : δ * κ ≤ 1 / 1000 * (1 / 100) :=
      mul_le_mul h2 h1 hC.κ_pos.le (by norm_num)
    nlinarith [hC.ρ_pos, mul_pos hC.δ_pos hC.κ_pos]
  have : δ * κ * γ * ρ ^ 2 = (γ * ρ) * (δ * κ * ρ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.γ_pos hC.ρ_pos).le
  linarith

theorem η_div_le_γρ : η / ρ ≤ γ * ρ / 10 ^ 8 := by
  refine (η_div_le hC).trans ?_
  have h1 := hC.κ_le
  have h2 := δ_le hC
  have h4 : δ * κ ≤ 1 / 10 ^ 4 := by
    have : δ * κ ≤ 1 / 1000 * (1 / 100) :=
      mul_le_mul h2 h1 hC.κ_pos.le (by norm_num)
    linarith
  have : δ * κ * γ * ρ = (γ * ρ) * (δ * κ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.γ_pos hC.ρ_pos).le
  linarith

theorem bound_le_δκ : δ * κ * γ * ρ ^ 2 / 10000 ≤ δ * κ / 10000 := by
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ^ 2 ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have : δ * κ * γ * ρ ^ 2 = (δ * κ) * (γ * ρ ^ 2) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.δ_pos hC.κ_pos).le
  linarith

theorem η_div_le_δκ : η / ρ ≤ δ * κ / 10000 := by
  refine (η_div_le hC).trans ?_
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have : δ * κ * γ * ρ = (δ * κ) * (γ * ρ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.δ_pos hC.κ_pos).le
  linarith

/-- Case (a) (§11.4). -/
theorem bdd_lt :
    (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) *
      (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ))) < Real.exp (-(2 * ξ)) := by
  have hCτ := C_mul_τ_le hC
  have hδθ := δ_le_θ hC
  have hr := r_le hC
  have hr0 := hC.r_pos
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hθ := hC.θ_le
  have hθ0 := hC.θ_pos
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hR : (1 + δ) * (r + 3 * Real.sqrt γ) ≤ 2 * (δ / 10 ^ 6 + 3 * (δ / 1000)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have hR0 : 0 ≤ (1 + δ) * (r + 3 * Real.sqrt γ) := by positivity
  have hX0 : 0 ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := by linarith
  have hX : 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) ≤ 1 - 2 * θ := by linarith
  calc (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) *
        (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ)))
      = (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) *
        (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ)) := by ring
    _ ≤ (1 + 6 * δ) * (1 - 2 * θ) := mul_le_mul hCτ hX hX0 (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith

/-- Case (b), primal side later (§11.5). -/
theorem lt_lt :
    (1 + δ) * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) +
      (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
        3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) <
      Real.exp (-(2 * ξ)) := by
  have hCτ := C_mul_τ_le hC
  have hCτ0 : 0 ≤ (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) := by
    have := hC.δ_pos
    positivity
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hη := η_le hC
  have hηρ := η_div_le' hC
  have hr := r_le hC
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hsmall : η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ ≤ δ / 50 := by
    have : 2 / ρ * η = 2 * (η / ρ) := by ring
    linarith
  have hsmall0 : 0 ≤ η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ := by
    have := hC.η_pos
    have := hC.r_pos
    positivity
  have i1 : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) ≤
      (1 + 6 * δ) * (1 - ρ) := mul_le_mul_of_nonneg_right hCτ (by linarith)
  have i2 : (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) ≤ 2 * (δ / 50) :=
    mul_le_mul (by linarith) hsmall hsmall0 (by norm_num)
  have i3 : 3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      3 * (δ / 1000) * 2 := mul_le_mul (by linarith) (by linarith) hCτ0 (by positivity)
  have hIn : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) +
      (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
        3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      1 - ρ + 7 * δ := by nlinarith
  calc _ ≤ (1 + δ) * (1 - ρ + 7 * δ) := mul_le_mul_of_nonneg_left hIn (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith

/-- Case (b'), dual side later (§11.5). -/
theorem gt_lt :
    (1 + δ) * ((1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) +
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
        6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ))) <
      Real.exp (-(2 * ξ)) := by
  have hCτ' := C_mul_τ_le hC
  have hCτ : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ) ≤ 1 + 6 * δ := by
    linarith [mul_comm ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) (1 + 11 / 10 * δ)]
  have hCτ0 : 0 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ) := by
    have := hC.δ_pos
    positivity
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hηρ := η_div_le' hC
  have hrρ := r_div_le hC
  have hγ := γ_le hC
  have hsqρ := sqrt_γ_div_le hC
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hγρ : γ * ρ / 1000 ≤ δ / 10 ^ 6 := by
    have : γ * ρ ≤ γ := mul_le_of_le_one_right hC.γ_pos.le (by linarith)
    linarith
  have hsmall : 2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) ≤ δ / 40 := by
    have e1 : 2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) =
        (1 + δ) * (2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ))) := by
      field_simp
    rw [e1]
    have h0 : 0 ≤ 2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ)) := by
      have := hC.η_pos
      have := hC.r_pos
      positivity
    have h1 : 2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ)) ≤ δ / 80 := by linarith
    calc _ ≤ 2 * (δ / 80) := mul_le_mul (by linarith) h1 h0 (by norm_num)
      _ = δ / 40 := by ring
  have i1 : (1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      (1 - ρ) * (1 + 6 * δ) := mul_le_mul_of_nonneg_left hCτ (by linarith)
  have i3 : 6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      6 * (δ / 1000) * 2 := mul_le_mul (by linarith) (by linarith) hCτ0 (by positivity)
  have hIn : (1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) +
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
        6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      1 - ρ + 7 * δ := by nlinarith
  calc _ ≤ (1 + δ) * (1 - ρ + 7 * δ) := mul_le_mul_of_nonneg_left hIn (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith

/-- `(1 + δ)² τ ≤ 1 + 8 δ`. -/
theorem sq_mul_τ_le :
    (1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤ 1 + 8 * δ := by
  have hτ := τ_le hC
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have h1 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h2 : (1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤
      (1 + 3 * δ) * (1 + 4 * δ) := mul_le_mul h1 hτ (by positivity) (by linarith)
  nlinarith

/-- Case (c), distinct residuals (§11.7). -/
theorem ne_lt :
    (1 + δ) ^ 2 * (3 * γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) +
      (1 + γ) * (1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) + 14 * η / ρ +
        21 * r / ρ) < Real.exp (-(2 * ξ)) := by
  have hτ := τ_le hC
  have hτ1 := one_le_τ hC
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hηρ := η_div_le' hC
  have hrρ := r_div_le hC
  have hγ := γ_le hC
  have hγ0 := hC.γ_pos
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hγρ : γ * ρ / 1000 ≤ δ / 10 ^ 6 := by
    have : γ * ρ ≤ γ := mul_le_of_le_one_right hC.γ_pos.le (by linarith)
    linarith
  have h1 : 3 * γ + (1 + γ) * (1 - ρ) ^ 2 ≤ 1 - ρ + 4 * γ := by nlinarith
  have h2 : 0 ≤ 3 * γ + (1 + γ) * (1 - ρ) ^ 2 := by positivity
  have h3 : ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (3 * γ + (1 + γ) * (1 - ρ) ^ 2) ≤
      (1 + 4 * δ) * (1 - ρ + 4 * γ) := mul_le_mul hτ h1 h2 (by linarith)
  have h4 : 14 * η / ρ + 21 * r / ρ ≤ δ / 1000 := by
    have : 14 * η / ρ + 21 * r / ρ = 14 * (η / ρ) + 21 * (r / ρ) := by ring
    linarith
  have hIn : 3 * γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) +
      (1 + γ) * (1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) + 14 * η / ρ +
        21 * r / ρ ≤ 1 - ρ + 6 * δ := by nlinarith
  have h5 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have hIn0 : 0 ≤ 1 - ρ + 6 * δ := by linarith
  calc _ ≤ (1 + 3 * δ) * (1 - ρ + 6 * δ) := mul_le_mul h5 hIn (by
        have := hC.η_pos
        have := hC.r_pos
        have := one_le_τ hC
        positivity) (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith

/-- The uniform bound of case (c), equal residuals and `ℓ ≠ ℓ'` (§11.7). -/
theorem pos_le {t : ℝ} (ht1 : 1 - 2 * γ ≤ t) (ht2 : t ≤ 1 - γ) :
    t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) +
      (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) ≤
    Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) := by
  have hE := one_le_exp hC
  have hδ := hC.δ_pos
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hγ := γ_le hC
  have hδ1 := δ_le hC
  have hγ0 := hC.γ_pos
  have hQ1 : 0 ≤ (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hQ2 : (1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      1 - ρ := by
    have h1 := sq_mul_τ_le hC
    have h2 : (1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) =
        ((1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) * (1 - ρ) ^ 2 := by ring
    rw [h2]
    have h3 : ((1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) * (1 - ρ) ^ 2 ≤
        (1 + 8 * δ) * (1 - ρ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h4 : (1 + 8 * δ) * (1 - ρ) ≤ 1 := by nlinarith
    nlinarith
  have ht0 : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := by linarith
  have i1 : t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) ≤
      t * Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    nlinarith
  have i2 : (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 *
      Real.exp (2 * ξ)))) ≤ (1 - t) * (1 - ρ) := mul_le_mul_of_nonneg_left hQ2 (by linarith)
  have i3 : t * Real.exp (2 * ξ) + (1 - t) * (1 - ρ) ≤ Real.exp (2 * ξ) - γ * ρ := by
    nlinarith
  linarith

/-- The uniform bound of `pos_le` is below `e^{-2ξ}`. -/
theorem pos_lt :
    Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) < Real.exp (-(2 * ξ)) := by
  have hE := exp_le hC
  have he := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hγρ0 : 0 < γ * ρ := mul_pos hC.γ_pos hC.ρ_pos
  have hb := bound_le_γρ hC
  have hηρ := η_div_le_γρ hC
  have hrρ := r_div_le hC
  have hd : d ≤ γ * ρ / 10 ^ 8 := hC.d_le.trans hb
  have hξ : ξ ≤ γ * ρ / 10 ^ 8 := hC.ξ_le.trans hb
  have hτE : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    have := τ_le hC
    have := ξ_le hC
    linarith
  have h1 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
  have h2 : 6 * η / ρ + 3 * d ≤ 9 * (γ * ρ / 10 ^ 8) := by
    have : 6 * η / ρ = 6 * (η / ρ) := by ring
    linarith
  have h20 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have h3 : (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) ≤
      9 * (γ * ρ / 10 ^ 8) * 3 := mul_le_mul h2 hτE (by positivity) (by positivity)
  have h4 : (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) ≤
      2 * (9 * (γ * ρ / 10 ^ 8) * 3) := mul_le_mul h1 h3 (by positivity) (by norm_num)
  have h5 : 14 * η / ρ + 21 * r / ρ ≤ 14 * (γ * ρ / 10 ^ 8) + 21 * (γ * ρ / 1000) := by
    have : 14 * η / ρ + 21 * r / ρ = 14 * (η / ρ) + 21 * (r / ρ) := by ring
    linarith
  have h50 : 0 ≤ 14 * η / ρ + 21 * r / ρ := by
    have := hC.η_pos
    have := hC.r_pos
    have := hC.ρ_pos
    positivity
  have h6 : (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) ≤
      2 * (14 * (γ * ρ / 10 ^ 8) + 21 * (γ * ρ / 1000)) :=
    mul_le_mul h1 h5 h50 (by norm_num)
  linarith

/-- Case (c), equal lifts: the local test (2) applies to the limit parameter. -/
theorem zero_le {W : ℝ} (h : Real.exp (-(2 * ξ)) ≤ (1 + δ) ^ 2 * (W + 14 * η / ρ)) :
    1 - s ≤ W := by
  by_contra hW
  push Not at hW
  have he := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδs := δ_le_s hC
  have hηρ := η_div_le' hC
  have hξ := ξ_le hC
  have hs := s_le_sixteenth hC
  have h1 : (1 + δ) ^ 2 * (W + 14 * η / ρ) < (1 + δ) ^ 2 * (1 - s + 14 * η / ρ) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have h2 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h3 : 14 * η / ρ ≤ 14 * (δ / 10 ^ 6) := by
    have : 14 * η / ρ = 14 * (η / ρ) := by ring
    linarith
  have h30 : 0 ≤ 14 * η / ρ := by
    have := hC.η_pos
    have := hC.ρ_pos
    positivity
  have h4 : (1 + δ) ^ 2 * (1 - s + 14 * η / ρ) ≤ (1 + 3 * δ) * (1 - s + 14 * (δ / 10 ^ 6)) :=
    mul_le_mul h2 (by linarith) (by linarith) (by linarith)
  nlinarith

/-- Case (c), equal lifts: the drop and the gain at the limit parameter are incompatible with
large evaluations. -/
theorem zero_false {A Ā W : ℝ} (hA1 : 1 + 9 / 10 * δ ≤ A) (hA2 : A ≤ 1 + δ) (hĀ1 : 1 ≤ Ā)
    (hĀ : Ā ≤ A - δ * κ) (hW0 : 0 ≤ W)
    (hW : W ≤ (A ^ 2)⁻¹ * Real.exp (2 * ξ) + (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))
    (he : Real.exp (-(2 * ξ)) ≤ Ā ^ 2 * (W + 14 * η / ρ)) : False := by
  have hE := exp_le hC
  have he' := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hκ := hC.κ_pos
  have hκ1 := hC.κ_le
  have hδκ : 0 < δ * κ := mul_pos hδ hκ
  have hδκ1 : δ * κ ≤ 1 / 1000 := by nlinarith
  have hb := bound_le_δκ hC
  have hηρ := η_div_le_δκ hC
  have hd : d ≤ δ * κ / 10000 := hC.d_le.trans hb
  have hξ : ξ ≤ δ * κ / 10000 := hC.ξ_le.trans hb
  have hA0 : 0 < A := by linarith
  have hτE : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    have := τ_le hC
    have := ξ_le hC
    linarith
  set err := (6 * η / ρ + 3 * d) *
    ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) with herrdef
  have herr : err ≤ (6 * (δ * κ / 10000) + 3 * (δ * κ / 10000)) * 3 := by
    have h1 : 6 * η / ρ + 3 * d ≤ 6 * (δ * κ / 10000) + 3 * (δ * κ / 10000) := by
      have : 6 * η / ρ = 6 * (η / ρ) := by ring
      linarith
    have h0 : 0 ≤ 6 * η / ρ + 3 * d := by
      have := hC.η_pos
      have := hC.d_pos
      have := hC.ρ_pos
      positivity
    exact mul_le_mul h1 hτE (by positivity) (by positivity)
  have herr0 : 0 ≤ err := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    rw [herrdef]
    positivity
  have h14 : 0 ≤ 14 * η / ρ := by
    have := hC.η_pos
    have := hC.ρ_pos
    positivity
  have h14' : 14 * η / ρ ≤ 14 * (δ * κ / 10000) := by
    rw [mul_div_assoc]
    linarith
  -- `(A - δκ)² ≤ (1 - δκ / 2) A²`
  have hpos : 0 ≤ 2 * A - A ^ 2 / 2 - δ * κ := by nlinarith
  have hsq : (A - δ * κ) ^ 2 ≤ (1 - δ * κ / 2) * A ^ 2 := by
    nlinarith [mul_nonneg hδκ.le hpos]
  have hsq' : (A - δ * κ) ^ 2 * (A ^ 2)⁻¹ ≤ 1 - δ * κ / 2 := by
    have := mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 (sq_nonneg A))
    calc (A - δ * κ) ^ 2 * (A ^ 2)⁻¹ ≤ (1 - δ * κ / 2) * A ^ 2 * (A ^ 2)⁻¹ := this
      _ = 1 - δ * κ / 2 := by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hĀsq : Ā ^ 2 ≤ (A - δ * κ) ^ 2 := pow_le_pow_left₀ (by linarith) hĀ 2
  have hAδκ : (A - δ * κ) ^ 2 ≤ 2 := by nlinarith
  have h1 : Ā ^ 2 * (W + 14 * η / ρ) ≤ (A - δ * κ) ^ 2 * (W + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_right hĀsq (by linarith)
  have h2 : (A - δ * κ) ^ 2 * (W + 14 * η / ρ) ≤
      (A - δ * κ) ^ 2 * ((A ^ 2)⁻¹ * Real.exp (2 * ξ) + err + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 : (A - δ * κ) ^ 2 * ((A ^ 2)⁻¹ * Real.exp (2 * ξ) + err + 14 * η / ρ) =
      ((A - δ * κ) ^ 2 * (A ^ 2)⁻¹) * Real.exp (2 * ξ) +
        (A - δ * κ) ^ 2 * (err + 14 * η / ρ) := by ring
  have h4 : ((A - δ * κ) ^ 2 * (A ^ 2)⁻¹) * Real.exp (2 * ξ) ≤
      (1 - δ * κ / 2) * Real.exp (2 * ξ) :=
    mul_le_mul_of_nonneg_right hsq' (Real.exp_pos _).le
  have h5 : (A - δ * κ) ^ 2 * (err + 14 * η / ρ) ≤ 2 * (err + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_right hAδκ (by linarith)
  have h6 : (1 - δ * κ / 2) * Real.exp (2 * ξ) ≤ (1 - δ * κ / 2) * (1 + 4 * ξ) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h7 : (1 - δ * κ / 2) * (1 + 4 * ξ) ≤ 1 + 4 * ξ - δ * κ / 2 := by
    nlinarith [mul_nonneg hδκ.le hC.ξ_pos.le]
  have hfin : Real.exp (-(2 * ξ)) ≤ 1 + 4 * ξ - δ * κ / 2 + 2 * (err + 14 * η / ρ) := by
    linarith
  linarith

end New

end Exclusion

end NormAttainment
