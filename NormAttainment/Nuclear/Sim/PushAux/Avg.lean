module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Uniform averages of real functions (helpers for the pushout files)

Elementary properties of `avg` on a finite type for real-valued functions: additivity,
monotonicity, constants, scalar factors and nonnegativity. Each is a one-line consequence of the
definition `avg f = |Ω|⁻¹ • ∑ f`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Sim.PushAux

variable {Ω : Type*} [Fintype Ω]

theorem avg_add (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, mul_add]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  simp [avg, Finset.card_univ]

theorem avg_mul_left (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  simp only [avg, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem avg_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ avg f := by
  simp only [avg, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ => h ω)

theorem radNorm_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (x : Fin n → X) : 0 ≤ radNorm x :=
  avg_nonneg fun _ => norm_nonneg _

/-- If `X ≤ (a + δ)(c + δ)` for every `δ > 0`, then `X ≤ a c` (take
`δ = min(1, ε / (a + c + 1))`). -/
theorem le_mul_of_forall_pos {X a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ δ > 0, X ≤ (a + δ) * (c + δ)) : X ≤ a * c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < min 1 (ε / (a + c + 1)) := lt_min one_pos (by positivity)
  have h1 : min 1 (ε / (a + c + 1)) ≤ 1 := min_le_left _ _
  have h2 : min 1 (ε / (a + c + 1)) * (a + c + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
  nlinarith [h _ hδ]

end NormAttainment.Nuclear.Sim.PushAux
