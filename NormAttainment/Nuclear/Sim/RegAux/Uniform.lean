module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Finite uniform probability spaces: averages, `L₁` and `L₂` norms

Helpers for Lemma `reg` (`Sim/Reg.lean`) and the moment functions (`Sim/Moments.lean`).
All probability spaces are finite types with the uniform law.

* The average over a product is the iterated average (`avg_prod`, `avg_prod_swap`), averages
  are invariant under equivalences (`avg_comp_equiv`), and a function of one factor has the
  average of that factor (`avg_fst`, `avg_snd`). The same holds for `l1Norm` and `l2Norm`.
* `l2Norm f = N^{-1/2} ‖f‖_{ℓ₂(Ω)}` (`l2Norm_eq`), which gives the triangle inequality
  (`l2Norm_add_le`); and `l1Norm f ≤ l2Norm f` (`l1Norm_le_l2Norm`, Cauchy–Schwarz against the
  constant `1`, i.e. `(∑ |f|)² ≤ N ∑ f²`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

/-! ### Averages -/

section Avg

variable {α β E : Type*} [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E]

theorem avg_prod (f : α × β → E) : avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, smul_sum,
    smul_smul]

theorem avg_comp_equiv (e : α ≃ β) (f : β → E) : avg (fun a => f (e a)) = avg f := by
  simp only [avg, Fintype.card_congr e, e.sum_comp]

theorem avg_prod_swap (f : α × β → E) : avg f = avg (fun b => avg (fun a => f (a, b))) := by
  rw [← avg_comp_equiv (Equiv.prodComm β α) f, avg_prod]
  rfl

theorem avg_const [Nonempty α] (c : E) : avg (fun _ : α => c) = c := by
  simp only [avg, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2
    Fintype.card_ne_zero), one_smul]

theorem avg_fst [Nonempty β] (f : α → E) : avg (fun p : α × β => f p.1) = avg f := by
  rw [avg_prod]
  simp only [avg_const]

theorem avg_snd [Nonempty α] (f : β → E) : avg (fun p : α × β => f p.2) = avg f := by
  rw [avg_prod]
  exact avg_const (α := α) (avg f)

theorem avg_add' (f g : α → E) : avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg, sum_add_distrib, smul_add]

theorem avg_neg' (f : α → E) : avg (fun a => -f a) = -avg f := by
  simp [avg, sum_neg_distrib]

theorem avg_sub' (f g : α → E) : avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg, sum_sub_distrib, smul_sub]

theorem avg_smul' (c : ℝ) (f : α → E) : avg (fun a => c • f a) = c • avg f := by
  simp [avg, ← smul_sum, smul_comm c]

theorem avg_sum' {ι : Type*} (s : Finset ι) (f : ι → α → E) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  simp [avg, smul_sum, sum_comm (s := s)]

theorem avg_zero' : avg (fun _ : α => (0 : E)) = 0 := by
  simp [avg]

end Avg

section Real

variable {α β : Type*} [Fintype α] [Fintype β]

theorem avg_mul_left (c : ℝ) (f : α → ℝ) : avg (fun a => c * f a) = c * avg f :=
  avg_smul' c f

theorem avg_mul_right (c : ℝ) (f : α → ℝ) : avg (fun a => f a * c) = avg f * c := by
  simp_rw [mul_comm _ c]
  exact avg_mul_left c f

theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h a) (by positivity)

theorem avg_nonneg' {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  simp only [avg, smul_eq_mul]
  exact mul_nonneg (by positivity) (sum_nonneg fun a _ => h a)

theorem avg_bool (f : Bool → ℝ) : avg f = (f true + f false) / 2 := by
  simp [avg, div_eq_inv_mul]

/-! ### The norms `l1Norm` and `l2Norm` -/

theorem l1Norm_nonneg (f : α → ℝ) : 0 ≤ l1Norm f :=
  avg_nonneg' fun _ => abs_nonneg _

theorem l2Norm_nonneg (f : α → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

theorem l2Norm_sq (f : α → ℝ) : l2Norm f ^ 2 = avg (fun a => f a ^ 2) :=
  Real.sq_sqrt (avg_nonneg' fun _ => sq_nonneg _)

theorem l1Norm_comp_equiv (e : α ≃ β) (f : β → ℝ) : l1Norm (fun a => f (e a)) = l1Norm f :=
  avg_comp_equiv e (fun b => |f b|)

theorem l2Norm_comp_equiv (e : α ≃ β) (f : β → ℝ) : l2Norm (fun a => f (e a)) = l2Norm f := by
  unfold l2Norm
  rw [avg_comp_equiv e (fun b => f b ^ 2)]

theorem l1Norm_fst [Nonempty β] (f : α → ℝ) : l1Norm (fun p : α × β => f p.1) = l1Norm f :=
  avg_fst (fun a => |f a|)

theorem l2Norm_fst [Nonempty β] (f : α → ℝ) : l2Norm (fun p : α × β => f p.1) = l2Norm f := by
  unfold l2Norm
  rw [avg_fst (fun a => f a ^ 2)]

theorem l1Norm_snd [Nonempty α] (f : β → ℝ) : l1Norm (fun p : α × β => f p.2) = l1Norm f :=
  avg_snd (fun b => |f b|)

theorem l2Norm_snd [Nonempty α] (f : β → ℝ) : l2Norm (fun p : α × β => f p.2) = l2Norm f := by
  unfold l2Norm
  rw [avg_snd (fun b => f b ^ 2)]

theorem l1Norm_add_le (f g : α → ℝ) : l1Norm (fun a => f a + g a) ≤ l1Norm f + l1Norm g := by
  unfold l1Norm
  rw [← avg_add']
  exact avg_mono fun a => abs_add_le _ _

theorem l1Norm_sub_le (f g : α → ℝ) : l1Norm (fun a => f a - g a) ≤ l1Norm f + l1Norm g := by
  unfold l1Norm
  rw [← avg_add']
  exact avg_mono fun a => abs_sub _ _

theorem l1Norm_mul_left (c : ℝ) (f : α → ℝ) : l1Norm (fun a => c * f a) = |c| * l1Norm f := by
  unfold l1Norm
  simp_rw [abs_mul]
  exact avg_mul_left _ _

theorem l2Norm_mul_left (c : ℝ) (f : α → ℝ) : l2Norm (fun a => c * f a) = |c| * l2Norm f := by
  unfold l2Norm
  simp_rw [mul_pow]
  rw [avg_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- `l2Norm f = N^{-1/2} ‖f‖_{ℓ₂}`. -/
theorem l2Norm_eq (f : α → ℝ) :
    l2Norm f = Real.sqrt ((Fintype.card α : ℝ)⁻¹) *
      ‖(WithLp.toLp 2 f : EuclideanSpace ℝ α)‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _))]
  unfold l2Norm avg
  simp [smul_eq_mul, Real.norm_eq_abs, sq_abs]

/-- The triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le (f g : α → ℝ) : l2Norm (fun a => f a + g a) ≤ l2Norm f + l2Norm g := by
  rw [l2Norm_eq, l2Norm_eq f, l2Norm_eq g, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  change ‖WithLp.toLp 2 (f + g)‖ ≤ _
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem l2Norm_sub_le (f g : α → ℝ) : l2Norm (fun a => f a - g a) ≤ l2Norm f + l2Norm g := by
  have h := l2Norm_add_le f (fun a => -g a)
  have hn : l2Norm (fun a => -g a) = l2Norm g := by
    have := l2Norm_mul_left (-1) g
    simpa using this
  simpa [sub_eq_add_neg, hn] using h

/-- `‖f‖_{L₁} ≤ ‖f‖_{L₂}` (Cauchy–Schwarz). -/
theorem l1Norm_le_l2Norm (f : α → ℝ) : l1Norm f ≤ l2Norm f := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  unfold l1Norm avg
  simp only [smul_eq_mul]
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := fun a => |f a|)
  simp only [card_univ, sq_abs] at hcs
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [mul_pow]
    calc N⁻¹ ^ 2 * (∑ a, |f a|) ^ 2 ≤ N⁻¹ ^ 2 * (N * ∑ a, f a ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = N⁻¹ * ∑ a, f a ^ 2 := by field_simp

theorem l2Norm_le_of_abs_le {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ a, |f a| ≤ M) :
    l2Norm f ≤ M := by
  unfold l2Norm
  rw [Real.sqrt_le_left hM]
  unfold avg
  simp only [smul_eq_mul]
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h1 : ∑ a, f a ^ 2 ≤ N * M ^ 2 := by
    calc ∑ a, f a ^ 2 ≤ ∑ _a : α, M ^ 2 :=
          sum_le_sum fun a _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2
      _ = N * M ^ 2 := by simp [N]
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · calc N⁻¹ * ∑ a, f a ^ 2 ≤ N⁻¹ * (N * M ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M ^ 2 := by field_simp

theorem l1Norm_le_of_abs_le {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ a, |f a| ≤ M) :
    l1Norm f ≤ M :=
  (l1Norm_le_l2Norm f).trans (l2Norm_le_of_abs_le hM h)

end Real

end NormAttainment.Nuclear.Sim.RegAux
