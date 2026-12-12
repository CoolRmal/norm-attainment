module

public import NormAttainment.Renorming.Norms.Basic

/-!
# The complete metric space of equivalent norms

The distance of two equivalent norms is `d(N, M) = sup_{x ≠ 0} |log (N x / M x)|`. It is realised
by the isometric embedding `N ↦ N.logRatio` into the bounded continuous functions on `E \ {0}`,
`x ↦ log (N x / ‖x‖)`; its range is closed, so the space of equivalent norms is complete and hence
a Baire space.

## Main API

* `EquivNorm.dist_le_iff`: `d(N, M) ≤ t ↔ ∀ x, N x ≤ exp t * M x ∧ M x ≤ exp t * N x` (`0 ≤ t`).
* `EquivNorm.le_exp_dist_mul`: `N x ≤ exp (d(N, M)) * M x`.
* `EquivNorm.le_exp_mul_of_dist_le`, `EquivNorm.le_exp_mul_of_dist_lt`.
* `EquivNorm.dist_le_log_of_le`: `M ≤ N ≤ K M` gives `d(N, M) ≤ log K`.
* `EquivNorm.le_two_mul_of_dist_ref_lt_log_two`: norms in the ball of radius `log 2` about the
  given norm are within a factor `2` of it.
* instances `MetricSpace`, `CompleteSpace`, `BaireSpace`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace NormAttainment

/-- For positive reals, `|log a - log b| ≤ t` iff `a ≤ exp t * b` and `b ≤ exp t * a`. -/
theorem abs_log_sub_log_le_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ t ↔ a ≤ exp t * b ∧ b ≤ exp t * a := by
  rw [abs_sub_le_iff]
  have h1 : log a - log b ≤ t ↔ a ≤ exp t * b := by
    rw [sub_le_iff_le_add, ← log_exp t, ← log_mul (exp_pos t).ne' hb.ne',
      log_le_log_iff ha (mul_pos (exp_pos t) hb), log_exp]
  have h2 : log b - log a ≤ t ↔ b ≤ exp t * a := by
    rw [sub_le_iff_le_add, ← log_exp t, ← log_mul (exp_pos t).ne' ha.ne',
      log_le_log_iff hb (mul_pos (exp_pos t) ha), log_exp]
  rw [h1, h2]

namespace EquivNorm

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem ratio_mem (N : EquivNorm 𝕜 E) {x : E} (hx : x ≠ 0) :
    N.lower ≤ N x / ‖x‖ ∧ N x / ‖x‖ ≤ N.upper := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact ⟨(le_div_iff₀ hn).2 (N.lower_mul_le x), (div_le_iff₀ hn).2 (N.le_upper_mul x)⟩

theorem ratio_pos (N : EquivNorm 𝕜 E) {x : E} (hx : x ≠ 0) : 0 < N x / ‖x‖ :=
  div_pos (N.pos_of_ne_zero hx) (norm_pos_iff.2 hx)

/-- The bounded continuous function `x ↦ log (N x / ‖x‖)` on `E \ {0}`. -/
def logRatio (N : EquivNorm 𝕜 E) : BoundedContinuousFunction {x : E // x ≠ 0} ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => log (N x / ‖(x : E)‖))
    (by
      refine continuousOn_log.comp_continuous
        ((N.continuous.comp continuous_subtypeVal).div
          (continuous_norm.comp continuous_subtypeVal) fun x => norm_ne_zero_iff.2 x.2)
        fun x => ?_
      exact (N.ratio_pos x.2).ne')
    (max |log N.lower| |log N.upper|)
    (by
      intro x
      have h := N.ratio_mem x.2
      rw [Real.norm_eq_abs, abs_le]
      have h1 := log_le_log N.lower_pos h.1
      have h2 := log_le_log (N.ratio_pos x.2) h.2
      constructor
      · have := neg_abs_le (log N.lower)
        have := le_max_left |log N.lower| |log N.upper|
        linarith
      · have := le_abs_self (log N.upper)
        have := le_max_right |log N.lower| |log N.upper|
        linarith)

theorem logRatio_apply (N : EquivNorm 𝕜 E) (x : {x : E // x ≠ 0}) :
    N.logRatio x = log (N x / ‖(x : E)‖) := rfl

theorem logRatio_injective : Function.Injective (logRatio : EquivNorm 𝕜 E → _) := by
  intro N M h
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have := congrArg (fun g => g ⟨x, hx⟩) h
  simp only [logRatio_apply] at this
  have h' := log_injOn_pos (Set.mem_Ioi.2 (N.ratio_pos hx)) (Set.mem_Ioi.2 (M.ratio_pos hx)) this
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp at h'
  exact h'

/-- The metric `d(N, M) = sup_{x ≠ 0} |log (N x / M x)|`. -/
instance : MetricSpace (EquivNorm 𝕜 E) :=
  MetricSpace.induced logRatio logRatio_injective inferInstance

theorem dist_def (N M : EquivNorm 𝕜 E) : dist N M = dist N.logRatio M.logRatio := rfl

theorem isometry_logRatio : Isometry (logRatio : EquivNorm 𝕜 E → _) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- The basic estimate behind the metric: `d(N, M) ≤ t` iff `N ≤ exp t * M` and `M ≤ exp t * N`
pointwise. -/
theorem dist_le_iff {N M : EquivNorm 𝕜 E} {t : ℝ} (ht : 0 ≤ t) :
    dist N M ≤ t ↔ ∀ x, N x ≤ exp t * M x ∧ M x ≤ exp t * N x := by
  rw [dist_def, BoundedContinuousFunction.dist_le ht]
  constructor
  · intro h x
    by_cases hx : x = 0
    · simp [hx]
    have := h ⟨x, hx⟩
    rw [Real.dist_eq, logRatio_apply, logRatio_apply,
      log_div (N.pos_of_ne_zero hx).ne' (norm_ne_zero_iff.2 hx),
      log_div (M.pos_of_ne_zero hx).ne' (norm_ne_zero_iff.2 hx), sub_sub_sub_cancel_right] at this
    exact (abs_log_sub_log_le_iff (N.pos_of_ne_zero hx) (M.pos_of_ne_zero hx)).1 this
  · intro h x
    rw [Real.dist_eq, logRatio_apply, logRatio_apply,
      log_div (N.pos_of_ne_zero x.2).ne' (norm_ne_zero_iff.2 x.2),
      log_div (M.pos_of_ne_zero x.2).ne' (norm_ne_zero_iff.2 x.2), sub_sub_sub_cancel_right]
    exact (abs_log_sub_log_le_iff (N.pos_of_ne_zero x.2) (M.pos_of_ne_zero x.2)).2 (h x)

theorem le_exp_dist_mul (N M : EquivNorm 𝕜 E) (x : E) : N x ≤ exp (dist N M) * M x :=
  ((dist_le_iff dist_nonneg).1 le_rfl x).1

theorem le_exp_mul_of_dist_le {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M ≤ t) (x : E) :
    N x ≤ exp t * M x :=
  (N.le_exp_dist_mul M x).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 h) (M.nonneg x))

theorem le_exp_mul_of_dist_le' {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M ≤ t) (x : E) :
    M x ≤ exp t * N x :=
  le_exp_mul_of_dist_le (by rwa [dist_comm]) x

theorem le_exp_mul_of_dist_lt {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M < t) (x : E) :
    N x ≤ exp t * M x :=
  le_exp_mul_of_dist_le h.le x

theorem le_exp_mul_of_dist_lt' {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M < t) (x : E) :
    M x ≤ exp t * N x :=
  le_exp_mul_of_dist_le' h.le x

/-- If `M ≤ N ≤ K M` pointwise then `d(N, M) ≤ log K`. -/
theorem dist_le_log_of_le {N M : EquivNorm 𝕜 E} {K : ℝ} (hK : 1 ≤ K) (h₁ : ∀ x, M x ≤ N x)
    (h₂ : ∀ x, N x ≤ K * M x) : dist N M ≤ log K := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  rw [dist_le_iff (log_nonneg hK), exp_log hK0]
  intro x
  refine ⟨h₂ x, (h₁ x).trans ?_⟩
  exact le_mul_of_one_le_left (N.nonneg x) hK

/-! ### Completeness -/

theorem isClosed_range_logRatio : IsClosed (Set.range (logRatio : EquivNorm 𝕜 E → _)) := by
  classical
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨Ns, hNs, hlim⟩ := mem_closure_iff_seq_limit.1 hg
  choose N hN using hNs
  -- pointwise limits
  set p : E → ℝ := fun x => if hx : x = 0 then 0 else ‖x‖ * exp (g ⟨x, hx⟩) with hp
  have hpt : ∀ x, Tendsto (fun n => N n x) atTop (𝓝 (p x)) := by
    intro x
    by_cases hx : x = 0
    · simp [hp, hx]
    have h1 : Tendsto (fun n => Ns n ⟨x, hx⟩) atTop (𝓝 (g ⟨x, hx⟩)) :=
      ((BoundedContinuousFunction.lipschitz_eval_const
        (⟨x, hx⟩ : {x : E // x ≠ 0})).continuous.tendsto g).comp hlim
    have h2 : Tendsto (fun n => ‖x‖ * exp (Ns n ⟨x, hx⟩)) atTop (𝓝 (‖x‖ * exp (g ⟨x, hx⟩))) :=
      ((continuous_exp.tendsto _).comp h1).const_mul _
    have h3 : ∀ n, ‖x‖ * exp (Ns n ⟨x, hx⟩) = N n x := by
      intro n
      rw [← hN n, logRatio_apply, exp_log ((N n).ratio_pos hx)]
      field_simp
    simp only [h3] at h2
    simpa [hp, hx] using h2
  have hadd : ∀ x y, p (x + y) ≤ p x + p y := fun x y =>
    le_of_tendsto_of_tendsto' (hpt (x + y)) ((hpt x).add (hpt y))
      fun n => map_add_le_add (N n) x y
  have hsmul : ∀ (a : 𝕜) (x : E), p (a • x) = ‖a‖ * p x := fun a x =>
    tendsto_nhds_unique (hpt (a • x)) (by
      simpa only [map_smul_eq_mul] using (hpt x).const_mul ‖a‖)
  let P : Seminorm 𝕜 E := Seminorm.of p hadd hsmul
  have hP : ∀ x, P x = p x := fun x => rfl
  have hbound : ∀ x (hx : x ≠ 0), |g ⟨x, hx⟩| ≤ ‖g‖ := fun x hx => by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨x, hx⟩
  have hlow : ∀ x, exp (-‖g‖) * ‖x‖ ≤ P x := by
    intro x
    by_cases hx : x = 0
    · simp [P, hp, hx]
    rw [hP]
    simp only [hp, hx, dite_false]
    rw [mul_comm]
    have h1 := neg_abs_le (g ⟨x, hx⟩)
    have h2 := hbound x hx
    have h3 : -‖g‖ ≤ g ⟨x, hx⟩ := by linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h3) (norm_nonneg x)
  have hup : ∀ x, P x ≤ exp ‖g‖ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [P, hp, hx]
    rw [hP]
    simp only [hp, hx, dite_false]
    have h1 := le_abs_self (g ⟨x, hx⟩)
    have h2 := hbound x hx
    have h3 : g ⟨x, hx⟩ ≤ ‖g‖ := by linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 h3) (norm_nonneg x)
  refine ⟨ofBounds P _ _ (exp_pos _) hlow hup, ?_⟩
  ext x
  rw [logRatio_apply, ofBounds_apply, hP]
  simp only [hp, x.2, dite_false]
  have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  rw [mul_div_assoc, mul_div_cancel₀ _ hn, log_exp]

instance : CompleteSpace (EquivNorm 𝕜 E) :=
  (completeSpace_iff_isComplete_range isometry_logRatio.isUniformInducing).2
    isClosed_range_logRatio.isComplete

example : BaireSpace (EquivNorm 𝕜 E) := inferInstance

/-- Norms at distance less than `log 2` from the given norm are within a factor `2` of it. -/
theorem le_two_mul_of_dist_ref_lt_log_two {N : EquivNorm 𝕜 E} (h : dist N (ref 𝕜 E) < log 2)
    (x : E) : N x ≤ 2 * ‖x‖ ∧ ‖x‖ ≤ 2 * N x := by
  have h1 := le_exp_mul_of_dist_lt h x
  have h2 := le_exp_mul_of_dist_lt' h x
  rw [exp_log two_pos, ref_apply] at h1 h2
  exact ⟨h1, h2⟩

end EquivNorm

end NormAttainment
