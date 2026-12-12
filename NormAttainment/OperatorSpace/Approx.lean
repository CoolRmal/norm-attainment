module

public import NormAttainment.OperatorSpace.Tensor

/-!
# Integrals of elementary tensors lie in `projTensor`

Step 4 of the proof in `PLAN.md`, in an abstract form. Let `ν` be a finite measure on a
measurable space `Ω`, and let `α : Ω → X`, `β : Ω → X*` take values in the closed unit balls, such
that the sets `{ω | ‖α ω - y‖ ≤ r}` and `{ω | ‖β ω - g‖ ≤ r}` are measurable. For separable `X`
and `X*` and every `ε > 0` there is `w ∈ projTensor 𝕜 X` with

  `‖∫ β ω (T (α ω)) dν - w T‖ ≤ ε (2 + ε) ‖T‖ ν(Ω)`

for every operator `T` for which the integrand is measurable.

Proof: choose sequences `y_k`, `g_l` that are `ε`-dense in the unit balls, and let `p ω` (resp.
`q ω`) be the first index `k` with `‖α ω - y_k‖ ≤ ε` (resp. `‖β ω - g_l‖ ≤ ε`). These are
measurable maps to `ℕ`; with the image measure `ν'` of `ν` under `(p, q)`, the functional
`w = ∑' (k, l), ν' {(k, l)} • ev y_k g_l` is an absolutely convergent series of elementary tensors,
and `w T = ∫ g_{q ω} (T y_{p ω}) dν` differs from `∫ β ω (T (α ω)) dν` by at most the uniform
bound `ε (2 + ε) ‖T‖` of the integrands, times `ν(Ω)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In a separable seminormed group, a sequence of points of norm `≤ 1 + ε` comes within `ε` of
every point of the closed unit ball. -/
lemma exists_seq_cover_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℕ → E, (∀ k, ‖y k‖ ≤ 1 + ε) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ k, ‖x - y k‖ ≤ ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨fun k => if ‖u k‖ ≤ 1 + ε then u k else 0, fun k => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rw [norm_zero]
      linarith
  · obtain ⟨k, hk⟩ := hu.exists_dist_lt x hε
    rw [dist_eq_norm] at hk
    have hk' : ‖u k‖ ≤ 1 + ε :=
      calc ‖u k‖ = ‖x - (x - u k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - u k‖ := norm_sub_le _ _
        _ ≤ 1 + ε := by linarith
    exact ⟨k, by simp only [hk', ite_true]; exact hk.le⟩

/-- **Step 4.** Integrals of elementary tensors over a finite measure can be approximated in
norm by elements of `projTensor 𝕜 X`. -/
theorem exists_mem_projTensor_norm_integral_sub_le [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)]
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (α : Ω → X) (β : Ω → StrongDual 𝕜 X) (hα : ∀ ω, ‖α ω‖ ≤ 1) (hβ : ∀ ω, ‖β ω‖ ≤ 1)
    (hαm : ∀ y r, MeasurableSet {ω | ‖α ω - y‖ ≤ r})
    (hβm : ∀ g r, MeasurableSet {ω | ‖β ω - g‖ ≤ r}) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ projTensor 𝕜 X, ∀ T : X →L[𝕜] X,
      AEStronglyMeasurable (fun ω => β ω (T (α ω))) ν →
      ‖∫ ω, β ω (T (α ω)) ∂ν - w T‖ ≤ ε * (2 + ε) * ‖T‖ * ν.real univ := by
  classical
  obtain ⟨y, hy, hyc⟩ := exists_seq_cover_closedBall (E := X) hε
  obtain ⟨g, hg, hgc⟩ := exists_seq_cover_closedBall (E := StrongDual 𝕜 X) hε
  have hp : ∀ ω, ∃ k, ‖α ω - y k‖ ≤ ε := fun ω => hyc _ (hα ω)
  have hq : ∀ ω, ∃ l, ‖β ω - g l‖ ≤ ε := fun ω => hgc _ (hβ ω)
  -- the indices of the first close points, and the image measure on `ℕ × ℕ`
  let p : Ω → ℕ := fun ω => Nat.find (hp ω)
  let q : Ω → ℕ := fun ω => Nat.find (hq ω)
  have hpm : Measurable p := measurable_find hp fun k => hαm (y k) ε
  have hqm : Measurable q := measurable_find hq fun l => hβm (g l) ε
  let Φ : Ω → ℕ × ℕ := fun ω => (p ω, q ω)
  have hΦ : Measurable Φ := hpm.prodMk hqm
  let ν' : Measure (ℕ × ℕ) := ν.map Φ
  have hsum : Summable fun j : ℕ × ℕ => ν'.real {j} := by
    refine ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top ν' univ) ?_)
    exact tsum_measure_le_measure_univ (fun j => (measurableSet_singleton j).nullMeasurableSet)
      fun i j hij => (Set.disjoint_singleton.mpr hij).aedisjoint
  -- the approximating series of elementary tensors
  let a : ℕ × ℕ → StrongDual 𝕜 (X →L[𝕜] X) := fun j => (ν'.real {j} : 𝕜) • ev (y j.1) (g j.2)
  have ha : ∀ j, ‖a j‖ ≤ ν'.real {j} * ((1 + ε) * (1 + ε)) := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    simp only [a, smul_apply, ev_apply, smul_eq_mul, norm_mul,
      RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg, mul_assoc]
    gcongr
    calc ‖g j.2 (T (y j.1))‖ ≤ ‖g j.2‖ * ‖T‖ * ‖y j.1‖ := norm_apply_apply_le _ _ _
      _ ≤ (1 + ε) * ‖T‖ * (1 + ε) := by gcongr <;> simp [hg, hy]
      _ = (1 + ε) * ((1 + ε) * ‖T‖) := by ring
  have hasum : Summable a :=
    Summable.of_norm_bounded (E := StrongDual 𝕜 (X →L[𝕜] X)) (hsum.mul_right _) ha
  refine ⟨∑' j, a j, ?_, fun T hT => ?_⟩
  · exact isClosed_projTensor.mem_of_tendsto hasum.hasSum (Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ev_mem_projTensor _ _))
  -- the approximating integrand `c (Φ ω) = g_{q ω} (T y_{p ω})`
  let c : ℕ × ℕ → 𝕜 := fun j => g j.2 (T (y j.1))
  have hcb : ∀ j, ‖c j‖ ≤ (1 + ε) * ‖T‖ * (1 + ε) := fun j =>
    (norm_apply_apply_le _ _ _).trans (by gcongr <;> simp [hg, hy])
  have hcm : Measurable c := measurable_of_countable c
  have hc' : Integrable c ν' := Integrable.of_bound hcm.aestronglyMeasurable _
    (Eventually.of_forall hcb)
  have h1 : (∑' j, a j) T = ∫ ω, c (Φ ω) ∂ν := by
    rw [tsum_apply hasum, ← integral_map hΦ.aemeasurable hcm.aestronglyMeasurable,
      integral_countable hc']
    congr 1 with j
    simp [a, c, RCLike.real_smul_eq_coe_mul]
  have hfi : Integrable (fun ω => β ω (T (α ω))) ν := Integrable.of_bound hT ‖T‖
    (Eventually.of_forall fun ω => (norm_apply_apply_le _ _ _).trans <| by
      calc ‖β ω‖ * ‖T‖ * ‖α ω‖ ≤ 1 * ‖T‖ * 1 := by gcongr <;> simp [hα, hβ]
        _ = ‖T‖ := by ring)
  have hci : Integrable (fun ω => c (Φ ω)) ν := Integrable.of_bound
    (hcm.comp hΦ).aestronglyMeasurable _ (Eventually.of_forall fun ω => hcb (Φ ω))
  rw [h1, ← integral_sub hfi hci]
  refine norm_integral_le_of_norm_le_const (C := ε * (2 + ε) * ‖T‖)
    (Eventually.of_forall fun ω => ?_)
  -- the pointwise estimate
  have hpω : ‖α ω - y (p ω)‖ ≤ ε := Nat.find_spec (hp ω)
  have hqω : ‖β ω - g (q ω)‖ ≤ ε := Nat.find_spec (hq ω)
  have hsplit : β ω (T (α ω)) - c (Φ ω) =
      β ω (T (α ω - y (p ω))) + (β ω - g (q ω)) (T (y (p ω))) := by
    simp only [c, Φ, map_sub, sub_apply]
    ring
  rw [hsplit]
  calc ‖β ω (T (α ω - y (p ω))) + (β ω - g (q ω)) (T (y (p ω)))‖
      ≤ ‖β ω (T (α ω - y (p ω)))‖ + ‖(β ω - g (q ω)) (T (y (p ω)))‖ := norm_add_le _ _
    _ ≤ ‖β ω‖ * ‖T‖ * ‖α ω - y (p ω)‖ + ‖β ω - g (q ω)‖ * ‖T‖ * ‖y (p ω)‖ :=
        add_le_add (norm_apply_apply_le _ _ _) (norm_apply_apply_le _ _ _)
    _ ≤ 1 * ‖T‖ * ε + ε * ‖T‖ * (1 + ε) := by
        gcongr
        · exact hβ ω
        · exact hy _
    _ = ε * (2 + ε) * ‖T‖ := by ring

end NormAttainment
