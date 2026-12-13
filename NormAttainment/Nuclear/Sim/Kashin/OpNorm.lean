module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net
public import NormAttainment.Nuclear.Sim.Kashin.GaussAux.OpNormNet

/-!
# The norm of a Gaussian matrix (for Lemma `split`, blueprint §4.4)

`exists_opNormLe` (leaf): there is an absolute `R` with `Pr(‖Γ‖ > R √N) ≤ 1/4` for Gaussian
`N × m` matrices with `m ≤ N`.

The proof takes `R = 12`. The deterministic net argument is
`GaussAux.abs_sum_mul_gApply_le_of_net` (`Sim/Kashin/GaussAux/OpNormNet.lean`), with the nets
taken in `EuclideanSpace`; the Gaussian tail used is `GaussAux.gaussianReal_abs_ge_le_of_nonneg`
(the leaf `gaussianReal_abs_ge_le` lacks the needed hypothesis `0 ≤ t`). With the threshold
`a = R √N / 2 = 6 √N`, each pair of net points fails with probability `≤ 2 e^{-a²/2} = 2 e^{-18N}`,
and `9^N · 9^N · 2 e^{-18N} = 2 (81 e^{-18})^N ≤ 2 · 81 e^{-18} ≤ 1/4` as `e^{18} ≥ 3^9`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.Kashin

/-- **Norm of a Gaussian matrix.**

*Proof.* Take `1/4`-nets `T₁` of the unit sphere of `ℓ₂^Ω` and `T₂` of that of `ℓ₂ᵐ`
(`exists_finset_net`, sizes `≤ 9^N`, `9^m`). If `|⟨x, Γ y⟩| ≤ R √N / 2` on `T₁ × T₂`, then
`‖Γ‖ ≤ R √N` (the usual approximation: `‖Γ‖ ≤ sup_{T₁ × T₂} + (1/4 + 1/4 + 1/16) ‖Γ‖`). Each
`⟨x, Γ y⟩` is `N(0, 1)` for unit `x, y` (`map_inner_gApply_gaussMat`), so by the Gaussian tail
and the union bound the failure probability is `≤ 81^N · 2 exp(-R² N / 8) ≤ 1/4` for, e.g.,
`R = 8` (using `m ≤ N`, `N ≥ 1`). -/
theorem exists_opNormLe : ∃ R : ℝ, 0 < R ∧ ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (m : ℕ),
    m ≤ Fintype.card Ω → gaussMat Ω m {Γ | ¬ OpNormLe R Γ} ≤ 1 / 4 := by
  refine ⟨12, by norm_num, fun Ω _ _ m hm => ?_⟩
  have hN1 : 1 ≤ Fintype.card Ω := Fintype.card_pos
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 12 * Real.sqrt (Fintype.card Ω) / 2 := ⟨_, rfl⟩
  have ha : 0 ≤ a := by rw [ha_def]; positivity
  -- `1/4`-nets of the unit spheres of `ℓ₂^Ω` and `ℓ₂^m`.
  obtain ⟨T₁, hT₁S, hT₁card, hT₁net⟩ := exists_finset_net (X := EuclideanSpace ℝ Ω)
    (A := Metric.sphere 0 1) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    Metric.sphere_subset_closedBall
  obtain ⟨T₂, hT₂S, hT₂card, hT₂net⟩ := exists_finset_net (X := EuclideanSpace ℝ (Fin m))
    (A := Metric.sphere 0 1) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    Metric.sphere_subset_closedBall
  have hT₁ : ∀ x ∈ T₁, ‖x‖ = 1 := fun x hx => by simpa using hT₁S hx
  have hT₂ : ∀ y ∈ T₂, ‖y‖ = 1 := fun y hy => by simpa using hT₂S hy
  -- The bad event lies in the union of the events `a < |⟨x₀, Γ y₀⟩|` over the nets.
  have hsub : {Γ | ¬ OpNormLe 12 Γ} ⊆ ⋃ p ∈ T₁ ×ˢ T₂,
      {Γ : Ω × Fin m → ℝ | a < |∑ ω, p.1 ω * gApply Γ (WithLp.ofLp p.2) ω|} := by
    intro Γ hΓ
    rw [Set.mem_ofPred_eq] at hΓ
    by_contra hcon
    apply hΓ
    have hgood : ∀ x ∈ T₁, ∀ y ∈ T₂, |∑ ω, x ω * gApply Γ (WithLp.ofLp y) ω| ≤ a := by
      intro x hx y hy
      by_contra h
      apply hcon
      rw [Set.mem_iUnion₂]
      exact ⟨(x, y), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx, hy⟩), lt_of_not_ge h⟩
    intro x y
    have := GaussAux.abs_sum_mul_gApply_le_of_net Γ ha T₁ T₂ hT₁
      (fun x hx => hT₁net x (by simpa using hx)) (fun y hy => hT₂net y (by simpa using hy))
      hgood x y
    calc _ ≤ 2 * a * _ * _ := this
      _ = _ := by rw [ha_def]; ring
  -- Each of these events has probability `≤ 2 e^{-18N}`: `⟨x₀, Γ y₀⟩` is `N(0, 1)`.
  have hone : ∀ p ∈ T₁ ×ˢ T₂, gaussMat Ω m
      {Γ : Ω × Fin m → ℝ | a < |∑ ω, p.1 ω * gApply Γ (WithLp.ofLp p.2) ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(18 * Fintype.card Ω))) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hp
    have hx1 : ∑ ω, (WithLp.ofLp x) ω ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq x
      rw [hT₁ x hx] at this; simpa using this.symm
    have hy1 : ∑ j, (WithLp.ofLp y) j ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq y
      rw [hT₂ y hy] at this; simpa using this.symm
    have hlaw := map_inner_gApply_gaussMat (Ω := Ω) (WithLp.ofLp x) (WithLp.ofLp y)
    rw [hx1, hy1, one_mul, Real.toNNReal_one] at hlaw
    have hmeas : Measurable fun Γ : Ω × Fin m → ℝ =>
        ∑ ω, (WithLp.ofLp x) ω * gApply Γ (WithLp.ofLp y) ω := by
      unfold gApply; fun_prop
    calc gaussMat Ω m {Γ : Ω × Fin m → ℝ | a < |∑ ω, x ω * gApply Γ (WithLp.ofLp y) ω|}
        = (gaussMat Ω m).map (fun Γ : Ω × Fin m → ℝ =>
            ∑ ω, (WithLp.ofLp x) ω * gApply Γ (WithLp.ofLp y) ω) {g | a < |g|} := by
          rw [Measure.map_apply hmeas (measurableSet_lt measurable_const (by fun_prop))]
          rfl
      _ = gaussianReal 0 1 {g | a < |g|} := by rw [hlaw]
      _ ≤ gaussianReal 0 1 {g | a ≤ |g|} := measure_mono fun g hg => by
          rw [Set.mem_ofPred_eq] at hg ⊢; exact hg.le
      _ ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * ((1 : NNReal) : ℝ)))) :=
          GaussAux.gaussianReal_abs_ge_le_of_nonneg ha
      _ = ENNReal.ofReal (2 * Real.exp (-(18 * Fintype.card Ω))) := by
          congr 3
          rw [ha_def, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast; ring
  -- Arithmetic: `|T₁| |T₂| · 2 e^{-18N} ≤ 81^N · 2 e^{-18N} ≤ 1/4`.
  have hq0 : 0 ≤ 81 * Real.exp (-18) := by positivity
  have hq : 81 * Real.exp (-18) ≤ 1 / 8 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    have h18 : Real.exp 18 = Real.exp 2 ^ 9 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h3 : (3 : ℝ) ^ 9 ≤ Real.exp 18 := by rw [h18]; gcongr
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 18)]
    nlinarith
  have hcard₁ : (T₁.card : ℝ) ≤ 9 ^ Fintype.card Ω := by
    rw [finrank_euclideanSpace] at hT₁card; norm_num at hT₁card; exact hT₁card
  have hcard₂ : (T₂.card : ℝ) ≤ 9 ^ Fintype.card Ω := by
    rw [finrank_euclideanSpace_fin] at hT₂card; norm_num at hT₂card
    exact hT₂card.trans (pow_le_pow_right₀ (by norm_num) hm)
  have hexpN : Real.exp (-(18 * Fintype.card Ω)) = Real.exp (-18) ^ Fintype.card Ω := by
    rw [← Real.exp_natCast_mul]; ring_nf
  have harith : ((T₁.card * T₂.card : ℕ) : ℝ) * (2 * Real.exp (-(18 * Fintype.card Ω))) ≤
      1 / 4 := by
    push_cast
    rw [hexpN]
    calc (T₁.card : ℝ) * T₂.card * (2 * Real.exp (-18) ^ Fintype.card Ω)
        ≤ 9 ^ Fintype.card Ω * 9 ^ Fintype.card Ω * (2 * Real.exp (-18) ^ Fintype.card Ω) := by
          gcongr
      _ = 2 * (81 * Real.exp (-18)) ^ Fintype.card Ω := by
          rw [show (81 : ℝ) = 9 * 9 by norm_num, mul_pow, mul_pow]; ring
      _ ≤ 2 * (81 * Real.exp (-18)) := by
          gcongr
          exact pow_le_of_le_one hq0 (hq.trans (by norm_num)) (by omega)
      _ ≤ 1 / 4 := by linarith
  -- Union bound.
  calc gaussMat Ω m {Γ | ¬ OpNormLe 12 Γ}
      ≤ gaussMat Ω m (⋃ p ∈ T₁ ×ˢ T₂,
          {Γ : Ω × Fin m → ℝ | a < |∑ ω, p.1 ω * gApply Γ (WithLp.ofLp p.2) ω|}) :=
        measure_mono hsub
    _ ≤ ∑ p ∈ T₁ ×ˢ T₂, gaussMat Ω m
          {Γ : Ω × Fin m → ℝ | a < |∑ ω, p.1 ω * gApply Γ (WithLp.ofLp p.2) ω|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ T₁ ×ˢ T₂, ENNReal.ofReal (2 * Real.exp (-(18 * Fintype.card Ω))) :=
        Finset.sum_le_sum hone
    _ = ENNReal.ofReal (((T₁.card * T₂.card : ℕ) : ℝ) *
          (2 * Real.exp (-(18 * Fintype.card Ω)))) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal harith
    _ = 1 / 4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

end NormAttainment.Nuclear.Sim.Kashin
