module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Sim.Kashin.GaussAux.Laws
public import NormAttainment.Nuclear.Sim.Kashin.GaussAux.SmallBall

/-!
# Gaussian matrices (for Lemma `split`, blueprint §4.4)

Lemma `split` is proved with a Gaussian matrix instead of a Haar-random orthogonal
transformation (see `Sim/Kashin.lean`). Real definitions:
* `gaussMat Ω m`: the law of `Γ : Ω × Fin m → ℝ` with independent `N(0,1)` entries;
* `gApply Γ y = Γ y : Ω → ℝ`, `gApplyT Γ u = Γᵀ u : Fin m → ℝ`;
* `OpNormLe R Γ`: the event `‖Γ‖ ≤ R √N` (`N = |Ω|`), in bilinear form.

Leaves: the laws of `Γ y`, `Γᵀ u` and `⟨x, Γ y⟩`; small-ball bounds for `ℓ₁` and `ℓ₂` balls;
the Gaussian tail. Events are arbitrary sets (measures are outer measures), so no measurability
is needed downstream.

## Proofs
* The three laws: `⟨x, Γ y⟩ = ∑_{(ω, j)} x_ω y_j Γ_{ω j}` is a linear functional of the standard
  Gaussian vector `Γ` with coefficient vector of squared norm `‖x‖₂² ‖y‖₂²`, so it is
  `N(0, ‖x‖₂² ‖y‖₂²)` (`GaussAux.map_sum_mul_pi_gaussianReal`). For the vector laws, the pairing
  of `Γ y` (resp. `Γᵀ u`) with `t` is `⟨t, Γ y⟩` (resp. `⟨u, Γ t⟩`), of variance `‖t‖₂²‖y‖₂²`
  (resp. `‖u‖₂²‖t‖₂²`), and `GaussAux.map_eq_pi_gaussianReal` (characteristic functions)
  identifies the law.
* `ℓ₁` balls: `N(0,1)^{⊗N} ≤ λ^N` (`GaussAux.pi_le_pi`, `GaussAux.gaussianReal_le_volume`);
  by translation invariance and `volume_sum_rpow_le` (with `p = 1`, `Γ(2) = 1`,
  `Γ(N + 1) = N!`) the ball has Lebesgue measure `(2r)^N / N!`.
* `ℓ₂` balls: see the docstring of `pi_gaussianReal_l2Ball_le`; the Gaussian integral is
  `GaussAux.integral_exp_neg_mul_sq_gaussianReal`, and `Γ ↦ ∏ⱼ φ(gⱼ)` is integrated with
  `integral_fintype_prod_eq_pow`. The case `t = 0` is a null hyperplane
  (`Measure.pi_hyperplane`).
* Tail: **the statement `gaussianReal_abs_ge_le` is false for `t < -(2s log 2)^{1/2}`** (the
  event is everything, the bound is `< 1`; see `GaussAux.not_forall_gaussianReal_abs_ge_le`). The
  corrected statement, with the extra hypothesis `0 ≤ t`, is
  `GaussAux.gaussianReal_abs_ge_le_of_nonneg`, which is what `Sim/Kashin/OpNorm.lean` uses.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.Kashin

/-- The law of an `Ω × m` matrix with independent standard Gaussian entries. -/
def gaussMat (Ω : Type*) [Fintype Ω] (m : ℕ) : Measure (Ω × Fin m → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- `Γ y`. -/
def gApply (Γ : Ω × Fin m → ℝ) (y : Fin m → ℝ) : Ω → ℝ := fun ω => ∑ j, Γ (ω, j) * y j

/-- `Γᵀ u`. -/
def gApplyT (Γ : Ω × Fin m → ℝ) (u : Ω → ℝ) : Fin m → ℝ := fun j => ∑ ω, Γ (ω, j) * u ω

/-- The event `‖Γ‖ ≤ R √N` (`N = |Ω|`), in bilinear form: `|⟨x, Γ y⟩| ≤ R √N ‖x‖₂ ‖y‖₂`. -/
def OpNormLe (R : ℝ) (Γ : Ω × Fin m → ℝ) : Prop :=
  ∀ (x : Ω → ℝ) (y : Fin m → ℝ), |∑ ω, x ω * gApply Γ y ω| ≤
    R * Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ ω, x ω ^ 2) * Real.sqrt (∑ j, y j ^ 2)

/-- For a unit vector `y`, `Γ y` is a standard Gaussian vector: its coordinates are
independent, each a sum of independent `N(0, yⱼ²)` (`gaussianReal_add_gaussianReal_of_indepFun`,
or characteristic functions). -/
theorem map_gApply_gaussMat (y : Fin m → ℝ) (hy : ∑ j, y j ^ 2 = 1) :
    (gaussMat Ω m).map (fun Γ => gApply Γ y) = Measure.pi (fun _ : Ω => gaussianReal 0 1) := by
  refine GaussAux.map_eq_pi_gaussianReal (by unfold gApply; fun_prop) 1
    (fun t p => t p.1 * y p.2) (fun t g => ?_) (fun t => ?_)
  · simp only [gApply, Finset.sum_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring
  · simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, hy]
    simp

/-- `Γᵀ u` has independent `N(0, ‖u‖₂²)` coordinates. -/
theorem map_gApplyT_gaussMat (u : Ω → ℝ) :
    (gaussMat Ω m).map (fun Γ => gApplyT Γ u) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 (∑ ω, u ω ^ 2).toNNReal) := by
  refine GaussAux.map_eq_pi_gaussianReal (by unfold gApplyT; fun_prop) _
    (fun t p => u p.1 * t p.2) (fun t g => ?_) (fun t => ?_)
  · simp only [gApplyT, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun ω _ => sq_nonneg _)]
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- `⟨x, Γ y⟩` is `N(0, ‖x‖₂² ‖y‖₂²)`. -/
theorem map_inner_gApply_gaussMat (x : Ω → ℝ) (y : Fin m → ℝ) :
    (gaussMat Ω m).map (fun Γ => ∑ ω, x ω * gApply Γ y ω) =
      gaussianReal 0 ((∑ ω, x ω ^ 2) * ∑ j, y j ^ 2).toNNReal := by
  have e1 : (fun Γ : Ω × Fin m → ℝ => ∑ ω, x ω * gApply Γ y ω) =
      fun g => ∑ p : Ω × Fin m, x p.1 * y p.2 * g p := by
    ext g
    simp only [gApply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ p : Ω × Fin m, (x p.1 * y p.2) ^ 2 = (∑ ω, x ω ^ 2) * ∑ j, y j ^ 2 := by
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [gaussMat, e1, GaussAux.map_sum_mul_pi_gaussianReal, e2]

/-- Small `ℓ₁` balls: the standard Gaussian measure of `{g : ∑ |g(ω) - v(ω)| ≤ r}` is at most
its Lebesgue measure `(2r)^N / N!` (the density is `≤ (2π)^{-1/2} ≤ 1`;
`MeasureTheory.volume_sum_rpow_le` with `p = 1`). -/
theorem pi_gaussianReal_l1Ball_le (v : Ω → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Measure.pi (fun _ : Ω => gaussianReal 0 1) {g | ∑ ω, |g ω - v ω| ≤ r} ≤
      ENNReal.ofReal ((2 * r) ^ Fintype.card Ω / (Fintype.card Ω).factorial) := by
  have hle : Measure.pi (fun _ : Ω => gaussianReal 0 1) ≤ volume := by
    rw [volume_pi]
    exact GaussAux.pi_le_pi _ _ fun _ => GaussAux.gaussianReal_le_volume
  refine (Measure.le_iff'.1 hle _).trans ?_
  have htr : {g : Ω → ℝ | ∑ ω, |g ω - v ω| ≤ r} =
      (fun g => g + (-v)) ⁻¹' {x | ∑ ω, |x ω| ≤ r} := by
    ext g
    simp [sub_eq_add_neg]
  rw [htr, measure_preimage_add_right]
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have : {x : Ω → ℝ | ∑ ω, |x ω| ≤ r} = Set.univ := by
      ext x
      simp [hr]
    rw [this, volume_pi, Measure.pi_of_empty]
    simp
  · have := volume_sum_rpow_le Ω (p := 1) le_rfl r
    simp only [Real.rpow_one, div_one] at this
    rw [this, one_add_one_eq_two, Real.Gamma_two, Real.Gamma_nat_eq_factorial,
      ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    rw [mul_pow]
    ring

/-- Small `ℓ₂` balls: for `g` with independent `N(0, s)` coordinates in `ℝᵐ`,
`Pr(‖g‖₂ ≤ t) ≤ (2t/(s m)^{1/2})ᵐ`.

*Proof.* Chernoff: `Pr(∑ gⱼ² ≤ t²) ≤ e^{λt²} (1 + 2λs)^{-m/2}`; with
`λ = m/(2t²) - 1/(2s)` (when `t² < ms`; otherwise the bound exceeds `1`) this is
`≤ (e t²/(ms))^{m/2}`, and `e ≤ 4`. -/
theorem pi_gaussianReal_l2Ball_le {s : NNReal} (hs : 0 < s) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 s) {g | ∑ j, g j ^ 2 ≤ t ^ 2} ≤
      ENNReal.ofReal ((2 * t / Real.sqrt (s * m)) ^ m) := by
  have hs' : (0 : ℝ) < s := hs
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsm : (0 : ℝ) < s * m := mul_pos hs' hm'
  set μ := Measure.pi (fun _ : Fin m => gaussianReal 0 s) with hμ
  set S := {g : Fin m → ℝ | ∑ j, g j ^ 2 ≤ t ^ 2} with hS
  rcases ht.eq_or_lt with rfl | ht0
  · -- `t = 0`: the event lies in the null hyperplane `{g₀ = 0}`.
    have hsub : S ⊆ {g | g ⟨0, hm⟩ = 0} := by
      intro g hg
      simp only [hS, Set.mem_ofPred_eq] at hg ⊢
      have h0 : ∑ j, g j ^ 2 = 0 :=
        le_antisymm (by simpa using hg) (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j))).1 h0 ⟨0, hm⟩
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have := nullSingletonClass_gaussianReal (μ := 0) hs.ne'
    calc μ S ≤ μ {g | g ⟨0, hm⟩ = 0} := measure_mono hsub
      _ = 0 := Measure.pi_hyperplane _ _ _
      _ ≤ _ := zero_le
  by_cases hbig : (s : ℝ) * m ≤ t ^ 2
  · -- `t² ≥ sm`: the bound is at least `1`.
    calc μ S ≤ 1 := prob_le_one
      _ ≤ _ := by
        rw [ENNReal.one_le_ofReal]
        apply one_le_pow₀
        rw [le_div_iff₀ (Real.sqrt_pos.2 hsm), one_mul]
        have : Real.sqrt (s * m) ≤ t :=
          (Real.sqrt_le_sqrt hbig).trans_eq (Real.sqrt_sq ht0.le)
        linarith [Real.sqrt_nonneg ((s : ℝ) * m)]
  push Not at hbig
  -- Chernoff with `λ = m/(2t²) - 1/(2s) ≥ 0` and `φ(x) = e^{λt²/m} e^{-λx²}`.
  set lam : ℝ := m / (2 * t ^ 2) - (2 * (s : ℝ))⁻¹ with hlam_def
  have hlam : 0 ≤ lam := by
    rw [hlam_def, sub_nonneg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set c : ℝ := lam * t ^ 2 / m with hc_def
  set φ : ℝ → ℝ := fun x => Real.exp c * Real.exp (-lam * x ^ 2) with hφ_def
  have hφnn : ∀ x, 0 ≤ φ x := fun x => by positivity
  have hφint : Integrable φ (gaussianReal 0 s) := by
    refine (integrable_const (Real.exp c)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hφnn x)]
    have : Real.exp (-lam * x ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    calc Real.exp c * Real.exp (-lam * x ^ 2) ≤ Real.exp c * 1 := by gcongr
      _ = Real.exp c := mul_one _
  have hφval : ∫ x, φ x ∂(gaussianReal 0 s) =
      Real.exp c * (Real.sqrt (1 + 2 * lam * s))⁻¹ := by
    rw [integral_const_mul, GaussAux.integral_exp_neg_mul_sq_gaussianReal hs hlam]
  have h1lam : 1 + 2 * lam * s = s * m / t ^ 2 := by
    rw [hlam_def]
    field_simp
    ring
  have hc_le : c ≤ 1 / 2 := by
    have : lam ≤ m / (2 * t ^ 2) := by
      rw [hlam_def]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * s)]
    calc c = lam * t ^ 2 / m := rfl
      _ ≤ m / (2 * t ^ 2) * t ^ 2 / m := by gcongr
      _ = 1 / 2 := by field_simp
  have hexp : Real.exp c ≤ 2 := by
    have h := Real.exp_add (1 / 2) (1 / 2)
    norm_num at h
    have := Real.exp_one_lt_d9
    have hp := Real.exp_pos (1 / 2)
    calc Real.exp c ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hc_le
      _ ≤ 2 := by nlinarith
  have hφle : ∫ x, φ x ∂(gaussianReal 0 s) ≤ 2 * t / Real.sqrt (s * m) := by
    rw [hφval, h1lam, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht0.le, inv_div,
      mul_div_assoc]
    gcongr
  have hpt : ∀ g ∈ S, (1 : ℝ) ≤ ∏ j, φ (g j) := by
    intro g hg
    have hg' : ∑ j, g j ^ 2 ≤ t ^ 2 := hg
    have : ∏ j, φ (g j) = Real.exp (lam * (t ^ 2 - ∑ j, g j ^ 2)) := by
      simp only [hφ_def]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      rw [hc_def]
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
      field_simp
      ring
    rw [this, Real.one_le_exp_iff]
    exact mul_nonneg hlam (sub_nonneg.2 hg')
  have hSmeas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hint : Integrable (fun g : Fin m → ℝ => ∏ j, φ (g j)) μ :=
    Integrable.fintype_prod (f := fun _ => φ) (fun _ => hφint)
  calc μ S = ∫⁻ g, S.indicator 1 g ∂μ := (lintegral_indicator_one hSmeas).symm
    _ ≤ ∫⁻ g, ENNReal.ofReal (∏ j, φ (g j)) ∂μ := by
        refine lintegral_mono fun g => ?_
        by_cases hg : g ∈ S
        · rw [Set.indicator_of_mem hg, Pi.one_apply]
          exact ENNReal.one_le_ofReal.2 (hpt g hg)
        · rw [Set.indicator_of_notMem hg]
          exact zero_le
    _ = ENNReal.ofReal (∫ g, ∏ j, φ (g j) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun g => Finset.prod_nonneg fun j _ => hφnn _)).symm
    _ = ENNReal.ofReal ((∫ x, φ x ∂(gaussianReal 0 s)) ^ m) := by
        rw [hμ, integral_fintype_prod_eq_pow, Fintype.card_fin]
    _ ≤ ENNReal.ofReal ((2 * t / Real.sqrt (s * m)) ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (integral_nonneg hφnn) hφle m

/-- Gaussian tail: `Pr(|g| ≥ t) ≤ 2 exp(-t²/(2s))` for `g ~ N(0, s)` and `t ≥ 0` (Chernoff with
`mgf_gaussianReal`). The hypothesis `0 ≤ t` was added on 2026-12-12: without it the statement is
false (`GaussAux.not_forall_gaussianReal_abs_ge_le`); the original hypothesis `0 < s` was not
needed and was dropped. -/
theorem gaussianReal_abs_ge_le {s : NNReal} {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 s {g | t ≤ |g|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) :=
  GaussAux.gaussianReal_abs_ge_le_of_nonneg ht

end NormAttainment.Nuclear.Sim.Kashin
