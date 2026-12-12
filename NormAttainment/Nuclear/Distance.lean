module

public import NormAttainment.Nuclear.Defs

/-!
# Lemma `distance`: (target) and norming give (dist)

Blueprint `blueprint/Nuclear.md`, §6.1. On the finite-dimensional span `L` of `ran W` and
`ran T W`, the restrictions `b(·, y)|_L`, `‖y‖ ≤ 1`, form a convex set dense in `B_{L*}` (by
norming), hence containing its interior; this gives `yᵢ ∈ B_Y` annihilating `ran W` with
`b(T W eᵢ, yᵢ) ≥ (1 - ε) dist(T W eᵢ, ran W)`. Apply (target) to `W`, `V eᵢ = aᵢ yᵢ`
(`∑ aᵢ² ≤ 1`) and the form `b(T ·, ·)`.

## Proof, as formalized

Throughout `|b(x, y)| ≤ ‖x‖ ‖y‖` and `Y` norms `X` (`Norms b`).

1. *Density* (`mem_closure_of_norms`). Let `x₁, …, x_k ∈ X` and `t ∈ ℝᵏ` with
   `∑ aᵢ tᵢ ≤ ‖∑ aᵢ xᵢ‖` for all `a ∈ ℝᵏ`. Then `t` lies in the closure of the convex set
   `K = {(b(xᵢ, y))ᵢ : ‖y‖ ≤ 1}`. Otherwise Hahn–Banach separation in `ℝᵏ` gives `a` and `u`
   with `b(∑ aᵢ xᵢ, y) = ∑ aᵢ b(xᵢ, y) < u` for `‖y‖ ≤ 1` and `u < ∑ aᵢ tᵢ`. Norming gives
   `‖∑ aᵢ xᵢ‖ ≤ u < ∑ aᵢ tᵢ`, a contradiction.
2. *Exact annihilation* (`exists_annihilating`). Let `w₁, …, wₙ, x₀ ∈ X` and `d` with
   `d ≤ ‖x₀ + ∑ aⱼ wⱼ‖` for all `a`, and `0 ≤ c < d`. Step 1, for the family `(x₀, w)` and
   `t = (d, 0)` (if `a₀ > 0` divide by `a₀`; if `a₀ ≤ 0` the left side is `≤ 0`), gives `y`
   with `‖y‖ ≤ 1`, `b(x₀, y) > d - δ` and `|b(wⱼ, y)| < δ`. The map
   `Ψ y = (b(wⱼ, y))ⱼ` onto its finite-dimensional range has a bounded right inverse `g`, so
   `z = g(Ψ y)` has `Ψ z = Ψ y` and `‖z‖ ≤ ‖g‖ δ`. Then `(1 + ‖g‖ δ)⁻¹ (y - z)` annihilates
   all `wⱼ`, has norm `≤ 1`, and its value at `x₀` exceeds `c` once
   `δ (1 + ‖x₀‖ ‖g‖ + c ‖g‖) < d - c`.
3. *Proof of `hasDistBound`*. Let `dᵢ = dist(T W eᵢ, ran W)` and `S = ∑ dᵢ²`. Since
   `T W eᵢ + ∑ aⱼ W eⱼ = T W eᵢ - W(-a)`, step 2 applies to `x₀ = T W eᵢ`, `wⱼ = W eⱼ`,
   `d = dᵢ` and `c = θ dᵢ` (`θ < 1`) and gives `yᵢ` annihilating `ran W`. Put
   `V h = ∑ hᵢ dᵢ yᵢ`, so `‖V‖ ≤ √S` (Cauchy–Schwarz), and `b(ran W, ran V) = 0`. With
   `β = b(T ·, ·)`, `‖β‖ ≤ 1`, (target) gives
   `θ S ≤ ∑ dᵢ b(T W eᵢ, yᵢ) = ∑ β(W eᵢ, V eᵢ) ≤ M ‖W‖ √S`. Letting `θ → 1`,
   `S ≤ M ‖W‖ √S`, hence `S ≤ M² ‖W‖²`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `Y` norms `X` through `b`, then every `t ∈ ℝᵏ` dominated by the norm on the finite family
`x` (`∑ aᵢ tᵢ ≤ ‖∑ aᵢ xᵢ‖`) is a limit of vectors `(b(xᵢ, y))ᵢ` with `‖y‖ ≤ 1`. -/
theorem mem_closure_of_norms {b : X →L[ℝ] Y →L[ℝ] ℝ} (hn : Norms b) {ι : Type*} [Fintype ι]
    (x : ι → X) {t : ι → ℝ} (ht : ∀ a : ι → ℝ, ∑ i, a i * t i ≤ ‖∑ i, a i • x i‖) :
    t ∈ closure ((fun y i => b (x i) y) '' Metric.closedBall (0 : Y) 1) := by
  classical
  set Φ : Y →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (b (x i) : Y →ₗ[ℝ] ℝ) with hΦ
  have hΦe : (fun y i => b (x i) y) = ⇑Φ := rfl
  have hconv : Convex ℝ ((fun y i => b (x i) y) '' Metric.closedBall (0 : Y) 1) := by
    rw [hΦe]
    exact (convex_closedBall (0 : Y) 1).linear_image Φ
  by_contra hnot
  obtain ⟨f, u, hfu, hut⟩ :=
    geometric_hahn_banach_closed_point hconv.closure isClosed_closure hnot
  set a : ι → ℝ := fun i => f (fun j => if i = j then 1 else 0) with ha
  have hf : ∀ s : ι → ℝ, f s = ∑ i, a i * s i := by
    intro s
    have h := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) s
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hz : ∀ y : Y, f (fun i => b (x i) y) = b (∑ i, a i • x i) y := by
    intro y
    rw [hf, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hzu : ‖∑ i, a i • x i‖ ≤ u := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, hlt⟩ := hn _ u h
    have h1 := hfu _ (subset_closure ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩)
    rw [hz] at h1
    linarith
  have h2 := ht a
  rw [← hf] at h2
  linarith

/-- **Exact annihilation.** If `Y` norms `X` and `d ≤ ‖x₀ + ∑ aⱼ wⱼ‖` for all `a`, then every
`c < d` is exceeded by `b(x₀, y)` for some `y` in the unit ball annihilating all `wⱼ`. -/
theorem exists_annihilating {b : X →L[ℝ] Y →L[ℝ] ℝ} (hb : ∀ x y, |b x y| ≤ ‖x‖ * ‖y‖)
    (hn : Norms b) {n : ℕ} (w : Fin n → X) (x₀ : X) {d : ℝ}
    (hd : ∀ a : Fin n → ℝ, d ≤ ‖x₀ + ∑ j, a j • w j‖) {c : ℝ} (hc : c < d) :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ j, b (w j) y = 0) ∧ c < b x₀ y := by
  classical
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact ⟨0, by simp, fun j => by simp, by simpa using hc0⟩
  have hd0 : 0 < d := lt_of_le_of_lt hc0 hc
  -- a bounded right inverse of `y ↦ (b(wⱼ, y))ⱼ` on its range
  set Ψ : Y →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun j => b (w j) with hΨ
  obtain ⟨g, hg⟩ := Ψ.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨C, hC0, hcorr⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : Y, ∃ z : Y, (∀ j, b (w j) z = b (w j) y) ∧ ‖z‖ ≤ C * ‖Ψ y‖ := by
    refine ⟨‖g‖, g.opNorm_nonneg, fun y => ⟨g (Ψ.rangeRestrict y), fun j => ?_, ?_⟩⟩
    · have h0 := ContinuousLinearMap.ext_iff.1 hg (Ψ.rangeRestrict y)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h0
      have h1 := congrArg (fun r : LinearMap.range (Ψ : Y →ₗ[ℝ] (Fin n → ℝ)) =>
        (r : Fin n → ℝ) j) h0
      simpa only [ContinuousLinearMap.coe_codRestrict_apply, Ψ,
        ContinuousLinearMap.pi_apply] using h1
    · exact g.le_opNorm _
  -- the tolerance
  have hden : 0 < 1 + ‖x₀‖ * C + c * C := by positivity
  set δ : ℝ := (d - c) / (2 * (1 + ‖x₀‖ * C + c * C)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ1 : δ * (1 + ‖x₀‖ * C + c * C) = (d - c) / 2 := by
    rw [hδ]; field_simp
  -- an approximate solution, from the density of the restrictions
  set x' : Option (Fin n) → X := fun o => o.elim x₀ w with hx'
  set t : Option (Fin n) → ℝ := fun o => o.elim d (fun _ => 0) with ht
  have hcl := mem_closure_of_norms hn x' (t := t) (by
    intro a
    simp only [Fintype.sum_option, hx', ht, Option.elim_none, Option.elim_some, mul_zero,
      Finset.sum_const_zero, add_zero]
    rcases le_or_gt (a none) 0 with ha | ha
    · exact (mul_nonpos_of_nonpos_of_nonneg ha hd0.le).trans (norm_nonneg _)
    · have hfac : a none • x₀ + ∑ j, a (some j) • w j =
          a none • (x₀ + ∑ j, (a (some j) / a none) • w j) := by
        rw [smul_add, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_div_cancel₀ _ ha.ne']
      rw [hfac, norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hd _) ha.le)
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hcl δ hδ0
  rw [mem_closedBall_zero_iff] at hy
  have hy0 : d - δ < b x₀ y := by
    have h1 := (dist_le_pi_dist t (fun i => b (x' i) y) none).trans_lt hdist
    simp only [ht, hx', Option.elim_none, Real.dist_eq] at h1
    linarith [neg_abs_le (d - b x₀ y), abs_lt.1 h1]
  have hΨy : ‖Ψ y‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hδ0.le).2 fun j => ?_
    have h1 := (dist_le_pi_dist t (fun i => b (x' i) y) (some j)).trans_lt hdist
    simp only [ht, hx', Option.elim_some, Real.dist_eq, zero_sub, abs_neg] at h1
    simpa [Ψ, Real.norm_eq_abs] using h1.le
  obtain ⟨z, hz, hzn⟩ := hcorr y
  have hzδ : ‖z‖ ≤ C * δ := hzn.trans (mul_le_mul_of_nonneg_left hΨy hC0)
  have hpos : 0 < 1 + C * δ := by positivity
  refine ⟨(1 + C * δ)⁻¹ • (y - z), ?_, fun j => ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hpos).le, inv_mul_le_iff₀ hpos, mul_one]
    exact (norm_sub_le y z).trans (by linarith)
  · rw [map_smul, map_sub, hz, sub_self, smul_zero]
  · rw [map_smul, map_sub, smul_eq_mul, lt_inv_mul_iff₀ hpos]
    have hbz : b x₀ z ≤ ‖x₀‖ * (C * δ) :=
      (le_abs_self _).trans ((hb x₀ z).trans (mul_le_mul_of_nonneg_left hzδ (norm_nonneg _)))
    nlinarith

/-- **Lemma `distance`.** -/
theorem hasDistBound {b : X →L[ℝ] Y →L[ℝ] ℝ} (hb : ∀ x y, |b x y| ≤ ‖x‖ * ‖y‖)
    (hn : Norms b) {M : ℝ} (hM : 0 ≤ M) (ht : HasTarget b M) : HasDistBound X M := by
  intro T hT n W
  set d : Fin n → ℝ := fun i => Metric.infDist (T (W (uvec i))) (Set.range W) with hd_def
  have hd0 : ∀ i, 0 ≤ d i := fun i => Metric.infDist_nonneg
  set S : ℝ := ∑ i, d i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdist : ∀ i (a : Fin n → ℝ), d i ≤ ‖T (W (uvec i)) + ∑ j, a j • W (uvec j)‖ := by
    intro i a
    have hmem : W (-(∑ j, a j • uvec j)) ∈ Set.range W := ⟨_, rfl⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := T (W (uvec i))) hmem
    simpa [dist_eq_norm, map_sum, map_smul] using h1
  have hbn : ‖b‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ b zero_le_one fun x y => by
    rw [Real.norm_eq_abs, one_mul]; exact hb x y
  have hβ : ‖b.comp T‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le b T).trans (by
      nlinarith [norm_nonneg b, norm_nonneg T])
  have key : ∀ θ < 1, θ * S ≤ M * ‖W‖ * √S := by
    intro θ hθ
    have hy : ∀ i, ∃ y : Y, ‖y‖ ≤ 1 ∧ (∀ j, b (W (uvec j)) y = 0) ∧
        θ * d i ≤ b (T (W (uvec i))) y := by
      intro i
      rcases (hd0 i).eq_or_lt with h | h
      · exact ⟨0, by simp, fun j => by simp, by simp [← h]⟩
      · obtain ⟨y, h1, h2, h3⟩ := exists_annihilating hb hn (fun j => W (uvec j))
          (T (W (uvec i))) (hdist i) (c := θ * d i) (by nlinarith)
        exact ⟨y, h1, h2, h3.le⟩
    choose y hy1 hy2 hy3 using hy
    set V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y :=
      ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (d i • y i)
      with hV
    have hVh : ∀ h, V h = ∑ i, h i • d i • y i := by
      intro h
      simp [hV]
    have hVe : ∀ j, V (uvec j) = d j • y j := by
      intro j
      rw [hVh]
      simp [uvec, PiLp.single_apply, ite_smul]
    have hVn : ‖V‖ ≤ √S := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h => ?_
      rw [hVh]
      calc ‖∑ i, h i • d i • y i‖ ≤ ∑ i, ‖h i • d i • y i‖ := norm_sum_le _ _
        _ ≤ ∑ i, |h i| * d i := Finset.sum_le_sum fun i _ => by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hd0 i)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (hd0 i) (hy1 i)) (abs_nonneg _)
        _ ≤ √(∑ i, |h i| ^ 2) * √S := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = √S * ‖h‖ := by
            rw [mul_comm, EuclideanSpace.norm_eq]
            simp [Real.norm_eq_abs]
    have hann : ∀ i j, b (W (uvec i)) (V (uvec j)) = 0 := by
      intro i j
      rw [hVe, map_smul, hy2 j i, smul_zero]
    have h1 := ht n W V hann (b.comp T)
    have h2 : θ * S ≤ ∑ i, (b.comp T) (W (uvec i)) (V (uvec i)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hVe, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
      have := hy3 i
      nlinarith [hd0 i]
    calc θ * S ≤ ∑ i, (b.comp T) (W (uvec i)) (V (uvec i)) := h2
      _ ≤ |∑ i, (b.comp T) (W (uvec i)) (V (uvec i))| := le_abs_self _
      _ ≤ M * ‖b.comp T‖ * ‖W‖ * ‖V‖ := h1
      _ ≤ M * 1 * ‖W‖ * √S := by gcongr
      _ = M * ‖W‖ * √S := by ring
  have hmain : S ≤ M * ‖W‖ * √S := by
    by_contra hlt
    push Not at hlt
    have hSpos : 0 < S := lt_of_le_of_lt (by positivity) hlt
    have hq : M * ‖W‖ * √S / S < 1 := by rw [div_lt_one hSpos]; exact hlt
    have h1 := key ((M * ‖W‖ * √S / S + 1) / 2) (by linarith)
    have h2 : (M * ‖W‖ * √S / S + 1) / 2 * S = (M * ‖W‖ * √S + S) / 2 := by
      field_simp
    linarith
  have hsq := Real.sq_sqrt hS0
  have hsqrt0 := Real.sqrt_nonneg S
  nlinarith [sq_nonneg (√S - M * ‖W‖), norm_nonneg W]

end NormAttainment.Nuclear
