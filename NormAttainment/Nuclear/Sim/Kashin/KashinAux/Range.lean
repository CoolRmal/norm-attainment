module

public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Basic

/-!
# The union bound of the range side (for `range_bad_le`)

Notation: `N = |Ω|`, `‖v‖₁ = ∑ |v ω|`, `‖v‖₂ = (∑ v ω²)^{1/2}` (unnormalized).

`range_measure_le`: for `R, c₁ > 0` and a subspace `W ⊆ ℝ^Ω`, the event
`{OpNormLe R Γ, ∃ unit y, ∃ w ∈ W, l1Norm (Γ y - w) < c₁}` has probability at most
`(1 + 2R/c₁)ᵐ (5 + 2R/c₁)^{dim W} (18 c₁)ᴺ`.

*Proof.* Let `T` be a `c₁/R`-net of the unit sphere of `ℓ₂ᵐ` (`|T| ≤ (1 + 2R/c₁)ᵐ`) and `T_W` a
`c₁N`-net, in `‖·‖₁`, of `W ∩ {‖w‖₁ ≤ (R + 2c₁)N}` (`|T_W| ≤ (5 + 2R/c₁)^{dim W}`; the subspace
is seen in `PiLp 1`). On the event, take `y₀ ∈ T` with `‖y - y₀‖₂ ≤ c₁/R`; then
`‖Γ(y - y₀)‖₁ ≤ √N ‖Γ(y - y₀)‖₂ ≤ √N · R √N · c₁/R = c₁N`, so `‖Γ y₀ - w‖₁ < 2c₁N`; with
`‖Γ y₀‖₁ ≤ RN` this gives `‖w‖₁ < (R + 2c₁)N`, so some `w₀ ∈ T_W` has `‖w - w₀‖₁ ≤ c₁N` and
`‖Γ y₀ - w₀‖₁ < 3c₁N`. For fixed `(y₀, w₀)`, `Γ y₀` is standard Gaussian
(`map_gApply_gaussMat`), so this has probability `≤ (6c₁N)ᴺ/N! ≤ (6c₁)ᴺ eᴺ ≤ (18c₁)ᴺ`
(`pi_gaussianReal_l1Ball_le`, `Nᴺ/N! ≤ e^N`). Sum over `T × T_W`.

`exists_range_const`: `c₁ = 1/(16 · 18⁴ (1 + 2R))` has `18c₁ ≤ 1/2` and
`(1 + 2R/c₁)(18c₁)⁴ = 18⁴ c₁³ (c₁ + 2R) ≤ 18⁴ c₁ (1 + 2R) = 1/16`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.KashinAux

open NormAttainment.Nuclear.Sim NormAttainment.Nuclear.Sim.Kashin

/-- The constant `c₁` of the range side. -/
theorem exists_range_const {R : ℝ} (hR : 0 < R) : ∃ c₁ : ℝ, 0 < c₁ ∧ 18 * c₁ ≤ 1 / 2 ∧
    (1 + 2 * R / c₁) * (18 * c₁) ^ 4 ≤ 1 / 16 := by
  set c₁ : ℝ := 1 / (1679616 * (1 + 2 * R)) with hc
  have hc0 : 0 < c₁ := by positivity
  have hcR : c₁ * (1 + 2 * R) = 1 / 1679616 := by rw [hc]; field_simp
  have hc1 : c₁ ≤ 1 / 1679616 := by
    calc c₁ = c₁ * 1 := (mul_one _).symm
      _ ≤ c₁ * (1 + 2 * R) := by gcongr; linarith
      _ = 1 / 1679616 := hcR
  refine ⟨c₁, hc0, by linarith, ?_⟩
  have e : (1 + 2 * R / c₁) * (18 * c₁) ^ 4 = 18 ^ 4 * c₁ ^ 3 * (c₁ + 2 * R) := by
    field_simp
  rw [e]
  have h3 : c₁ ^ 3 ≤ c₁ := by
    have h2 : c₁ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  calc 18 ^ 4 * c₁ ^ 3 * (c₁ + 2 * R) ≤ 18 ^ 4 * c₁ * (1 + 2 * R) := by
        gcongr; linarith
    _ = 18 ^ 4 * (c₁ * (1 + 2 * R)) := by ring
    _ = 1 / 16 := by rw [hcR]; norm_num

/-- `(6 c N)ᴺ / N! ≤ (18 c)ᴺ` (`Nᴺ/N! ≤ eᴺ ≤ 3ᴺ`). -/
theorem pow_div_factorial_le {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    (2 * (3 * c * N)) ^ N / (N.factorial : ℝ) ≤ (18 * c) ^ N := by
  have hf : (N : ℝ) ^ N / N.factorial ≤ 3 ^ N := by
    calc (N : ℝ) ^ N / N.factorial ≤ Real.exp N :=
          Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg _) N
      _ = Real.exp 1 ^ N := (Real.exp_one_pow N).symm
      _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le N
  calc (2 * (3 * c * N)) ^ N / (N.factorial : ℝ) = (6 * c) ^ N * ((N : ℝ) ^ N / N.factorial) := by
        rw [show 2 * (3 * c * (N : ℝ)) = (6 * c) * N by ring, mul_pow, mul_div_assoc]
    _ ≤ (6 * c) ^ N * 3 ^ N := by gcongr
    _ = (18 * c) ^ N := by rw [← mul_pow]; ring_nf

/-- The covering step of the range side: on the bad event, some `(y₀, w₀)` of the nets has
`‖Γ y₀ - w₀‖₁ ≤ 3 c₁ N`. -/
theorem range_cover {R c₁ : ℝ} (hR : 0 < R) {Ω : Type*} [Fintype Ω]
    (hN : 0 < Fintype.card Ω) {m : ℕ} (W : Submodule ℝ (Ω → ℝ))
    (T : Finset (EuclideanSpace ℝ (Fin m))) (hTA : ∀ y₀ ∈ T, ‖y₀‖ = 1)
    (hTnet : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 → ∃ y₀ ∈ T, dist y y₀ ≤ c₁ / R)
    (TW : Finset (PiLp 1 (fun _ : Ω => ℝ)))
    (hTWnet : ∀ x : PiLp 1 (fun _ : Ω => ℝ),
      x ∈ W.map (WithLp.linearEquiv 1 ℝ (Ω → ℝ)).symm.toLinearMap →
        ‖x‖ ≤ (R + 2 * c₁) * Fintype.card Ω → ∃ w₀ ∈ TW, dist x w₀ ≤ c₁ * Fintype.card Ω)
    {Γ : Ω × Fin m → ℝ} (hΓ : OpNormLe R Γ) {y : Fin m → ℝ} (hy : ∑ j, y j ^ 2 = 1)
    {w : Ω → ℝ} (hw : w ∈ W) (hlt : l1Norm (gApply Γ y - w) < c₁) :
    ∃ y₀ ∈ T, ∃ w₀ ∈ TW,
      ∑ ω, |gApply Γ (WithLp.ofLp y₀) ω - WithLp.ofLp w₀ ω| ≤ 3 * c₁ * Fintype.card Ω := by
  set N := Fintype.card Ω with hNdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  -- the net point `y₀`
  have hyn : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ = 1 := by
    rw [norm_toLp_two, hy, Real.sqrt_one]
  obtain ⟨y₀, hy₀T, hyy₀⟩ := hTnet _ hyn
  set y₀' : Fin m → ℝ := WithLp.ofLp y₀ with hy₀'
  have hy₀1 : Real.sqrt (∑ j, y₀' j ^ 2) = 1 := by
    rw [← norm_eq_sqrt_sum]; exact hTA y₀ hy₀T
  have hdist : Real.sqrt (∑ j, (y - y₀') j ^ 2) ≤ c₁ / R := by
    have : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m)) - y₀ = WithLp.toLp 2 (y - y₀') := by
      rw [WithLp.toLp_sub, WithLp.toLp_ofLp]
    rw [dist_eq_norm, this, norm_toLp_two] at hyy₀
    exact hyy₀
  -- `‖Γ(y - y₀)‖₁ ≤ c₁ N`
  have h1 : ∑ ω, |gApply Γ y ω - gApply Γ y₀' ω| ≤ c₁ * N := by
    calc ∑ ω, |gApply Γ y ω - gApply Γ y₀' ω| = ∑ ω, |gApply Γ (y - y₀') ω| := by
          rw [gApply_sub]; rfl
      _ ≤ Real.sqrt N * Real.sqrt (∑ ω, gApply Γ (y - y₀') ω ^ 2) := sum_abs_le_sqrt_card_mul _
      _ ≤ Real.sqrt N * (R * Real.sqrt N * Real.sqrt (∑ j, (y - y₀') j ^ 2)) := by
          gcongr; exact sqrt_sum_gApply_sq_le hR.le hΓ _
      _ ≤ Real.sqrt N * (R * Real.sqrt N * (c₁ / R)) := by gcongr
      _ = c₁ * N := by
          have hRc : R * (c₁ / R) = c₁ := mul_div_cancel₀ _ hR.ne'
          linear_combination (R * (c₁ / R)) * hsN + (N : ℝ) * hRc
  -- `‖Γ y₀‖₁ ≤ R N`
  have h2 : ∑ ω, |gApply Γ y₀' ω| ≤ R * N := by
    calc ∑ ω, |gApply Γ y₀' ω| ≤ Real.sqrt N * Real.sqrt (∑ ω, gApply Γ y₀' ω ^ 2) :=
          sum_abs_le_sqrt_card_mul _
      _ ≤ Real.sqrt N * (R * Real.sqrt N * Real.sqrt (∑ j, y₀' j ^ 2)) := by
          gcongr; exact sqrt_sum_gApply_sq_le hR.le hΓ _
      _ = R * N := by rw [hy₀1]; linear_combination R * hsN
  -- `‖Γ y - w‖₁ < c₁ N`
  have h3 : ∑ ω, |gApply Γ y ω - w ω| < c₁ * N := by
    rw [l1Norm_eq] at hlt
    simp only [Pi.sub_apply] at hlt
    rwa [inv_mul_lt_iff₀ hNr, mul_comm] at hlt
  -- `‖Γ y₀ - w‖₁ < 2 c₁ N`
  have h4 : ∑ ω, |gApply Γ y₀' ω - w ω| < 2 * c₁ * N := by
    have := sum_abs_sub_le (gApply Γ y₀') (gApply Γ y) w
    have e : ∑ ω, |gApply Γ y₀' ω - gApply Γ y ω| = ∑ ω, |gApply Γ y ω - gApply Γ y₀' ω| :=
      Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
    linarith
  -- `‖w‖₁ < (R + 2 c₁) N`
  have h5 : ∑ ω, |w ω| ≤ (R + 2 * c₁) * N := by
    have := sum_abs_sub_le w (gApply Γ y₀') 0
    have e1 : ∑ ω, |w ω - gApply Γ y₀' ω| = ∑ ω, |gApply Γ y₀' ω - w ω| :=
      Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
    simp only [Pi.zero_apply, sub_zero] at this
    linarith
  -- the net point `w₀`
  set wL : PiLp 1 (fun _ : Ω => ℝ) := WithLp.toLp 1 w
  have hwL : wL ∈ W.map (WithLp.linearEquiv 1 ℝ (Ω → ℝ)).symm.toLinearMap :=
    Submodule.mem_map_of_mem hw
  have hwLn : ‖wL‖ = ∑ ω, |w ω| := by
    rw [PiLp.norm_eq_of_L1]; simp [wL, Real.norm_eq_abs]
  obtain ⟨w₀, hw₀T, hww₀⟩ := hTWnet wL hwL (hwLn ▸ h5)
  have h6 : ∑ ω, |w ω - WithLp.ofLp w₀ ω| ≤ c₁ * N := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L1] at hww₀
    simpa [wL, Real.norm_eq_abs] using hww₀
  refine ⟨y₀, hy₀T, w₀, hw₀T, ?_⟩
  have := sum_abs_sub_le (gApply Γ y₀') w (WithLp.ofLp w₀)
  linarith

/-- **The union bound of the range side.** -/
theorem range_measure_le {R c₁ : ℝ} (hR : 0 < R) (hc₁ : 0 < c₁) {Ω : Type*} [Fintype Ω]
    (hN : 0 < Fintype.card Ω) {m : ℕ} (W : Submodule ℝ (Ω → ℝ)) :
    gaussMat Ω m {Γ | OpNormLe R Γ ∧ ∃ y : Fin m → ℝ, ∑ j, y j ^ 2 = 1 ∧
        ∃ w ∈ W, l1Norm (gApply Γ y - w) < c₁} ≤
      ENNReal.ofReal ((1 + 2 * R / c₁) ^ m * (5 + 2 * R / c₁) ^ Module.finrank ℝ W *
        (18 * c₁) ^ Fintype.card Ω) := by
  set N := Fintype.card Ω with hNdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- the net of the unit sphere of `ℓ₂ᵐ`
  obtain ⟨T, hTA, hTcard, hTnet⟩ := exists_finset_net (X := EuclideanSpace ℝ (Fin m))
    (A := {y | ‖y‖ = 1}) zero_le_one (div_pos hc₁ hR)
    (fun y (hy : ‖y‖ = 1) => by simp [Metric.mem_closedBall, dist_zero_right, hy])
  -- the net of `W ∩ {‖·‖₁ ≤ (R + 2c₁) N}`
  set W₁ : Submodule ℝ (PiLp 1 (fun _ : Ω => ℝ)) :=
    W.map (WithLp.linearEquiv 1 ℝ (Ω → ℝ)).symm.toLinearMap with hW₁
  obtain ⟨TW, -, hTWcard, hTWnet⟩ := exists_finset_net_submodule W₁
    (A := {x | x ∈ W₁ ∧ ‖x‖ ≤ (R + 2 * c₁) * N}) (ρ := (R + 2 * c₁) * N) (δ := c₁ * N)
    (by positivity) (by positivity)
    (fun x hx => hx.1)
    (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hfin : Module.finrank ℝ W₁ = Module.finrank ℝ W := LinearEquiv.finrank_map_eq _ _
  -- the pieces of the covering
  set P : EuclideanSpace ℝ (Fin m) → PiLp 1 (fun _ : Ω => ℝ) → Set (Ω × Fin m → ℝ) :=
    fun y₀ w₀ => {Γ | ∑ ω, |gApply Γ (WithLp.ofLp y₀) ω - WithLp.ofLp w₀ ω| ≤ 3 * c₁ * N}
    with hP
  have hcover : {Γ | OpNormLe R Γ ∧ ∃ y : Fin m → ℝ, ∑ j, y j ^ 2 = 1 ∧
        ∃ w ∈ W, l1Norm (gApply Γ y - w) < c₁} ⊆ ⋃ y₀ ∈ T, ⋃ w₀ ∈ TW, P y₀ w₀ := by
    rintro Γ ⟨hΓ, y, hy, w, hw, hlt⟩
    obtain ⟨y₀, hy₀T, w₀, hw₀T, h⟩ := range_cover hR hN W T (fun y₀ hy₀ => hTA hy₀)
      (fun y hy => hTnet y hy) TW (fun x hx hxn => hTWnet x ⟨hx, hxn⟩) hΓ hy hw hlt
    exact Set.mem_iUnion₂.2 ⟨y₀, hy₀T, Set.mem_iUnion₂.2 ⟨w₀, hw₀T, h⟩⟩
  -- each piece is small
  have hpiece : ∀ y₀ ∈ T, ∀ w₀ ∈ TW, gaussMat Ω m (P y₀ w₀) ≤ ENNReal.ofReal ((18 * c₁) ^ N) := by
    intro y₀ hy₀ w₀ _
    have hy₀1 : ∑ j, WithLp.ofLp y₀ j ^ 2 = 1 := by
      have h : ‖y₀‖ = 1 := hTA hy₀
      rw [norm_eq_sqrt_sum, Real.sqrt_eq_one] at h
      exact h
    calc gaussMat Ω m (P y₀ w₀)
        = gaussMat Ω m ((fun Γ => gApply Γ (WithLp.ofLp y₀)) ⁻¹'
            {g | ∑ ω, |g ω - WithLp.ofLp w₀ ω| ≤ 3 * c₁ * N}) := rfl
      _ ≤ (gaussMat Ω m).map (fun Γ => gApply Γ (WithLp.ofLp y₀))
            {g | ∑ ω, |g ω - WithLp.ofLp w₀ ω| ≤ 3 * c₁ * N} :=
          Measure.le_map_apply (measurable_gApply _).aemeasurable _
      _ = Measure.pi (fun _ : Ω => gaussianReal 0 1)
            {g | ∑ ω, |g ω - WithLp.ofLp w₀ ω| ≤ 3 * c₁ * N} := by
          rw [map_gApply_gaussMat _ hy₀1]
      _ ≤ ENNReal.ofReal ((2 * (3 * c₁ * N)) ^ N / (N.factorial : ℝ)) :=
          pi_gaussianReal_l1Ball_le _ (by positivity)
      _ ≤ ENNReal.ofReal ((18 * c₁) ^ N) :=
          ENNReal.ofReal_le_ofReal (pow_div_factorial_le hc₁.le N)
  calc gaussMat Ω m {Γ | OpNormLe R Γ ∧ ∃ y : Fin m → ℝ, ∑ j, y j ^ 2 = 1 ∧
        ∃ w ∈ W, l1Norm (gApply Γ y - w) < c₁}
      ≤ gaussMat Ω m (⋃ y₀ ∈ T, ⋃ w₀ ∈ TW, P y₀ w₀) := measure_mono hcover
    _ ≤ ∑ y₀ ∈ T, gaussMat Ω m (⋃ w₀ ∈ TW, P y₀ w₀) := measure_biUnion_finset_le _ _
    _ ≤ ∑ y₀ ∈ T, ∑ w₀ ∈ TW, gaussMat Ω m (P y₀ w₀) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ y₀ ∈ T, ∑ w₀ ∈ TW, ENNReal.ofReal ((18 * c₁) ^ N) :=
        Finset.sum_le_sum fun y₀ hy₀ => Finset.sum_le_sum fun w₀ hw₀ => hpiece y₀ hy₀ w₀ hw₀
    _ = ENNReal.ofReal ((T.card : ℝ) * TW.card * (18 * c₁) ^ N) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ ENNReal.ofReal ((1 + 2 * R / c₁) ^ m * (5 + 2 * R / c₁) ^ Module.finrank ℝ W *
        (18 * c₁) ^ N) := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : (1 + 2 * 1 / (c₁ / R)) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
            (1 + 2 * R / c₁) ^ m := by
          rw [finrank_euclideanSpace_fin]; congr 1; field_simp
        have e2 : (1 + 2 * ((R + 2 * c₁) * N) / (c₁ * N)) ^ Module.finrank ℝ W₁ =
            (5 + 2 * R / c₁) ^ Module.finrank ℝ W := by
          rw [hfin]; congr 1; field_simp; ring
        rw [e1] at hTcard
        rw [e2] at hTWcard
        gcongr

end NormAttainment.Nuclear.Sim.KashinAux
