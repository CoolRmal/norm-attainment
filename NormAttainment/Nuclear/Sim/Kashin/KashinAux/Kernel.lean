module

public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Basic

/-!
# The union bound of the kernel side (for `kernel_bad_le`)

Notation: `N = |Ω|`, `‖v‖₁ = ∑ |v ω|`, `‖v‖₂ = (∑ v ω²)^{1/2}` (unnormalized); `p ≥ 1` is an
integer with `p ρ ≥ 1`, so `ρN ≤ m` gives `N ≤ pm`.

* `kerSpace W S = W + ℝ^S ⊆ EuclideanSpace ℝ Ω`, of dimension `≤ dim W + |S|`.
* `kernel_cover` (deterministic): let `OpNormLe R Γ`, `‖u‖_{L₂} = 1`, `Γᵀ u = 0`, `w ∈ W` and
  `‖u - w‖₁ < θN/(2p)` (`θ ≤ 1/2`). Put `r = u - w` and `S = {|r| > θ}`; then
  `|S| θ ≤ ‖r‖₁ < θN/(2p)`, so `2p|S| ≤ N`, and `r_small = r 1_{Sᶜ}` has
  `‖r_small‖₂² ≤ θ ‖r‖₁ ≤ θ² N`. The vector `v = u - r_small = w + r 1_S` lies in
  `kerSpace W S`, with `√N/2 ≤ ‖v‖₂ ≤ 2√N`, and every `t` with `‖v - t‖₂ ≤ θ√N` has
  `‖u - t‖₂ ≤ 2θ√N`, hence `‖Γᵀ t‖₂ = ‖Γᵀ (t - u)‖₂ ≤ R √N · 2θ√N = 2RθN`.
* `kernel_point_le`: if `‖t‖₂² ≥ N/4` then `Γᵀ t` has independent `N(0, s)` coordinates,
  `s = ‖t‖₂² ≥ N/4` (`map_gApplyT_gaussMat`), so `Pr(‖Γᵀ t‖₂ ≤ 2RθN) ≤ (4RθN/√(sm))ᵐ ≤ qᵐ`
  when `8Rθ ≤ q√ρ` and `ρN ≤ m` (`pi_gaussianReal_l2Ball_le`; `(4RθN)² ≤ q² s m`).
* `kernel_measure_le`: take `θ√N`-nets of `kerSpace W S ∩ {√N/2 ≤ ‖·‖₂ ≤ 2√N}` for all `S`
  with `2p|S| ≤ N` (at most `2ᴺ` sets, nets of size `≤ (1 + 4/θ)^{dim W + |S|}`); the union
  bound gives `≤ 2ᴺ (1 + 4/θ)^{dim W} 4^{-N}`, using
  `(1 + 4/θ)^{|S|} qᵐ ≤ 4^{-N}` (`pow_mul_pow_le_quarter_pow`).
* `exists_kernel_const`: `q = 16^{-p}/(9 + 32R/√ρ)` and `θ = min(1/2, q√ρ/(8R))`; then
  `4/θ ≤ 8 + 32R/(q√ρ)` and `(1 + 4/θ) q² ≤ 9q² + 32Rq/√ρ ≤ (9 + 32R/√ρ) q = 16^{-p}`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.KashinAux

open NormAttainment.Nuclear.Sim NormAttainment.Nuclear.Sim.Kashin

/-- The constants of the kernel side. -/
theorem exists_kernel_const {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ (p : ℕ) (θ q : ℝ), 0 < p ∧ 1 ≤ p * ρ ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 ≤ q ∧
      8 * R * θ ≤ q * Real.sqrt ρ ∧ q ≤ (1 / 4) ^ p ∧ (1 + 4 / θ) * q ^ 2 ≤ (1 / 16) ^ p := by
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / ρ)
  have hp0' : (0 : ℝ) < p := lt_trans (by positivity) hp
  have hp0 : 0 < p := by exact_mod_cast hp0'
  have hpρ : 1 ≤ p * ρ := by
    rw [div_lt_iff₀ hρ] at hp; linarith
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  set K : ℝ := 9 + 32 * R / Real.sqrt ρ with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 32 * R / Real.sqrt ρ := by positivity
    linarith
  set q : ℝ := (1 / 16) ^ p / K with hq
  have hq0 : 0 < q := by positivity
  have hq16 : q ≤ (1 / 16) ^ p := div_le_self (by positivity) hK1
  have hq1 : q ≤ 1 := hq16.trans (pow_le_one₀ (by norm_num) (by norm_num))
  set a : ℝ := q * Real.sqrt ρ / (8 * R) with ha
  have ha0 : 0 < a := by positivity
  set θ : ℝ := min (1 / 2) a with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) ha0
  refine ⟨p, θ, q, hp0, hpρ, hθ0, min_le_left _ _, hq0.le, ?_, ?_, ?_⟩
  · have : θ ≤ a := min_le_right _ _
    rw [ha, le_div_iff₀ (by positivity)] at this
    linarith
  · exact hq16.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) p)
  · have h4θ : 4 / θ ≤ 8 + 32 * R / (q * Real.sqrt ρ) := by
      have h0 : 0 ≤ 32 * R / (q * Real.sqrt ρ) := by positivity
      rcases min_cases (1 / 2 : ℝ) a with ⟨h, _⟩ | ⟨h, _⟩
      · rw [hθ, h]; linarith
      · rw [hθ, h, ha]
        have : 4 / (q * Real.sqrt ρ / (8 * R)) = 32 * R / (q * Real.sqrt ρ) := by
          field_simp; ring
        rw [this]; linarith
    calc (1 + 4 / θ) * q ^ 2 ≤ (9 + 32 * R / (q * Real.sqrt ρ)) * q ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
      _ = 9 * q ^ 2 + 32 * R / Real.sqrt ρ * q := by field_simp
      _ ≤ 9 * q + 32 * R / Real.sqrt ρ * q := by gcongr; nlinarith
      _ = K * q := by rw [hK]; ring
      _ = (1 / 16) ^ p := by rw [hq]; field_simp

/-- **Small ball for `Γᵀ t`.** If `‖t‖₂² ≥ N/4`, `ρN ≤ m` and `8Rθ ≤ q √ρ`, then
`Pr(‖Γᵀ t‖₂ ≤ 2RθN) ≤ qᵐ`. -/
theorem kernel_point_le {R ρ θ q : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hθ : 0 < θ) (hq : 0 ≤ q)
    (hqθ : 8 * R * θ ≤ q * Real.sqrt ρ) {Ω : Type*} [Fintype Ω] (hN : 0 < Fintype.card Ω)
    {m : ℕ} (hm : ρ * Fintype.card Ω ≤ m) (v : Ω → ℝ)
    (hv : (Fintype.card Ω : ℝ) / 4 ≤ ∑ ω, v ω ^ 2) :
    gaussMat Ω m {Γ | ∑ j, gApplyT Γ v j ^ 2 ≤ (2 * R * θ * Fintype.card Ω) ^ 2} ≤
      ENNReal.ofReal (q ^ m) := by
  set N := Fintype.card Ω with hNdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmr : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hmr
  set s : ℝ := ∑ ω, v ω ^ 2 with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hv
  have hsN : 0 < s.toNNReal := Real.toNNReal_pos.2 hs0
  calc gaussMat Ω m {Γ | ∑ j, gApplyT Γ v j ^ 2 ≤ (2 * R * θ * N) ^ 2}
      = gaussMat Ω m ((fun Γ => gApplyT Γ v) ⁻¹'
          {g | ∑ j, g j ^ 2 ≤ (2 * R * θ * N) ^ 2}) := rfl
    _ ≤ (gaussMat Ω m).map (fun Γ => gApplyT Γ v) {g | ∑ j, g j ^ 2 ≤ (2 * R * θ * N) ^ 2} :=
        Measure.le_map_apply (measurable_gApplyT _).aemeasurable _
    _ = Measure.pi (fun _ : Fin m => gaussianReal 0 s.toNNReal)
          {g | ∑ j, g j ^ 2 ≤ (2 * R * θ * N) ^ 2} := by rw [map_gApplyT_gaussMat]
    _ ≤ ENNReal.ofReal ((2 * (2 * R * θ * N) / Real.sqrt (s.toNNReal * m)) ^ m) :=
        pi_gaussianReal_l2Ball_le hsN hm0 (by positivity)
    _ ≤ ENNReal.ofReal (q ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (by positivity)
        rw [Real.coe_toNNReal _ hs0.le]
        have hsm : 0 < Real.sqrt (s * m) := Real.sqrt_pos.2 (by positivity)
        rw [div_le_iff₀ hsm]
        have h1 : (8 * R * θ) ^ 2 ≤ q ^ 2 * ρ := by
          have := pow_le_pow_left₀ (by positivity) hqθ 2
          rwa [mul_pow q, Real.sq_sqrt hρ.le] at this
        have h2 : (2 * (2 * R * θ * N)) ^ 2 ≤ (q * Real.sqrt (s * m)) ^ 2 := by
          rw [mul_pow q, Real.sq_sqrt (by positivity)]
          have h3 : ρ * N * (N / 4) ≤ m * s := mul_le_mul hm hv (by positivity) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg q),
            mul_le_mul_of_nonneg_right h1 (sq_nonneg (N : ℝ))]
        exact (sq_le_sq₀ (by positivity) (by positivity)).1 h2

section Cover

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The subspace `W + ℝ^S`, seen in `EuclideanSpace ℝ Ω`. -/
def kerSpace (W : Submodule ℝ (Ω → ℝ)) (S : Finset Ω) : Submodule ℝ (EuclideanSpace ℝ Ω) :=
  (W ⊔ Submodule.span ℝ (Set.range fun ω : S => (Pi.single (ω : Ω) (1 : ℝ) : Ω → ℝ))).map
    (WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm.toLinearMap

theorem finrank_kerSpace_le (W : Submodule ℝ (Ω → ℝ)) (S : Finset Ω) :
    Module.finrank ℝ (kerSpace W S) ≤ Module.finrank ℝ W + S.card := by
  unfold kerSpace
  rw [LinearEquiv.finrank_map_eq]
  calc Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ
        (Set.range fun ω : S => (Pi.single (ω : Ω) (1 : ℝ) : Ω → ℝ)))
      ≤ Module.finrank ℝ W + Module.finrank ℝ ↥(Submodule.span ℝ
          (Set.range fun ω : S => (Pi.single (ω : Ω) (1 : ℝ) : Ω → ℝ))) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℝ W + S.card := by
        gcongr
        exact (finrank_range_le_card (R := ℝ)
          (fun ω : S => (Pi.single (ω : Ω) (1 : ℝ) : Ω → ℝ))).trans_eq (Fintype.card_coe S)

/-- **The covering step of the kernel side** (deterministic). -/
theorem kernel_cover {R θ : ℝ} {p : ℕ} (hR : 0 < R) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hp : 0 < p) (hN : 0 < Fintype.card Ω) {m : ℕ} (W : Submodule ℝ (Ω → ℝ))
    {Γ : Ω × Fin m → ℝ} (hΓ : OpNormLe R Γ) {u w : Ω → ℝ} (hu : l2Norm u = 1)
    (hΓu : gApplyT Γ u = 0) (hw : w ∈ W) (huw : l1Norm (u - w) < θ / (2 * p)) :
    ∃ S : Finset Ω, 2 * p * S.card ≤ Fintype.card Ω ∧ ∃ v ∈ kerSpace W S,
      Real.sqrt (Fintype.card Ω) / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * Real.sqrt (Fintype.card Ω) ∧
      ∀ t : EuclideanSpace ℝ Ω, dist v t ≤ θ * Real.sqrt (Fintype.card Ω) →
        ∑ j, gApplyT Γ (WithLp.ofLp t) j ^ 2 ≤ (2 * R * θ * Fintype.card Ω) ^ 2 := by
  set N := Fintype.card Ω with hNdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hsqrt : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set r : Ω → ℝ := u - w with hr
  have hr1 : ∑ ω, |r ω| < θ / (2 * p) * N := by
    rw [l1Norm_eq] at huw
    rwa [inv_mul_lt_iff₀ hNr, mul_comm] at huw
  have hu2 : ∑ ω, u ω ^ 2 = N := by
    rw [l2Norm_eq, div_eq_one_iff_eq (Real.sqrt_pos.2 hNr).ne'] at hu
    have := congrArg (· ^ 2) hu
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hNr.le] at this
  -- the large coordinates of `r`
  set S : Finset Ω := Finset.univ.filter (fun ω => θ < |r ω|) with hS
  have hScard : (S.card : ℝ) * θ ≤ ∑ ω, |r ω| := by
    calc (S.card : ℝ) * θ = ∑ ω ∈ S, θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ S, |r ω| := Finset.sum_le_sum fun ω hω => (Finset.mem_filter.1 hω).2.le
      _ ≤ ∑ ω, |r ω| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => abs_nonneg _)
  have hSN : 2 * p * S.card ≤ N := by
    have h := hScard.trans_lt hr1
    have : (2 * p * S.card : ℝ) < N := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h
      nlinarith
    exact_mod_cast this.le
  -- the small part of `r`
  set rs : Ω → ℝ := fun ω => if ω ∈ S then 0 else r ω with hrs
  have hrs2 : ∑ ω, rs ω ^ 2 ≤ θ ^ 2 * N := by
    calc ∑ ω, rs ω ^ 2 ≤ ∑ ω, θ * |r ω| := Finset.sum_le_sum fun ω _ => by
          by_cases hω : ω ∈ S
          · have h0 : rs ω = 0 := by simp [hrs, hω]
            calc rs ω ^ 2 = 0 := by rw [h0]; ring
              _ ≤ θ * |r ω| := by positivity
          · have h0 : rs ω = r ω := by simp [hrs, hω]
            rw [h0]
            have h' : |r ω| ≤ θ := by simpa [hS, Finset.mem_filter] using hω
            rw [← sq_abs]
            nlinarith [abs_nonneg (r ω)]
      _ = θ * ∑ ω, |r ω| := by rw [Finset.mul_sum]
      _ ≤ θ * (θ / (2 * p) * N) := by gcongr
      _ ≤ θ * (θ * N) := by
          have : θ / (2 * p) ≤ θ := div_le_self hθ.le (by linarith)
          gcongr
      _ = θ ^ 2 * N := by ring
  -- `v = u - r_small = w + r 1_S`
  set v : Ω → ℝ := u - rs with hv
  have hvdecomp : v = w + ∑ ω ∈ S, Pi.single ω (r ω) := by
    ext ω'
    simp only [hv, hrs, hr, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single]
    by_cases h : ω' ∈ S <;> simp [h]
  have hvmem : (WithLp.toLp 2 v : EuclideanSpace ℝ Ω) ∈ kerSpace W S := by
    refine Submodule.mem_map_of_mem ?_
    rw [hvdecomp]
    refine Submodule.add_mem_sup hw (Submodule.sum_mem _ fun ω hω => ?_)
    have : Pi.single ω (r ω) = r ω • (Pi.single ω (1 : ℝ) : Ω → ℝ) := by
      ext ω'; by_cases h : ω' = ω <;> simp [h]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ω, hω⟩, rfl⟩)
  have hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ Ω)‖ = Real.sqrt N := by
    rw [norm_toLp_two, hu2]
  have hrs_norm : ‖(WithLp.toLp 2 rs : EuclideanSpace ℝ Ω)‖ ≤ θ * Real.sqrt N := by
    rw [norm_toLp_two]
    calc Real.sqrt (∑ ω, rs ω ^ 2) ≤ Real.sqrt (θ ^ 2 * N) := Real.sqrt_le_sqrt hrs2
      _ = θ * Real.sqrt N := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ.le]
  have hv_eq : (WithLp.toLp 2 v : EuclideanSpace ℝ Ω) =
      WithLp.toLp 2 u - WithLp.toLp 2 rs := WithLp.toLp_sub _ _ _
  have hθN : θ * Real.sqrt N ≤ 1 / 2 * Real.sqrt N := mul_le_mul_of_nonneg_right hθ2 hsqrt
  refine ⟨S, hSN, WithLp.toLp 2 v, hvmem, ?_, ?_, ?_⟩
  · rw [hv_eq]
    have := norm_sub_norm_le (WithLp.toLp 2 u : EuclideanSpace ℝ Ω) (WithLp.toLp 2 rs)
    rw [hu_norm] at this
    linarith
  · rw [hv_eq]
    have := norm_sub_le (WithLp.toLp 2 u : EuclideanSpace ℝ Ω) (WithLp.toLp 2 rs)
    rw [hu_norm] at this
    linarith
  · intro t ht
    rw [dist_eq_norm] at ht
    have hut : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ Ω) - t‖ ≤ 2 * θ * Real.sqrt N := by
      calc ‖(WithLp.toLp 2 u : EuclideanSpace ℝ Ω) - t‖
          ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ Ω) - WithLp.toLp 2 v‖ +
              ‖WithLp.toLp 2 v - t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖(WithLp.toLp 2 rs : EuclideanSpace ℝ Ω)‖ + ‖WithLp.toLp 2 v - t‖ := by
            rw [hv_eq, sub_sub_cancel]
        _ ≤ θ * Real.sqrt N + θ * Real.sqrt N := add_le_add hrs_norm ht
        _ = 2 * θ * Real.sqrt N := by ring
    have hΓt : gApplyT Γ (WithLp.ofLp t) = gApplyT Γ (WithLp.ofLp t - u) := by
      rw [gApplyT_sub, hΓu, sub_zero]
    have hnorm : Real.sqrt (∑ ω, (WithLp.ofLp t - u) ω ^ 2) =
        ‖(WithLp.toLp 2 u : EuclideanSpace ℝ Ω) - t‖ := by
      rw [norm_sub_rev, ← norm_toLp_two, WithLp.toLp_sub, WithLp.toLp_ofLp]
    have hb := sqrt_sum_gApplyT_sq_le hR.le hΓ (WithLp.ofLp t - u)
    rw [← hΓt, hnorm] at hb
    have hfin : Real.sqrt (∑ j, gApplyT Γ (WithLp.ofLp t) j ^ 2) ≤ 2 * R * θ * N := by
      calc Real.sqrt (∑ j, gApplyT Γ (WithLp.ofLp t) j ^ 2)
          ≤ R * Real.sqrt N * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ Ω) - t‖ := hb
        _ ≤ R * Real.sqrt N * (2 * θ * Real.sqrt N) := by gcongr
        _ = 2 * R * θ * N := by linear_combination (2 * R * θ) * hsN
    calc ∑ j, gApplyT Γ (WithLp.ofLp t) j ^ 2
        = Real.sqrt (∑ j, gApplyT Γ (WithLp.ofLp t) j ^ 2) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      _ ≤ (2 * R * θ * N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2

end Cover

/-- **The union bound of the kernel side.** -/
theorem kernel_measure_le {R ρ θ q : ℝ} {p : ℕ} (hR : 0 < R) (hρ : 0 < ρ) (hp : 0 < p)
    (hpρ : 1 ≤ p * ρ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hq : 0 ≤ q)
    (hqθ : 8 * R * θ ≤ q * Real.sqrt ρ) (hq4 : q ≤ (1 / 4) ^ p)
    (hBq : (1 + 4 / θ) * q ^ 2 ≤ (1 / 16) ^ p) {Ω : Type*} [Fintype Ω]
    (hN : 0 < Fintype.card Ω) {m : ℕ} (hm : ρ * Fintype.card Ω ≤ m)
    (W : Submodule ℝ (Ω → ℝ)) :
    gaussMat Ω m {Γ | OpNormLe R Γ ∧ ∃ u : Ω → ℝ, l2Norm u = 1 ∧ gApplyT Γ u = 0 ∧
        ∃ w ∈ W, l1Norm (u - w) < θ / (2 * p)} ≤
      ENNReal.ofReal (2 ^ Fintype.card Ω * (1 + 4 / θ) ^ Module.finrank ℝ W *
        (1 / 4) ^ Fintype.card Ω) := by
  classical
  set N := Fintype.card Ω with hNdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  set B : ℝ := 1 + 4 / θ with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 4 / θ := by positivity
    linarith
  have hNpm : N ≤ p * m := by
    have : (N : ℝ) ≤ p * m := by
      calc (N : ℝ) = 1 * N := (one_mul _).symm
        _ ≤ (p * ρ) * N := by gcongr
        _ = p * (ρ * N) := by ring
        _ ≤ p * m := by gcongr
    exact_mod_cast this
  -- the nets
  have hnet : ∀ S : Finset Ω, ∃ T : Finset (EuclideanSpace ℝ Ω),
      (∀ t ∈ T, Real.sqrt N / 2 ≤ ‖t‖) ∧
      (T.card : ℝ) ≤ B ^ (Module.finrank ℝ W + S.card) ∧
      ∀ v ∈ kerSpace W S, Real.sqrt N / 2 ≤ ‖v‖ → ‖v‖ ≤ 2 * Real.sqrt N →
        ∃ t ∈ T, dist v t ≤ θ * Real.sqrt N := by
    intro S
    obtain ⟨T, hTA, hTcard, hTnet⟩ := exists_finset_net_submodule (kerSpace W S)
      (A := {x | x ∈ kerSpace W S ∧ Real.sqrt N / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt N})
      (ρ := 2 * Real.sqrt N) (δ := θ * Real.sqrt N) (by positivity) (by positivity)
      (fun x hx => hx.1)
      (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.2)
    refine ⟨T, fun t ht => (hTA ht).2.1, ?_, fun v hv h1 h2 => hTnet v ⟨hv, h1, h2⟩⟩
    calc (T.card : ℝ)
        ≤ (1 + 2 * (2 * Real.sqrt N) / (θ * Real.sqrt N)) ^
            Module.finrank ℝ (kerSpace W S) := hTcard
      _ = B ^ Module.finrank ℝ (kerSpace W S) := by
          congr 1; rw [hB]; field_simp; ring
      _ ≤ B ^ (Module.finrank ℝ W + S.card) := pow_le_pow_right₀ hB1 (finrank_kerSpace_le W S)
  choose T hTnorm hTcard hTnet using hnet
  set 𝒮 : Finset (Finset Ω) := Finset.univ.filter (fun S => 2 * p * S.card ≤ N) with h𝒮
  set P : EuclideanSpace ℝ Ω → Set (Ω × Fin m → ℝ) :=
    fun t => {Γ | ∑ j, gApplyT Γ (WithLp.ofLp t) j ^ 2 ≤ (2 * R * θ * N) ^ 2} with hP
  have hcover : {Γ | OpNormLe R Γ ∧ ∃ u : Ω → ℝ, l2Norm u = 1 ∧ gApplyT Γ u = 0 ∧
        ∃ w ∈ W, l1Norm (u - w) < θ / (2 * p)} ⊆ ⋃ S ∈ 𝒮, ⋃ t ∈ T S, P t := by
    rintro Γ ⟨hΓ, u, hu, hΓu, w, hw, huw⟩
    obtain ⟨S, hS, v, hv, hv1, hv2, hvt⟩ := kernel_cover hR hθ hθ2 hp hN W hΓ hu hΓu hw huw
    obtain ⟨t, ht, hvt'⟩ := hTnet S v hv hv1 hv2
    exact Set.mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩,
      Set.mem_iUnion₂.2 ⟨t, ht, hvt t hvt'⟩⟩
  have hpiece : ∀ S, ∀ t ∈ T S, gaussMat Ω m (P t) ≤ ENNReal.ofReal (q ^ m) := by
    intro S t ht
    apply kernel_point_le hR hρ hθ hq hqθ hN hm
    have h := hTnorm S t ht
    rw [norm_eq_sqrt_sum] at h
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_pow,
      Real.sq_sqrt hNr.le] at h'
    linarith
  have hS_le : ∀ S ∈ 𝒮, ((T S).card : ℝ) * q ^ m ≤ B ^ Module.finrank ℝ W * (1 / 4) ^ N := by
    intro S hS
    have hS' : 2 * p * S.card ≤ N := (Finset.mem_filter.1 hS).2
    calc ((T S).card : ℝ) * q ^ m ≤ B ^ (Module.finrank ℝ W + S.card) * q ^ m := by
          gcongr; exact hTcard S
      _ = B ^ Module.finrank ℝ W * (B ^ S.card * q ^ m) := by rw [pow_add]; ring
      _ ≤ B ^ Module.finrank ℝ W * (1 / 4) ^ N := by
          gcongr
          exact pow_mul_pow_le_quarter_pow (by positivity) hq hq4 hBq hp hS' hNpm
  have h𝒮card : (𝒮.card : ℝ) ≤ 2 ^ N := by
    have : 𝒮.card ≤ 2 ^ N := by
      calc 𝒮.card ≤ (Finset.univ : Finset (Finset Ω)).card := Finset.card_filter_le _ _
        _ = 2 ^ N := by rw [Finset.card_univ, Fintype.card_finset]
    exact_mod_cast this
  calc gaussMat Ω m {Γ | OpNormLe R Γ ∧ ∃ u : Ω → ℝ, l2Norm u = 1 ∧ gApplyT Γ u = 0 ∧
        ∃ w ∈ W, l1Norm (u - w) < θ / (2 * p)}
      ≤ gaussMat Ω m (⋃ S ∈ 𝒮, ⋃ t ∈ T S, P t) := measure_mono hcover
    _ ≤ ∑ S ∈ 𝒮, gaussMat Ω m (⋃ t ∈ T S, P t) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ 𝒮, ∑ t ∈ T S, gaussMat Ω m (P t) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ 𝒮, ∑ t ∈ T S, ENNReal.ofReal (q ^ m) :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun t ht => hpiece S t ht
    _ = ∑ S ∈ 𝒮, ENNReal.ofReal (((T S).card : ℝ) * q ^ m) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (∑ S ∈ 𝒮, ((T S).card : ℝ) * q ^ m) :=
        (ENNReal.ofReal_sum_of_nonneg fun S _ => by positivity).symm
    _ ≤ ENNReal.ofReal (2 ^ N * B ^ Module.finrank ℝ W * (1 / 4) ^ N) := by
        apply ENNReal.ofReal_le_ofReal
        calc ∑ S ∈ 𝒮, ((T S).card : ℝ) * q ^ m
            ≤ ∑ S ∈ 𝒮, B ^ Module.finrank ℝ W * (1 / 4) ^ N := Finset.sum_le_sum hS_le
          _ = 𝒮.card * (B ^ Module.finrank ℝ W * (1 / 4) ^ N) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 ^ N * (B ^ Module.finrank ℝ W * (1 / 4) ^ N) := by gcongr
          _ = 2 ^ N * B ^ Module.finrank ℝ W * (1 / 4) ^ N := by ring

end NormAttainment.Nuclear.Sim.KashinAux
