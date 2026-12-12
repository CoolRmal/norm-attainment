module

public import NormAttainment.Renorming.Generic.UKK

/-!
# The generic preliminary properties

Subsection "Generic preliminary properties" of the draft: the equivalent norms `N` such that `N`
is uniformly Kadec–Klee (weak convergence), `N*` is uniformly Kadec–Klee (weak-star convergence)
and `N` satisfies the rotundity condition (renorm:rot) contain a dense `G_δ` (`exists_generic`).

* `RotAt N J s`: the uniform rotundity drop at `J`-separation `s`:
  `N v, N w ≤ 1`, `s ≤ ‖J (v - w)‖` imply `N (v + w) ≤ 2 - ρ`.
* `EquivNorm.IsRotund N J`: `RotAt N J s` for all `s > 0`; this is (renorm:rot) in uniform form.
  `EquivNorm.IsRotund.tendsto_zero` gives the sequential form of the draft:
  `N(v_i), N(w_i) ≤ 1 + o(1)` and `N(v_i + w_i) → 2` imply `J (v_i - w_i) → 0`.
* `RotAt.nhds`: persistence of rotundity drops on `d`-neighbourhoods.
* `rotAt_addSq`: `√(N² + (η ‖J ·‖)²)` is rotund (parallelogram identity), for `J` into an inner
  product space.
* `exists_generic`: the dense `G_δ`, as a countable family of open dense sets.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The uniform rotundity drop (renorm:rot) of `N` at `J`-separation `s`. -/
def RotAt (N : E → ℝ) (J : E →L[𝕜] H) (s : ℝ) : Prop :=
  ∃ ρ > 0, ∀ v w, N v ≤ 1 → N w ≤ 1 → s ≤ ‖J (v - w)‖ → N (v + w) ≤ 2 - ρ

theorem RotAt.mono {N : E → ℝ} {J : E →L[𝕜] H} {s t : ℝ} (h : RotAt N J s) (hst : s ≤ t) :
    RotAt N J t := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, hρ, fun v w hv hw hvw => h v w hv hw (hst.trans hvw)⟩

namespace EquivNorm

/-- Condition (renorm:rot), in uniform form: for every `s > 0` there is `ρ > 0` such that
`N v ≤ 1`, `N w ≤ 1` and `‖J (v - w)‖ ≥ s` imply `N (v + w) ≤ 2 - ρ`. -/
def IsRotund (N : EquivNorm 𝕜 E) (J : E →L[𝕜] H) : Prop := ∀ s > 0, RotAt N J s

theorem isRotund_of_forall_nat {N : EquivNorm 𝕜 E} {J : E →L[𝕜] H}
    (h : ∀ n : ℕ, RotAt N J (1 / (n + 1))) : N.IsRotund J := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (h n).mono hn.le

/-- (renorm:rot) in the sequential form of the draft. -/
theorem IsRotund.tendsto_zero {N : EquivNorm 𝕜 E} {J : E →L[𝕜] H} (h : N.IsRotund J)
    {v w : ℕ → E} (hv : ∀ ε > 0, ∀ᶠ i in atTop, N (v i) ≤ 1 + ε)
    (hw : ∀ ε > 0, ∀ᶠ i in atTop, N (w i) ≤ 1 + ε)
    (hvw : Tendsto (fun i => N (v i + w i)) atTop (𝓝 2)) :
    Tendsto (fun i => J (v i - w i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro s hs
  obtain ⟨ρ, hρ, hrot⟩ := h (s / 2) (by positivity)
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  set ε := min 1 (ρ' / 8) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hερ : ε ≤ ρ' / 8 := min_le_right _ _
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hv ε hε0).and (hw ε hε0))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1
    (hvw.eventually (lt_mem_nhds (show 2 - ρ' / 2 < 2 by linarith)))
  refine ⟨max n₁ n₂, fun i hi => ?_⟩
  rw [dist_zero_right]
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hvi, hwi⟩ := hn₁ i (le_of_max_le_left hi)
  have hvwi := hn₂ i (le_of_max_le_right hi)
  have h1ε : 0 < 1 + ε := by linarith
  set c : 𝕜 := (((1 + ε)⁻¹ : ℝ) : 𝕜)
  have hc0 : (0 : ℝ) ≤ (1 + ε)⁻¹ := inv_nonneg.2 h1ε.le
  have key := hrot (c • v i) (c • w i)
    (by rw [N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε, mul_one]; exact hvi)
    (by rw [N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε, mul_one]; exact hwi)
    (by
      rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc0]
      rw [le_inv_mul_iff₀ h1ε]
      nlinarith [norm_nonneg (J (v i - w i))])
  rw [← smul_add, N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε] at key
  have : (1 + ε) * (2 - ρ) ≤ (1 + ε) * (2 - ρ') :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_left ρ 1]) h1ε.le
  nlinarith

theorem RotAt.nhds {N : EquivNorm 𝕜 E} {J : E →L[𝕜] H} {s : ℝ} (h : RotAt N J (s / 2)) :
    ∃ t > 0, ∀ M : EquivNorm 𝕜 E, dist M N < t → RotAt M J s := by
  obtain ⟨ρ, hρ, hN⟩ := h
  set ρ' := min ρ 1 with hρ'def
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hK : 1 < min 2 ((2 - ρ' / 2) / (2 - ρ')) := by
    refine lt_min (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hexp⟩ := exists_pos_exp_le hK
  refine ⟨t₀ / 2, by positivity, fun M hM => ⟨ρ' / 2, by positivity, fun v w hv hw hvw => ?_⟩⟩
  set t := t₀ / 2 with htdef
  have h2t : exp t * exp t = exp t₀ := by rw [← exp_add]; congr 1; ring
  have hNM : ∀ x, N x ≤ exp t * M x := fun x => le_exp_mul_of_dist_lt' hM x
  have hMN : ∀ x, M x ≤ exp t * N x := fun x => le_exp_mul_of_dist_lt hM x
  have het : 0 < exp (-t) := exp_pos _
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hexpt : exp t ≤ 2 := by
    have : exp t ≤ exp t₀ := exp_le_exp.2 (by linarith)
    linarith [hexp.trans (min_le_left _ _)]
  set c : 𝕜 := ((exp (-t) : ℝ) : 𝕜)
  have hsc : ∀ x, N (c • x) ≤ 1 → N (c • x) = exp (-t) * N x := fun x _ =>
    N.apply_ofReal_smul het.le x
  have hv' : N (c • v) ≤ 1 := by
    rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N v ≤ exp (-t) * (exp t * M v) := mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M v := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hv
  have hw' : N (c • w) ≤ 1 := by
    rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N w ≤ exp (-t) * (exp t * M w) := mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M w := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hw
  have hsep : s / 2 ≤ ‖J (c • v - c • w)‖ := by
    rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg het.le]
    have h1 : s ≤ exp t * (exp (-t) * ‖J (v - w)‖) := by
      rw [← mul_assoc, mul_comm (exp t), hinv, one_mul]; exact hvw
    nlinarith [mul_nonneg het.le (norm_nonneg (J (v - w)))]
  have key := hN _ _ hv' hw' hsep
  rw [← smul_add, N.apply_ofReal_smul het.le] at key
  have h1 : M (v + w) ≤ exp t₀ * (2 - ρ) := by
    calc M (v + w) ≤ exp t * N (v + w) := hMN _
      _ = exp t * exp t * (exp (-t) * N (v + w)) := by
        rw [← mul_assoc, mul_assoc (exp t) (exp t) (exp (-t)), mul_comm (exp t) (exp (-t)),
          hinv, mul_one]
      _ ≤ exp t * exp t * (2 - ρ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = exp t₀ * (2 - ρ) := by rw [h2t]
  have h2 : exp t₀ * (2 - ρ) ≤ exp t₀ * (2 - ρ') :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h3 : exp t₀ * (2 - ρ') ≤ (2 - ρ' / 2) / (2 - ρ') * (2 - ρ') :=
    mul_le_mul_of_nonneg_right (hexp.trans (min_le_right _ _)) (by linarith)
  rw [div_mul_cancel₀ _ (by linarith)] at h3
  linarith

/-- The seminorm `x ↦ ‖J x‖`. -/
def jSeminorm (J : E →L[𝕜] H) : Seminorm 𝕜 E := (normSeminorm 𝕜 H).comp J.toLinearMap

@[simp] theorem jSeminorm_apply (J : E →L[𝕜] H) (x : E) : jSeminorm J x = ‖J x‖ := rfl

/-- **Density of (renorm:rot)**: `√(N² + (η ‖J ·‖)²)` is rotund (parallelogram identity). -/
theorem rotAt_addSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (N : EquivNorm 𝕜 E) (J : E →L[𝕜] H) {η : ℝ} (hη : 0 < η) (C : ℝ)
    (hq : ∀ x, smulSeminorm η hη.le (jSeminorm J) x ≤ C * ‖x‖) {s : ℝ} (hs : 0 < s) :
    RotAt (N.addSq (smulSeminorm η hη.le (jSeminorm J)) C hq) J s := by
  set N' := N.addSq (smulSeminorm η hη.le (jSeminorm J)) C hq with hN'
  set g := η ^ 2 * s ^ 2 with hg
  have hg0 : 0 < g := by positivity
  refine ⟨min g 4 / 4, by positivity, fun v w hv hw hvw => ?_⟩
  have hsq : ∀ x, N' x ^ 2 = N x ^ 2 + η ^ 2 * ‖J x‖ ^ 2 := fun x => by
    rw [hN', addSq_sq, smulSeminorm_apply, jSeminorm_apply]
    ring
  have hpar := parallelogram_law_with_norm 𝕜 (J v) (J w)
  have hNvw : N (v + w) ^ 2 ≤ 2 * N v ^ 2 + 2 * N w ^ 2 := by
    have h1 := map_add_le_add N v w
    have h2 := N.nonneg (v + w)
    nlinarith [sq_nonneg (N v - N w)]
  have hJ : ‖J (v + w)‖ ^ 2 = 2 * ‖J v‖ ^ 2 + 2 * ‖J w‖ ^ 2 - ‖J (v - w)‖ ^ 2 := by
    rw [map_add, map_sub]
    nlinarith
  have hv2 : N' v ^ 2 ≤ 1 := by nlinarith [N'.nonneg v]
  have hw2 : N' w ^ 2 ≤ 1 := by nlinarith [N'.nonneg w]
  have hs2 : s ^ 2 ≤ ‖J (v - w)‖ ^ 2 := pow_le_pow_left₀ hs.le hvw 2
  have hmain : N' (v + w) ^ 2 ≤ 4 - g := by
    rw [hsq (v + w), hJ, hg]
    rw [hsq v] at hv2
    rw [hsq w] at hw2
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg η)]
  have h0 := N'.nonneg (v + w)
  by_cases hg4 : g ≤ 4
  · rw [min_eq_left hg4]
    nlinarith [sq_nonneg (g / 4)]
  · rw [not_le] at hg4
    nlinarith

end EquivNorm

/-- Dense interiors from approximation by norms with a neighbourhood property. -/
theorem dense_interior_of {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {P : EquivNorm 𝕜 X → Prop}
    (hP : ∀ (N₀ : EquivNorm 𝕜 X) (ε : ℝ), 0 < ε →
      ∃ N', dist N' N₀ < ε ∧ ∃ t > 0, ∀ M, dist M N' < t → P M) :
    Dense (interior {N | P N}) := by
  rw [Metric.dense_iff]
  intro N₀ r hr
  obtain ⟨N', hN', t, ht, hP'⟩ := hP N₀ r hr
  refine ⟨N', Metric.mem_ball.2 hN', ?_⟩
  rw [mem_interior]
  exact ⟨Metric.ball N' t, fun M hM => hP' M (Metric.mem_ball.1 hM), Metric.isOpen_ball,
    Metric.mem_ball_self ht⟩

/-- An equivalent norm from the data of `HasEquivUKKNorm`. -/
def EquivNorm.ofHasEquivUKKNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ν : Seminorm 𝕜 X) (h : ∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) : EquivNorm 𝕜 X :=
  EquivNorm.ofBounds ν 1 h.choose one_pos (fun x => by simpa using (h.choose_spec x).1)
    (fun x => (h.choose_spec x).2)

theorem exists_ukk_equivNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {conv : (ℕ → X) → X → Prop} (h : HasEquivUKKNorm 𝕜 X conv) :
    ∃ ν : EquivNorm 𝕜 X, IsUKK ν conv := by
  obtain ⟨ν, hν, hU⟩ := h
  exact ⟨EquivNorm.ofHasEquivUKKNorm ν hν, hU⟩

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Uniformly Kadec–Klee norms are dense. -/
theorem exists_isUKK_near (ν : EquivNorm 𝕜 X) (hν : IsUKK ν (WeakTendsto 𝕜))
    (N₀ : EquivNorm 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N₀ < ε ∧ IsUKK N' (WeakTendsto 𝕜) := by
  set K₀ := ν.upper * N₀.lower⁻¹ with hK₀def
  have hK₀ : 0 < K₀ := mul_pos ν.upper_pos (inv_pos.2 N₀.lower_pos)
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNorm.smulSeminorm η hη0.le ν.toSeminorm x ≤ (η * ν.upper) * ‖x‖ :=
    fun x => by
      rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ν.le_upper_mul x) hη0.le
  refine ⟨N₀.addSq _ _ hq, ?_, N₀.isUKK_addSq isSeqConv_weakTendsto ν
    N₀.isLSCAlong_weakTendsto ν.isLSCAlong_weakTendsto hν hη0 _ hq⟩
  refine lt_of_le_of_lt (N₀.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun x => ?_) ?_
  · rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    calc ν x ≤ ν.upper * ‖x‖ := ν.le_upper_mul x
      _ ≤ ν.upper * (N₀.lower⁻¹ * N₀ x) :=
        mul_le_mul_of_nonneg_left (N₀.norm_le_mul x) ν.upper_pos.le
      _ = K₀ * N₀ x := by ring
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith

/-- Norms with uniformly Kadec–Klee (weak-star) dual norm are dense (reflexive case). -/
theorem exists_dual_isUKK_near (hX : IsReflexive 𝕜 X) (ν : EquivNorm 𝕜 (StrongDual 𝕜 X))
    (hν : IsUKK ν WeakStarTendsto) (N₀ : EquivNorm 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N₀ < ε ∧ IsUKK N'.dual WeakStarTendsto := by
  set N₁ := N₀.dual
  set K₀ := ν.upper * N₁.lower⁻¹ with hK₀def
  have hK₀ : 0 < K₀ := mul_pos ν.upper_pos (inv_pos.2 N₁.lower_pos)
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNorm.smulSeminorm η hη0.le ν.toSeminorm x ≤ (η * ν.upper) * ‖x‖ :=
    fun x => by
      rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ν.le_upper_mul x) hη0.le
  set Q := N₁.addSq _ _ hq with hQ
  have hQU : IsUKK Q WeakStarTendsto :=
    N₁.isUKK_addSq isSeqConv_weakStarTendsto ν N₀.isLSCAlong_dual
      (EquivNorm.isLSCAlong_weakStarTendsto hX ν) hν hη0 _ hq
  refine ⟨Q.predual, ?_, by rw [EquivNorm.predual_dual hX]; exact hQU⟩
  rw [← EquivNorm.dist_dual, EquivNorm.predual_dual hX]
  refine lt_of_le_of_lt (N₁.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun f => ?_) ?_
  · rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    calc ν f ≤ ν.upper * ‖f‖ := ν.le_upper_mul f
      _ ≤ ν.upper * (N₁.lower⁻¹ * N₁ f) :=
        mul_le_mul_of_nonneg_left (N₁.norm_le_mul f) ν.upper_pos.le
      _ = K₀ * N₁ f := by ring
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith

/-- Rotund norms are dense. -/
theorem exists_isRotund_near {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : X →L[𝕜] H) (N₀ : EquivNorm 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N₀ < ε ∧ N'.IsRotund J := by
  set K₀ := ‖J‖ * N₀.lower⁻¹ + 1 with hK₀def
  have hK₀ : 0 < K₀ := by have := N₀.lower_pos; positivity
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNorm.smulSeminorm η hη0.le (EquivNorm.jSeminorm J) x ≤
      (η * ‖J‖) * ‖x‖ := fun x => by
    rw [EquivNorm.smulSeminorm_apply, EquivNorm.jSeminorm_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (J.le_opNorm x) hη0.le
  refine ⟨N₀.addSq _ _ hq, ?_, fun s hs => EquivNorm.rotAt_addSq N₀ J hη0 _ hq hs⟩
  refine lt_of_le_of_lt (N₀.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun x => ?_) ?_
  · rw [EquivNorm.smulSeminorm_apply, EquivNorm.jSeminorm_apply, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    have h0 := N₀.nonneg x
    calc ‖J x‖ ≤ ‖J‖ * ‖x‖ := J.le_opNorm x
      _ ≤ ‖J‖ * (N₀.lower⁻¹ * N₀ x) :=
        mul_le_mul_of_nonneg_left (N₀.norm_le_mul x) (norm_nonneg J)
      _ ≤ K₀ * N₀ x := by rw [hK₀def]; nlinarith
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith

/-- **The generic preliminary properties** (subsection "Generic preliminary properties"): the
norms `N` with `N` uniformly Kadec–Klee, `N*` uniformly Kadec–Klee (weak-star) and (renorm:rot)
contain the intersection of countably many open dense sets. -/
theorem exists_generic (hX : IsReflexive 𝕜 X) (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (J : X →L[𝕜] H) :
    ∃ U : ℕ → Set (EquivNorm 𝕜 X), (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧
      ∀ N : EquivNorm 𝕜 X, (∀ n, N ∈ U n) →
        IsUKK N (WeakTendsto 𝕜) ∧ IsUKK N.dual WeakStarTendsto ∧ N.IsRotund J := by
  obtain ⟨ν₁, hν₁⟩ := exists_ukk_equivNorm h₁
  obtain ⟨ν₂, hν₂⟩ := exists_ukk_equivNorm h₂
  set A : ℕ → Set (EquivNorm 𝕜 X) := fun n => interior {N | UKKAt N (WeakTendsto 𝕜) (1 / (n + 1))}
  set B : ℕ → Set (EquivNorm 𝕜 X) := fun n =>
    interior {N | UKKAt N.dual WeakStarTendsto (1 / (n + 1))}
  set C : ℕ → Set (EquivNorm 𝕜 X) := fun n => interior {N | RotAt N J (1 / (n + 1))}
  have hA : ∀ n, Dense (A n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hU⟩ := exists_isUKK_near ν₁ hν₁ N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNorm.UKKAt.nhds isSeqConv_weakTendsto
      (hU (1 / (n + 1) / 2) (by positivity))
    exact ⟨N', hN', t, ht, hnhds⟩
  have hB : ∀ n, Dense (B n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hU⟩ := exists_dual_isUKK_near hX ν₂ hν₂ N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNorm.UKKAt.nhds isSeqConv_weakStarTendsto
      (hU (1 / (n + 1) / 2) (by positivity))
    refine ⟨N', hN', t, ht, fun M hM => hnhds M.dual ?_⟩
    rwa [EquivNorm.dist_dual]
  have hC : ∀ n, Dense (C n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hR⟩ := exists_isRotund_near J N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNorm.RotAt.nhds (hR (1 / (n + 1) / 2) (by positivity))
    exact ⟨N', hN', t, ht, hnhds⟩
  refine ⟨fun n => A n ∩ B n ∩ C n, fun n => (isOpen_interior.inter isOpen_interior).inter
    isOpen_interior, fun n => ((hA n).inter_of_isOpen_left (hB n) isOpen_interior).inter_of_isOpen_left
    (hC n) (isOpen_interior.inter isOpen_interior), fun N hN => ⟨?_, ?_, ?_⟩⟩
  · exact isUKK_of_forall_nat fun n => interior_subset (hN n).1.1
  · exact isUKK_of_forall_nat fun n => interior_subset (hN n).1.2
  · exact EquivNorm.isRotund_of_forall_nat fun n => interior_subset (hN n).2

end Generic

end NormAttainment
