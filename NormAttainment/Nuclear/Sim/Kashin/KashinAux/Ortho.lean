module

public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Basic

/-!
# Orthogonality for `∑ f g` and the deterministic parts of `exists_kashin`, `exists_split`

* `orthSub A`: the orthogonal complement of `A ⊆ ℝ^Ω` for `∑_ω f(ω) g(ω)`;
  `exists_orth_decomp`: every `f` is `a + (f - a)` with `a ∈ A`, `f - a ⊥ A` (orthogonal
  projection in `EuclideanSpace ℝ Ω`, transported along `WithLp.toLp 2`).
* `kashin_of_good`: let `OpNormLe R Γ`, and suppose `‖Γ y - w‖_{L₁} ≥ c₁` for unit `y` and
  `w ∈ W`, and `‖u - w‖_{L₁} ≥ c₂` for `‖u‖_{L₂} = 1`, `Γᵀ u = 0`, `w ∈ W`. With
  `M = ran Γ`, put `L = (M + W) ∩ W^⊥` and `L' = W^⊥ ∩ M^⊥` (`M^⊥ = ker Γᵀ`). Then `W, L, L'` are
  mutually orthogonal, `W + L + L' = ℝ^Ω` (decompose `f = a + f₁` along `W`, then
  `f₁ = b + f₂` along `M + W`; `b ∈ L`, `f₂ ∈ L'`), and with `c = min(c₁/R, c₂)`:
  - for `u = Γ y + w₀ ∈ L`: `‖u‖₂ ≤ ‖Γ y‖₂` (as `u ⊥ w₀`), so `‖u‖_{L₂} ≤ R ‖y‖₂`, while
    `‖u - w‖_{L₁} = ‖y‖₂ ‖Γ ŷ - (w - w₀)/‖y‖₂‖_{L₁} ≥ c₁ ‖y‖₂` (`ŷ = y/‖y‖₂`);
  - for `u ∈ L'`: `Γᵀ u = 0`, and scaling `u` to `‖u‖_{L₂} = 1` gives
    `‖u - w‖_{L₁} ≥ c₂ ‖u‖_{L₂}`.
* `Orth` is symmetric, monotone and compatible with `⊔`.
* `hasDistortion_sup` (the step of Lemma `split`): if `X ⊆ W` has distortion `≤ D` (`D ≥ 1`)
  and `‖u - w‖_{L₁} ≥ c ‖u‖_{L₂}` for `u ∈ L`, `w ∈ W`, then `X + L` has distortion
  `≤ (1 + 2/c) D`: for `v = x + u`, `‖u‖_{L₂} ≤ c⁻¹ ‖v‖_{L₁}` and
  `‖x‖_{L₂} ≤ D ‖x‖_{L₁} ≤ D (‖v‖_{L₁} + ‖u‖_{L₂})`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.KashinAux

open NormAttainment.Nuclear.Sim NormAttainment.Nuclear.Sim.Kashin

section Orth

variable {Ω : Type*} [Fintype Ω]

/-- The orthogonal complement of `A` for `∑_ω f(ω) g(ω)`. -/
def orthSub (A : Submodule ℝ (Ω → ℝ)) : Submodule ℝ (Ω → ℝ) where
  carrier := {g | ∀ f ∈ A, ∑ ω, f ω * g ω = 0}
  add_mem' := by
    intro g g' hg hg' f hf
    have h1 := hg f hf
    have h2 := hg' f hf
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  zero_mem' := by intro f _; simp
  smul_mem' := by
    intro c g hg f hf
    have h1 := hg f hf
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ ω, f ω * (c * g ω) = c * ∑ ω, f ω * g ω by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h1, mul_zero]

theorem mem_orthSub {A : Submodule ℝ (Ω → ℝ)} {g : Ω → ℝ} :
    g ∈ orthSub A ↔ ∀ f ∈ A, ∑ ω, f ω * g ω = 0 := Iff.rfl

theorem orthSub_anti {A B : Submodule ℝ (Ω → ℝ)} (h : A ≤ B) : orthSub B ≤ orthSub A :=
  fun _ hg f hf => hg f (h hf)

/-- The inner product of `EuclideanSpace ℝ Ω` is `∑ f g`. -/
theorem inner_toLp (f g : Ω → ℝ) :
    inner ℝ (WithLp.toLp 2 f : EuclideanSpace ℝ Ω) (WithLp.toLp 2 g) = ∑ ω, f ω * g ω := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Orthogonal decomposition**: `f = a + (f - a)` with `a ∈ A` and `f - a ⊥ A`. -/
theorem exists_orth_decomp (A : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) :
    ∃ a ∈ A, f - a ∈ orthSub A := by
  set K : Submodule ℝ (EuclideanSpace ℝ Ω) :=
    A.map (WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm.toLinearMap with hK
  obtain ⟨y, hy, z, hz, hyz⟩ := K.exists_add_mem_mem_orthogonal (WithLp.toLp 2 f)
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
  refine ⟨a, ha, fun f' hf' => ?_⟩
  have hz' : WithLp.toLp 2 (f - a) = z := by
    rw [WithLp.toLp_sub, hyz]
    simp
  rw [← inner_toLp, hz']
  exact (Submodule.mem_orthogonal K z).1 hz _ (Submodule.mem_map_of_mem hf')

/-- `Orth` is symmetric. -/
theorem orth_symm {A B : Submodule ℝ (Ω → ℝ)} (h : Orth A B) : Orth B A := by
  intro f hf g hg
  rw [← h g hg f hf]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem orth_mono_left {A A' B : Submodule ℝ (Ω → ℝ)} (hA : A' ≤ A) (h : Orth A B) :
    Orth A' B := fun f hf g hg => h f (hA hf) g hg

theorem orth_mono_right {A B B' : Submodule ℝ (Ω → ℝ)} (hB : B' ≤ B) (h : Orth A B) :
    Orth A B' := fun f hf g hg => h f hf g (hB hg)

theorem orth_sup_right {A B C : Submodule ℝ (Ω → ℝ)} (hB : Orth A B) (hC : Orth A C) :
    Orth A (B ⊔ C) := by
  intro f hf g hg
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hg
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hB f hf b hb, hC f hf c hc, add_zero]

theorem orth_sup_left {A B C : Submodule ℝ (Ω → ℝ)} (hA : Orth A C) (hB : Orth B C) :
    Orth (A ⊔ B) C :=
  orth_symm (orth_sup_right (orth_symm hA) (orth_symm hB))

end Orth

section Kashin

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

omit [Fintype Ω] in
theorem gApply_add (Γ : Ω × Fin m → ℝ) (y y' : Fin m → ℝ) :
    gApply Γ (y + y') = gApply Γ y + gApply Γ y' := by
  ext ω; simp [gApply, mul_add, Finset.sum_add_distrib]

/-- `y ↦ Γ y` as a linear map. -/
def gApplyₗ (Γ : Ω × Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun := gApply Γ
  map_add' := gApply_add Γ
  map_smul' := gApply_smul Γ

omit [Fintype Ω] in
@[simp] theorem gApplyₗ_apply (Γ : Ω × Fin m → ℝ) (y : Fin m → ℝ) :
    gApplyₗ Γ y = gApply Γ y := rfl

/-- `u ⊥ ran Γ` gives `Γᵀ u = 0`. -/
theorem gApplyT_eq_zero_of_mem_orthSub {Γ : Ω × Fin m → ℝ} {u : Ω → ℝ}
    (hu : u ∈ orthSub (LinearMap.range (gApplyₗ Γ))) : gApplyT Γ u = 0 := by
  ext j
  have h := hu (gApply Γ (Pi.single j 1)) (LinearMap.mem_range.2 ⟨Pi.single j 1, rfl⟩)
  have e : ∑ ω, gApply Γ (Pi.single j 1) ω * u ω = gApplyT Γ u j := by
    rw [show ∑ ω, gApply Γ (Pi.single j 1) ω * u ω = ∑ ω, u ω * gApply Γ (Pi.single j 1) ω from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, sum_mul_gApply]
    simp [Pi.single_apply]
  rw [← e, h]
  rfl

/-- **The deterministic part of the Kashin splitting.** -/
theorem kashin_of_good {R c₁ c₂ : ℝ} (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN : 0 < Fintype.card Ω) (W : Submodule ℝ (Ω → ℝ)) {Γ : Ω × Fin m → ℝ}
    (hΓ : OpNormLe R Γ)
    (hran : ∀ y : Fin m → ℝ, ∑ j, y j ^ 2 = 1 → ∀ w ∈ W, c₁ ≤ l1Norm (gApply Γ y - w))
    (hker : ∀ u : Ω → ℝ, l2Norm u = 1 → gApplyT Γ u = 0 → ∀ w ∈ W, c₂ ≤ l1Norm (u - w)) :
    ∃ L L' : Submodule ℝ (Ω → ℝ), Orth W L ∧ Orth W L' ∧ Orth L L' ∧ W ⊔ L ⊔ L' = ⊤ ∧
      (∀ u ∈ L, ∀ w ∈ W, min (c₁ / R) c₂ * l2Norm u ≤ l1Norm (u - w)) ∧
      (∀ u ∈ L', ∀ w ∈ W, min (c₁ / R) c₂ * l2Norm u ≤ l1Norm (u - w)) := by
  set M : Submodule ℝ (Ω → ℝ) := LinearMap.range (gApplyₗ Γ) with hM
  set c : ℝ := min (c₁ / R) c₂ with hc
  have hc0 : 0 < c := lt_min (div_pos hc₁ hR) hc₂
  have hNr : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt (Fintype.card Ω) := Real.sqrt_pos.2 hNr
  refine ⟨(M ⊔ W) ⊓ orthSub W, orthSub W ⊓ orthSub M, fun f hf g hg => hg.2 f hf,
    fun f hf g hg => hg.1 f hf, ?_, ?_, ?_, ?_⟩
  · -- `L ⊥ L'`
    intro f hf g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf.1
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hg.2 a ha, hg.1 b hb, add_zero]
  · -- `W + L + L' = ℝ^Ω`
    rw [eq_top_iff]
    intro f _
    obtain ⟨a, ha, h1⟩ := exists_orth_decomp W f
    obtain ⟨b, hb, h2⟩ := exists_orth_decomp (M ⊔ W) (f - a)
    have h2W : f - a - b ∈ orthSub W := orthSub_anti le_sup_right h2
    have h2M : f - a - b ∈ orthSub M := orthSub_anti le_sup_left h2
    have hbL : b ∈ (M ⊔ W) ⊓ orthSub W := by
      refine ⟨hb, ?_⟩
      have e : b = (f - a) - (f - a - b) := by abel
      rw [e]; exact Submodule.sub_mem _ h1 h2W
    have e : f = a + b + (f - a - b) := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left ha))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hbL)))
      (Submodule.mem_sup_right ⟨h2W, h2M⟩)
  · -- the range side: `u = Γ y + w₀`
    intro u hu w hw
    obtain ⟨g, hg, w₀, hw₀, hgw⟩ := Submodule.mem_sup.1 hu.1
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hg
    simp only [gApplyₗ_apply] at hgw
    have huw₀ : ∑ ω, w₀ ω * u ω = 0 := hu.2 w₀ hw₀
    -- `‖u‖₂ ≤ ‖Γ y‖₂`
    have hu_le : ∑ ω, u ω ^ 2 ≤ ∑ ω, gApply Γ y ω ^ 2 := by
      have e : ∑ ω, gApply Γ y ω ^ 2 = ∑ ω, u ω ^ 2 + ∑ ω, w₀ ω ^ 2 := by
        have : ∀ ω, gApply Γ y ω = u ω - w₀ ω := fun ω => by
          rw [← hgw]; simp
        simp only [this, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [show ∑ ω, 2 * u ω * w₀ ω = 2 * ∑ ω, w₀ ω * u ω by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, huw₀]
        ring
      rw [e]
      have : 0 ≤ ∑ ω, w₀ ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    set s : ℝ := Real.sqrt (∑ j, y j ^ 2) with hs
    have hl2 : l2Norm u ≤ R * s := by
      rw [l2Norm_eq, div_le_iff₀ hsN]
      calc Real.sqrt (∑ ω, u ω ^ 2) ≤ Real.sqrt (∑ ω, gApply Γ y ω ^ 2) :=
            Real.sqrt_le_sqrt hu_le
        _ ≤ R * Real.sqrt (Fintype.card Ω) * s := sqrt_sum_gApply_sq_le hR.le hΓ y
        _ = R * s * Real.sqrt (Fintype.card Ω) := by ring
    rcases (Real.sqrt_nonneg (∑ j, y j ^ 2)).eq_or_lt with h0 | hpos
    · -- `y = 0`
      rw [← hs] at h0
      rw [← h0, mul_zero] at hl2
      have : l2Norm u = 0 := le_antisymm hl2 (l2Norm_nonneg u)
      rw [this, mul_zero]; exact l1Norm_nonneg _
    · rw [← hs] at hpos
      have hy1 : ∑ j, (s⁻¹ • y) j ^ 2 = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [inv_pow, ← Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (y j)), ← hs,
          inv_mul_cancel₀ (pow_pos hpos 2).ne']
      have hmem : s⁻¹ • (w - w₀) ∈ W := W.smul_mem _ (W.sub_mem hw hw₀)
      have h := hran (s⁻¹ • y) hy1 _ hmem
      have e : gApply Γ (s⁻¹ • y) - s⁻¹ • (w - w₀) = s⁻¹ • (u - w) := by
        rw [gApply_smul, ← smul_sub, ← hgw]
        congr 1; abel
      rw [e, l1Norm_smul, abs_of_pos (inv_pos.2 hpos)] at h
      have h' : c₁ * s ≤ l1Norm (u - w) := by
        rw [le_inv_mul_iff₀ hpos] at h; linarith
      calc c * l2Norm u ≤ (c₁ / R) * (R * s) :=
            mul_le_mul (min_le_left _ _) hl2 (l2Norm_nonneg _) (by positivity)
        _ = c₁ * s := by field_simp
        _ ≤ l1Norm (u - w) := h'
  · -- the kernel side
    intro u hu w hw
    have hΓu : gApplyT Γ u = 0 := gApplyT_eq_zero_of_mem_orthSub hu.2
    rcases (l2Norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact l1Norm_nonneg _
    · set t := l2Norm u with ht
      have hu1 : l2Norm (t⁻¹ • u) = 1 := by
        rw [l2Norm_smul, abs_of_pos (inv_pos.2 hpos), ← ht, inv_mul_cancel₀ hpos.ne']
      have hΓu1 : gApplyT Γ (t⁻¹ • u) = 0 := by rw [gApplyT_smul, hΓu, smul_zero]
      have h := hker _ hu1 hΓu1 (t⁻¹ • w) (W.smul_mem _ hw)
      rw [← smul_sub, l1Norm_smul, abs_of_pos (inv_pos.2 hpos), le_inv_mul_iff₀ hpos] at h
      calc c * t ≤ c₂ * t := mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = t * c₂ := mul_comm _ _
        _ ≤ l1Norm (u - w) := h

end Kashin

section Split

variable {Ω : Type*} [Fintype Ω]

/-- **The distortion step of Lemma `split`.** -/
theorem hasDistortion_sup {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) {X L W : Submodule ℝ (Ω → ℝ)}
    (hXW : X ≤ W) (hX : HasDistortion X D)
    (hL : ∀ u ∈ L, ∀ w ∈ W, c * l2Norm u ≤ l1Norm (u - w)) :
    HasDistortion (X ⊔ L) ((1 + 2 / c) * D) := by
  intro v hv
  obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
  -- `‖u‖_{L₂} ≤ c⁻¹ ‖v‖_{L₁}`
  have h1 : c * l2Norm u ≤ l1Norm (x + u) := by
    have := hL u hu (-x) (W.neg_mem (hXW hx))
    rwa [sub_neg_eq_add, add_comm] at this
  -- `‖x‖_{L₂} ≤ D (‖v‖_{L₁} + ‖u‖_{L₂})`
  have h2 : l2Norm x ≤ D * (l1Norm (x + u) + l2Norm u) := by
    calc l2Norm x ≤ D * l1Norm x := hX x hx
      _ ≤ D * (l1Norm (x + u) + l1Norm u) := by
          gcongr
          have := l1Norm_sub_le (x + u) 0 u
          simpa [l1Norm_neg] using this
      _ ≤ D * (l1Norm (x + u) + l2Norm u) := by
          gcongr; exact l1Norm_le_l2Norm u
  have h3 := l2Norm_add_le x u
  have hl1 : 0 ≤ l1Norm (x + u) := l1Norm_nonneg _
  have hu0 : 0 ≤ l2Norm u := l2Norm_nonneg _
  -- combine: `‖v‖₂ ≤ D ‖v‖₁ + (D + 1) ‖u‖₂ ≤ (D + (D + 1)/c) ‖v‖₁`
  have h4 : (D + 1) * l2Norm u ≤ (D + 1) / c * l1Norm (x + u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have h5 : (D + 1) / c * l1Norm (x + u) ≤ 2 / c * D * l1Norm (x + u) := by
    have : (D + 1) / c ≤ 2 / c * D := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]; linarith
    exact mul_le_mul_of_nonneg_right this hl1
  calc l2Norm (x + u) ≤ l2Norm x + l2Norm u := h3
    _ ≤ D * (l1Norm (x + u) + l2Norm u) + l2Norm u := by linarith
    _ = D * l1Norm (x + u) + (D + 1) * l2Norm u := by ring
    _ ≤ D * l1Norm (x + u) + 2 / c * D * l1Norm (x + u) := by linarith
    _ = (1 + 2 / c) * D * l1Norm (x + u) := by ring

end Split

end NormAttainment.Nuclear.Sim.KashinAux
