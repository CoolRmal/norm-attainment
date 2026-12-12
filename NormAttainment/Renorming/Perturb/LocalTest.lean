module

public import NormAttainment.Renorming.Perturb.Param

/-!
# The local test

Blueprint `blueprint/Perturb.md`, §3 (subsection "A local test" of the draft). Throughout,
`T = c • 1 + K` with `K` compact.

* `SepCond J b a₀ c K`: condition (renorm:sep) (the `sep` field of `EquivNorm.IsBadFor`).
* `LocalTest₁ N b θ s`: part (1) of the local test at level `s`; `exists_localTest₁` (leaf,
  §3.1) gives `θ` with `LocalTest₁ N b θ s` for all `0 ≤ s ≤ b / 12`.
* `LocalTest₂ N J z b a₀ θ s ρ`: part (2) at level `s`; `exists_localTest₂` (proved here, §3.4)
  from the leaves `localTest₂_c` (§3.2, `‖c_p‖ ≥ θ / 2`), `localTest₂_f` (§3.2, dual uniform
  Kadec–Klee drop) and `localTest₂_a` (§3.3, rotundity and (renorm:sep)).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Condition (renorm:sep) for `T = c • 1 + K` (the `sep` field of `EquivNorm.IsBadFor`). -/
def SepCond (J : X →L[𝕜] H) (b a₀ : ℝ) (c : 𝕜) (K : X →L[𝕜] X) : Prop :=
  ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : X, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
    a₀ ≤ ‖J ((c • ContinuousLinearMap.id 𝕜 X + K) y - t • y)‖

/-- Part (1) of the local test at level `s` (blueprint §3.1). -/
def LocalTest₁ (N : EquivNorm 𝕜 X) (b θ s : ℝ) : Prop :=
  ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 →
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
    ∀ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) (y₀ : X) (g₀ : StrongDual 𝕜 X),
      (∀ i, N (y i) ≤ 1) → (∀ i, N.dual (g i) ≤ 1) → WeakTendsto 𝕜 y y₀ →
      WeakStarTendsto g g₀ → N.dual g₀ ≤ 1 - b / 2 →
      (∀ i, 1 - s ≤ ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖) → N y₀ ≤ 1 - 4 * θ

/-- Part (2) of the local test at level `s` (blueprint §3.4): large evaluations of `W(p)` with a
short first head only occur at parameters of `𝒫_ρ`. -/
def LocalTest₂ (N : EquivNorm 𝕜 X) (J : X →L[𝕜] H) (z : StrongDual 𝕜 (X →L[𝕜] X))
    (b a₀ θ s ρ : ℝ) : Prop :=
  ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 - 4 * b → SepCond J b a₀ c K →
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
    ∀ p : Param 𝕜 X, p.IsParam N → N p.x ≤ 1 - θ →
      1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ → p.IsGood N ρ

theorem LocalTest₁.mono {N : EquivNorm 𝕜 X} {b θ s s' : ℝ} (h : LocalTest₁ N b θ s)
    (hs : s' ≤ s) : LocalTest₁ N b θ s' :=
  fun c K hK hc hT y g y₀ g₀ hy hg hyy hgg hg₀ hl =>
    h c K hK hc (hT.trans (by linarith)) y g y₀ g₀ hy hg hyy hgg hg₀
      fun i => le_trans (by linarith) (hl i)

/-- **Local test (1)** (blueprint §3.1, leaf). With `θ = min (ρ_N (b / 4)) 1 / 4`: a weakly
convergent sequence in `B` paired against a weak-star convergent sequence in `B*` with limit of
norm `≤ 1 - b / 2`, with evaluations of `T` of modulus `≥ 1 - s`, has a weak limit of norm
`≤ 1 - 4 θ`. -/
theorem exists_localTest₁ (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜)) {b : ℝ}
    (hb : 0 < b) : ∃ θ > 0, θ ≤ 1 / 4 ∧ ∀ s, 0 ≤ s → s ≤ b / 12 → LocalTest₁ N b θ s := by
  obtain ⟨ρ, hρ, hU⟩ := hN₁ (b / 4) (by positivity)
  refine ⟨min ρ 1 / 4, by positivity, by have := min_le_right ρ 1; linarith, ?_⟩
  intro s hs0 hsb c K _ _ hT y g y₀ g₀ hy hg hyy hgg hg₀ hl
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hy₀ : N y₀ ≤ 1 := N.le_of_weakTendsto hyy (Eventually.of_forall hy)
  have hgT : ‖g₀ (T y₀)‖ ≤ (1 - b / 2) * (1 + s) :=
    calc ‖g₀ (T y₀)‖ ≤ N.dual g₀ * N (T y₀) := N.norm_apply_le_dual_mul _ _
      _ ≤ (1 - b / 2) * ((1 + s) * 1) :=
          mul_le_mul hg₀ ((N.le_opNorm _ _).trans (mul_le_mul hT hy₀ (N.nonneg _)
            (by linarith))) (N.nonneg _) ((N.dual.nonneg _).trans hg₀)
      _ = _ := by ring
  have hev : ∀ᶠ i in atTop, ‖g i (T y₀)‖ < ‖g₀ (T y₀)‖ + b / 24 :=
    (hgg (T y₀)).norm.eventually (gt_mem_nhds (by linarith))
  have hsep : ∀ᶠ i in atTop, b / 4 ≤ N (y i - y₀) := hev.mono fun i hi => by
    have h1 : ‖g i (T (y i))‖ ≤ ‖g i (T y₀)‖ + (1 + s) * N (y i - y₀) := by
      have : g i (T (y i)) = g i (T y₀) + g i (T (y i - y₀)) := by
        rw [map_sub, map_sub]
        ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      calc ‖g i (T (y i - y₀))‖ ≤ N.dual (g i) * N (T (y i - y₀)) :=
            N.norm_apply_le_dual_mul _ _
        _ ≤ 1 * ((1 + s) * N (y i - y₀)) :=
            mul_le_mul (hg i) ((N.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hT (N.nonneg _))) (N.nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 := hl i
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (show 0 < 1 + s by linarith), mul_nonneg hb.le hs0]
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsep
  have h := hU (fun i => y (i + i₀)) y₀ (hyy.shift i₀) (fun i => hy _)
    (fun i => hi₀ _ (Nat.le_add_left _ _))
  have : min ρ 1 ≤ ρ := min_le_left _ _
  linarith

/-- Local test (2), first claim (blueprint §3.2, leaf): `‖c_p‖ ≥ θ / 2`. -/
theorem localTest₂_c {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {θ s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ θ / 4) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s) {p : Param 𝕜 X}
    (hp : p.IsParam N) (hpx : N p.x ≤ 1 - θ)
    (hW : 1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) : θ / 2 ≤ ‖p.c‖ := by
  obtain ⟨-, hpf1, -⟩ := hp.bounds
  have hθ : 0 ≤ 1 - θ := (N.nonneg _).trans hpx
  have hzT : z (c • ContinuousLinearMap.id 𝕜 X + K) = c := by
    rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
  have h1 : ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖ ≤ (1 + s) * (1 - θ) :=
    calc _ ≤ N.dual p.f * N ((c • ContinuousLinearMap.id 𝕜 X + K) p.x) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * ((1 + s) * (1 - θ)) :=
          mul_le_mul hpf1 ((N.le_opNorm _ _).trans (mul_le_mul hT hpx (N.nonneg _)
            (by linarith))) (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖p.c * c‖ ≤ ‖p.c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  have h3 : ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤ (1 + s) * (1 - θ) + ‖p.c‖ := by
    rw [Param.W_apply, hzT]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  nlinarith [mul_nonneg hs₀ (show 0 ≤ θ by linarith)]

/-- Local test (2), second claim (blueprint §3.2, leaf): the dual uniform Kadec–Klee drop at
separation `θ / 4` bounds `N* f` for parameters with `‖c_p‖ ≥ θ / 2`. -/
theorem localTest₂_f {N : EquivNorm 𝕜 X} (hN₂ : IsUKK N.dual WeakStarTendsto) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ ρ₂ > 0, ∀ p : Param 𝕜 X, p.IsParam N → θ / 2 ≤ ‖p.c‖ → N.dual p.f ≤ 1 - ρ₂ := by
  obtain ⟨ρ₂, hρ₂, hU⟩ := hN₂ (θ / 4) (by positivity)
  refine ⟨ρ₂, hρ₂, fun p hp hc => ?_⟩
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  have hlim : Tendsto (fun i => (g i - p.f) (y i)) atTop (𝓝 p.c) := by
    have := ha.sub (hyx p.f)
    simpa [Param.c, sub_apply] using this
  have hev : ∀ᶠ i in atTop, θ / 4 ≤ N.dual (g i - p.f) := by
    have h1 := hlim.norm.eventually (lt_mem_nhds (show θ / 4 < ‖p.c‖ by linarith))
    refine h1.mono fun i hi => ?_
    have h2 := N.norm_apply_le_dual_mul (g i - p.f) (y i)
    have h3 : N.dual (g i - p.f) * N (y i) ≤ N.dual (g i - p.f) :=
      mul_le_of_le_one_right (N.dual.nonneg _) (hy i)
    linarith
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  exact hU (fun i => g (i + i₀)) p.f (hgf.shift i₀) (fun i => hg _)
    (fun i => hi₀ _ (Nat.le_add_left _ _))

/-- Two scalars can be aligned by a unimodular factor: `‖t α + β‖ = ‖α‖ + ‖β‖`. -/
theorem exists_norm_one_norm_mul_add_eq (α β : 𝕜) :
    ∃ t : 𝕜, ‖t‖ = 1 ∧ ‖t * α + β‖ = ‖α‖ + ‖β‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · exact ⟨1, norm_one, by simp⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · exact ⟨1, norm_one, by simp⟩
  have ha : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have ha' : ((‖α‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((‖β‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨β * (‖α‖ : 𝕜) / (α * (‖β‖ : 𝕜)), ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm,
      abs_norm, mul_comm ‖β‖, div_self (by positivity)]
  · have h : β * (‖α‖ : 𝕜) / (α * (‖β‖ : 𝕜)) * α + β = ((1 + ‖α‖ / ‖β‖ : ℝ) : 𝕜) * β := by
      push_cast
      field_simp
      ring
    rw [h, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    field_simp
    ring

/-- Local test (2), third claim (blueprint §3.3, leaf): with `ρ₃ = ρ_R (a₀ / 2)` (rotundity
(renorm:rot) at `J`-separation `a₀ / 2`), (renorm:sep) and `d(N, ‖·‖) < log 2` give
`‖a‖ ≤ 1 - ρ₃ / 2`. -/
theorem localTest₂_a {N : EquivNorm 𝕜 X} {J : X →L[𝕜] H} (hN₃ : N.IsRotund J)
    (hN₀ : dist N (EquivNorm.ref 𝕜 X) < Real.log 2) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {b a₀ : ℝ} (hb : 0 < b)
    (ha₀ : 0 < a₀) :
    ∃ ρ₃ > 0, ∀ s, 0 ≤ s → s ≤ b → s ≤ ρ₃ / 8 → s ≤ 1 →
      ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 - 4 * b →
        SepCond J b a₀ c K → N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
        ∀ p : Param 𝕜 X, p.IsParam N →
          1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ → ‖p.a‖ ≤ 1 - ρ₃ / 2 := by
  obtain ⟨ρ₃, hρ₃, hR⟩ := hN₃ (a₀ / 2) (by positivity)
  refine ⟨ρ₃, hρ₃, fun s hs0 hsb hsρ hs1 c K hK hc hsep hT p hp hW => ?_⟩
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hlimT : Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
    rw [hTdef, Param.W_apply_smul_add hz1 (hzK K hK)]
    refine ((ha.const_mul c).add (Param.tendsto_apply_compact hg hgf hK hyx)).congr fun i => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      smul_eq_mul]
  have href := fun x => EquivNorm.le_two_mul_of_dist_ref_lt_log_two hN₀ x
  have key : ∀ ε, 0 < ε → ε ≤ b / 2 → ‖p.a‖ ≤ 1 - ρ₃ + 3 * s + 2 * ε := by
    intro ε hε hεb
    have h1 := ha.norm.eventually (lt_mem_nhds (show ‖p.a‖ - ε < ‖p.a‖ by linarith))
    have h2 := hlimT.norm.eventually (lt_mem_nhds (show 1 - s - ε < ‖p.W z T‖ by linarith))
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    obtain ⟨t, ht1, ht⟩ := exists_norm_one_norm_mul_add_eq (g i (y i)) (g i (T (y i)))
    have hs' : 0 < 1 + s := by linarith
    have hTy : N (T (y i)) ≤ 1 + s := (N.le_opNorm _ _).trans
      ((mul_le_mul hT (hy i) (N.nonneg _) hs'.le).trans (le_of_eq (mul_one _)))
    have hβ : ‖g i (T (y i))‖ ≤ N (T (y i)) :=
      (N.norm_apply_le_dual_mul _ _).trans (mul_le_of_le_one_left (N.nonneg _) (hg i))
    have hy4 : ‖y i‖ ≤ 4 := by linarith [(href (y i)).2, hy i]
    have hKy : b ≤ ‖K (y i)‖ := by
      have hsplit : T (y i) = K (y i) + c • y i := by
        simp only [hTdef, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        exact add_comm _ _
      have h3 : N (T (y i)) ≤ N (K (y i)) + ‖c‖ * N (y i) := by
        rw [hsplit, ← map_smul_eq_mul N c (y i)]
        exact map_add_le_add N _ _
      have h4 : ‖c‖ * N (y i) ≤ 1 - 4 * b :=
        (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans hc
      linarith [(href (K (y i))).1]
    have hJ := hsep t ht1 (y i) hy4 hKy
    set r : ℝ := (1 + s)⁻¹ with hrdef
    have hr0 : 0 < r := inv_pos.2 hs'
    have hr2 : 1 / 2 ≤ r := by
      rw [hrdef, one_div]
      exact inv_anti₀ hs' (by linarith)
    have hv : N ((r : 𝕜) • T (y i)) ≤ 1 := by
      rw [N.apply_ofReal_smul hr0.le, hrdef, inv_mul_le_iff₀ hs', mul_one]
      exact hTy
    have hw : N ((r : 𝕜) • (t • y i)) ≤ 1 := by
      rw [N.apply_ofReal_smul hr0.le, map_smul_eq_mul, ht1, one_mul, hrdef, inv_mul_le_iff₀ hs',
        mul_one]
      linarith [hy i]
    have hvw : a₀ / 2 ≤ ‖J ((r : 𝕜) • T (y i) - (r : 𝕜) • (t • y i))‖ := by
      rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr0]
      nlinarith [mul_le_mul_of_nonneg_left hJ hr0.le, mul_le_mul_of_nonneg_right hr2 ha₀.le]
    have hrot := hR _ _ hv hw hvw
    have hlow : r * (‖g i (y i)‖ + ‖g i (T (y i))‖) ≤
        N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) := by
      have hg' : g i ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) =
          (r : 𝕜) * (t * g i (y i) + g i (T (y i))) := by
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      calc r * (‖g i (y i)‖ + ‖g i (T (y i))‖) =
            ‖g i ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i))‖ := by
            rw [hg', norm_mul, RCLike.norm_ofReal, abs_of_pos hr0, ht]
        _ ≤ N.dual (g i) * N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) :=
            N.norm_apply_le_dual_mul _ _
        _ ≤ 1 * N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) :=
            mul_le_mul_of_nonneg_right (hg i) (N.nonneg _)
        _ = _ := one_mul _
    have hfin : ‖g i (y i)‖ + ‖g i (T (y i))‖ ≤ (1 + s) * (2 - ρ₃) := by
      have := hlow.trans hrot
      rwa [hrdef, inv_mul_le_iff₀ hs'] at this
    nlinarith [mul_nonneg hs0 hρ₃.le]
  have hmain : ‖p.a‖ ≤ 1 - ρ₃ + 3 * s := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (min (ε / 2) (b / 2)) (lt_min (by linarith) (by linarith)) (min_le_right _ _)
    have : min (ε / 2) (b / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  linarith

/-- **Local test (2)** (blueprint §3.4): there are `s` and `ρ` such that every parameter of `𝒲`
with first head of norm `≤ 1 - θ` and a large evaluation of `W(p)` lies in `𝒫_ρ`. -/
theorem exists_localTest₂ {N : EquivNorm 𝕜 X} {J : X →L[𝕜] H}
    (hN₂ : IsUKK N.dual WeakStarTendsto) (hN₃ : N.IsRotund J)
    (hN₀ : dist N (EquivNorm.ref 𝕜 X) < Real.log 2) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {b a₀ θ : ℝ} (hb : 0 < b)
    (ha₀ : 0 < a₀) (hθ : 0 < θ) :
    ∃ s > 0, s ≤ b / 12 ∧ s ≤ θ / 4 ∧ ∃ ρ > 0, ρ ≤ θ / 2 ∧ LocalTest₂ N J z b a₀ θ s ρ := by
  obtain ⟨ρ₂, hρ₂, hf⟩ := localTest₂_f (N := N) hN₂ hθ
  obtain ⟨ρ₃, hρ₃, ha⟩ := localTest₂_a hN₃ hN₀ hz1 hzK hb ha₀
  set s := min (min (b / 12) (θ / 4)) (min (ρ₃ / 8) 1) with hsdef
  have hs₁ : s ≤ b / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have hs₂ : s ≤ θ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₃ : s ≤ ρ₃ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₄ : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hs₀ : 0 < s := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity)
    one_pos)
  set ρ := min (min (θ / 2) ρ₂) (ρ₃ / 2) with hρdef
  have hρ₁ : ρ ≤ θ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂' : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃' : ρ ≤ ρ₃ / 2 := min_le_right _ _
  have hρ₀ : 0 < ρ := lt_min (lt_min (by positivity) hρ₂) (by positivity)
  refine ⟨s, hs₀, hs₁, hs₂, ρ, hρ₀, hρ₁, fun c K hK hc hsep hT p hp hpx hW => ?_⟩
  have hc1 : ‖c‖ ≤ 1 := hc.trans (by linarith)
  have hcp : θ / 2 ≤ ‖p.c‖ := localTest₂_c hz1 hzK hs₀.le hs₂ hK hc1 hT hp hpx hW
  have hfp := hf p hp hcp
  have hap := ha s hs₀.le (by linarith) hs₃ hs₄ c K hK hc hsep hT p hp hW
  refine ⟨hp, by linarith, by linarith, by linarith, by linarith⟩

end NormAttainment
