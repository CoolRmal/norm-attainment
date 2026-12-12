module

public import NormAttainment.Renorming.Perturb.Param

/-!
# The drop (renorm:drop)

Blueprint `blueprint/Perturb.md`, §4 (subsection "Two partitions and the choice of scales" of the
draft). `Drop N r κ`: along a convergent sequence of parameters with heads in the unit balls that
stays at `D`-distance `≥ r / 4` from its limit, `H` drops by `κ` in the limit. `exists_drop`
(leaf) produces `κ > 0` from the uniform Kadec–Klee properties of `N` and `N*`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- (renorm:drop) with drop `κ` at separation `r / 4` (blueprint §4). -/
def Drop (N : EquivNorm 𝕜 X) (r κ : ℝ) : Prop :=
  ∀ (p : ℕ → Param 𝕜 X) (q : Param 𝕜 X), (∀ i, N (p i).x ≤ 1) → (∀ i, N.dual (p i).f ≤ 1) →
    Param.Conv p q → (∀ i, r / 4 ≤ Param.D N (p i) q) →
    ∀ ε > 0, ∀ᶠ i in atTop, Param.H N (p i) ≤ Param.H N q - κ + ε

theorem Drop.mono {N : EquivNorm 𝕜 X} {r κ κ' : ℝ} (h : Drop N r κ) (hκ : κ' ≤ κ) :
    Drop N r κ' := fun p q hx hf hpq hD ε hε =>
  (h p q hx hf hpq hD ε hε).mono fun _ hi => by linarith

/-- The quantitative uniform Kadec–Klee drop (blueprint §4): if `u n → u₀` along `conv`,
`ν (u n) → L ≤ 1` and `ν (u n - u₀) ≥ σ` for all `n`, then `ν u₀ ≤ L - (σ / 2) ρ`, where `ρ` is
the drop of `ν` at separation `σ / 2` (applied to `u n / (L + η)` on a tail). -/
theorem le_sub_of_ukk_drop {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ν : EquivNorm 𝕜 E) {conv : (ℕ → E) → E → Prop}
    (hsmul : ∀ {u : ℕ → E} {x : E} (c : 𝕜), conv u x → conv (fun n => c • u n) (c • x))
    (hshift : ∀ {u : ℕ → E} {x : E} (k : ℕ), conv u x → conv (fun n => u (n + k)) x)
    (hlsc : ∀ {u : ℕ → E} {x : E} {C : ℝ}, conv u x → (∀ᶠ n in atTop, ν (u n) ≤ C) → ν x ≤ C)
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (hU : ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
      (∀ n, σ / 2 ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ)
    {u : ℕ → E} {u₀ : E} {L : ℝ} (hu : conv u u₀)
    (hL : Tendsto (fun n => ν (u n)) atTop (𝓝 L)) (hL1 : L ≤ 1)
    (hsep : ∀ n, σ ≤ ν (u n - u₀)) : ν u₀ ≤ L - σ / 2 * ρ := by
  have hle : ν u₀ ≤ L := by
    refine le_of_forall_pos_le_add fun η hη => hlsc hu ?_
    exact (hL.eventually (gt_mem_nhds (by linarith : L < L + η))).mono fun n hn => hn.le
  have hLσ : σ / 2 ≤ L := by
    have h1 : ∀ n, σ ≤ ν (u n) + ν u₀ := fun n => (hsep n).trans (map_sub_le_add ν _ _)
    have h2 : σ ≤ L + ν u₀ := ge_of_tendsto (hL.add_const (ν u₀)) (Eventually.of_forall h1)
    linarith
  have key : ∀ η, 0 < η → η ≤ 1 → ν u₀ ≤ (L + η) * (1 - ρ) := by
    intro η hη hη1
    have hLη : 0 < L + η := by linarith
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (by linarith : L < L + η)))
    set c : ℝ := (L + η)⁻¹ with hcdef
    have hc0 : 0 < c := inv_pos.2 hLη
    have h := hU (fun n => (c : 𝕜) • u (n + k)) ((c : 𝕜) • u₀) (hsmul _ (hshift k hu))
      (fun n => by
        rw [ν.apply_ofReal_smul hc0.le, hcdef, inv_mul_le_iff₀ hLη, mul_one]
        exact (hk (n + k) (Nat.le_add_left _ _)).le)
      (fun n => by
        rw [← smul_sub, ν.apply_ofReal_smul hc0.le, hcdef, le_inv_mul_iff₀ hLη]
        nlinarith [hsep (n + k), mul_le_mul_of_nonneg_right (show L + η ≤ 2 by linarith) hσ.le])
    rwa [ν.apply_ofReal_smul hc0.le, hcdef, inv_mul_le_iff₀ hLη] at h
  have hlim : ν u₀ ≤ L * (1 - ρ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    have h1 : min ε 1 ≤ ε := min_le_left _ _
    nlinarith [mul_nonneg (le_of_lt (lt_min hε one_pos)) hρ.le]
  nlinarith [mul_nonneg (sub_nonneg.2 hLσ) hρ.le]

/-- **The drop** (blueprint §4, leaf): `κ(r) = min (1 / 100) (r / 480 · min (ρ_N (r / 24))
(ρ_{N*} (r / 24)))` works. -/
theorem exists_drop (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜))
    (hN₂ : IsUKK N.dual WeakStarTendsto) {r : ℝ} (hr : 0 < r) : ∃ κ > 0, Drop N r κ := by
  obtain ⟨ρ₁, hρ₁, hU₁⟩ := hN₁ (r / 12 / 2) (by positivity)
  obtain ⟨ρ₂, hρ₂, hU₂⟩ := hN₂ (r / 12 / 2) (by positivity)
  have hmin₁ : min ρ₁ ρ₂ ≤ ρ₁ := min_le_left _ _
  have hmin₂ : min ρ₁ ρ₂ ≤ ρ₂ := min_le_right _ _
  refine ⟨r / 480 * min ρ₁ ρ₂, by positivity, ?_⟩
  intro p q hx hf hpq hD ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨hqx, hqf, hqa⟩ := hpq
  -- along `φ` the heads are eventually `r / 12`-separated in one coordinate
  have hev : ∀ᶠ i in atTop, r / 12 ≤ N ((p (φ i)).x - q.x) ∨
      r / 12 ≤ N.dual ((p (φ i)).f - q.f) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hqa.comp hφ.tendsto_atTop)).eventually
      (gt_mem_nhds (show (0 : ℝ) < r / 12 by positivity))
    refine h1.mono fun i hi => ?_
    by_contra hcon'
    push Not at hcon'
    have h2 := hD (φ i)
    simp only [Param.D] at h2
    simp only [Function.comp] at hi
    linarith [hcon'.1, hcon'.2]
  have hH : ∀ i, N (p (φ i)).x + N.dual (p (φ i)).f <
      N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 20 * ε := fun i => by
    have h := hφP i
    simp only [Param.H, not_le] at h
    linarith
  rcases frequently_or_distrib.1 hev.frequently with hA | hB
  · -- the first heads are separated
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hA
    have hmem : ∀ i, N (p (φ (ψ i))).x ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨N.nonneg _, hx _⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hmem
    have hL1 : L ≤ 1 := le_of_tendsto' hL fun i => hx _
    have hux : WeakTendsto 𝕜 (fun i => (p (φ (ψ (χ i)))).x) q.x :=
      ((hqx.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hdrop := le_sub_of_ukk_drop N (conv := WeakTendsto 𝕜) (fun c h => h.const_smul c)
      (fun k h => h.shift k) (fun h hC => N.le_of_weakTendsto h hC) (by positivity) hρ₁ hU₁
      hux hL hL1 (fun i => hψP (χ i))
    have hfx : WeakStarTendsto (fun i => (p (φ (ψ (χ i)))).f) q.f :=
      ((hqf.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hev2 : ∀ᶠ i in atTop, N.dual (p (φ (ψ (χ i)))).f ≤
        N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 10 * ε - L := by
      refine (hL.eventually (lt_mem_nhds (show L - 10 * ε < L by linarith))).mono fun i hi => ?_
      have := hH (ψ (χ i))
      simp only [Function.comp] at hi
      linarith
    have := N.dual_le_of_weakStarTendsto hfx hev2
    nlinarith
  · -- the second heads are separated
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hB
    have hmem : ∀ i, N.dual (p (φ (ψ i))).f ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨N.dual.nonneg _, hf _⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hmem
    have hL1 : L ≤ 1 := le_of_tendsto' hL fun i => hf _
    have huf : WeakStarTendsto (fun i => (p (φ (ψ (χ i)))).f) q.f :=
      ((hqf.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hdrop := le_sub_of_ukk_drop N.dual (conv := WeakStarTendsto)
      (fun c h => h.const_smul c) (fun k h => h.shift k)
      (fun h hC => N.dual_le_of_weakStarTendsto h hC) (by positivity) hρ₂ hU₂ huf hL hL1
      (fun i => hψP (χ i))
    have hxx : WeakTendsto 𝕜 (fun i => (p (φ (ψ (χ i)))).x) q.x :=
      ((hqx.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hev2 : ∀ᶠ i in atTop, N (p (φ (ψ (χ i)))).x ≤
        N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 10 * ε - L := by
      refine (hL.eventually (lt_mem_nhds (show L - 10 * ε < L by linarith))).mono fun i hi => ?_
      have := hH (ψ (χ i))
      simp only [Function.comp] at hi
      linarith
    have := N.le_of_weakTendsto hxx hev2
    nlinarith

end NormAttainment
