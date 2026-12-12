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
  sorry

/-- Local test (2), first claim (blueprint §3.2, leaf): `‖c_p‖ ≥ θ / 2`. -/
theorem localTest₂_c {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {θ s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ θ / 4) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s) {p : Param 𝕜 X}
    (hp : p.IsParam N) (hpx : N p.x ≤ 1 - θ)
    (hW : 1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) : θ / 2 ≤ ‖p.c‖ := by
  sorry

/-- Local test (2), second claim (blueprint §3.2, leaf): the dual uniform Kadec–Klee drop at
separation `θ / 4` bounds `N* f` for parameters with `‖c_p‖ ≥ θ / 2`. -/
theorem localTest₂_f {N : EquivNorm 𝕜 X} (hN₂ : IsUKK N.dual WeakStarTendsto) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ ρ₂ > 0, ∀ p : Param 𝕜 X, p.IsParam N → θ / 2 ≤ ‖p.c‖ → N.dual p.f ≤ 1 - ρ₂ := by
  sorry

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
  sorry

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
