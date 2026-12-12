module

public import NormAttainment.Nuclear.Defs
public import NormAttainment.Nuclear.Lim.Escape

/-!
# The Schur property from the slack between stages

Blueprint `blueprint/Nuclear.md`, §5.5 (Lemma `schur` of the draft). Completeness of `X` is not
used. Write `θ = 1 - η > 0` and `δ = min(1/12, θ/8)`.

*Reduction.* Suppose `uₙ → x` weakly but not in norm. Then `‖u_{φ(j)} - x‖ ≥ ε > 0` along a
subsequence, and `w_j = (u_{φ(j)} - x)/‖u_{φ(j)} - x‖` is a normalized weakly null sequence,
since `|f(w_j)| ≤ ε⁻¹ |f(u_{φ(j)}) - f(x)|`. (No boundedness argument is needed.)

*Escape* (`Lim.eventually_lt_infDist`). For each stage, eventually `dist(wₙ, E m) > 1/3`.

*One step.* Let `|f| ≤ ‖·‖` on `E m`. Take `n ≥ m` with `dist(wₙ, E m) > 1/3`, and `z` in a
later stage `E m'` (`m' > m`) with `‖wₙ - z‖ < δ`; then `dist(z, E m) ≥ 1/4`. Take `h` of norm
`≤ 1`, vanishing on `E m`, with `h(z) = dist(z, E m)` (`Lim.exists_dual_eq_infDist`), and `f₁`
from `Slack (E m) (E m') η` applied to `f`. Let `s` be the sign of `f₁(z)`. Then
`f' = f₁ + s θ h` agrees with `f` on `E m`, satisfies `|f'| ≤ ‖·‖` on `E m'` by (slack), and
`|f'(z)| = |f₁(z)| + θ h(z) ≥ θ/4`.

*Limit.* Iterating from `f = 0` on `E 0` gives stages `m₀ < m₁ < ⋯`, functionals `fₖ`
compatible on these stages, indices `nₖ ≥ mₖ ≥ k` and `zₖ ∈ E m_{k+1}` with
`‖w_{nₖ} - zₖ‖ < δ` and `|f_{k+1}(zₖ)| ≥ θ/4`. The compatible functionals come from one `g`
with `‖g‖ ≤ 1` (`Lim.exists_dual_of_compatible`, by Hahn–Banach). Then
`|g(w_{nₖ})| ≥ |f_{k+1}(zₖ)| - ‖w_{nₖ} - zₖ‖ ≥ θ/4 - δ ≥ θ/8` for all `k`, contradicting
`g(w_{nₖ}) → 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Lim

/-- The heart of Lemma `schur`: there is no normalized weakly null sequence. -/
theorem not_weaklyNull_of_slack {E : ℕ → Submodule ℝ X} (hmono : Monotone E)
    (hfin : ∀ m, FiniteDimensional ℝ (E m)) (hdense : Dense (⋃ m, (E m : Set X))) {η : ℝ}
    (hη : η < 1) (hslack : ∀ m m', m ≤ m' → Slack (E m) (E m') η) {w : ℕ → X}
    (hw1 : ∀ n, ‖w n‖ = 1)
    (hw : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (w n)) atTop (𝓝 0)) : False := by
  have hθ : 0 < 1 - η := by linarith
  set δ : ℝ := min (1 / 12) ((1 - η) / 8) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 12 := min_le_left _ _
  have hδ2 : δ ≤ (1 - η) / 8 := min_le_right _ _
  -- One step: a later stage, a late term of the sequence approximated there, and a new
  -- functional, large at the approximation, obtained from (slack).
  have step : ∀ (m : ℕ) (f : StrongDual ℝ X), (∀ y ∈ E m, |f y| ≤ ‖y‖) →
      ∃ (m' : ℕ) (f' : StrongDual ℝ X) (n : ℕ) (z : X), m < m' ∧ m ≤ n ∧
        (∀ y ∈ E m', |f' y| ≤ ‖y‖) ∧ (∀ y ∈ E m, f' y = f y) ∧ z ∈ E m' ∧
        ‖w n - z‖ < δ ∧ (1 - η) / 4 ≤ |f' z| := by
    intro m f hf
    have := hfin m
    obtain ⟨n, hn1, hn2⟩ :=
      ((eventually_lt_infDist (E m) hw1 hw).and (eventually_ge_atTop m)).exists
    obtain ⟨z, hzU, hz⟩ := hdense.exists_dist_lt (w n) hδ
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hzU
    have hzm' : z ∈ E (max j (m + 1)) := hmono (le_max_left _ _) hj
    have hdz : 1 / 4 ≤ Metric.infDist z (E m) := by
      have := Metric.infDist_le_infDist_add_dist (x := w n) (y := z) (s := (E m : Set X))
      linarith
    obtain ⟨h, hh1, hh0, hhz⟩ := exists_dual_eq_infDist (E m) z
    obtain ⟨f₁, hf₁eq, hf₁⟩ := hslack m (max j (m + 1)) (by omega) f hf
    have hhb : ∀ y ∈ E (max j (m + 1)), |h y| ≤ ‖y‖ := fun y _ => by
      calc |h y| = ‖h y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖h‖ * ‖y‖ := h.le_opNorm y
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
    have key := hf₁ h hh0 hhb
    have hwz : ‖w n - z‖ < δ := by rwa [← dist_eq_norm]
    have hθz : (1 - η) / 4 ≤ (1 - η) * Metric.infDist z (E m) := by nlinarith
    by_cases hs : 0 ≤ f₁ z
    · refine ⟨max j (m + 1), f₁ + (1 - η) • h, n, z, by omega, hn2, fun y hy => ?_,
        fun y hy => ?_, hzm', hwz, ?_⟩
      · simpa using (key y hy).1
      · simp [hf₁eq y hy, hh0 y hy]
      · have : (f₁ + (1 - η) • h) z = f₁ z + (1 - η) * Metric.infDist z (E m) := by
          simp [hhz]
        rw [this, abs_of_nonneg (by nlinarith)]
        linarith
    · refine ⟨max j (m + 1), f₁ - (1 - η) • h, n, z, by omega, hn2, fun y hy => ?_,
        fun y hy => ?_, hzm', hwz, ?_⟩
      · simpa using (key y hy).2
      · simp [hf₁eq y hy, hh0 y hy]
      · have : (f₁ - (1 - η) • h) z = f₁ z - (1 - η) * Metric.infDist z (E m) := by
          simp [hhz]
        rw [this, abs_of_neg (by linarith)]
        linarith
  choose! M' F' N' Z' hM' hN' hF'bd hF'eq hZ'mem hZ'near hZ'big using step
  -- Iterate the step from the zero functional on the stage `E 0`.
  let st : ℕ → ℕ × StrongDual ℝ X := fun k =>
    Nat.rec (0, 0) (fun _ p => (M' p.1 p.2, F' p.1 p.2)) k
  have hsts : ∀ k, st (k + 1) = (M' (st k).1 (st k).2, F' (st k).1 (st k).2) := fun k => rfl
  have hinv : ∀ k, ∀ y ∈ E (st k).1, |(st k).2 y| ≤ ‖y‖ := by
    intro k
    induction k with
    | zero => intro y _; simp [st]
    | succ k ih => rw [hsts]; exact hF'bd _ _ ih
  have hm : ∀ k, (st k).1 < (st (k + 1)).1 := fun k => by
    rw [hsts]; exact hM' _ _ (hinv k)
  have hsm : StrictMono fun k => (st k).1 := strictMono_nat_of_lt_succ hm
  have hcompat1 : ∀ k, ∀ y ∈ E (st k).1, (st (k + 1)).2 y = (st k).2 y := fun k y hy => by
    rw [hsts]; exact hF'eq _ _ (hinv k) y hy
  have hcompat : ∀ j k, j ≤ k → ∀ y ∈ E (st j).1, (st k).2 y = (st j).2 y := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro y _; rfl
    | succ k hjk ih =>
      intro y hy
      rw [hcompat1 k y (hmono (hsm.monotone hjk) hy), ih y hy]
  obtain ⟨g, hg1, hg⟩ := exists_dual_of_compatible (S := fun k => E (st k).1)
    (fun j k hjk => hmono (hsm.monotone hjk)) hinv hcompat
  -- The limit functional stays large on the selected terms of the sequence.
  have hlow : ∀ k, (1 - η) / 8 ≤ |g (w (N' (st k).1 (st k).2))| := by
    intro k
    set z := Z' (st k).1 (st k).2
    set n := N' (st k).1 (st k).2
    have hz : z ∈ E (st (k + 1)).1 := by rw [hsts]; exact hZ'mem _ _ (hinv k)
    have hgz : g z = (st (k + 1)).2 z := hg (k + 1) z hz
    have hbig : (1 - η) / 4 ≤ |(st (k + 1)).2 z| := by rw [hsts]; exact hZ'big _ _ (hinv k)
    have hnear : ‖w n - z‖ < δ := hZ'near _ _ (hinv k)
    have hdiff : |g z - g (w n)| ≤ ‖w n - z‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      calc ‖g (z - w n)‖ ≤ ‖g‖ * ‖z - w n‖ := g.le_opNorm _
        _ ≤ 1 * ‖z - w n‖ := by gcongr
        _ = ‖w n - z‖ := by rw [one_mul, norm_sub_rev]
    have := abs_sub_abs_le_abs_sub (g z) (g (w n))
    rw [hgz] at this hdiff
    linarith
  have hnk : ∀ k, k ≤ N' (st k).1 (st k).2 := fun k =>
    (hsm.id_le k).trans (hN' _ _ (hinv k))
  have hlim : Tendsto (fun k => g (w (N' (st k).1 (st k).2))) atTop (𝓝 0) :=
    (hw g).comp (tendsto_atTop_mono hnk tendsto_id)
  have h0 : |(0 : ℝ)| < (1 - η) / 8 := by rw [abs_zero]; linarith
  obtain ⟨k, hk⟩ := (hlim.abs.eventually (gt_mem_nhds h0)).exists
  linarith [hlow k]

end Lim

/-- **Schur property.** -/
theorem hasSchur_of_slack [CompleteSpace X] {E : ℕ → Submodule ℝ X} (hmono : Monotone E)
    (hfin : ∀ m, FiniteDimensional ℝ (E m)) (hdense : Dense (⋃ m, (E m : Set X))) {η : ℝ}
    (hη : η < 1) (hslack : ∀ m m', m ≤ m' → Slack (E m) (E m') η) : HasSchur ℝ X := by
  intro u x hux
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  have hfr : ∃ᶠ n in atTop, ε ≤ ‖u n - x‖ := Filter.frequently_atTop.2 fun N => by
    obtain ⟨n, hn, h⟩ := hfreq N
    exact ⟨n, hn, by rwa [← dist_eq_norm]⟩
  obtain ⟨φ, hφ, hφε⟩ := Filter.extraction_of_frequently_atTop hfr
  have hpos : ∀ j, 0 < ‖u (φ j) - x‖ := fun j => lt_of_lt_of_le hε (hφε j)
  refine Lim.not_weaklyNull_of_slack hmono hfin hdense hη hslack
    (w := fun j => ‖u (φ j) - x‖⁻¹ • (u (φ j) - x)) (fun j => ?_) (fun f => ?_)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos j).ne']
  · have h1 : Tendsto (fun j => f (u (φ j)) - f x) atTop (𝓝 0) := by
      have := ((hux f).comp hφ.tendsto_atTop).sub_const (f x)
      simpa using this
    have h2 : Tendsto (fun j => ε⁻¹ * ‖f (u (φ j)) - f x‖) atTop (𝓝 0) := by
      simpa using h1.norm.const_mul ε⁻¹
    refine squeeze_zero_norm (fun j => ?_) h2
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, norm_norm, map_sub]
    gcongr
    exact hφε j

end NormAttainment.Nuclear
