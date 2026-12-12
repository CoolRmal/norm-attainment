module

public import NormAttainment.Construction.Space
public import NormAttainment.Renorming.WeakAux

/-!
# Tails of weakly null sequences in `X`

For a weakly null sequence `w_n` in `X = Space 𝕜 S` and a level `l`, eventually `w_n` is close to
a finite vector supported after level `l` (`Tail.eventually_exists_tail_approx`).

## Proof

The projection `headProj M` onto the coordinates `j < M` (`M` the first coordinate of level
`l + 1`) is a finite sum of rank one operators `y ↦ e_j^*(y) e_j`, so it maps the weakly null
sequence `w_n` to a norm null sequence (`tendsto_headProj`). Approximate `w_n` by a finite vector
`z` with `‖w_n - z‖ ≤ η`; its tail `y = z - headProj M z` (the coordinates `j ≥ M`) is supported
after level `l`, and `w_n - y = (w_n - z) - headProj M (w_n - z) + headProj M w_n` has norm at
most `(1 + ‖headProj M‖) η + ‖headProj M w_n‖`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Tail

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The projection `y ↦ ∑_{j < M} e_j^*(y) e_j` onto the coordinates `j < M`. -/
def headProj (M : ℕ) : Space 𝕜 S →L[𝕜] Space 𝕜 S :=
  ∑ j ∈ Finset.range M, (coordFun 𝕜 S j).smulRight (ι 𝕜 S (Finsupp.single j 1))

theorem headProj_apply (M : ℕ) (y : Space 𝕜 S) :
    headProj S M y = ∑ j ∈ Finset.range M, coordFun 𝕜 S j y • ι 𝕜 S (Finsupp.single j 1) := by
  simp [headProj]

theorem headProj_ι (M : ℕ) (z : ℕ →₀ 𝕜) :
    headProj S M (ι 𝕜 S z) = ι 𝕜 S (z.filter (· < M)) := by
  rw [headProj_apply]
  simp only [coordFun_ι]
  have h : ∑ j ∈ Finset.range M, z j • Finsupp.single j (1 : 𝕜) = z.filter (· < M) := by
    ext i
    simp [Finsupp.single_apply, Finsupp.filter_apply]
  rw [← h, map_sum]
  simp only [map_smul]

/-- The head projection of a weakly null sequence is norm null. -/
theorem tendsto_headProj {w : ℕ → Space 𝕜 S} (hw : WeakTendsto 𝕜 w 0) (M : ℕ) :
    Tendsto (fun n => headProj S M (w n)) atTop (𝓝 0) := by
  have h : ∀ j ∈ Finset.range M, Tendsto
      (fun n => coordFun 𝕜 S j (w n) • ι 𝕜 S (Finsupp.single j 1)) atTop (𝓝 0) := by
    intro j _
    have := (hw (coordFun 𝕜 S j)).smul_const (ι 𝕜 S (Finsupp.single j 1))
    simpa using this
  have := tendsto_finsetSum (Finset.range M) h
  simp only [Finset.sum_const_zero] at this
  simpa [headProj_apply] using this

/-- Coordinates at or after the first coordinate of level `l + 1` have level `> l`. -/
theorem lt_lev_of_levelStart_le {t₀ l j : ℕ} (h : levelStart t₀ (l + 1) ≤ j) : l < lev t₀ j := by
  by_contra hc
  push Not at hc
  have h1 := lt_levelStart_lev_succ t₀ j
  have h2 := levelStart_mono t₀ (show lev t₀ j + 1 ≤ l + 1 by omega)
  omega

/-- **Tails of weakly null sequences**: eventually `w_n` is `δ`-close to a finite vector
supported after level `l`. -/
theorem eventually_exists_tail_approx {w : ℕ → Space 𝕜 S} (hw : WeakTendsto 𝕜 w 0) (l : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ y : ℕ →₀ 𝕜, (∀ j ∈ y.support, l < lev S.t₀ j) ∧
      ‖w n - ι 𝕜 S y‖ ≤ δ := by
  set M := levelStart S.t₀ (l + 1)
  set H : Space 𝕜 S →L[𝕜] Space 𝕜 S := headProj S M
  have hev : ∀ᶠ n in atTop, ‖H (w n)‖ < δ / 2 := by
    have h := (tendsto_headProj S hw M).norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  set η := δ / (2 * (1 + ‖H‖)) with hη_def
  have hH0 : 0 ≤ ‖H‖ := norm_nonneg _
  have hη : 0 < η := by positivity
  obtain ⟨z, hz⟩ := (denseRange_ι (𝕜 := 𝕜) (S := S)).exists_dist_lt (w n) hη
  rw [dist_eq_norm] at hz
  refine ⟨z.filter fun j => ¬ j < M, fun j hj => ?_, ?_⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hj
    exact lt_lev_of_levelStart_le (not_lt.1 hj.2)
  · have hsplit : ι 𝕜 S z = H (ι 𝕜 S z) + ι 𝕜 S (z.filter fun j => ¬ j < M) := by
      rw [headProj_ι, ← map_add, Finsupp.filter_add_filter_not]
    have hy : ι 𝕜 S (z.filter fun j => ¬ j < M) = ι 𝕜 S z - H (ι 𝕜 S z) :=
      eq_sub_of_add_eq' hsplit.symm
    have heq : w n - ι 𝕜 S (z.filter fun j => ¬ j < M) =
        (w n - ι 𝕜 S z) - H (w n - ι 𝕜 S z) + H (w n) := by
      rw [hy, map_sub]; abel
    rw [heq]
    calc ‖(w n - ι 𝕜 S z) - H (w n - ι 𝕜 S z) + H (w n)‖
        ≤ ‖w n - ι 𝕜 S z‖ + ‖H‖ * ‖w n - ι 𝕜 S z‖ + δ / 2 :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add le_rfl (H.le_opNorm _))) hn.le)
      _ ≤ η + ‖H‖ * η + δ / 2 := by gcongr
      _ = δ := by rw [hη_def]; field_simp; ring

end Tail

end NormAttainment.Construction
