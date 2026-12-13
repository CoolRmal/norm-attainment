module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Gaussian matrices (for Lemma `split`, blueprint §4.4)

Lemma `split` is proved with a Gaussian matrix instead of a Haar-random orthogonal
transformation (see `Sim/Kashin.lean`). Real definitions:
* `gaussMat Ω m`: the law of `Γ : Ω × Fin m → ℝ` with independent `N(0,1)` entries;
* `gApply Γ y = Γ y : Ω → ℝ`, `gApplyT Γ u = Γᵀ u : Fin m → ℝ`;
* `OpNormLe R Γ`: the event `‖Γ‖ ≤ R √N` (`N = |Ω|`), in bilinear form.

Leaves: the laws of `Γ y`, `Γᵀ u` and `⟨x, Γ y⟩`; small-ball bounds for `ℓ₁` and `ℓ₂` balls;
the Gaussian tail. Events are arbitrary sets (measures are outer measures), so no measurability
is needed downstream.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.Kashin

/-- The law of an `Ω × m` matrix with independent standard Gaussian entries. -/
def gaussMat (Ω : Type*) [Fintype Ω] (m : ℕ) : Measure (Ω × Fin m → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- `Γ y`. -/
def gApply (Γ : Ω × Fin m → ℝ) (y : Fin m → ℝ) : Ω → ℝ := fun ω => ∑ j, Γ (ω, j) * y j

/-- `Γᵀ u`. -/
def gApplyT (Γ : Ω × Fin m → ℝ) (u : Ω → ℝ) : Fin m → ℝ := fun j => ∑ ω, Γ (ω, j) * u ω

/-- The event `‖Γ‖ ≤ R √N` (`N = |Ω|`), in bilinear form: `|⟨x, Γ y⟩| ≤ R √N ‖x‖₂ ‖y‖₂`. -/
def OpNormLe (R : ℝ) (Γ : Ω × Fin m → ℝ) : Prop :=
  ∀ (x : Ω → ℝ) (y : Fin m → ℝ), |∑ ω, x ω * gApply Γ y ω| ≤
    R * Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ ω, x ω ^ 2) * Real.sqrt (∑ j, y j ^ 2)

/-- For a unit vector `y`, `Γ y` is a standard Gaussian vector: its coordinates are
independent, each a sum of independent `N(0, yⱼ²)` (`gaussianReal_add_gaussianReal_of_indepFun`,
or characteristic functions). -/
theorem map_gApply_gaussMat (y : Fin m → ℝ) (hy : ∑ j, y j ^ 2 = 1) :
    (gaussMat Ω m).map (fun Γ => gApply Γ y) = Measure.pi (fun _ : Ω => gaussianReal 0 1) := by
  sorry

/-- `Γᵀ u` has independent `N(0, ‖u‖₂²)` coordinates. -/
theorem map_gApplyT_gaussMat (u : Ω → ℝ) :
    (gaussMat Ω m).map (fun Γ => gApplyT Γ u) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 (∑ ω, u ω ^ 2).toNNReal) := by
  sorry

/-- `⟨x, Γ y⟩` is `N(0, ‖x‖₂² ‖y‖₂²)`. -/
theorem map_inner_gApply_gaussMat (x : Ω → ℝ) (y : Fin m → ℝ) :
    (gaussMat Ω m).map (fun Γ => ∑ ω, x ω * gApply Γ y ω) =
      gaussianReal 0 ((∑ ω, x ω ^ 2) * ∑ j, y j ^ 2).toNNReal := by
  sorry

/-- Small `ℓ₁` balls: the standard Gaussian measure of `{g : ∑ |g(ω) - v(ω)| ≤ r}` is at most
its Lebesgue measure `(2r)^N / N!` (the density is `≤ (2π)^{-1/2} ≤ 1`;
`MeasureTheory.volume_sum_rpow_le` with `p = 1`). -/
theorem pi_gaussianReal_l1Ball_le (v : Ω → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Measure.pi (fun _ : Ω => gaussianReal 0 1) {g | ∑ ω, |g ω - v ω| ≤ r} ≤
      ENNReal.ofReal ((2 * r) ^ Fintype.card Ω / (Fintype.card Ω).factorial) := by
  sorry

/-- Small `ℓ₂` balls: for `g` with independent `N(0, s)` coordinates in `ℝᵐ`,
`Pr(‖g‖₂ ≤ t) ≤ (2t/(s m)^{1/2})ᵐ`.

*Proof.* Chernoff: `Pr(∑ gⱼ² ≤ t²) ≤ e^{λt²} (1 + 2λs)^{-m/2}`; with
`λ = m/(2t²) - 1/(2s)` (when `t² < ms`; otherwise the bound exceeds `1`) this is
`≤ (e t²/(ms))^{m/2}`, and `e ≤ 4`. -/
theorem pi_gaussianReal_l2Ball_le {s : NNReal} (hs : 0 < s) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 s) {g | ∑ j, g j ^ 2 ≤ t ^ 2} ≤
      ENNReal.ofReal ((2 * t / Real.sqrt (s * m)) ^ m) := by
  sorry

/-- Gaussian tail: `Pr(|g| ≥ t) ≤ 2 exp(-t²/(2s))` for `g ~ N(0, s)` (Chernoff with
`mgf_gaussianReal`). -/
theorem gaussianReal_abs_ge_le {s : NNReal} (hs : 0 < s) (t : ℝ) :
    gaussianReal 0 s {g | t ≤ |g|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) := by
  sorry

end NormAttainment.Nuclear.Sim.Kashin
