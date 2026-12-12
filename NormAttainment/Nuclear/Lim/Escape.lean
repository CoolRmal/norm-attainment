module

public import NormAttainment.Nuclear.Defs

/-!
# Functionals for the Schur property

Helpers for `NormAttainment/Nuclear/Schur.lean` (blueprint `blueprint/Nuclear.md`, §5.5).

* `exists_dual_eq_infDist`: for a subspace `F` and a point `z` there is `h` with `‖h‖ ≤ 1`,
  `h = 0` on `F` and `h z = dist(z, F)`. Take a norming functional of `z + F` in the quotient
  `X ⧸ F`, whose norm is the distance to `F`, and compose with the quotient map.
* `eventually_lt_infDist`: a normalized weakly null sequence `(wₙ)` eventually has distance
  `> 1/3` from a finite-dimensional subspace `F`. Otherwise, along a subsequence there are
  `eₙ ∈ F` with `‖wₙ - eₙ‖ < 5/12`. They lie in the compact set `F ∩ 2B`, so a further
  subsequence converges to some `a ∈ F`. Then `‖a‖ ≥ 1 - 5/12 = 7/12`. But `wₙ - eₙ` tends
  weakly to `-a`, so `|f(a)| ≤ 5/12` for every `f` of norm `≤ 1`, and a norming functional
  gives `‖a‖ ≤ 5/12`.
* `exists_dual_of_compatible`: functionals `fₖ` that are compatible on an increasing sequence of
  subspaces `Sₖ` (`fₖ = fⱼ` on `Sⱼ` for `j ≤ k`), with `|fₖ| ≤ ‖·‖` on `Sₖ`, define a linear
  functional of norm `≤ 1` on `⋃ₖ Sₖ`. A Hahn–Banach extension of it agrees with every `fₖ` on
  `Sₖ`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Lim

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A functional of norm `≤ 1` vanishing on `F` and equal to the distance to `F` at `z`. -/
theorem exists_dual_eq_infDist (F : Submodule ℝ X) (z : X) :
    ∃ h : StrongDual ℝ X, ‖h‖ ≤ 1 ∧ (∀ y ∈ F, h y = 0) ∧ h z = Metric.infDist z F := by
  obtain ⟨ψ, hψ, hψz⟩ := exists_dual_vector'' ℝ (Submodule.Quotient.mk z : X ⧸ F)
  refine ⟨ψ.comp F.mkQL, ?_, fun y hy => ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    calc ‖ψ (F.mkQL y)‖ ≤ ‖ψ‖ * ‖F.mkQL y‖ := ψ.le_opNorm _
      _ ≤ 1 * ‖y‖ := by
        gcongr
        exact Submodule.Quotient.norm_mk_le F y
  · simp [(Submodule.Quotient.mk_eq_zero F).2 hy]
  · have h1 : ‖(Submodule.Quotient.mk z : X ⧸ F)‖ = Metric.infDist z F :=
      QuotientAddGroup.norm_mk (S := F.toAddSubgroup) z
    simpa [h1] using hψz

/-- A normalized weakly null sequence eventually has distance `> 1/3` from a
finite-dimensional subspace. -/
theorem eventually_lt_infDist (F : Submodule ℝ X) [FiniteDimensional ℝ F] {w : ℕ → X}
    (hw1 : ∀ n, ‖w n‖ = 1)
    (hw : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (w n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 1 / 3 < Metric.infDist (w n) F := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφd⟩ := Filter.extraction_of_frequently_atTop hcon
  have hne : (F : Set X).Nonempty := ⟨0, F.zero_mem⟩
  have hex : ∀ j, ∃ e ∈ (F : Set X), dist (w (φ j)) e < 5 / 12 := fun j =>
    (Metric.infDist_lt_iff hne).1 (by linarith [not_lt.1 (hφd j)])
  choose e heF hed using hex
  have hed' : ∀ j, ‖w (φ j) - e j‖ < 5 / 12 := fun j => by rw [← dist_eq_norm]; exact hed j
  set K : Set X := (Subtype.val : F → X) '' Metric.closedBall (0 : F) 2 with hKdef
  have hK : IsCompact K := (isCompact_closedBall (0 : F) 2).image continuous_subtypeVal
  have heK : ∀ j, e j ∈ K := fun j => by
    refine ⟨⟨e j, heF j⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe]
    have h1 := norm_sub_norm_le (e j) (w (φ j))
    rw [hw1, norm_sub_rev] at h1
    show ‖e j‖ ≤ 2
    linarith [hed' j]
  obtain ⟨a, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq heK
  have h1 : 7 / 12 ≤ ‖a‖ := by
    refine ge_of_tendsto' hlim.norm fun j => ?_
    have h := norm_sub_norm_le (w (φ (ψ j))) (e (ψ j))
    rw [hw1] at h
    show 7 / 12 ≤ ‖e (ψ j)‖
    linarith [hed' (ψ j)]
  obtain ⟨f, hf1, hfa⟩ := exists_dual_vector'' ℝ a
  have h2 : Tendsto (fun j => f (w (φ (ψ j))) - f (e (ψ j))) atTop (𝓝 (0 - f a)) := by
    have hA : Tendsto (fun j => f (w (φ (ψ j)))) atTop (𝓝 0) :=
      (hw f).comp (hφ.comp hψ).tendsto_atTop
    have hB : Tendsto (fun j => f (e (ψ j))) atTop (𝓝 (f a)) :=
      (f.continuous.tendsto a).comp hlim
    exact hA.sub hB
  have h3 : ∀ j, |f (w (φ (ψ j))) - f (e (ψ j))| ≤ 5 / 12 := fun j => by
    rw [← map_sub, ← Real.norm_eq_abs]
    calc ‖f (w (φ (ψ j)) - e (ψ j))‖ ≤ ‖f‖ * ‖w (φ (ψ j)) - e (ψ j)‖ := f.le_opNorm _
      _ ≤ 1 * (5 / 12) := by
        gcongr
        exact (hed' (ψ j)).le
      _ = 5 / 12 := one_mul _
  have h4 : |0 - f a| ≤ 5 / 12 := le_of_tendsto' h2.abs h3
  rw [zero_sub, abs_neg] at h4
  have h5 : f a = ‖a‖ := by simpa using hfa
  rw [h5, abs_of_nonneg (norm_nonneg a)] at h4
  linarith

/-- Compatible functionals on an increasing sequence of subspaces, bounded by the norm there,
come from one functional of norm `≤ 1`. -/
theorem exists_dual_of_compatible {S : ℕ → Submodule ℝ X} (hS : Monotone S)
    {f : ℕ → StrongDual ℝ X} (hbd : ∀ k, ∀ x ∈ S k, |f k x| ≤ ‖x‖)
    (hcompat : ∀ j k, j ≤ k → ∀ x ∈ S j, f k x = f j x) :
    ∃ g : StrongDual ℝ X, ‖g‖ ≤ 1 ∧ ∀ k, ∀ x ∈ S k, g x = f k x := by
  set T : Submodule ℝ X := ⨆ k, S k with hT
  have hmemT : ∀ {x : X}, x ∈ T ↔ ∃ k, x ∈ S k := fun {x} =>
    Submodule.mem_iSup_of_directed S hS.directed_le
  have hmem : ∀ x : T, ∃ k, (x : X) ∈ S k := fun x => hmemT.1 x.2
  let idx : T → ℕ := fun x => Classical.choose (hmem x)
  have hidx : ∀ x : T, (x : X) ∈ S (idx x) := fun x => Classical.choose_spec (hmem x)
  have hval : ∀ (x : T) k, (x : X) ∈ S k → f (idx x) x = f k x := by
    intro x k hk
    rw [← hcompat (idx x) (max (idx x) k) (le_max_left _ _) x (hidx x),
      ← hcompat k (max (idx x) k) (le_max_right _ _) x hk]
  let g₀ : T →ₗ[ℝ] ℝ :=
    { toFun := fun x => f (idx x) x
      map_add' := fun x y => by
        have hx : (x : X) ∈ S (max (idx x) (idx y)) := hS (le_max_left _ _) (hidx x)
        have hy : (y : X) ∈ S (max (idx x) (idx y)) := hS (le_max_right _ _) (hidx y)
        have hxy : ((x + y : T) : X) ∈ S (max (idx x) (idx y)) := by
          simpa using (S _).add_mem hx hy
        rw [hval (x + y) _ hxy, hval x _ hx, hval y _ hy]
        simp
      map_smul' := fun c x => by
        have hcx : ((c • x : T) : X) ∈ S (idx x) := by
          simpa using (S (idx x)).smul_mem c (hidx x)
        rw [hval (c • x) _ hcx]
        simp }
  have hg₀ : ∀ x : T, ‖g₀ x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul, Real.norm_eq_abs]
    exact hbd (idx x) x (hidx x)
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq T (g₀.mkContinuous 1 hg₀)
  refine ⟨g, hgn ▸ LinearMap.mkContinuous_norm_le _ zero_le_one _, fun k x hx => ?_⟩
  have hxT : x ∈ T := hmemT.2 ⟨k, hx⟩
  have := hg ⟨x, hxT⟩
  rw [LinearMap.mkContinuous_apply] at this
  rw [show x = ((⟨x, hxT⟩ : T) : X) from rfl, this]
  exact hval ⟨x, hxT⟩ k hx

end NormAttainment.Nuclear.Lim
