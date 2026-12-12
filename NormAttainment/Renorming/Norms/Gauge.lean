module

public import NormAttainment.Renorming.Norms.Dual

/-!
# Equivalent norms with a prescribed closed unit ball

For a bounded set `S` in a normed space `E` over `𝕜` (`RCLike`) whose closed absolutely convex
hull `closedAbsConvexHull 𝕜 S` is a neighbourhood of `0`, `EquivNorm.ofSet 𝕜 S` is the equivalent
norm whose closed unit ball is `closedAbsConvexHull 𝕜 S` (the gauge of that set). Its dual norm is
`f ↦ sup_{s ∈ S} ‖f s‖`. This is the toolbox for the perturbation step of Section 3 of the draft
(subsections "The new unit ball" and "Excluding large evaluations"), which replaces the unit ball
`B` of a norm `N` by `B' = closed aconv ((B ∩ V°) ∪ U)`: this is `N.perturb V U` below.

Absolute convexity over `𝕜` uses the partial order of `𝕜` from the scope `ComplexOrder` (opened in
this file; stating `closedAbsConvexHull 𝕜 S` elsewhere needs `open scoped ComplexOrder`). Since
`Convex 𝕜 s ↔ Convex ℝ s` for `RCLike` scalars (`convex_RCLike_iff_convex_real`),
`closedAbsConvexHull 𝕜 S` is the smallest closed, convex and balanced set containing `S`;
Mathlib's `closedAbsConvexHull_eq_closure_absConvexHull` rewrites it as
`closure (absConvexHull 𝕜 S)`.

## Main API

Most statements assume `h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0` and `hb : IsBounded S`; otherwise
`ofSet 𝕜 S` is the norm of `E` (`ofSet_eq_ref_of_not`). Sufficient conditions for `h0`:
`closedAbsConvexHull_mem_nhds_of_mem_nhds` (`S ∈ 𝓝 0`) and
`EquivNorm.closedAbsConvexHull_mem_nhds_of_forall_le` (`{N ≤ a} ⊆ closedAbsConvexHull 𝕜 S` for an
equivalent norm `N` and `a > 0`); for `hb`: `EquivNorm.isBounded_of_forall_le` (`N ≤ b` on `S`).
All names below are in the namespace `NormAttainment.EquivNorm`.

* `ofSet_le_one_iff`: `ofSet 𝕜 S x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S` (and
  `ofSet_le_one_iff_mem_closure` with `closure (absConvexHull 𝕜 S)`); `ofSet_le_one_of_mem`;
  `ofSet_le_iff_mem_smul` (`ofSet 𝕜 S x ≤ t ↔ x ∈ (t : 𝕜) • closedAbsConvexHull 𝕜 S`, `t > 0`).
* The gauge: `ofSet_apply_eq_sInf` (`ofSet 𝕜 S x = sInf {r > 0 | x ∈ (r : 𝕜) • closedAbsConvexHull
  𝕜 S}`) and `ofSet_apply_eq_gauge` (`= gauge (closedAbsConvexHull 𝕜 S) x` for any real structure
  `[NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]`).
* `ofSet_le_iff_forall` (bipolar formula):
  `ofSet 𝕜 S x ≤ t ↔ ∀ f, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ t`, and
  `mem_closedAbsConvexHull_iff_forall` (the bipolar theorem for such `S`).
* The dual norm: `dual_ofSet_le_iff` (`(ofSet 𝕜 S).dual f ≤ c ↔ ∀ s ∈ S, ‖f s‖ ≤ c` for
  `0 ≤ c`), `dual_ofSet_le_one_iff_mem_polar`, `norm_apply_le_dual_ofSet`, `dual_ofSet_eq_iSup`
  (`= ⨆ s : S, ‖f s‖`) and `exists_lt_norm_apply_of_lt_dual_ofSet` (the generating description:
  `t < (ofSet 𝕜 S).dual f` gives `s ∈ S` with `t < ‖f s‖`).
* Comparison with an equivalent norm `N`: `le_mul_ofSet` (`N x ≤ b * ofSet 𝕜 S x` if `N ≤ b` on
  `S`), `ofSet_le_inv_mul` (`ofSet 𝕜 S x ≤ a⁻¹ * N x` if `{N ≤ a} ⊆ closedAbsConvexHull 𝕜 S`),
  the quotient forms `div_le_ofSet` and `ofSet_le_div`, and for the metric `d`:
  `dist_ofSet_le` (`d(ofSet 𝕜 S, N) ≤ max (log b) (-log a)` under both conditions) and
  `dist_ofSet_le_log` (`≤ log c` when `c⁻¹ B ⊆ B' ⊆ c B`). Monotonicity: `ofSet_le_of_subset`.
  Sanity check: `ofSet_setOf_le_one` (`ofSet 𝕜 {x | N x ≤ 1} = N`).
* Comparison with the norm of `E`: `norm_le_mul_ofSet`, `norm_div_le_ofSet`
  (`‖x‖ / R ≤ ofSet 𝕜 S x` if `‖s‖ ≤ R` on `S`), `ofSet_le_inv_mul_norm`, `ofSet_le_norm_div`
  (`ofSet 𝕜 S x ≤ ‖x‖ / r` if `ball 0 r ⊆ closedAbsConvexHull 𝕜 S`).

## The perturbed norm of the draft

For an equivalent norm `N` with unit ball `B = {x | N x ≤ 1}`, a set `V` of functionals with
polar `V° = {x | ∀ g ∈ V, ‖g x‖ ≤ 1}` and a set `U` of vectors,
`N.perturb V U = ofSet 𝕜 (N.perturbSet V U)` where `N.perturbSet V U = (B ∩ V°) ∪ U`. The lemmas
assume `hV : ∀ g ∈ V, N.dual g ≤ cV` and `hU : ∀ u ∈ U, N u ≤ cU`; write `N' = N.perturb V U`
and `B* = {f | N.dual f ≤ 1}`.

* `perturb_le_one_iff`, `perturb_le_one_of_mem`, `perturb_le_one_of_mem_left`,
  `perturb_le_one_of_mem_right`: the generators lie in the new unit ball.
* `perturb_le_of_le`: `N' x ≤ t` whenever `N x ≤ t` and `‖g x‖ ≤ t` for all `g ∈ V`, i.e.
  `N' ≤ max N (sup_{g ∈ V} ‖g ·‖)`; contrapositive `lt_or_exists_lt_of_lt_perturb`
  (`t < N' x` gives `t < N x` or some `g ∈ V` with `t < ‖g x‖`). This is the primal form of the
  inclusion `(B')° ⊆ closed aconv (B* ∪ V)` of the draft, and needs no reflexivity.
* `perturb_le_mul` (`N' ≤ c N` if `cV = c ≥ 1`, i.e. `c⁻¹ B ⊆ B'`), `le_mul_perturb`
  (`N ≤ c N'` if `cU = c ≥ 1`, i.e. `B' ⊆ c B`) and `dist_perturb_le` (`d(N', N) ≤ log c`).
* The dual norm: `dual_perturb_le_iff`
  (`N'* f ≤ t ↔ (‖f x‖ ≤ t on B ∩ V°) ∧ (‖f u‖ ≤ t on U)`), `dual_perturb_eq_iSup`,
  `dual_perturb_le` (`N'* f ≤ t` if `N* f ≤ t` and `‖f u‖ ≤ t` on `U`),
  `dual_perturb_le_one_of_mem` (`V ⊆ (B')°` when `‖g u‖ ≤ 1` for `g ∈ V`, `u ∈ U`) and
  `exists_lt_of_lt_dual_perturb` (the generating description of `B'`).
* `ofSet_union_le_dual_perturb`, `mem_closedAbsConvexHull_of_dual_perturb_le_one`: on a reflexive
  space, `(B')° ⊆ closed aconv (B* ∪ V)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real Bornology Metric
open scoped ComplexOrder Pointwise

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-! ### Closed absolutely convex hulls, seminorms and gauges -/

section SeminormClass

variable {F : Type*} [FunLike F E ℝ] [SeminormClass F 𝕜 E]

/-- Sublevel sets of a seminorm are absolutely convex. -/
theorem absConvex_setOf_le (p : F) (c : ℝ) : AbsConvex 𝕜 {x | p x ≤ c} := by
  refine ⟨fun a ha y hy => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    show p (a • z) ≤ c
    rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg p z) ha).trans hz
  · have h1 : ‖a‖ + ‖b‖ = 1 := by
      have : ((‖a‖ + ‖b‖ : ℝ) : 𝕜) = 1 := by
        rw [RCLike.ofReal_add, RCLike.norm_of_nonneg' ha, RCLike.norm_of_nonneg' hb, hab]
      exact_mod_cast this
    show p (a • x + b • y) ≤ c
    calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
      _ = ‖a‖ * p x + ‖b‖ * p y := by rw [map_smul_eq_mul, map_smul_eq_mul]
      _ ≤ ‖a‖ * c + ‖b‖ * c := by
        gcongr
        · exact hx
        · exact hy
      _ = c := by rw [← add_mul, h1, one_mul]

/-- The closed absolutely convex hull of `S` lies in every closed sublevel set of a continuous
seminorm containing `S`. -/
theorem closedAbsConvexHull_subset_setOf_le {p : F} (hp : Continuous p) {S : Set E} {c : ℝ}
    (h : ∀ s ∈ S, p s ≤ c) : closedAbsConvexHull 𝕜 S ⊆ {x | p x ≤ c} :=
  closedAbsConvexHull_min h (absConvex_setOf_le p c) (isClosed_le hp continuous_const)

end SeminormClass

variable {S : Set E}

theorem closedAbsConvexHull_subset_setOf_norm_apply_le (f : StrongDual 𝕜 E) {c : ℝ}
    (h : ∀ s ∈ S, ‖f s‖ ≤ c) : closedAbsConvexHull 𝕜 S ⊆ {x | ‖f x‖ ≤ c} :=
  closedAbsConvexHull_subset_setOf_le (p := (normSeminorm 𝕜 𝕜).comp f.toLinearMap)
    (continuous_norm.comp f.continuous) h

theorem nonempty_of_closedAbsConvexHull_mem_nhds (h : closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E)) :
    S.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  have h1 : closedAbsConvexHull 𝕜 (∅ : Set E) ⊆ ∅ :=
    closedAbsConvexHull_min subset_rfl AbsConvex.empty isClosed_empty
  exact h1 (mem_of_mem_nhds h)

theorem closedAbsConvexHull_mem_nhds_of_mem_nhds (h : S ∈ 𝓝 (0 : E)) :
    closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E) :=
  mem_of_superset h subset_closedAbsConvexHull

/-- The gauge only depends on the action of the real scalars through `𝕜`. -/
theorem gauge_eq_sInf_ofReal_smul {X : Type*} [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] (s : Set X) (x : X) :
    gauge s x = sInf {r : ℝ | 0 < r ∧ x ∈ (r : 𝕜) • s} := by
  have hs : ∀ r : ℝ, ((r : 𝕜) • s : Set X) = r • s := fun r => by
    ext y
    simp only [Set.mem_smul_set, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp only [gauge_def, hs]
  rfl

/-! ### Equivalent norms and their balls -/

namespace EquivNorm

/-- Homogeneity: if `p ≤ c` on the `M`-ball of radius `t > 0`, then `p ≤ (c / t) M`. -/
theorem apply_le_div_mul_of_forall_le {F : Type*} [FunLike F E ℝ] [SeminormClass F 𝕜 E] (p : F)
    (M : EquivNorm 𝕜 E) {t c : ℝ} (ht : 0 < t) (h : ∀ x, M x ≤ t → p x ≤ c) (x : E) :
    p x ≤ c / t * M x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hM := M.pos_of_ne_zero hx
  have key := h (((t / M x : ℝ) : 𝕜) • x) (by
    rw [M.apply_ofReal_smul (div_nonneg ht.le hM.le), div_mul_cancel₀ _ hM.ne'])
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (div_pos ht hM), div_mul_eq_mul_div,
    div_le_iff₀ hM] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  linarith

theorem setOf_le_mem_nhds (N : EquivNorm 𝕜 E) {t : ℝ} (ht : 0 < t) :
    {x | N x ≤ t} ∈ 𝓝 (0 : E) :=
  (N.continuous.tendsto 0).eventually_le_const (by rwa [map_zero])

theorem isBounded_of_forall_le (N : EquivNorm 𝕜 E) {t : ℝ} (h : ∀ s ∈ S, N s ≤ t) :
    IsBounded S :=
  isBounded_iff_forall_norm_le.2 ⟨N.lower⁻¹ * t, fun s hs =>
    (N.norm_le_mul s).trans (mul_le_mul_of_nonneg_left (h s hs) (inv_nonneg.2 N.lower_pos.le))⟩

theorem closedAbsConvexHull_mem_nhds_of_forall_le (N : EquivNorm 𝕜 E) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) : closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E) :=
  mem_of_superset (N.setOf_le_mem_nhds ha) h

/-- The closed absolutely convex hull of `{N ≤ 1} ∪ T` is a neighbourhood of `0`. -/
theorem closedAbsConvexHull_setOf_le_one_union_mem_nhds (N : EquivNorm 𝕜 E) (T : Set E) :
    closedAbsConvexHull 𝕜 ({x | N x ≤ 1} ∪ T) ∈ 𝓝 (0 : E) :=
  closedAbsConvexHull_mem_nhds_of_mem_nhds
    (mem_of_superset (N.setOf_le_mem_nhds one_pos) Set.subset_union_left)

theorem isBounded_setOf_le_one_union (N : EquivNorm 𝕜 E) {T : Set E} {c : ℝ}
    (hT : ∀ s ∈ T, N s ≤ c) : IsBounded ({x | N x ≤ 1} ∪ T) :=
  N.isBounded_of_forall_le (t := max 1 c) fun s hs => by
    rcases hs with hs | hs
    · exact le_trans hs (le_max_left _ _)
    · exact (hT s hs).trans (le_max_right _ _)

/-! ### The gauge of a closed absolutely convex hull -/

section RealScalars

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

theorem convex_closedAbsConvexHull_real (S : Set E) : Convex ℝ (closedAbsConvexHull 𝕜 S) :=
  convex_RCLike_iff_convex_real.1 (absConvex_convexClosedHull (𝕜 := 𝕜)).2

/-- The gauge of the closed absolutely convex hull of `S`, as an equivalent norm. Auxiliary for
`EquivNorm.ofSet`, which does not depend on a choice of real scalars. -/
def gaugeHull (S : Set E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) :
    EquivNorm 𝕜 E where
  toSeminorm := gaugeSeminorm (𝕜 := 𝕜) (absConvex_convexClosedHull (𝕜 := 𝕜)).1
    (convex_closedAbsConvexHull_real S) (absorbent_nhds_zero h0)
  exists_bounds' := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    have hR1 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hsub : closedAbsConvexHull 𝕜 S ⊆ closedBall 0 (max R 1) := by
      intro x hx
      have := closedAbsConvexHull_subset_setOf_le (p := normSeminorm 𝕜 E) continuous_norm
        (fun s hs => (hR s hs).trans (le_max_left R 1)) hx
      simpa using this
    refine ⟨(max R 1)⁻¹, r⁻¹, inv_pos.2 hR1, fun x => ⟨?_, ?_⟩⟩
    · have := le_gauge_of_subset_closedBall (absorbent_nhds_zero h0) hR1.le hsub (x := x)
      rw [inv_mul_eq_div]
      exact this
    · have := mul_gauge_le_norm hball (x := x)
      rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
      exact this

theorem gaugeHull_apply (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    gaugeHull S h0 hb x = gauge (closedAbsConvexHull 𝕜 S) x := rfl

theorem gaugeHull_le_one_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E} :
    gaugeHull S h0 hb x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S := by
  rw [gaugeHull_apply, gauge_le_one_iff_mem_closure (convex_closedAbsConvexHull_real S) h0,
    isClosed_closedAbsConvexHull.closure_eq]

end RealScalars

/-! ### The norm with a prescribed unit ball -/

variable (𝕜) in
open scoped Classical in
/-- The equivalent norm whose closed unit ball is the closed absolutely convex hull of `S`, i.e.
the gauge of `closedAbsConvexHull 𝕜 S`, when `S` is bounded and its closed absolutely convex hull
is a neighbourhood of `0`; the norm of `E` otherwise. -/
def ofSet (S : Set E) : EquivNorm 𝕜 E :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  haveI : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  if h : closedAbsConvexHull 𝕜 S ∈ 𝓝 0 ∧ IsBounded S then gaugeHull S h.1 h.2 else ref 𝕜 E

theorem ofSet_eq_ref_of_not (h : ¬(closedAbsConvexHull 𝕜 S ∈ 𝓝 0 ∧ IsBounded S)) :
    ofSet 𝕜 S = ref 𝕜 E := by
  rw [ofSet, dite_eq_right h]

/-- `ofSet 𝕜 S` is the gauge of `closedAbsConvexHull 𝕜 S`, written with the real scalars acting
through `𝕜`. -/
theorem ofSet_apply_eq_sInf (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x = sInf {r : ℝ | 0 < r ∧ x ∈ (r : 𝕜) • closedAbsConvexHull 𝕜 S} := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [ofSet, dite_eq_left ⟨h0, hb⟩, gaugeHull_apply]
  exact gauge_eq_sInf_ofReal_smul _ x

/-- `ofSet 𝕜 S` is the gauge of `closedAbsConvexHull 𝕜 S` for every real structure on `E`
compatible with `𝕜`. -/
theorem ofSet_apply_eq_gauge [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x = gauge (closedAbsConvexHull 𝕜 S) x := by
  rw [ofSet_apply_eq_sInf h0 hb, gauge_eq_sInf_ofReal_smul (𝕜 := 𝕜)]

/-- The closed unit ball of `ofSet 𝕜 S` is the closed absolutely convex hull of `S`. -/
theorem ofSet_le_one_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E} :
    ofSet 𝕜 S x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [ofSet, dite_eq_left ⟨h0, hb⟩]
  exact gaugeHull_le_one_iff h0 hb

/-- The closed unit ball of `ofSet 𝕜 S` is `closure (absConvexHull 𝕜 S)`. -/
theorem ofSet_le_one_iff_mem_closure (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {x : E} : ofSet 𝕜 S x ≤ 1 ↔ x ∈ closure (absConvexHull 𝕜 S) := by
  rw [← closedAbsConvexHull_eq_closure_absConvexHull]
  exact ofSet_le_one_iff h0 hb

/-- Every point of `S` lies in the closed unit ball of `ofSet 𝕜 S`. -/
theorem ofSet_le_one_of_mem (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    (hx : x ∈ S) : ofSet 𝕜 S x ≤ 1 :=
  (ofSet_le_one_iff h0 hb).2 (subset_closedAbsConvexHull hx)

/-- The closed ball of radius `t > 0` of `ofSet 𝕜 S` is `t • closedAbsConvexHull 𝕜 S`. -/
theorem ofSet_le_iff_mem_smul (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    {t : ℝ} (ht : 0 < t) : ofSet 𝕜 S x ≤ t ↔ x ∈ (t : 𝕜) • closedAbsConvexHull 𝕜 S := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (RCLike.ofReal_ne_zero.2 ht.ne'),
    ← ofSet_le_one_iff h0 hb, ← RCLike.ofReal_inv,
    (ofSet 𝕜 S).apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht, mul_one]

/-! ### The dual norm -/

/-- The dual norm of `ofSet 𝕜 S` is `f ↦ sup_{s ∈ S} ‖f s‖`. -/
theorem dual_ofSet_le_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    (ofSet 𝕜 S).dual f ≤ c ↔ ∀ s ∈ S, ‖f s‖ ≤ c := by
  refine ⟨fun h s hs => ?_, fun h => (ofSet 𝕜 S).dual_le hc fun x => ?_⟩
  · calc ‖f s‖ ≤ (ofSet 𝕜 S).dual f * ofSet 𝕜 S s := (ofSet 𝕜 S).norm_apply_le_dual_mul f s
      _ ≤ c * 1 := mul_le_mul h (ofSet_le_one_of_mem h0 hb hs) (apply_nonneg _ _) hc
      _ = c := mul_one c
  · have := apply_le_div_mul_of_forall_le ((normSeminorm 𝕜 𝕜).comp f.toLinearMap) (ofSet 𝕜 S)
      one_pos (c := c) (fun y hy => closedAbsConvexHull_subset_setOf_norm_apply_le f h
        ((ofSet_le_one_iff h0 hb).1 hy)) x
    rwa [div_one] at this

/-- The closed unit ball of the dual norm of `ofSet 𝕜 S` is the polar of `S`. -/
theorem dual_ofSet_le_one_iff_mem_polar (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {f : StrongDual 𝕜 E} : (ofSet 𝕜 S).dual f ≤ 1 ↔ f ∈ StrongDual.polar 𝕜 S := by
  rw [dual_ofSet_le_iff h0 hb zero_le_one, StrongDual.mem_polar_iff]

theorem norm_apply_le_dual_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    (f : StrongDual 𝕜 E) {s : E} (hs : s ∈ S) : ‖f s‖ ≤ (ofSet 𝕜 S).dual f :=
  (dual_ofSet_le_iff h0 hb (apply_nonneg _ _)).1 le_rfl s hs

theorem dual_ofSet_eq_iSup (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    (f : StrongDual 𝕜 E) : (ofSet 𝕜 S).dual f = ⨆ s : S, ‖f s‖ := by
  refine le_antisymm ?_
    (Real.iSup_le (fun s => norm_apply_le_dual_ofSet h0 hb f s.2) (apply_nonneg _ _))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  have hbdd : BddAbove (Set.range fun s : S => ‖f s‖) := ⟨‖f‖ * R, by
    rintro _ ⟨s, rfl⟩
    exact (f.le_opNorm s).trans (mul_le_mul_of_nonneg_left (hR s s.2) (norm_nonneg f))⟩
  exact (dual_ofSet_le_iff h0 hb (Real.iSup_nonneg fun _ => norm_nonneg _)).2 fun s hs =>
    le_ciSup hbdd (⟨s, hs⟩ : S)

/-- The generating description: values of `(ofSet 𝕜 S).dual f` are approached on `S`. -/
theorem exists_lt_norm_apply_of_lt_dual_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0)
    (hb : IsBounded S) {f : StrongDual 𝕜 E} {t : ℝ} (h : t < (ofSet 𝕜 S).dual f) :
    ∃ s ∈ S, t < ‖f s‖ := by
  by_contra hcon
  push Not at hcon
  rcases lt_or_ge t 0 with ht | ht
  · obtain ⟨s, hs⟩ := nonempty_of_closedAbsConvexHull_mem_nhds h0
    exact absurd (hcon s hs) (not_le.2 (ht.trans_le (norm_nonneg _)))
  · exact absurd ((dual_ofSet_le_iff h0 hb ht).2 hcon) (not_le.2 h)

/-- The bipolar formula: `ofSet 𝕜 S x ≤ t` iff `‖f x‖ ≤ t` for every functional `f` of modulus at
most one on `S`. -/
theorem ofSet_le_iff_forall (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    {t : ℝ} : ofSet 𝕜 S x ≤ t ↔ ∀ f : StrongDual 𝕜 E, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ t := by
  refine ⟨fun hx f hf => ?_, fun h => ?_⟩
  · calc ‖f x‖ ≤ (ofSet 𝕜 S).dual f * ofSet 𝕜 S x := (ofSet 𝕜 S).norm_apply_le_dual_mul f x
      _ ≤ 1 * t := mul_le_mul ((dual_ofSet_le_iff h0 hb zero_le_one).2 hf) hx
          (apply_nonneg _ _) zero_le_one
      _ = t := one_mul t
  · obtain ⟨f, hf, hfx⟩ := (ofSet 𝕜 S).exists_dual_le_one x
    have := h f ((dual_ofSet_le_iff h0 hb zero_le_one).1 hf)
    rwa [hfx, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg _ _)] at this

/-- The bipolar theorem for a bounded set whose closed absolutely convex hull is a neighbourhood
of `0`. -/
theorem mem_closedAbsConvexHull_iff_forall (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0)
    (hb : IsBounded S) {x : E} :
    x ∈ closedAbsConvexHull 𝕜 S ↔ ∀ f : StrongDual 𝕜 E, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ 1 := by
  rw [← ofSet_le_one_iff h0 hb, ofSet_le_iff_forall h0 hb]

/-! ### Comparison with other norms -/

/-- Monotonicity: a larger generating set gives a smaller norm. -/
theorem ofSet_le_of_subset {T : Set E} (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded T)
    (hST : S ⊆ T) (x : E) : ofSet 𝕜 T x ≤ ofSet 𝕜 S x := by
  have hmono := (closedAbsConvexHull 𝕜).monotone hST
  have h0T : closedAbsConvexHull 𝕜 T ∈ 𝓝 0 := mem_of_superset h0 hmono
  have := apply_le_div_mul_of_forall_le (ofSet 𝕜 T) (ofSet 𝕜 S) one_pos (c := 1)
    (fun y hy => (ofSet_le_one_iff h0T hb).2 (hmono ((ofSet_le_one_iff h0 (hb.subset hST)).1 hy)))
    x
  rwa [div_one, one_mul] at this

/-- If `N ≤ b` on `S`, then `N ≤ b * ofSet 𝕜 S`: the new unit ball lies in `b B_N`. -/
theorem le_mul_ofSet (N : EquivNorm 𝕜 E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {b : ℝ}
    (hS : ∀ s ∈ S, N s ≤ b) (x : E) : N x ≤ b * ofSet 𝕜 S x := by
  have hb := N.isBounded_of_forall_le hS
  have := apply_le_div_mul_of_forall_le N (ofSet 𝕜 S) one_pos (c := b) (fun y hy =>
    closedAbsConvexHull_subset_setOf_le N.continuous hS ((ofSet_le_one_iff h0 hb).1 hy)) x
  rwa [div_one] at this

/-- If the `N`-ball of radius `a > 0` lies in `closedAbsConvexHull 𝕜 S`, then
`ofSet 𝕜 S ≤ a⁻¹ * N`. -/
theorem ofSet_le_inv_mul (N : EquivNorm 𝕜 E) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ a⁻¹ * N x := by
  have h0 := N.closedAbsConvexHull_mem_nhds_of_forall_le ha hK
  have := apply_le_div_mul_of_forall_le (ofSet 𝕜 S) N ha (c := 1)
    (fun y hy => (ofSet_le_one_iff h0 hb).2 (hK y hy)) x
  rwa [one_div] at this

theorem div_le_ofSet (N : EquivNorm 𝕜 E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {b : ℝ}
    (hb0 : 0 < b) (hS : ∀ s ∈ S, N s ≤ b) (x : E) : N x / b ≤ ofSet 𝕜 S x := by
  rw [div_le_iff₀ hb0, mul_comm]
  exact le_mul_ofSet N h0 hS x

theorem ofSet_le_div (N : EquivNorm 𝕜 E) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ N x / a := by
  rw [div_eq_inv_mul]
  exact ofSet_le_inv_mul N ha hK hb x

/-- If `{N ≤ a} ⊆ closedAbsConvexHull 𝕜 S ⊆ {N ≤ b}` (the latter as `N ≤ b` on `S`), then
`d(ofSet 𝕜 S, N) ≤ max (log b) (-log a)`. -/
theorem dist_ofSet_le (N : EquivNorm 𝕜 E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ s ∈ S, N s ≤ b) (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) :
    dist (ofSet 𝕜 S) N ≤ max (log b) (-log a) := by
  have hb0 : 0 < b := ha.trans_le hab
  have hb := N.isBounded_of_forall_le hS
  have h0 := N.closedAbsConvexHull_mem_nhds_of_forall_le ha hK
  have ht : 0 ≤ max (log b) (-log a) := by
    rcases le_total 1 b with h | h
    · exact (log_nonneg h).trans (le_max_left _ _)
    · exact (neg_nonneg.2 (log_nonpos ha.le (hab.trans h))).trans (le_max_right _ _)
  have hainv : a⁻¹ = exp (-log a) := by rw [exp_neg, exp_log ha]
  rw [dist_le_iff ht]
  intro x
  constructor
  · calc ofSet 𝕜 S x ≤ a⁻¹ * N x := ofSet_le_inv_mul N ha hK hb x
      _ ≤ exp (max (log b) (-log a)) * N x := by
        refine mul_le_mul_of_nonneg_right ?_ (N.nonneg x)
        rw [hainv]
        exact exp_le_exp.2 (le_max_right _ _)
  · calc N x ≤ b * ofSet 𝕜 S x := le_mul_ofSet N h0 hS x
      _ ≤ exp (max (log b) (-log a)) * ofSet 𝕜 S x :=
        mul_le_mul_of_nonneg_right
          ((exp_log hb0).symm.le.trans (exp_le_exp.2 (le_max_left _ _))) (apply_nonneg _ _)

/-- If `c⁻¹ B_N ⊆ closedAbsConvexHull 𝕜 S` and `S ⊆ c B_N` with `1 ≤ c`, then
`d(ofSet 𝕜 S, N) ≤ log c`. -/
theorem dist_ofSet_le_log (N : EquivNorm 𝕜 E) {c : ℝ} (hc : 1 ≤ c) (hS : ∀ s ∈ S, N s ≤ c)
    (hK : ∀ x, N x ≤ c⁻¹ → x ∈ closedAbsConvexHull 𝕜 S) : dist (ofSet 𝕜 S) N ≤ log c := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have := dist_ofSet_le N (inv_pos.2 hc0) ((inv_le_one_of_one_le₀ hc).trans hc) hS hK
  rwa [log_inv, neg_neg, max_self] at this

/-- `ofSet` recovers an equivalent norm from its closed unit ball. -/
theorem ofSet_setOf_le_one (N : EquivNorm 𝕜 E) : ofSet 𝕜 {x | N x ≤ 1} = N := by
  have h := dist_ofSet_le_log (S := {x | N x ≤ 1}) N le_rfl (fun s hs => hs)
    (fun x hx => subset_closedAbsConvexHull (by rwa [inv_one] at hx))
  rw [log_one] at h
  exact dist_le_zero.1 h

theorem norm_le_mul_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {R : ℝ}
    (hR : ∀ s ∈ S, ‖s‖ ≤ R) (x : E) : ‖x‖ ≤ R * ofSet 𝕜 S x :=
  le_mul_ofSet (ref 𝕜 E) h0 hR x

theorem norm_div_le_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ s ∈ S, ‖s‖ ≤ R) (x : E) : ‖x‖ / R ≤ ofSet 𝕜 S x :=
  div_le_ofSet (ref 𝕜 E) h0 hR0 hR x

theorem ofSet_le_inv_mul_norm {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E) r ⊆ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ r⁻¹ * ‖x‖ := by
  have hcb : closedBall (0 : E) r ⊆ closedAbsConvexHull 𝕜 S := by
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [← closure_ball (0 : E) hr.ne']
    exact closure_minimal hball isClosed_closedAbsConvexHull
  exact ofSet_le_inv_mul (ref 𝕜 E) hr (fun y hy => hcb (mem_closedBall_zero_iff.2 hy)) hb x

theorem ofSet_le_norm_div {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E) r ⊆ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ ‖x‖ / r := by
  rw [div_eq_inv_mul]
  exact ofSet_le_inv_mul_norm hr hball hb x

/-! ### The perturbed norm of the draft -/

variable (N : EquivNorm 𝕜 E)

/-- The set `(B ∩ V°) ∪ U`, where `B = {x | N x ≤ 1}` and `V° = {x | ∀ g ∈ V, ‖g x‖ ≤ 1}`. -/
def perturbSet (V : Set (StrongDual 𝕜 E)) (U : Set E) : Set E :=
  {x | N x ≤ 1 ∧ ∀ g ∈ V, ‖g x‖ ≤ 1} ∪ U

theorem mem_perturbSet {V : Set (StrongDual 𝕜 E)} {U : Set E} {x : E} :
    x ∈ N.perturbSet V U ↔ (N x ≤ 1 ∧ ∀ g ∈ V, ‖g x‖ ≤ 1) ∨ x ∈ U := Iff.rfl

/-- The perturbed norm of Section 3 of the draft: its closed unit ball is the closed absolutely
convex hull of `(B ∩ V°) ∪ U`, where `B = {x | N x ≤ 1}` and `V° = {x | ∀ g ∈ V, ‖g x‖ ≤ 1}`. -/
def perturb (V : Set (StrongDual 𝕜 E)) (U : Set E) : EquivNorm 𝕜 E :=
  ofSet 𝕜 (N.perturbSet V U)

variable {N} {V : Set (StrongDual 𝕜 E)} {U : Set E} {cV cU : ℝ}

theorem perturb_def : N.perturb V U = ofSet 𝕜 (N.perturbSet V U) := rfl

theorem closedAbsConvexHull_perturbSet_mem_nhds (hV : ∀ g ∈ V, N.dual g ≤ cV) :
    closedAbsConvexHull 𝕜 (N.perturbSet V U) ∈ 𝓝 (0 : E) := by
  have hc : 0 < max 1 cV := one_pos.trans_le (le_max_left _ _)
  refine closedAbsConvexHull_mem_nhds_of_mem_nhds
    (mem_of_superset (N.setOf_le_mem_nhds (inv_pos.2 hc)) fun x hx => Or.inl ⟨?_, fun g hg => ?_⟩)
  · exact le_trans hx (inv_le_one_of_one_le₀ (le_max_left _ _))
  · calc ‖g x‖ ≤ N.dual g * N x := N.norm_apply_le_dual_mul g x
      _ ≤ max 1 cV * (max 1 cV)⁻¹ :=
        mul_le_mul ((hV g hg).trans (le_max_right _ _)) hx (N.nonneg x) hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'

theorem isBounded_perturbSet (hU : ∀ u ∈ U, N u ≤ cU) : IsBounded (N.perturbSet V U) :=
  N.isBounded_of_forall_le (t := max 1 cU) fun x hx => by
    rcases hx with hx | hx
    · exact hx.1.trans (le_max_left _ _)
    · exact (hU x hx).trans (le_max_right _ _)

theorem perturb_le_one_iff (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E} :
    N.perturb V U x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 (N.perturbSet V U) :=
  ofSet_le_one_iff (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU)

theorem perturb_le_one_of_mem (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E}
    (hx : x ∈ N.perturbSet V U) : N.perturb V U x ≤ 1 :=
  ofSet_le_one_of_mem (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) hx

/-- The vectors of `B ∩ V°` are admissible in the new unit ball. -/
theorem perturb_le_one_of_mem_left (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {x : E} (hx : N x ≤ 1) (hg : ∀ g ∈ V, ‖g x‖ ≤ 1) : N.perturb V U x ≤ 1 :=
  perturb_le_one_of_mem hV hU (Or.inl ⟨hx, hg⟩)

/-- The members of `U` are admissible in the new unit ball. -/
theorem perturb_le_one_of_mem_right (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {u : E} (hu : u ∈ U) : N.perturb V U u ≤ 1 :=
  perturb_le_one_of_mem hV hU (Or.inr hu)

/-- `N.perturb V U ≤ max N (sup_{g ∈ V} ‖g ·‖)`, since `B ∩ V°` lies in the new unit ball. -/
theorem perturb_le_of_le (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E}
    {t : ℝ} (ht : 0 ≤ t) (hx : N x ≤ t) (hg : ∀ g ∈ V, ‖g x‖ ≤ t) : N.perturb V U x ≤ t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [N.eq_zero_iff.1 (le_antisymm hx (N.nonneg x)), map_zero]
  have h1 := perturb_le_one_of_mem_left (x := ((t⁻¹ : ℝ) : 𝕜) • x) hV hU
    (by rw [N.apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht, mul_one]; exact hx)
    (fun g hgV => by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht),
        inv_mul_le_iff₀ ht, mul_one]
      exact hg g hgV)
  rwa [(N.perturb V U).apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht,
    mul_one] at h1

/-- If `t < N.perturb V U x`, then `t < N x` or `t < ‖g x‖` for some `g ∈ V`: the primal form of
the inclusion `(B')° ⊆ closed aconv (B* ∪ V)` of the draft. -/
theorem lt_or_exists_lt_of_lt_perturb (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {x : E} {t : ℝ} (h : t < N.perturb V U x) : t < N x ∨ ∃ g ∈ V, t < ‖g x‖ := by
  by_contra hcon
  push Not at hcon
  exact absurd (perturb_le_of_le hV hU ((N.nonneg x).trans hcon.1) hcon.1 hcon.2) (not_le.2 h)

/-- If `N.dual ≤ c` on `V` with `1 ≤ c`, then `N.perturb V U ≤ c * N`: `c⁻¹ B ⊆ B'`. -/
theorem perturb_le_mul {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ c) (hU : ∀ u ∈ U, N u ≤ cU)
    (hc : 1 ≤ c) (x : E) : N.perturb V U x ≤ c * N x := by
  refine perturb_le_of_le hV hU (mul_nonneg (zero_le_one.trans hc) (N.nonneg x))
    (le_mul_of_one_le_left (N.nonneg x) hc) fun g hg => ?_
  exact (N.norm_apply_le_dual_mul g x).trans (mul_le_mul_of_nonneg_right (hV g hg) (N.nonneg x))

/-- If `N ≤ c` on `U` with `1 ≤ c`, then `N ≤ c * N.perturb V U`: `B' ⊆ c B`. -/
theorem le_mul_perturb {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ c)
    (hc : 1 ≤ c) (x : E) : N x ≤ c * N.perturb V U x :=
  le_mul_ofSet N (closedAbsConvexHull_perturbSet_mem_nhds hV) (fun s hs => by
    rcases hs with hs | hs
    · exact hs.1.trans hc
    · exact hU s hs) x

/-- If `V ⊆ c B*` and `U ⊆ c B` with `1 ≤ c`, then `d(N.perturb V U, N) ≤ log c`. -/
theorem dist_perturb_le {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ c) (hU : ∀ u ∈ U, N u ≤ c)
    (hc : 1 ≤ c) : dist (N.perturb V U) N ≤ log c := by
  rw [dist_le_iff (log_nonneg hc), exp_log (one_pos.trans_le hc)]
  exact fun x => ⟨perturb_le_mul hV hU hc x, le_mul_perturb hV hU hc x⟩

/-- The dual norm of `N.perturb V U`: the supremum of `‖f‖` over `B ∩ V°` and over `U`. -/
theorem dual_perturb_le_iff (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (ht : 0 ≤ t) :
    (N.perturb V U).dual f ≤ t ↔
      (∀ x, N x ≤ 1 → (∀ g ∈ V, ‖g x‖ ≤ 1) → ‖f x‖ ≤ t) ∧ ∀ u ∈ U, ‖f u‖ ≤ t := by
  rw [perturb, dual_ofSet_le_iff (closedAbsConvexHull_perturbSet_mem_nhds hV)
    (isBounded_perturbSet hU) ht]
  constructor
  · intro h
    exact ⟨fun x hx hg => h x (Or.inl ⟨hx, hg⟩), fun u hu => h u (Or.inr hu)⟩
  · rintro ⟨h1, h2⟩ s (hs | hs)
    · exact h1 s hs.1 hs.2
    · exact h2 s hs

theorem dual_perturb_eq_iSup (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    (f : StrongDual 𝕜 E) : (N.perturb V U).dual f = ⨆ s : N.perturbSet V U, ‖f s‖ :=
  dual_ofSet_eq_iSup (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) f

theorem dual_perturb_le (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (hf : N.dual f ≤ t) (hfU : ∀ u ∈ U, ‖f u‖ ≤ t) :
    (N.perturb V U).dual f ≤ t := by
  have ht : 0 ≤ t := (apply_nonneg _ _).trans hf
  refine (dual_perturb_le_iff hV hU ht).2 ⟨fun x hx _ => ?_, hfU⟩
  calc ‖f x‖ ≤ N.dual f * N x := N.norm_apply_le_dual_mul f x
    _ ≤ t * 1 := mul_le_mul hf hx (N.nonneg x) ht
    _ = t := mul_one t

/-- The members of `V` are admissible in the new dual unit ball when they have modulus at most
one on `U`: `V ⊆ (B')°`. -/
theorem dual_perturb_le_one_of_mem (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {g : StrongDual 𝕜 E} (hg : g ∈ V) (hgU : ∀ u ∈ U, ‖g u‖ ≤ 1) :
    (N.perturb V U).dual g ≤ 1 :=
  (dual_perturb_le_iff hV hU zero_le_one).2 ⟨fun _ _ hx => hx g hg, hgU⟩

/-- The generating description of the new unit ball: if `t < (N.perturb V U).dual f`, then
`t < ‖f x‖` for some `x ∈ B ∩ V°` or `t < ‖f u‖` for some `u ∈ U`. -/
theorem exists_lt_of_lt_dual_perturb (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (h : t < (N.perturb V U).dual f) :
    (∃ x, N x ≤ 1 ∧ (∀ g ∈ V, ‖g x‖ ≤ 1) ∧ t < ‖f x‖) ∨ ∃ u ∈ U, t < ‖f u‖ := by
  obtain ⟨s, hs, hts⟩ := exists_lt_norm_apply_of_lt_dual_ofSet
    (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) h
  rcases hs with hs | hs
  · exact Or.inl ⟨s, hs.1, hs.2, hts⟩
  · exact Or.inr ⟨s, hs, hts⟩

/-- On a reflexive space, the norm on `E*` with unit ball `closed aconv (B* ∪ V)` is at most the
dual norm of `N.perturb V U`: `(B')° ⊆ closed aconv (B* ∪ V)`. -/
theorem ofSet_union_le_dual_perturb (hE : IsReflexive 𝕜 E) (hV : ∀ g ∈ V, N.dual g ≤ cV)
    (hU : ∀ u ∈ U, N u ≤ cU) (f : StrongDual 𝕜 E) :
    ofSet 𝕜 ({φ | N.dual φ ≤ 1} ∪ V) f ≤ (N.perturb V U).dual f := by
  set Q := ofSet 𝕜 ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V)
  have hgen : ∀ x, ∀ φ ∈ ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V), ‖φ x‖ ≤ Q.predual x := by
    intro x φ hφ
    have h1 := Q.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) φ
    rw [NormedSpace.dual_def] at h1
    calc ‖φ x‖ ≤ Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) * Q φ := h1
      _ ≤ Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) * 1 :=
        mul_le_mul_of_nonneg_left (ofSet_le_one_of_mem
          (N.dual.closedAbsConvexHull_setOf_le_one_union_mem_nhds V)
          (N.dual.isBounded_setOf_le_one_union hV) hφ) (apply_nonneg _ _)
      _ = Q.predual x := by rw [mul_one, predual_apply]
  have key : ∀ x, N.perturb V U x ≤ 1 * Q.predual x := by
    intro x
    rw [one_mul]
    refine perturb_le_of_le hV hU (apply_nonneg _ _) ?_ fun g hg => hgen x g (Or.inr hg)
    obtain ⟨φ, hφ, hφx⟩ := N.exists_dual_le_one x
    have := hgen x φ (Or.inl hφ)
    rwa [hφx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at this
  have := dual_le_of_le zero_le_one key f
  rwa [predual_dual hE, one_mul] at this

/-- On a reflexive space, `(B')° ⊆ closed aconv (B* ∪ V)` with `B* = {f | N.dual f ≤ 1}`. -/
theorem mem_closedAbsConvexHull_of_dual_perturb_le_one (hE : IsReflexive 𝕜 E)
    (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {f : StrongDual 𝕜 E}
    (hf : (N.perturb V U).dual f ≤ 1) :
    f ∈ closedAbsConvexHull 𝕜 ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V) :=
  (ofSet_le_one_iff (N.dual.closedAbsConvexHull_setOf_le_one_union_mem_nhds V)
    (N.dual.isBounded_setOf_le_one_union hV)).1 ((ofSet_union_le_dual_perturb hE hV hU f).trans hf)

end EquivNorm

end NormAttainment
