module

public import NormAttainment.Renorming.WeakAux

/-!
# Equivalent norms

`EquivNorm 𝕜 E` is the type of *equivalent norms* on a normed space `E`: seminorms `N` with
`c ‖x‖ ≤ N x ≤ C ‖x‖` for constants `0 < c`, `C`.

## Main API

* `EquivNorm.ofBounds p c C hc h₁ h₂`: build an equivalent norm from a seminorm and bounds.
* `EquivNorm.ref 𝕜 E`: the norm of `E` itself (the reference norm `‖·‖₀` of the draft).
* `N.lower`, `N.upper`: explicit constants with `N.lower * ‖x‖ ≤ N x ≤ N.upper * ‖x‖`
  (`N.lower_mul_le`, `N.le_upper_mul`, both positive).
* `N.Space`: the type `E` with the norm `N` (a `NormedAddCommGroup` and `NormedSpace 𝕜`), and
  `N.equiv : E ≃L[𝕜] N.Space`, the identity map, with `‖N.equiv x‖ = N x` (`norm_equiv`).
* `N.continuous`, `N.pos_of_ne_zero`, `N.eq_zero_iff`.
* `N.le_of_weakTendsto`: weak lower semicontinuity of an equivalent norm along weakly convergent
  sequences.

`EquivNorm 𝕜 E` is a `FunLike` type with a `SeminormClass` instance, so the lemmas
`map_add_le_add`, `map_sub_le_add`, `map_smul_eq_mul`, `map_neg_eq_map`, `map_zero`,
`apply_nonneg` apply to it.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

/-- An equivalent norm on the normed space `E`: a seminorm `N` with `c ‖x‖ ≤ N x ≤ C ‖x‖` for
some `c > 0`. -/
structure EquivNorm (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] where
  /-- The underlying seminorm. -/
  toSeminorm : Seminorm 𝕜 E
  /-- Two-sided comparison with the norm of `E`. -/
  exists_bounds' : ∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ toSeminorm x ∧ toSeminorm x ≤ C * ‖x‖

namespace EquivNorm

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance : FunLike (EquivNorm 𝕜 E) E ℝ where
  coe N := N.toSeminorm
  coe_injective N M h := by
    cases N; cases M; congr; exact DFunLike.coe_injective h

instance : SeminormClass (EquivNorm 𝕜 E) 𝕜 E where
  map_zero N := map_zero N.toSeminorm
  map_add_le_add N := map_add_le_add N.toSeminorm
  map_neg_eq_map N := map_neg_eq_map N.toSeminorm
  map_smul_eq_mul N := map_smul_eq_mul N.toSeminorm

@[ext] theorem ext {N M : EquivNorm 𝕜 E} (h : ∀ x, N x = M x) : N = M := DFunLike.ext _ _ h

@[simp] theorem coe_toSeminorm (N : EquivNorm 𝕜 E) : ⇑N.toSeminorm = N := rfl

/-- Build an equivalent norm from a seminorm and two-sided bounds. -/
def ofBounds (p : Seminorm 𝕜 E) (c C : ℝ) (hc : 0 < c) (h₁ : ∀ x, c * ‖x‖ ≤ p x)
    (h₂ : ∀ x, p x ≤ C * ‖x‖) : EquivNorm 𝕜 E :=
  ⟨p, c, C, hc, fun x => ⟨h₁ x, h₂ x⟩⟩

@[simp] theorem ofBounds_apply (p : Seminorm 𝕜 E) (c C : ℝ) (hc : 0 < c)
    (h₁ : ∀ x, c * ‖x‖ ≤ p x) (h₂ : ∀ x, p x ≤ C * ‖x‖) (x : E) :
    ofBounds p c C hc h₁ h₂ x = p x := rfl

variable (𝕜 E) in
/-- The norm of `E` itself, as an equivalent norm (the reference norm `‖·‖₀` of the draft). -/
def ref : EquivNorm 𝕜 E :=
  ofBounds (normSeminorm 𝕜 E) 1 1 one_pos (fun x => by simp) (fun x => by simp)

@[simp] theorem ref_apply (x : E) : ref 𝕜 E x = ‖x‖ := rfl

variable (N : EquivNorm 𝕜 E)

/-- A lower comparison constant: `N.lower * ‖x‖ ≤ N x`. -/
def lower : ℝ := N.exists_bounds'.choose

/-- An upper comparison constant: `N x ≤ N.upper * ‖x‖`. -/
def upper : ℝ := max 1 N.exists_bounds'.choose_spec.choose

theorem lower_pos : 0 < N.lower := N.exists_bounds'.choose_spec.choose_spec.1

theorem upper_pos : 0 < N.upper := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem lower_mul_le (x : E) : N.lower * ‖x‖ ≤ N x :=
  (N.exists_bounds'.choose_spec.choose_spec.2 x).1

theorem le_upper_mul (x : E) : N x ≤ N.upper * ‖x‖ :=
  (N.exists_bounds'.choose_spec.choose_spec.2 x).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))

theorem norm_le_mul (x : E) : ‖x‖ ≤ N.lower⁻¹ * N x := by
  rw [le_inv_mul_iff₀ N.lower_pos]
  exact N.lower_mul_le x

theorem nonneg (x : E) : 0 ≤ N x := apply_nonneg N x

theorem eq_zero_iff {x : E} : N x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have := N.lower_mul_le x
  rw [h] at this
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this N.lower_pos)
    (norm_nonneg x))

theorem pos_of_ne_zero {x : E} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (N.nonneg x) (fun h => hx (N.eq_zero_iff.1 h.symm))

theorem apply_ofReal_smul {r : ℝ} (hr : 0 ≤ r) (x : E) : N ((r : 𝕜) • x) = r * N x := by
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hr]

theorem map_sub_rev (x y : E) : N (x - y) = N (y - x) := by
  rw [← map_neg_eq_map N, neg_sub]

theorem abs_sub_le (x y : E) : |N x - N y| ≤ N (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · simpa using map_add_le_add N (x - y) y
  · have := map_add_le_add N (y - x) x
    rw [sub_add_cancel, N.map_sub_rev] at this
    linarith

/-! ### The renormed space -/

/-- The space `E` with the norm `N`. -/
@[nolint unusedArguments]
def Space (_N : EquivNorm 𝕜 E) : Type _ := E

instance : AddCommGroup N.Space := inferInstanceAs (AddCommGroup E)

instance : Module 𝕜 N.Space := inferInstanceAs (Module 𝕜 E)

/-- `N` as a group norm on `N.Space`. -/
def toAddGroupNorm : AddGroupNorm N.Space where
  toFun := N
  map_zero' := map_zero N
  add_le' := map_add_le_add N
  neg' := map_neg_eq_map N
  eq_zero_of_map_eq_zero' _ h := N.eq_zero_iff.1 h

instance : NormedAddCommGroup N.Space := N.toAddGroupNorm.toNormedAddCommGroup

instance : NormedSpace 𝕜 N.Space where
  norm_smul_le a x := (map_smul_eq_mul N a x).le

/-- The identity of `E` as a linear map `E ≃ₗ[𝕜] N.Space`. -/
def equivₗ : E ≃ₗ[𝕜] N.Space where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity of `E` as a linear homeomorphism `E ≃L[𝕜] N.Space`. -/
def equiv : E ≃L[𝕜] N.Space :=
  N.equivₗ.toContinuousLinearEquivOfBounds N.upper N.lower⁻¹ (fun x => N.le_upper_mul x)
    (fun x => N.norm_le_mul x)

@[simp] theorem norm_equiv (x : E) : ‖N.equiv x‖ = N x := rfl

@[simp] theorem apply_equiv_symm (y : N.Space) : N (N.equiv.symm y) = ‖y‖ := rfl

@[simp] theorem equiv_symm_equiv (x : E) : N.equiv.symm (N.equiv x) = x := rfl

@[simp] theorem equiv_equiv_symm (y : N.Space) : N.equiv (N.equiv.symm y) = y := rfl

theorem continuous : Continuous N := continuous_norm.comp N.equiv.continuous

instance [CompleteSpace E] : CompleteSpace N.Space :=
  (completeSpace_congr (e := N.equiv.toEquiv)
    (N.equiv.antilipschitzWith.isUniformEmbedding
      N.equiv.toContinuousLinearMap.lipschitzWith.uniformContinuous)).mp inferInstance

theorem tendsto_zero_of_tendsto_zero {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => N (u n)) atTop (𝓝 0) := by
  have := (N.continuous.tendsto 0).comp hu
  rw [map_zero] at this
  exact this

theorem tendsto_of_tendsto {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => N (u n)) atTop (𝓝 (N x)) :=
  (N.continuous.tendsto x).comp hu

/-- Weak lower semicontinuity of an equivalent norm. -/
theorem le_of_weakTendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {C : ℝ}
    (hC : ∀ᶠ n in atTop, N (u n) ≤ C) : N x ≤ C := by
  have h' : WeakTendsto 𝕜 (fun n => N.equiv (u n)) (N.equiv x) :=
    h.map N.equiv.toContinuousLinearMap
  exact h'.norm_le_of_eventually_le hC

/-- Weak lower semicontinuity of an equivalent norm, limit form. -/
theorem le_of_weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {a : ℝ}
    (ha : Tendsto (fun n => N (u n)) atTop (𝓝 a)) : N x ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have : N x ≤ a + ε / 2 :=
    N.le_of_weakTendsto h ((ha.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))).mono
      fun _ h => h.le)
  linarith

end EquivNorm

end NormAttainment
