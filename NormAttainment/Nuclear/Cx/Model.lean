module

public import NormAttainment.Nuclear.Cx.Basic

/-!
# The `ℓ∞` model of the complexification

Blueprint `blueprint/Nuclear.md`, §9. Let `X` be a separable real normed space.

* `exists_norming_seq`: there are `γₖ ∈ X*`, `‖γₖ‖ ≤ 1`, with `sup_k |γₖ x| = ‖x‖`. Take a dense
  sequence `uₖ` and `γₖ uₖ = ‖uₖ‖` (Hahn–Banach); if `‖x - uₖ‖ < ε` then
  `γₖ x ≥ ‖uₖ‖ - ‖x - uₖ‖ ≥ ‖x‖ - 2ε`.
* `cxSeq`: `Φ(x, y) = (γₖ x + I γₖ y)ₖ ∈ ℓ∞(ℕ; 𝕜)`, of norm `≤ ‖x‖ + ‖y‖`.
* `cxSub`: the image of `Φ`, a `𝕜`-subspace, since
  `c Φ(x, y) = Φ(re c x - im c y, im c x + re c y)` coordinatewise
  (`mul_ofReal_add_I_mul`; for `I = 0` this reads `c Φ(x, y) = Φ(c x, ·)`). As a subtype of
  `ℓ∞(ℕ; 𝕜)` it lives in the universe of `𝕜`, whatever the universe of `X`.
* `cxEmb x = Φ(x, 0)`, so `cxEmb x + I cxEmb y = Φ(x, y)`. The real part of the `k`-th
  coordinate of `Φ(x, y)` is `γₖ x` and, when `I ≠ 0`, its imaginary part is `γₖ y`, whence
  `‖x‖ ≤ ‖Φ(x, y)‖` and `‖y‖ ≤ ‖Φ(x, y)‖` by the norming property; with `y = 0` also
  `‖Φ(x, 0)‖ ≤ ‖x‖`. This is `IsCxDecomp` (`exists_isCxDecomp`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace NormAttainment.Nuclear.Cx

universe u

section Norming

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A norming sequence in the unit ball of the dual of a separable real space. -/
theorem exists_norming_seq [TopologicalSpace.SeparableSpace X] :
    ∃ γ : ℕ → StrongDual ℝ X, (∀ k, ‖γ k‖ ≤ 1) ∧ ∀ x : X, ∀ r < ‖x‖, ∃ k, r < |γ k x| := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose γ hγ1 hγu using fun k => exists_dual_vector'' ℝ (u k)
  refine ⟨γ, hγ1, fun x r hr => ?_⟩
  obtain ⟨k, hk⟩ := hu.exists_dist_lt x (by linarith : 0 < (‖x‖ - r) / 2)
  refine ⟨k, ?_⟩
  rw [dist_eq_norm] at hk
  have h1 : |γ k (x - u k)| ≤ ‖x - u k‖ := by
    rw [← Real.norm_eq_abs]
    exact ((γ k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hγ1 k))
  have h2 : ‖x‖ ≤ ‖u k‖ + ‖x - u k‖ := by
    calc ‖x‖ = ‖u k + (x - u k)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have h3 : γ k x = γ k (u k) + γ k (x - u k) := by rw [map_sub]; ring
  have h4 : γ k (u k) = ‖u k‖ := hγu k
  have h5 := neg_abs_le (γ k (x - u k))
  calc r < ‖x‖ - 2 * ‖x - u k‖ := by linarith
    _ ≤ γ k x := by linarith
    _ ≤ |γ k x| := le_abs_self _

end Norming

section Model

variable (𝕜 : Type u) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (γ : ℕ → StrongDual ℝ X) (hγ : ∀ k, ‖γ k‖ ≤ 1)

include hγ in
theorem abs_apply_le_of_norm_le_one (k : ℕ) (x : X) : |γ k x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact ((γ k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hγ k))

/-- `Φ(x, y) = (γₖ x + I γₖ y)ₖ ∈ ℓ∞(ℕ; 𝕜)`. -/
def cxSeq (x y : X) : lp (fun _ : ℕ => 𝕜) ∞ :=
  ⟨fun k => (γ k x : 𝕜) + RCLike.I * (γ k y : 𝕜), memℓp_infty ⟨‖x‖ + ‖y‖, by
    rintro _ ⟨k, rfl⟩
    exact (norm_ofReal_add_I_mul_le _ _).trans (add_le_add
      (abs_apply_le_of_norm_le_one γ hγ k x) (abs_apply_le_of_norm_le_one γ hγ k y))⟩⟩

@[simp] theorem cxSeq_apply (x y : X) (k : ℕ) :
    cxSeq 𝕜 γ hγ x y k = (γ k x : 𝕜) + RCLike.I * (γ k y : 𝕜) := rfl

/-- The image of `Φ`, a `𝕜`-subspace of `ℓ∞(ℕ; 𝕜)`. -/
def cxSub : Submodule 𝕜 (lp (fun _ : ℕ => 𝕜) ∞) where
  carrier := {v | ∃ x y : X, v = cxSeq 𝕜 γ hγ x y}
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    refine ⟨x + x', y + y', lp.ext (funext fun k => ?_)⟩
    simp only [lp.coeFn_add, Pi.add_apply, cxSeq_apply, map_add]
    ring
  zero_mem' := ⟨0, 0, lp.ext (funext fun k => by simp)⟩
  smul_mem' := by
    rintro c _ ⟨x, y, rfl⟩
    refine ⟨RCLike.re c • x - RCLike.im c • y, RCLike.im c • x + RCLike.re c • y,
      lp.ext (funext fun k => ?_)⟩
    simp only [lp.coeFn_smul, Pi.smul_apply, cxSeq_apply, smul_eq_mul]
    rw [mul_ofReal_add_I_mul]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]

/-- `ι x = Φ(x, 0)`. -/
def cxEmb (x : X) : cxSub 𝕜 γ hγ := ⟨cxSeq 𝕜 γ hγ x 0, x, 0, rfl⟩

theorem coe_cxEmb_add_I_smul (x y : X) :
    ((cxEmb 𝕜 γ hγ x + (RCLike.I : 𝕜) • cxEmb 𝕜 γ hγ y : cxSub 𝕜 γ hγ) :
      lp (fun _ : ℕ => 𝕜) ∞) = cxSeq 𝕜 γ hγ x y := by
  refine lp.ext (funext fun k => ?_)
  rw [Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply]
  simp [cxEmb]

theorem norm_cxEmb_add_I_smul (x y : X) :
    ‖cxEmb 𝕜 γ hγ x + (RCLike.I : 𝕜) • cxEmb 𝕜 γ hγ y‖ = ‖cxSeq 𝕜 γ hγ x y‖ := by
  rw [← Submodule.norm_coe, coe_cxEmb_add_I_smul]

variable {γ} in
theorem le_norm_cxSeq (hγn : ∀ x : X, ∀ r < ‖x‖, ∃ k, r < |γ k x|) (x y : X) :
    ‖x‖ ≤ ‖cxSeq 𝕜 γ hγ x y‖ ∧ ((RCLike.I : 𝕜) ≠ 0 → ‖y‖ ≤ ‖cxSeq 𝕜 γ hγ x y‖) := by
  constructor
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨k, hk⟩ := hγn x r hr
    calc r < |γ k x| := hk
      _ = |RCLike.re (cxSeq 𝕜 γ hγ x y k)| := by rw [cxSeq_apply, re_ofReal_add_I_mul]
      _ ≤ ‖cxSeq 𝕜 γ hγ x y k‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖cxSeq 𝕜 γ hγ x y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
  · intro hI
    refine le_of_forall_lt fun r hr => ?_
    obtain ⟨k, hk⟩ := hγn y r hr
    calc r < |γ k y| := hk
      _ = |RCLike.im (cxSeq 𝕜 γ hγ x y k)| := by rw [cxSeq_apply, im_ofReal_add_I_mul hI]
      _ ≤ ‖cxSeq 𝕜 γ hγ x y k‖ := RCLike.abs_im_le_norm _
      _ ≤ ‖cxSeq 𝕜 γ hγ x y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _

variable {γ} in
/-- The `ℓ∞` model is a complexification. -/
theorem isCxDecomp_cxEmb (hγn : ∀ x : X, ∀ r < ‖x‖, ∃ k, r < |γ k x|) :
    IsCxDecomp 𝕜 X (cxSub 𝕜 γ hγ) (cxEmb 𝕜 γ hγ) where
  map_add' x y := by
    refine Subtype.ext (lp.ext (funext fun k => ?_))
    simp [cxEmb]
  map_smul' r x := by
    refine Subtype.ext (lp.ext (funext fun k => ?_))
    simp [cxEmb]
  norm_map' x := by
    refine le_antisymm ?_ ?_
    · rw [← Submodule.norm_coe]
      refine lp.norm_le_of_forall_le (norm_nonneg _) fun k => ?_
      simpa [cxEmb] using abs_apply_le_of_norm_le_one γ hγ k x
    · have := (le_norm_cxSeq 𝕜 hγ hγn x 0).1
      rwa [← Submodule.norm_coe]
  surj' := by
    rintro ⟨_, x, y, rfl⟩
    exact ⟨x, y, Subtype.ext (coe_cxEmb_add_I_smul 𝕜 γ hγ x y).symm⟩
  le_norm' x y := by
    rw [norm_cxEmb_add_I_smul]
    exact le_norm_cxSeq 𝕜 hγ hγn x y

/-- **The `ℓ∞` model.** A separable real space has a complexification over `𝕜 : Type u`
in `Type u`. -/
theorem exists_isCxDecomp (𝕜 : Type u) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (ι : X → Z),
      IsCxDecomp 𝕜 X Z ι := by
  obtain ⟨γ, hγ, hγn⟩ := exists_norming_seq (X := X)
  exact ⟨cxSub 𝕜 γ hγ, inferInstance, inferInstance, cxEmb 𝕜 γ hγ,
    isCxDecomp_cxEmb 𝕜 hγ hγn⟩

end Model

end NormAttainment.Nuclear.Cx
