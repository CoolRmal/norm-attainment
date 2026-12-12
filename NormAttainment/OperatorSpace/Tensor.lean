module

public import NormAttainment.Defs

/-!
# Elementary tensors and the dual pairing

Basic facts on the functionals `ev x f : T ↦ f (T x)` on `𝓛(X)` and their closed span
`projTensor 𝕜 X`:

* `norm_ev_le`: `‖ev x f‖ ≤ ‖x‖ ‖f‖`;
* `isReflexive_opSpace_of_projTensor_eq_top` (step 1 of the proof in `PLAN.md`): if `X` is
  reflexive and the elementary tensors span a dense subspace of `𝓛(X)*`, then `𝓛(X)` is
  reflexive. For `Ψ ∈ 𝓛(X)**` the functionals `f ↦ Ψ (ev x f)` on `X*` are evaluations at the
  points `T x` of `X`; the resulting operator `T` satisfies `J T = Ψ` on every `ev x f`, hence
  everywhere.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

@[simp] lemma ev_apply (x : X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) : ev x f T = f (T x) := rfl

lemma ev_add_left (x x' : X) (f : StrongDual 𝕜 X) : ev (x + x') f = ev x f + ev x' f := by
  ext T; simp

lemma ev_smul_left (c : 𝕜) (x : X) (f : StrongDual 𝕜 X) : ev (c • x) f = c • ev x f := by
  ext T; simp

lemma ev_add_right (x : X) (f f' : StrongDual 𝕜 X) : ev x (f + f') = ev x f + ev x f' := by
  ext T; simp

lemma ev_smul_right (c : 𝕜) (x : X) (f : StrongDual 𝕜 X) : ev x (c • f) = c • ev x f := by
  ext T; simp

/-- `‖f (T x)‖ ≤ ‖f‖ ‖T‖ ‖x‖`. -/
lemma norm_apply_apply_le (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    ‖f (T x)‖ ≤ ‖f‖ * ‖T‖ * ‖x‖ :=
  calc ‖f (T x)‖ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ = ‖f‖ * ‖T‖ * ‖x‖ := (mul_assoc _ _ _).symm

lemma norm_ev_le (x : X) (f : StrongDual 𝕜 X) : ‖ev x f‖ ≤ ‖x‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
  rw [ev_apply]
  calc ‖f (T x)‖ ≤ ‖f‖ * ‖T‖ * ‖x‖ := norm_apply_apply_le f T x
    _ = ‖x‖ * ‖f‖ * ‖T‖ := by ring

lemma ev_mem_projTensor (x : X) (f : StrongDual 𝕜 X) : ev x f ∈ projTensor 𝕜 X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, f), rfl⟩)

lemma isClosed_projTensor : IsClosed (projTensor 𝕜 X : Set (StrongDual 𝕜 (X →L[𝕜] X))) :=
  Submodule.isClosed_topologicalClosure _

variable (𝕜 X) in
/-- The bounded bilinear map `(x, f) ↦ ev x f`, i.e. `x ↦ (f ↦ f ∘ (T ↦ T x))`. -/
def evCLM : X →L[𝕜] StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 (X →L[𝕜] X) :=
  (ContinuousLinearMap.compL 𝕜 (X →L[𝕜] X) X 𝕜).flip ∘L ContinuousLinearMap.apply 𝕜 X

@[simp] lemma evCLM_apply (x : X) (f : StrongDual 𝕜 X) : evCLM 𝕜 X x f = ev x f := rfl

/-- **Step 1.** If `X` is reflexive and the elementary tensors have dense span in `𝓛(X)*`, then
`𝓛(X)` is reflexive. -/
theorem isReflexive_opSpace_of_projTensor_eq_top (hX : IsReflexive 𝕜 X)
    (h : projTensor 𝕜 X = ⊤) : IsReflexive 𝕜 (X →L[𝕜] X) := by
  intro Ψ
  let e : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) hX
  let β : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.compL 𝕜 (StrongDual 𝕜 X) (StrongDual 𝕜 (X →L[𝕜] X)) 𝕜 Ψ ∘L evCLM 𝕜 X
  let T : X →L[𝕜] X := e.symm.toLinearIsometry.toContinuousLinearMap ∘L β
  refine ⟨T, ?_⟩
  have hT : ∀ x f, f (T x) = Ψ (ev x f) := by
    intro x f
    have h1 : e (T x) = β x := by simp [T]
    have h2 : e (T x) f = f (T x) := rfl
    rw [← h2, h1]
    rfl
  refine ContinuousLinearMap.ext_on (s := range fun p : X × StrongDual 𝕜 X => ev p.1 p.2) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact h
  · rintro _ ⟨⟨x, f⟩, rfl⟩
    simp [hT]

end NormAttainment
