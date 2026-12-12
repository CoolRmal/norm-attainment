module

public import NormAttainment.OperatorSpace.Approx
public import NormAttainment.OperatorSpace.Riesz

/-!
# Reflexivity of the operator space

If `X` is separable and reflexive, every operator on `X` is a scalar plus a compact operator,
and some `z` in the closed span of the elementary tensors has `z I = 1` and vanishes on the
compact operators, then `𝓛(X)` is reflexive (draft, end of Section 2, "The operators and the
tensor").

The draft argues through the projective tensor product, Eberlein–Šmulian and Krein's theorem.
Here we show instead that **every functional on `𝓛(X)` lies in `projTensor 𝕜 X`**
(`projTensor_eq_top`), which gives reflexivity of `𝓛(X)` directly
(`isReflexive_opSpace_of_projTensor_eq_top`, file `Tensor.lean`: for `Ψ ∈ 𝓛(X)**` the
functionals `f ↦ Ψ (ev x f)` are evaluations at points `T x`, and `J T = Ψ` on a dense set).

Proof of `projTensor_eq_top`. Let `φ ∈ 𝓛(X)*`. Since every `T` is `c I + K` with `K` compact and
`z I = 1`, `z K = 0`, the operator `T - z(T) I` is compact. It suffices to show that
`χ = φ - φ(I) z` lies in `projTensor 𝕜 X`; note `χ T = φ (T - z(T) I)`.

* (`Riesz.lean`) There are a finite measure `ν` on `Ω = B_X × B_{X*} × Bool` (weak, weak-star
  and discrete topologies; compact Hausdorff) and maps `α : Ω → B_X`, `β : Ω → B_{X*}` with
  `φ K = ∫ β ω (K (α ω)) dν` for every compact `K` (positive extension of
  `K ↦ Re φ K` relative to the subspace of functions `ω ↦ Re β ω (K (α ω))` plus constants,
  and the Riesz–Markov–Kakutani theorem `RealRMK`).
* (`Approx.lean`) For every `ε > 0` there is `w ∈ projTensor 𝕜 X` with
  `‖∫ β ω (T (α ω)) dν - w T‖ ≤ ε (2 + ε) ‖T‖ ν(Ω)`, using that `X` and `X*` are separable and
  that norm-closed balls are weakly (weak-star) closed, hence Borel in `Ω`.
* Then `χ_ε = w - w(I) z ∈ projTensor 𝕜 X` and `(χ - χ_ε) T = φ K - w K` with
  `K = T - z(T) I`, `‖K‖ ≤ (1 + ‖z‖) ‖T‖`; so `‖χ - χ_ε‖ ≤ ε (2 + ε) (1 + ‖z‖) ν(Ω) → 0` and
  `χ` is in the closed subspace `projTensor 𝕜 X`.

Completeness of `X` is not used.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Every functional on `𝓛(X)` lies in the closed span of the elementary tensors**, for `X`
separable reflexive with the scalar-plus-compact property and the tensor `z`. -/
theorem projTensor_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) : projTensor 𝕜 X = ⊤ := by
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨z, hzmem, hzI, hzK⟩ := hz
  set I := ContinuousLinearMap.id 𝕜 X
  -- `T - z(T) I` is compact for every operator `T`
  have hKT : ∀ T : X →L[𝕜] X, IsCompactOperator (T - z T • I) := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    have : z (c • I + K) = c := by
      rw [map_add, map_smul, hzI, hzK K hK, smul_eq_mul, mul_one, add_zero]
    rw [this, add_sub_cancel_left]
    exact hK
  have hnormKT : ∀ T : X →L[𝕜] X, ‖T - z T • I‖ ≤ (1 + ‖z‖) * ‖T‖ := by
    intro T
    calc ‖T - z T • I‖ ≤ ‖T‖ + ‖z T • I‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + ‖z T‖ * ‖I‖ := by gcongr; exact ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖T‖ + ‖z‖ * ‖T‖ * 1 := by
          gcongr
          · exact z.le_opNorm T
          · exact ContinuousLinearMap.norm_id_le
      _ = (1 + ‖z‖) * ‖T‖ := by ring
  rw [eq_top_iff]
  intro φ _
  suffices hχ : φ - φ I • z ∈ projTensor 𝕜 X by
    simpa using add_mem hχ (Submodule.smul_mem _ (φ I) hzmem)
  obtain ⟨Ω, _, ν, α, β, hν, hα, hβ, hαm, hβm, hrep⟩ := exists_measure_compactOperator hX φ
  rw [← SetLike.mem_coe, ← isClosed_projTensor.closure_eq]
  refine (Metric.mem_closure_iff (α := StrongDual 𝕜 (X →L[𝕜] X))).mpr fun δ hδ => ?_
  -- an error bound `ε (2 + ε) (1 + ‖z‖) ν(Ω) ≤ ε C` with `ε ≤ 1`
  set C := 3 * (1 + ‖z‖) * (ν.real univ + 1)
  have hC : 0 < C := by positivity
  set ε := min 1 (δ / (2 * C))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : ε * C ≤ δ / 2 := by
    calc ε * C ≤ δ / (2 * C) * C := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
  obtain ⟨w, hw, hwT⟩ := exists_mem_projTensor_norm_integral_sub_le ν α β hα hβ hαm hβm hε
  refine ⟨w - w I • z, sub_mem hw (Submodule.smul_mem _ _ hzmem), ?_⟩
  have key : ∀ T : X →L[𝕜] X, ‖((φ - φ I • z) - (w - w I • z)) T‖ ≤
      ε * (2 + ε) * (1 + ‖z‖) * ν.real univ * ‖T‖ := by
    intro T
    obtain ⟨hmeas, hφ⟩ := hrep _ (hKT T)
    have h1 : ((φ - φ I • z) - (w - w I • z)) T = φ (T - z T • I) - w (T - z T • I) := by
      simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_smul]
      ring
    rw [h1, hφ]
    calc ‖∫ ω, β ω ((T - z T • I) (α ω)) ∂ν - w (T - z T • I)‖
        ≤ ε * (2 + ε) * ‖T - z T • I‖ * ν.real univ := hwT _ hmeas
      _ ≤ ε * (2 + ε) * ((1 + ‖z‖) * ‖T‖) * ν.real univ := by gcongr; exact hnormKT T
      _ = ε * (2 + ε) * (1 + ‖z‖) * ν.real univ * ‖T‖ := by ring
  refine (dist_eq_norm (E := StrongDual 𝕜 (X →L[𝕜] X)) _ _).trans_lt ?_
  calc ‖(φ - φ I • z) - (w - w I • z)‖ ≤ ε * (2 + ε) * (1 + ‖z‖) * ν.real univ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) key
    _ ≤ ε * C := by
        have h3 : 2 + ε ≤ 3 := by linarith
        have h4 : ν.real univ ≤ ν.real univ + 1 := by linarith
        calc ε * (2 + ε) * (1 + ‖z‖) * ν.real univ ≤ ε * 3 * (1 + ‖z‖) * (ν.real univ + 1) := by
              gcongr
          _ = ε * C := by ring
    _ ≤ δ / 2 := hεC
    _ < δ := by linarith

/-- **The operator space is reflexive.** -/
theorem isReflexive_opSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) :
    IsReflexive 𝕜 (X →L[𝕜] X) :=
  isReflexive_opSpace_of_projTensor_eq_top hX (projTensor_eq_top hX hT hz)

end NormAttainment
