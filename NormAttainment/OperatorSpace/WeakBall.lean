module

public import NormAttainment.Basic.Weak

/-!
# The compact space `B_X × B_{X*} × Bool`

Topological facts for step 3 of the proof in `PLAN.md`:

* `weakBall 𝕜 X`: the closed unit ball of `X` inside `WeakSpace 𝕜 X` (weak topology), compact
  for reflexive `X`; `weakStarBall 𝕜 X`: the closed unit ball of `X*` inside `WeakDual 𝕜 X`
  (weak-star topology), compact by Banach–Alaoglu. `Omega 𝕜 X` is their product with `Bool`; it
  is compact Hausdorff.
* `isClosed_setOf_norm_sub_le`: norm-closed balls of `X` are weakly closed (Hahn–Banach).
* `continuous_compactOperator_weakBall`: a compact operator is continuous from the weak topology
  on `B_X` to the norm topology (on the norm-compact closure of `K(B_X)` the weak and the norm
  topologies agree, a continuous injection of a compact space into a Hausdorff space being a
  closed embedding).
* `continuous_eval_weakStarBall`: `(v, f) ↦ f v` is continuous on `X × B_{X*}` (norm, weak-star):
  `f v - f₀ v₀ = (f - f₀) v₀ + f (v - v₀)` and `‖f (v - v₀)‖ ≤ ‖v - v₀‖`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜 X) in
/-- The closed unit ball of `X` with the weak topology. -/
def weakBall : Set (WeakSpace 𝕜 X) := (toWeakSpace 𝕜 X).symm ⁻¹' Metric.closedBall 0 1

variable (𝕜 X) in
/-- The closed unit ball of `X*` with the weak-star topology. -/
def weakStarBall : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1

lemma mem_weakBall {x : WeakSpace 𝕜 X} : x ∈ weakBall 𝕜 X ↔ ‖(toWeakSpace 𝕜 X).symm x‖ ≤ 1 := by
  simp [weakBall]

lemma mem_weakStarBall {f : WeakDual 𝕜 X} :
    f ∈ weakStarBall 𝕜 X ↔ ‖WeakDual.toStrongDual f‖ ≤ 1 := by
  simp [weakStarBall]

lemma isCompact_weakBall (hX : IsReflexive 𝕜 X) : IsCompact (weakBall 𝕜 X) := by
  have h := isCompact_closedBall_weakSpace hX
  rwa [LinearEquiv.image_eq_preimage_symm] at h

lemma isCompact_weakStarBall : IsCompact (weakStarBall 𝕜 X) :=
  WeakDual.isCompact_closedBall 0 1

lemma zero_mem_weakBall : (0 : WeakSpace 𝕜 X) ∈ weakBall 𝕜 X := by
  simp [mem_weakBall]

lemma zero_mem_weakStarBall : (0 : WeakDual 𝕜 X) ∈ weakStarBall 𝕜 X := by
  simp [mem_weakStarBall]

variable (𝕜 X) in
/-- The space `B_X × B_{X*} × Bool` (weak, weak-star and discrete topologies). -/
abbrev Omega : Type _ := weakBall 𝕜 X × weakStarBall 𝕜 X × Bool

lemma compactSpace_omega (hX : IsReflexive 𝕜 X) : CompactSpace (Omega 𝕜 X) := by
  have : CompactSpace (weakBall 𝕜 X) := isCompact_iff_compactSpace.mp (isCompact_weakBall hX)
  have : CompactSpace (weakStarBall 𝕜 X) := isCompact_iff_compactSpace.mp isCompact_weakStarBall
  infer_instance

example : T2Space (Omega 𝕜 X) := inferInstance

/-- Evaluation of a fixed functional is continuous for the weak topology. -/
lemma continuous_apply_toWeakSpace_symm (f : StrongDual 𝕜 X) :
    Continuous fun x : WeakSpace 𝕜 X => f ((toWeakSpace 𝕜 X).symm x) := by
  simp only [WeakSpace.pairing_apply_apply]
  exact LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 X) f

/-- Norm-closed balls are weakly closed. -/
lemma isClosed_setOf_norm_sub_le (y : X) (r : ℝ) :
    IsClosed {x : WeakSpace 𝕜 X | ‖(toWeakSpace 𝕜 X).symm x - y‖ ≤ r} := by
  have : {x : WeakSpace 𝕜 X | ‖(toWeakSpace 𝕜 X).symm x - y‖ ≤ r} =
      ⋂ f ∈ {f : StrongDual 𝕜 X | ‖f‖ ≤ 1},
        {x : WeakSpace 𝕜 X | ‖f ((toWeakSpace 𝕜 X).symm x) - f y‖ ≤ r} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx f hf
      rw [← map_sub]
      calc ‖f ((toWeakSpace 𝕜 X).symm x - y)‖ ≤ ‖f‖ * ‖(toWeakSpace 𝕜 X).symm x - y‖ :=
            f.le_opNorm _
        _ ≤ 1 * r := mul_le_mul hf hx (norm_nonneg _) zero_le_one
        _ = r := one_mul r
    · intro hx
      obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' 𝕜 ((toWeakSpace 𝕜 X).symm x - y)
      have := hx g hg
      rwa [← map_sub, hgv, RCLike.norm_ofReal, abs_norm] at this
  rw [this]
  exact isClosed_biInter fun f _ =>
    isClosed_le ((continuous_apply_toWeakSpace_symm f).sub continuous_const).norm continuous_const

/-- A compact operator is continuous from the weak topology on the unit ball to the norm
topology. -/
lemma continuous_compactOperator_weakBall {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Continuous fun x : weakBall 𝕜 X => K ((toWeakSpace 𝕜 X).symm x) := by
  set L := closure (K '' Metric.closedBall (0 : X) 1)
  have hL : IsCompact L := hK.isCompact_closure_image_closedBall 1
  have hmem : ∀ x : weakBall 𝕜 X, K ((toWeakSpace 𝕜 X).symm x) ∈ L := fun x =>
    subset_closure ⟨_, mem_closedBall_zero_iff.mpr (mem_weakBall.mp x.2), rfl⟩
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  -- on `L`, the identity from the norm topology to the weak topology is a closed embedding
  have he : IsClosedEmbedding fun v : L => toWeakSpace 𝕜 X (v : X) :=
    (WeakSpace.continuous_toWeakSpace.comp continuous_subtypeVal).isClosedEmbedding
      fun v w h => Subtype.ext ((toWeakSpace 𝕜 X).injective h)
  let g : weakBall 𝕜 X → L := fun x => ⟨K ((toWeakSpace 𝕜 X).symm x), hmem x⟩
  have hg : Continuous g := by
    rw [he.isEmbedding.continuous_iff]
    have : Continuous fun x : weakBall 𝕜 X => WeakSpace.map K (x : WeakSpace 𝕜 X) :=
      (WeakSpace.map K).continuous.comp continuous_subtypeVal
    exact this.congr fun x => WeakSpace.map_apply K _
  exact continuous_subtypeVal.comp hg

/-- Evaluation `(v, f) ↦ f v` is continuous on `X × B_{X*}` (norm and weak-star topologies). -/
lemma continuous_eval_weakStarBall :
    Continuous fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v₀, f₀⟩
  have h1 : Continuous fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) v₀ :=
    WeakDual.continuous_eval (continuous_subtypeVal.comp continuous_snd) v₀
  have h2 : Tendsto (fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) (p.1 - v₀))
      (𝓝 (v₀, f₀)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p : X × weakStarBall 𝕜 X => ‖p.1 - v₀‖) (fun p => ?_) ?_
    · have hp : ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X)‖ ≤ 1 := mem_weakStarBall.mp p.2.2
      calc ‖(p.2 : WeakDual 𝕜 X) (p.1 - v₀)‖
          = ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X) (p.1 - v₀)‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X)‖ * ‖p.1 - v₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖p.1 - v₀‖ := by gcongr
        _ = ‖p.1 - v₀‖ := one_mul _
    · have : Continuous fun p : X × weakStarBall 𝕜 X => ‖p.1 - v₀‖ :=
        (continuous_fst.sub continuous_const).norm
      simpa using this.tendsto (v₀, f₀)
  have h3 := (h1.tendsto (v₀, f₀)).add h2
  rw [add_zero] at h3
  refine h3.congr fun p => ?_
  simp [map_sub]

end NormAttainment
