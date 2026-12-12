module

public import NormAttainment.Basic.RieszC
public import NormAttainment.OperatorSpace.WeakBall

/-!
# Functionals on compact operators as integrals of elementary tensors

Step 3 of the proof in `PLAN.md`. Let `X` be reflexive and `φ ∈ 𝓛(X)*`. On the compact Hausdorff
space `Ω = B_X × B_{X*} × Bool` (weak, weak-star and discrete topologies) write `x_ω ∈ B_X` and
`f_ω = ± f ∈ B_{X*}` for the coordinates of `ω = (x, f, s)`, the sign being that of `s`. For a
compact operator `K` the function `ω ↦ Re f_ω (K x_ω)` is continuous, and
`Re φ (K) + c ‖φ‖ ≥ 0` whenever `Re f_ω (K x_ω) + c ≥ 0` for all `ω` (both signs occur, so
`‖K x‖ ≤ c` for `‖x‖ ≤ 1`). By `exists_measure_of_nonneg` (positive extension and
Riesz–Markov–Kakutani) there is a finite measure `ν` on `Ω` with
`Re φ (K) = ∫ Re f_ω (K x_ω) dν` for every compact `K`; applying this to `-i K` recovers the
imaginary part, so `φ K = ∫ f_ω (K x_ω) dν`.

The statement `exists_measure_compactOperator` packages `Ω`, its Borel σ-algebra, `ν` and the
two coordinate maps together with the measurability properties needed in step 4
(`NormAttainment.OperatorSpace.Approx`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace NormAttainment

universe u v

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

namespace Omega

/-- The point `x` of `ω = (x, f, s)`, as an element of `X`. -/
def pt (ω : Omega 𝕜 X) : X := (toWeakSpace 𝕜 X).symm ω.1

/-- The signed functional `± f` of `ω = (x, f, s)` (sign `+` for `s = true`), weak-star. -/
def fnW (ω : Omega 𝕜 X) : WeakDual 𝕜 X := ((boolSign ω.2.2 : ℝ) : 𝕜) • (ω.2.1 : WeakDual 𝕜 X)

/-- The signed functional `± f` of `ω = (x, f, s)` as an element of `X*`. -/
def fn (ω : Omega 𝕜 X) : StrongDual 𝕜 X := WeakDual.toStrongDual ω.fnW

lemma fn_apply (ω : Omega 𝕜 X) (v : X) :
    ω.fn v = ((boolSign ω.2.2 : ℝ) : 𝕜) * (ω.2.1 : WeakDual 𝕜 X) v :=
  rfl

lemma norm_pt_le (ω : Omega 𝕜 X) : ‖ω.pt‖ ≤ 1 := mem_weakBall.mp ω.1.2

lemma norm_fn_le (ω : Omega 𝕜 X) : ‖ω.fn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have hf : ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X)‖ ≤ 1 := mem_weakStarBall.mp ω.2.1.2
  rw [fn_apply, norm_mul, RCLike.norm_ofReal, abs_boolSign, one_mul]
  calc ‖(ω.2.1 : WeakDual 𝕜 X) v‖ = ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X) v‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by gcongr

lemma continuous_sign : Continuous fun ω : Omega 𝕜 X => ((boolSign ω.2.2 : ℝ) : 𝕜) :=
  (continuous_of_discreteTopology (f := fun s : Bool => ((boolSign s : ℝ) : 𝕜))).comp
    (continuous_snd.comp continuous_snd)

lemma continuous_fnW : Continuous (fnW : Omega 𝕜 X → WeakDual 𝕜 X) :=
  continuous_sign.smul (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))

lemma isClosed_setOf_norm_pt_sub_le (y : X) (r : ℝ) :
    IsClosed {ω : Omega 𝕜 X | ‖ω.pt - y‖ ≤ r} :=
  (isClosed_setOf_norm_sub_le y r).preimage (continuous_subtypeVal.comp continuous_fst)

lemma isClosed_setOf_norm_fn_sub_le (g : StrongDual 𝕜 X) (r : ℝ) :
    IsClosed {ω : Omega 𝕜 X | ‖ω.fn - g‖ ≤ r} := by
  have := (WeakDual.isClosed_closedBall g r).preimage continuous_fnW
  convert this using 1
  ext ω
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rfl

/-- For a compact operator `K`, the function `ω ↦ f_ω (K x_ω)` is continuous on `Ω`. -/
lemma continuous_fn_apply_pt {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Continuous fun ω : Omega 𝕜 X => ω.fn (K ω.pt) := by
  have h1 : Continuous fun ω : Omega 𝕜 X => (K ω.pt, ω.2.1) :=
    ((continuous_compactOperator_weakBall hK).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)
  have h2 := continuous_eval_weakStarBall.comp h1
  exact (continuous_sign.mul h2).congr fun ω => (fn_apply ω _).symm

/-- The point `(x, f, s)` of `Ω` built from `x ∈ B_X` and `f ∈ B_{X*}`. -/
def mk (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool) : Omega 𝕜 X :=
  (⟨toWeakSpace 𝕜 X x, mem_weakBall.mpr (by simpa using hx)⟩,
    ⟨StrongDual.toWeakDual f, mem_weakStarBall.mpr (by simpa using hf)⟩, s)

@[simp] lemma pt_mk (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool) :
    (mk x hx f hf s).pt = x := by
  simp [mk, pt]

lemma fn_mk_apply (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool)
    (v : X) : (mk x hx f hf s).fn v = ((boolSign s : ℝ) : 𝕜) * f v := by
  rw [fn_apply]
  rfl

end Omega

/-- **Step 3.** On a reflexive space, every functional on `𝓛(X)` is, on the compact operators,
an integral of elementary tensors `ev x f` over a finite measure, with `‖x‖, ‖f‖ ≤ 1`. -/
theorem exists_measure_compactOperator (hX : IsReflexive 𝕜 X) (φ : StrongDual 𝕜 (X →L[𝕜] X)) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (ν : Measure Ω) (α : Ω → X)
      (β : Ω → StrongDual 𝕜 X), IsFiniteMeasure ν ∧ (∀ ω, ‖α ω‖ ≤ 1) ∧ (∀ ω, ‖β ω‖ ≤ 1) ∧
      (∀ y r, MeasurableSet {ω | ‖α ω - y‖ ≤ r}) ∧
      (∀ g r, MeasurableSet {ω | ‖β ω - g‖ ≤ r}) ∧
      ∀ K : X →L[𝕜] X, IsCompactOperator K →
        AEStronglyMeasurable (fun ω => β ω (K (α ω))) ν ∧ φ K = ∫ ω, β ω (K (α ω)) ∂ν := by
  let _ : MeasurableSpace (Omega 𝕜 X) := borel _
  have _ : BorelSpace (Omega 𝕜 X) := ⟨rfl⟩
  have _ : CompactSpace (Omega 𝕜 X) := compactSpace_omega hX
  -- the compact operators, as a real vector space
  let _ : Module ℝ (compactOperator (RingHom.id 𝕜) X X) :=
    Module.compHom (compactOperator (RingHom.id 𝕜) X X) (algebraMap ℝ 𝕜)
  have hsmul : ∀ (r : ℝ) (K : compactOperator (RingHom.id 𝕜) X X),
      ((r • K : compactOperator (RingHom.id 𝕜) X X) : X →L[𝕜] X) = (r : 𝕜) • (K : X →L[𝕜] X) :=
    fun r K => rfl
  let A : compactOperator (RingHom.id 𝕜) X X →ₗ[ℝ] C(Omega 𝕜 X, ℝ) :=
    { toFun := fun K => ⟨fun ω => RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)),
        RCLike.continuous_re.comp (Omega.continuous_fn_apply_pt K.2)⟩
      map_add' := fun K K' => by
        ext ω
        simp only [Submodule.coe_add, add_apply, map_add, ContinuousMap.coe_mk]
      map_smul' := fun r K => by
        ext ω
        simp [hsmul] }
  let ℓ : compactOperator (RingHom.id 𝕜) X X →ₗ[ℝ] ℝ :=
    { toFun := fun K => RCLike.re (φ K)
      map_add' := fun K K' => by simp only [Submodule.coe_add, map_add]
      map_smul' := fun r K => by simp [hsmul] }
  have hA : ∀ K ω, A K ω = RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)) := fun K ω => rfl
  have hpos : ∀ K c, (∀ ω, 0 ≤ A K ω + c) → 0 ≤ ℓ K + c * ‖φ‖ := by
    intro K c hKc
    have hle : ∀ x : X, ‖x‖ ≤ 1 → ‖(K : X →L[𝕜] X) x‖ ≤ c := by
      intro x hx
      obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' 𝕜 ((K : X →L[𝕜] X) x)
      have h1 := hKc (Omega.mk x hx f hf false)
      rw [hA, Omega.pt_mk, Omega.fn_mk_apply, hfx] at h1
      simp only [boolSign_false, RCLike.ofReal_one, neg_mul, one_mul, map_neg,
        RCLike.ofReal_re] at h1
      linarith
    have hc : 0 ≤ c := (norm_nonneg _).trans (hle 0 (by simp))
    have hK : ‖(K : X →L[𝕜] X)‖ ≤ c :=
      ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => hle x hx.le
    have h2 : -RCLike.re (φ K) ≤ ‖φ‖ * c :=
      calc -RCLike.re (φ K) ≤ |RCLike.re (φ K)| := neg_le_abs _
        _ ≤ ‖φ K‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖(K : X →L[𝕜] X)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * c := by gcongr
    change 0 ≤ RCLike.re (φ K) + c * ‖φ‖
    linarith
  obtain ⟨ν, hν, -, hνA⟩ := exists_measure_of_nonneg A ℓ ‖φ‖ hpos
  refine ⟨Omega 𝕜 X, borel _, ν, Omega.pt, Omega.fn, hν, Omega.norm_pt_le, Omega.norm_fn_le,
    fun y r => (Omega.isClosed_setOf_norm_pt_sub_le y r).measurableSet,
    fun g r => (Omega.isClosed_setOf_norm_fn_sub_le g r).measurableSet, fun K hK => ?_⟩
  have hcont := Omega.continuous_fn_apply_pt (𝕜 := 𝕜) hK
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hint : Integrable (fun ω : Omega 𝕜 X => ω.fn (K ω.pt)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the real part of `φ` on compact operators
  have hre : ∀ K' : X →L[𝕜] X, IsCompactOperator K' →
      ∫ ω, RCLike.re ((ω : Omega 𝕜 X).fn (K' ω.pt)) ∂ν = RCLike.re (φ K') :=
    fun K' hK' => hνA ⟨K', hK'⟩
  have hIK : IsCompactOperator (-(RCLike.I : 𝕜) • K) := hK.smul _
  apply RCLike.ext
  · rw [← integral_re hint, hre K hK]
  · rw [← integral_im hint]
    have := hre _ hIK
    simp only [smul_apply, map_smul, smul_eq_mul, neg_mul, map_neg, RCLike.I_mul_re,
      neg_neg] at this
    rw [this]

end NormAttainment
