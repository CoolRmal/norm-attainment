module

public import NormAttainment.Basic.RieszC
public import NormAttainment.Basic.Weak

/-!
# Reflexivity from a weak-star compact norming set of functionals

Steps 3 and 4 of the proof plan in `NormAttainment.Basic.ReflexiveCriterion`, in an abstract form.
Let `X` be a Banach space and `K` a weak-star compact set of functionals of norm at most one such
that

* `WeakDual.toStrongDual '' K` is norm-separable,
* every `Φ ∈ X**` is weak-star continuous on `K`,
* `K` norms `X` through real parts: `‖x‖ ≤ 2 sup_{k ∈ K} |Re k x|`.

Then `X` is reflexive (`isReflexive_of_isCompact`).

Proof. Give `K` its Borel σ-algebra and write `±k` (`signedPt K ω`) for the point `ω = (k, s)` of
`K × Bool`, the sign being `+` for `s = true`. By separability, `ω ↦ ±k` is strongly measurable
into `X*` (`stronglyMeasurable_signedPt`: it is a pointwise limit of countably-valued measurable
maps, the norm-closed balls of `X*` being weak-star closed). So every finite measure `ν` on
`K × Bool` has a Bochner integral `intPt ν = ∫ ±k dν ∈ X*`, with `(∫ ±k dν) x = ∫ ±k x dν` and
`Φ (∫ ±k dν) = ∫ ±Φ k dν` for `Φ ∈ X**`.

* `exists_intPt_eq`: every `f ∈ X*` is such an integral. Indeed `Re f x + c (2 ‖f‖) ≥ 0` whenever
  `±Re k x + c ≥ 0` on `K × Bool` (then `|Re k x| ≤ c` on `K`, so `‖x‖ ≤ 2 c`), and
  `exists_measure_of_nonneg` gives `ν` with `Re f x = ∫ ±Re k x dν = Re (∫ ±k dν) x`; a functional
  is determined by its real part.
* `eq_zero_of_forall_re_apply_eq_zero`: hence `Ψ ∈ X**` vanishes as soon as `Re Ψ k = 0` on `K`.
* `exists_re_apply_eq`: the map `T x = (k ↦ Re k x)` from `X` to `C(K, ℝ)` has closed range
  (`‖x‖ ≤ 2 ‖T x‖` and `X` is complete). If `k ↦ Re Φ k` were not in it, Hahn–Banach and
  `exists_measure_signed` would give `ν` with `∫ ±Re k x dν = 0` for all `x`, i.e.
  `∫ ±k dν = 0`, while `Re Φ (∫ ±k dν) = ∫ ±Re Φ k dν ≠ 0`.
* So `Re Φ k = Re k x` on `K` for some `x ∈ X`, and `Φ = J x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A continuous linear functional is determined by its real part. -/
lemma eq_of_forall_re_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : StrongDual 𝕜 E} (h : ∀ x, RCLike.re (f x) = RCLike.re (g x)) : f = g := by
  ext x
  refine RCLike.ext (h x) ?_
  have h1 := h ((RCLike.I : 𝕜) • x)
  simp only [map_smul, smul_eq_mul, RCLike.I_mul_re] at h1
  linarith

/-- A function approximated at every point by the terms of a fixed sequence is strongly
measurable, provided the sets `{a | dist (f a) (y j) ≤ r}` are measurable. -/
lemma stronglyMeasurable_of_forall_dist_le {α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] {f : α → E} (y : ℕ → E) (hy : ∀ a, ∀ ε > 0, ∃ j, dist (f a) (y j) ≤ ε)
    (hm : ∀ j (r : ℝ), MeasurableSet {a | dist (f a) (y j) ≤ r}) : StronglyMeasurable f := by
  classical
  have hp : ∀ (n : ℕ) (a : α), ∃ j, dist (f a) (y j) ≤ 1 / ((n : ℝ) + 1) :=
    fun n a => hy a _ Nat.one_div_pos_of_nat
  refine stronglyMeasurable_of_tendsto atTop (f := fun n a => y (Nat.find (hp n a)))
    (fun n => StronglyMeasurable.of_discrete.comp_measurable
      (measurable_find (hp n) fun j => hm j _)) ?_
  refine tendsto_pi_nhds.2 fun a => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact Nat.find_spec (hp n a)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (K : Set (WeakDual 𝕜 X))

/-- The functional `± k` attached to `(k, s) ∈ K × Bool` (sign `+` for `s = true`). -/
def signedPt (ω : K × Bool) : StrongDual 𝕜 X :=
  ((boolSign ω.2 : ℝ) : 𝕜) • WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X)

lemma re_signedPt_apply (ω : K × Bool) (x : X) :
    RCLike.re (signedPt K ω x) = boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) := by
  rw [signedPt, smul_apply, smul_eq_mul, RCLike.re_ofReal_mul]
  rfl

lemma re_apply_signedPt (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) (ω : K × Bool) :
    RCLike.re (Φ (signedPt K ω)) =
      boolSign ω.2 * RCLike.re (Φ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) := by
  rw [signedPt, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]

/-- The function `k ↦ Re k x` on `K`. -/
def reEval (x : X) : C(K, ℝ) :=
  ⟨fun k => RCLike.re ((k : WeakDual 𝕜 X) x),
    RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_subtypeVal x)⟩

@[simp] lemma reEval_apply (x : X) (k : K) :
    reEval K x k = RCLike.re ((k : WeakDual 𝕜 X) x) := rfl

lemma reEval_add (x y : X) : reEval K (x + y) = reEval K x + reEval K y := by
  ext k
  simp [map_add]

lemma reEval_smul (r : ℝ) (x : X) : reEval K ((r : 𝕜) • x) = r • reEval K x := by
  ext k
  simp [map_smul]

variable {K}

lemma norm_signedPt_le (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1) (ω : K × Bool) :
    ‖signedPt K ω‖ ≤ 1 := by
  rw [signedPt, norm_smul, RCLike.norm_ofReal, abs_boolSign, one_mul]
  exact hK₁ _ ω.1.2

/-- If `K` norms `X` through real parts, `|Re k x| ≤ c` on `K` forces `‖x‖ ≤ 2 c`. -/
lemma norm_le_of_forall_abs_re_le
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|) {x : X} {c : ℝ}
    (h : ∀ k ∈ K, |RCLike.re (k x)| ≤ c) : ‖x‖ ≤ 2 * c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk, hkx⟩ := hnorm x ε hε
  linarith [h k hk]

section Measurable

variable [MeasurableSpace K] [BorelSpace K]

/-- For norm-separable `K`, the map `(k, s) ↦ ± k` is strongly measurable into `X*`. -/
lemma stronglyMeasurable_signedPt
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K)) :
    StronglyMeasurable (signedPt K) := by
  obtain ⟨c, hc, hsub⟩ := hsep
  obtain ⟨y, hy⟩ := (hc.insert 0).exists_eq_range (insert_nonempty 0 c)
  have hκ : StronglyMeasurable fun k : K => WeakDual.toStrongDual (k : WeakDual 𝕜 X) := by
    refine stronglyMeasurable_of_forall_dist_le y (fun k ε hε => ?_) (fun j r => ?_)
    · have hk : WeakDual.toStrongDual (k : WeakDual 𝕜 X) ∈ closure (range y) := by
        rw [← hy]
        exact closure_mono (subset_insert 0 c) (hsub ⟨k, k.2, rfl⟩)
      obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.1 hk ε hε
      exact ⟨j, hj.le⟩
    · exact ((WeakDual.isClosed_closedBall (y j) r).preimage continuous_subtypeVal).measurableSet
  have hs : StronglyMeasurable fun ω : K × Bool => ((boolSign ω.2 : ℝ) : 𝕜) :=
    (StronglyMeasurable.of_discrete (f := fun s : Bool => ((boolSign s : ℝ) : 𝕜))).comp_measurable
      measurable_snd
  exact hs.smul (hκ.comp_measurable measurable_fst)

/-- The weak-star integral `∫ ± k dν ∈ X*` against a measure `ν` on `K × Bool`. -/
def intPt (ν : Measure (K × Bool)) : StrongDual 𝕜 X := ∫ ω, signedPt K ω ∂ν

section Integral

variable (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
  (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
  (ν : Measure (K × Bool)) [IsFiniteMeasure ν]
include hK₁ hsep

lemma integrable_signedPt : Integrable (signedPt K) ν :=
  Integrable.of_bound (stronglyMeasurable_signedPt hsep).aestronglyMeasurable 1
    (Eventually.of_forall (norm_signedPt_le hK₁))

lemma re_intPt_apply (x : X) :
    RCLike.re (intPt ν x) = ∫ ω, boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) ∂ν := by
  have hint := integrable_signedPt hK₁ hsep ν
  rw [intPt, ContinuousLinearMap.integral_apply hint, ← integral_re]
  · simp only [re_signedPt_apply]
  · exact (ContinuousLinearMap.apply 𝕜 𝕜 x).integrable_comp hint

lemma re_apply_intPt (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    RCLike.re (Φ (intPt ν)) =
      ∫ ω, boolSign ω.2 * RCLike.re (Φ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) ∂ν := by
  have hint := integrable_signedPt hK₁ hsep ν
  rw [intPt, ← Φ.integral_comp_comm hint, ← integral_re (Φ.integrable_comp hint)]
  simp only [re_apply_signedPt]

end Integral

section Compact

variable [CompactSpace K] (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
  (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
  (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|)
include hK₁ hsep hnorm

/-- **Representation.** Every functional on `X` is a weak-star integral `∫ ± k dν` over `K`. -/
theorem exists_intPt_eq (f : StrongDual 𝕜 X) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ intPt ν = f := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let A : X →ₗ[ℝ] C(K × Bool, ℝ) := signedLift ∘ₗ
    { toFun := reEval K
      map_add' := reEval_add K
      map_smul' := fun r x => reEval_smul K r x }
  let ℓ : X →ₗ[ℝ] ℝ :=
    { toFun := fun x => RCLike.re (f x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        change RCLike.re (f ((r : 𝕜) • x)) = r * RCLike.re (f x)
        rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul] }
  have hA : ∀ x ω, A x ω = boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) := fun x ω => rfl
  have hpos : ∀ x c, (∀ ω, 0 ≤ A x ω + c) → 0 ≤ ℓ x + c * (2 * ‖f‖) := by
    intro x c hxc
    have hle : ∀ k ∈ K, |RCLike.re (k x)| ≤ c := by
      intro k hk
      have h1 := hxc (⟨k, hk⟩, true)
      have h2 := hxc (⟨k, hk⟩, false)
      rw [hA] at h1 h2
      simp only [boolSign_true, boolSign_false, one_mul, neg_one_mul] at h1 h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hx := norm_le_of_forall_abs_re_le hnorm hle
    have h3 : -RCLike.re (f x) ≤ ‖f‖ * (2 * c) :=
      calc -RCLike.re (f x) ≤ ‖f x‖ := (neg_le_abs _).trans (RCLike.abs_re_le_norm _)
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * (2 * c) := by gcongr
    change 0 ≤ RCLike.re (f x) + c * (2 * ‖f‖)
    linarith
  obtain ⟨ν, hν, -, hνA⟩ := exists_measure_of_nonneg A ℓ (2 * ‖f‖) hpos
  refine ⟨ν, hν, eq_of_forall_re_eq fun x => ?_⟩
  rw [re_intPt_apply hK₁ hsep ν x]
  exact hνA x

/-- **Uniqueness.** An element of the bidual whose real part vanishes on `K` is zero. -/
theorem eq_zero_of_forall_re_apply_eq_zero {Ψ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (h : ∀ k ∈ K, RCLike.re (Ψ (WeakDual.toStrongDual k)) = 0) : Ψ = 0 := by
  refine eq_of_forall_re_eq fun f => ?_
  obtain ⟨ν, hν, rfl⟩ := exists_intPt_eq hK₁ hsep hnorm f
  have h0 : ∀ ω : K × Bool,
      boolSign ω.2 * RCLike.re (Ψ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) = 0 :=
    fun ω => by rw [h _ ω.1.2, mul_zero]
  rw [re_apply_intPt hK₁ hsep ν Ψ]
  simp only [h0, integral_zero, zero_apply, map_zero]

/-- **Approximation.** If `Φ ∈ X**` is weak-star continuous on `K`, then `Re Φ = Re J x` on `K`
for some `x ∈ X`. -/
theorem exists_re_apply_eq [CompleteSpace X] (Φ : StrongDual 𝕜 (StrongDual 𝕜 X))
    (hΦ : Continuous fun k : K => RCLike.re (Φ (WeakDual.toStrongDual (k : WeakDual 𝕜 X)))) :
    ∃ x : X, ∀ k ∈ K, RCLike.re (k x) = RCLike.re (Φ (WeakDual.toStrongDual k)) := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let T : X →ₗ[ℝ] C(K, ℝ) :=
    { toFun := reEval K
      map_add' := reEval_add K
      map_smul' := fun r x => reEval_smul K r x }
  have hT₁ : ∀ x, ‖T x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun k => ?_
    calc ‖T x k‖ = |RCLike.re ((k : WeakDual 𝕜 X) x)| := Real.norm_eq_abs _
      _ ≤ ‖(k : WeakDual 𝕜 X) x‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖WeakDual.toStrongDual (k : WeakDual 𝕜 X)‖ * ‖x‖ :=
          (WeakDual.toStrongDual (k : WeakDual 𝕜 X)).le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr; exact hK₁ _ k.2
      _ = ‖x‖ := one_mul _
  have hT₂ : ∀ x, ‖x‖ ≤ ((2 : NNReal) : ℝ) * ‖T x‖ := fun x => by
    rw [NNReal.coe_ofNat]
    refine norm_le_of_forall_abs_re_le hnorm fun k hk => ?_
    have := (T x).norm_coe_le_norm ⟨k, hk⟩
    rwa [Real.norm_eq_abs] at this
  have hclosed : IsClosed (LinearMap.range T : Set C(K, ℝ)) := by
    rw [LinearMap.coe_range]
    exact (AddMonoidHomClass.antilipschitz_of_bound T hT₂).isClosed_range
      (AddMonoidHomClass.uniformContinuous_of_bound T 1 hT₁)
  let g : C(K, ℝ) := ⟨_, hΦ⟩
  by_cases hg : g ∈ LinearMap.range T
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hg
    exact ⟨x, fun k hk => DFunLike.congr_fun hx ⟨k, hk⟩⟩
  · exfalso
    obtain ⟨Λ, hΛT, hΛg⟩ := exists_dual_forall_mem_eq_zero hclosed hg
    obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
    have h0 : intPt ν = 0 := eq_of_forall_re_eq fun x => by
      rw [re_intPt_apply hK₁ hsep ν x, zero_apply, map_zero]
      have := hΛT (T x) (LinearMap.mem_range_self T x)
      rw [hΛ] at this
      exact this
    apply hΛg
    rw [hΛ]
    have := re_apply_intPt hK₁ hsep ν Φ
    rw [h0, map_zero, map_zero] at this
    exact this.symm

end Compact

end Measurable

/-- **Reflexivity criterion, abstract form.** A Banach space `X` is reflexive if some weak-star
compact, norm-separable set `K` of functionals of norm at most one norms `X` through real parts
and every element of the bidual is weak-star continuous on `K`. -/
theorem isReflexive_of_isCompact [CompleteSpace X] (hK : IsCompact K)
    (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
    (hcont : ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
      ContinuousOn (fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k)) K)
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|) :
    IsReflexive 𝕜 X := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Φ
  obtain ⟨x, hx⟩ := exists_re_apply_eq hK₁ hsep hnorm Φ
    (RCLike.continuous_re.comp (hcont Φ).domRestrict)
  refine ⟨x, (sub_eq_zero.1 (eq_zero_of_forall_re_apply_eq_zero hK₁ hsep hnorm
    fun k hk => ?_)).symm⟩
  rw [sub_apply, map_sub, NormedSpace.dual_def, ← hx k hk]
  exact sub_self _

end NormAttainment
