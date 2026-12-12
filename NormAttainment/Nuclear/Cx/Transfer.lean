module

public import NormAttainment.Nuclear.Cx.Basic
public import NormAttainment.Nuclear.General

/-!
# Transfer of `IsGood` to a complexification

Blueprint `blueprint/Nuclear.md`, §9. Let `IsCxDecomp 𝕜 X Z ι` (`Cx/Basic.lean`), with parts
`z = ι (Re z) + I ι (Im z)`, `‖Re z‖, ‖Im z‖ ≤ ‖z‖`.

* *Completeness*: `Re`, `Im` are `1`-Lipschitz, so a Cauchy sequence `zₙ` has `Re zₙ → a`,
  `Im zₙ → b` and `zₙ → ι a + I ι b`.
* *Separability*: `Z` is the continuous image of `X × X` under `(x, y) ↦ ι x + I ι y`.
* *Schur*: if `zₙ → z` weakly then, for `f ∈ X*` with extension `g` (`exists_extend`),
  `f (Re zₙ) = re (g zₙ) → re (g z) = f (Re z)` and (when `I ≠ 0`)
  `f (Im zₙ) = im (g zₙ) → f (Im z)`; by the Schur property of `X` the parts converge in norm.
* *Uniform scalar-plus-nuclear bound, constant `2C`*: for `T` on `Z` let
  `T₁ x = Re (T (ι x))`, `T₂ x = Im (T (ι x))`, so `‖Tᵢ‖ ≤ ‖T‖` and
  `T (ι x) = ι (T₁ x) + I ι (T₂ x)`. Write `Tᵢ = cᵢ I + ∑ⱼ fᵢⱼ(·) yᵢⱼ` and let `gᵢⱼ` extend
  `fᵢⱼ`. With `c = c₁ + I c₂`,
  `T z - c z = ∑ⱼ g₁ⱼ(z) ι y₁ⱼ + ∑ⱼ g₂ⱼ(z) I ι y₂ⱼ` for `z = ι a + I ι b`: both sides equal
  `ι (T₁ a - c₁ a) + I ι (T₁ b - c₁ b) + I (ι (T₂ a - c₂ a) + I ι (T₂ b - c₂ b))` (a formal
  identity, valid whatever `I²` is). The two series are interleaved (even and odd indices), and
  the cost is at most `|c₁| + |c₂| + ν₁ + ν₂ ≤ C ‖T₁‖ + C ‖T₂‖ ≤ 2 C ‖T‖`.
* *Bad projections, constant `2K`*: `(gᵢ, ι yᵢ)` is biorthogonal, and
  `∑ gᵢ(z) ι yᵢ = ι (P (Re z)) + I ι (P (Im z))` has norm `≤ K √m (‖Re z‖ + ‖Im z‖)`.
* *Infinite dimension* follows from the bad projections.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Cx

namespace IsCxDecomp

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : X → Z}

theorem completeSpace (hd : IsCxDecomp 𝕜 X Z ι) [CompleteSpace X] : CompleteSpace Z := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨a, ha⟩ :=
    cauchySeq_tendsto_of_complete (hd.lipschitz_rePart.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨b, hb⟩ :=
    cauchySeq_tendsto_of_complete (hd.lipschitz_imPart.uniformContinuous.comp_cauchySeq hu)
  refine ⟨ι a + (RCLike.I : 𝕜) • ι b, ?_⟩
  have h := ((hd.continuous.tendsto a).comp ha).add
    (((hd.continuous.tendsto b).comp hb).const_smul (RCLike.I : 𝕜))
  convert h using 1
  funext n
  exact hd.decomp (u n)

theorem separableSpace (hd : IsCxDecomp 𝕜 X Z ι) [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace Z := by
  have hc : Continuous fun p : X × X => ι p.1 + (RCLike.I : 𝕜) • ι p.2 :=
    (hd.continuous.comp continuous_fst).add ((hd.continuous.comp continuous_snd).const_smul _)
  have hs : Function.Surjective fun p : X × X => ι p.1 + (RCLike.I : 𝕜) • ι p.2 :=
    fun z => ⟨(hd.rePart z, hd.imPart z), (hd.decomp z).symm⟩
  exact hs.denseRange.separableSpace hc

theorem hasSchur (hd : IsCxDecomp 𝕜 X Z ι) (h : HasSchur ℝ X) : HasSchur 𝕜 Z := by
  intro u z hw
  have hre : Tendsto (fun n => hd.rePart (u n)) atTop (𝓝 (hd.rePart z)) := by
    refine h _ _ fun f => ?_
    obtain ⟨g, -, hg, -⟩ := hd.exists_extend f
    have := (RCLike.continuous_re.tendsto _).comp (hw g)
    simpa only [Function.comp_def, hg, re_ofReal_add_I_mul] using this
  have him : Tendsto (fun n => hd.imPart (u n)) atTop (𝓝 (hd.imPart z)) := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · simp only [hd.imPart_of_I_eq_zero hI]
      exact tendsto_const_nhds
    · refine h _ _ fun f => ?_
      obtain ⟨g, -, hg, -⟩ := hd.exists_extend f
      have := (RCLike.continuous_im.tendsto _).comp (hw g)
      simpa only [Function.comp_def, hg, im_ofReal_add_I_mul hI] using this
  have := ((hd.continuous.tendsto _).comp hre).add
    (((hd.continuous.tendsto _).comp him).const_smul (RCLike.I : 𝕜))
  rw [← hd.decomp z] at this
  convert this using 1
  funext n
  exact hd.decomp (u n)

/-- The real operator `x ↦ Re (T (ι x))`. -/
def reOp (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => hd.rePart (T (ι x))
      map_add' := fun x y => by rw [hd.map_add', map_add, hd.rePart_add]
      map_smul' := fun r x => by rw [hd.map_smul', map_smul, hd.rePart_ofReal_smul]; rfl }
    ‖T‖ fun x => by
      calc ‖hd.rePart (T (ι x))‖ ≤ ‖T (ι x)‖ := hd.norm_rePart_le _
        _ ≤ ‖T‖ * ‖ι x‖ := T.le_opNorm _
        _ = ‖T‖ * ‖x‖ := by rw [hd.norm_map']

/-- The real operator `x ↦ Im (T (ι x))`. -/
def imOp (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => hd.imPart (T (ι x))
      map_add' := fun x y => by rw [hd.map_add', map_add, hd.imPart_add]
      map_smul' := fun r x => by rw [hd.map_smul', map_smul, hd.imPart_ofReal_smul]; rfl }
    ‖T‖ fun x => by
      calc ‖hd.imPart (T (ι x))‖ ≤ ‖T (ι x)‖ := hd.norm_imPart_le _
        _ ≤ ‖T‖ * ‖ι x‖ := T.le_opNorm _
        _ = ‖T‖ * ‖x‖ := by rw [hd.norm_map']

theorem reOp_apply (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) (x : X) :
    hd.reOp T x = hd.rePart (T (ι x)) := rfl

theorem imOp_apply (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) (x : X) :
    hd.imOp T x = hd.imPart (T (ι x)) := rfl

theorem norm_reOp_le (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) : ‖hd.reOp T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem norm_imOp_le (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) : ‖hd.imOp T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem apply_map (hd : IsCxDecomp 𝕜 X Z ι) (T : Z →L[𝕜] Z) (x : X) :
    T (ι x) = ι (hd.reOp T x) + (RCLike.I : 𝕜) • ι (hd.imOp T x) :=
  hd.decomp _

/-- **Uniform scalar-plus-nuclear bound** for the complexification, with constant `2C`. -/
theorem uniformSPN (hd : IsCxDecomp 𝕜 X Z ι) {C : ℝ} (hC : 0 ≤ C) (h : UniformSPN ℝ X C) :
    UniformSPN 𝕜 Z (2 * C) := by
  intro T
  obtain ⟨c₁, f₁, y₁, hs₁, hsum₁, hcost₁⟩ := h (hd.reOp T)
  obtain ⟨c₂, f₂, y₂, hs₂, hsum₂, hcost₂⟩ := h (hd.imOp T)
  choose g₁ hg₁n _ hg₁ using fun j => hd.exists_extend (f₁ j)
  choose g₂ hg₂n _ hg₂ using fun j => hd.exists_extend (f₂ j)
  set F : ℕ → StrongDual 𝕜 Z := fun n => if n % 2 = 0 then g₁ (n / 2) else g₂ (n / 2) with hF
  set Y : ℕ → Z := fun n =>
    if n % 2 = 0 then ι (y₁ (n / 2)) else (RCLike.I : 𝕜) • ι (y₂ (n / 2)) with hY
  have h0 : ∀ k, (2 * k) % 2 = 0 ∧ (2 * k) / 2 = k := fun k => by omega
  have h1 : ∀ k, ¬ (2 * k + 1) % 2 = 0 ∧ (2 * k + 1) / 2 = k := fun k => by omega
  have hF0 : ∀ k, F (2 * k) = g₁ k := fun k => by simp only [hF, (h0 k).1, (h0 k).2, ite_true]
  have hF1 : ∀ k, F (2 * k + 1) = g₂ k := fun k => by
    simp only [hF, ite_eq_right (h1 k).1, (h1 k).2]
  have hY0 : ∀ k, Y (2 * k) = ι (y₁ k) := fun k => by simp only [hY, (h0 k).1, (h0 k).2, ite_true]
  have hY1 : ∀ k, Y (2 * k + 1) = (RCLike.I : 𝕜) • ι (y₂ k) := fun k => by
    simp only [hY, ite_eq_right (h1 k).1, (h1 k).2]
  have hle₁ : ∀ k, ‖g₁ k‖ * ‖ι (y₁ k)‖ ≤ ‖f₁ k‖ * ‖y₁ k‖ := fun k => by
    rw [hd.norm_map']
    exact mul_le_mul_of_nonneg_right (hg₁n k) (norm_nonneg _)
  have hle₂ : ∀ k, ‖g₂ k‖ * ‖(RCLike.I : 𝕜) • ι (y₂ k)‖ ≤ ‖f₂ k‖ * ‖y₂ k‖ := fun k => by
    rw [norm_smul, hd.norm_map']
    calc ‖g₂ k‖ * (‖(RCLike.I : 𝕜)‖ * ‖y₂ k‖) ≤ ‖f₂ k‖ * (1 * ‖y₂ k‖) := by
          gcongr
          exacts [hg₂n k, norm_I_le_one]
      _ = ‖f₂ k‖ * ‖y₂ k‖ := by ring
  have hS₁ : Summable fun k => ‖g₁ k‖ * ‖ι (y₁ k)‖ :=
    hs₁.of_nonneg_of_le (fun k => by positivity) hle₁
  have hS₂ : Summable fun k => ‖g₂ k‖ * ‖(RCLike.I : 𝕜) • ι (y₂ k)‖ :=
    hs₂.of_nonneg_of_le (fun k => by positivity) hle₂
  have hcost : HasSum (fun n => ‖F n‖ * ‖Y n‖)
      ((∑' k, ‖g₁ k‖ * ‖ι (y₁ k)‖) + ∑' k, ‖g₂ k‖ * ‖(RCLike.I : 𝕜) • ι (y₂ k)‖) := by
    apply HasSum.even_add_odd
    · simpa only [hF0, hY0] using hS₁.hasSum
    · simpa only [hF1, hY1] using hS₂.hasSum
  refine ⟨(c₁ : 𝕜) + RCLike.I * (c₂ : 𝕜), F, Y, hcost.summable, fun z => ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b, z = ι a + (RCLike.I : 𝕜) • ι b := ⟨_, _, hd.decomp z⟩
    have e1 := hd.hasSum (hsum₁ a)
    have e2 := hd.hasSum (hsum₁ b)
    have e3 := hd.hasSum (hsum₂ a)
    have e4 := hd.hasSum (hsum₂ b)
    have heven : HasSum (fun k => F (2 * k) (ι a + (RCLike.I : 𝕜) • ι b) • Y (2 * k))
        (ι (hd.reOp T a - c₁ • a) + (RCLike.I : 𝕜) • ι (hd.reOp T b - c₁ • b)) := by
      convert e1.add (e2.const_smul (RCLike.I : 𝕜)) using 1
      funext k
      rw [hF0, hY0, hg₁, hd.map_smul', hd.map_smul', add_smul, mul_smul]
    have hodd : HasSum (fun k => F (2 * k + 1) (ι a + (RCLike.I : 𝕜) • ι b) • Y (2 * k + 1))
        ((RCLike.I : 𝕜) • (ι (hd.imOp T a - c₂ • a) +
          (RCLike.I : 𝕜) • ι (hd.imOp T b - c₂ • b))) := by
      convert (e3.add (e4.const_smul (RCLike.I : 𝕜))).const_smul (RCLike.I : 𝕜) using 1
      funext k
      rw [hF1, hY1, hg₂, hd.map_smul', hd.map_smul', smul_comm, add_smul, mul_smul]
    have htot := HasSum.even_add_odd
      (f := fun n => F n (ι a + (RCLike.I : 𝕜) • ι b) • Y n) heven hodd
    convert htot using 1
    rw [map_add, map_smul, hd.apply_map T a, hd.apply_map T b, hd.sub, hd.sub, hd.sub, hd.sub,
      hd.map_smul', hd.map_smul', hd.map_smul', hd.map_smul']
    module
  · rw [hcost.tsum_eq]
    have hc1 : ∑' k, ‖g₁ k‖ * ‖ι (y₁ k)‖ ≤ ∑' k, ‖f₁ k‖ * ‖y₁ k‖ := hS₁.tsum_le_tsum hle₁ hs₁
    have hc2 : ∑' k, ‖g₂ k‖ * ‖(RCLike.I : 𝕜) • ι (y₂ k)‖ ≤ ∑' k, ‖f₂ k‖ * ‖y₂ k‖ :=
      hS₂.tsum_le_tsum hle₂ hs₂
    have hc : ‖(c₁ : 𝕜) + RCLike.I * (c₂ : 𝕜)‖ ≤ ‖c₁‖ + ‖c₂‖ := by
      simpa only [Real.norm_eq_abs] using norm_ofReal_add_I_mul_le (𝕜 := 𝕜) c₁ c₂
    have hT1 : C * ‖hd.reOp T‖ ≤ C * ‖T‖ := mul_le_mul_of_nonneg_left (hd.norm_reOp_le T) hC
    have hT2 : C * ‖hd.imOp T‖ ≤ C * ‖T‖ := mul_le_mul_of_nonneg_left (hd.norm_imOp_le T) hC
    linarith

/-- **Bad projections** for the complexification, with constant `2K`. -/
theorem hasBadProjections (hd : IsCxDecomp 𝕜 X Z ι) {K : ℝ} (hK : 0 ≤ K)
    (h : HasBadProjections ℝ X K) : HasBadProjections 𝕜 Z (2 * K) := by
  intro m
  obtain ⟨f, y, hbi, hP⟩ := h m
  choose g _ _ hg using fun i => hd.exists_extend (f i)
  refine ⟨g, fun i => ι (y i), fun i j => ?_, fun z => ?_⟩
  · have := hg i (y j) 0
    rw [hd.zero, smul_zero, add_zero] at this
    rw [this, hbi, map_zero, RCLike.ofReal_zero, mul_zero, add_zero]
    split_ifs <;> simp
  · obtain ⟨a, b, hz, ha, hb⟩ : ∃ a b, z = ι a + (RCLike.I : 𝕜) • ι b ∧ ‖a‖ ≤ ‖z‖ ∧ ‖b‖ ≤ ‖z‖ :=
      ⟨_, _, hd.decomp z, hd.norm_rePart_le z, hd.norm_imPart_le z⟩
    have hsum : ∑ i, g i z • ι (y i) =
        ι (∑ i, f i a • y i) + (RCLike.I : 𝕜) • ι (∑ i, f i b • y i) := by
      rw [hz]
      simp only [hg, add_smul, Finset.sum_add_distrib, hd.sum, hd.map_smul', Finset.smul_sum,
        mul_smul]
    have hKm : 0 ≤ K * Real.sqrt m := mul_nonneg hK (Real.sqrt_nonneg _)
    rw [hsum]
    calc ‖ι (∑ i, f i a • y i) + (RCLike.I : 𝕜) • ι (∑ i, f i b • y i)‖
        ≤ ‖∑ i, f i a • y i‖ + ‖∑ i, f i b • y i‖ := hd.norm_le _ _
      _ ≤ K * Real.sqrt m * ‖a‖ + K * Real.sqrt m * ‖b‖ := add_le_add (hP a) (hP b)
      _ ≤ K * Real.sqrt m * ‖z‖ + K * Real.sqrt m * ‖z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ha hKm) (mul_le_mul_of_nonneg_left hb hKm)
      _ = 2 * K * Real.sqrt m * ‖z‖ := by ring

/-- **Transfer of `IsGood`** to the complexification. -/
theorem isGood (hd : IsCxDecomp 𝕜 X Z ι) (hX : IsGood ℝ X) : IsGood 𝕜 Z := by
  have := hX.complete
  have := hX.separable
  obtain ⟨C, hC⟩ := hX.uniform
  obtain ⟨K, hK⟩ := hX.bad
  have hbad := hd.hasBadProjections (le_max_right K 0) (hasBadProjections_mono hK (le_max_left K 0))
  exact ⟨hd.completeSpace, hd.separableSpace, not_finiteDimensional_of_hasBadProjections hbad,
    hd.hasSchur hX.schur, ⟨_, hd.uniformSPN (le_max_right C 0) (uniformSPN_mono hC (le_max_left C 0))⟩,
    ⟨_, hbad⟩⟩

end IsCxDecomp

end NormAttainment.Nuclear.Cx
