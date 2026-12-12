module

public import NormAttainment.Nuclear.Defs

/-!
# Renorming to make a copy of `ℓ₁` isometric, and transfer along isomorphisms

Blueprint `blueprint/Nuclear.md`, §9. If `J : ℓ₁(𝕜) → Z` satisfies `c ‖a‖ ≤ ‖J a‖` then
`|z| = inf_a (‖a‖₁ + c⁻¹ ‖z - J a‖)` is an equivalent norm with `|J a| = ‖a‖₁`. Concretely
`(Z, |·|)` is the quotient of `ℓ₁(𝕜) ⊕₁ Z` by the closed graph `{(a, -c⁻¹ J a)}` (rescaled), and
`a ↦ [(a, 0)]` is the isometry. The properties in `IsGood` are invariant under isomorphism.

## Proofs

*Renorming* (`exists_renorm_l1`). Let `M = ℓ₁(𝕜) ⊕₁ Z` (`WithLp 1`, norm `‖u‖ + ‖v‖`) and
`G = {(u, v) : c v + J u = 0}`, the kernel of a continuous linear map, hence closed, so that
`Z' = M ⧸ G` is a normed space (in the universe of `𝕜` and `Z`). Then `(u, v) ≡ (u', v')` iff
`c (v - v') + J (u - u') = 0`.
* `a ↦ [(a, 0)]` is isometric: `‖[(a, 0)]‖ ≤ ‖(a, 0)‖ = ‖a‖`, and if `(u, v) ≡ (a, 0)` then
  `c ‖u - a‖ ≤ ‖J (u - a)‖ = ‖c v‖ = c ‖v‖`, so `‖(u, v)‖ = ‖u‖ + ‖v‖ ≥ ‖u‖ + ‖u - a‖ ≥ ‖a‖`.
* `e z = [(0, z)]` is an isomorphism: `‖e z‖ ≤ ‖z‖`; if `(u, v) ≡ (0, z)` then
  `c z = c v + J u`, so `c ‖z‖ ≤ max c ‖J‖ (‖u‖ + ‖v‖)`, i.e. `‖z‖ ≤ (max c ‖J‖ / c) ‖e z‖`
  (injectivity and the inverse bound); and `(u, v) ≡ (0, v + c⁻¹ J u)` (surjectivity).

*Transfer* (`IsGood.of_equiv`), with `A = ‖e‖ ‖e⁻¹‖`: completeness along the uniform embedding
`e`; separability of the continuous image; infinite dimension through `e⁻¹`; Schur by
pulling weakly convergent sequences back with `e⁻¹` (`f ∘ e⁻¹ ∈ Z'*`). For `T'` on `Z'`
decompose `T = e⁻¹ T' e = c I + ∑ fⱼ(·) yⱼ`; then `T' = c I + ∑ (fⱼ ∘ e⁻¹)(·) e yⱼ` with cost
`‖c‖ + A ν ≤ max 1 A (‖c‖ + ν) ≤ max 1 A C ‖T‖ ≤ max 1 A C A ‖T'‖`. Bad projections:
`(fᵢ ∘ e⁻¹, e yᵢ)` is biorthogonal with `‖∑ fᵢ(e⁻¹ z) e yᵢ‖ ≤ ‖e‖ K √m ‖e⁻¹ z‖ ≤ A K √m ‖z‖`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

universe u

namespace Renorm

variable {𝕜 : Type*} [RCLike 𝕜] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

variable (𝕜 Z) in
/-- `ℓ₁(𝕜) ⊕₁ Z`. -/
abbrev L1Prod := WithLp 1 (lp (fun _ : ℕ => 𝕜) 1 × Z)

/-- `(u, v) ↦ c v + J u`. -/
def graphMap (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) (c : ℝ) : L1Prod 𝕜 Z →L[𝕜] Z :=
  (c : 𝕜) • WithLp.sndL 1 𝕜 (lp (fun _ : ℕ => 𝕜) 1) Z +
    J.comp (WithLp.fstL 1 𝕜 (lp (fun _ : ℕ => 𝕜) 1) Z)

/-- The closed subspace `{(u, v) : c v + J u = 0}`. -/
def graph (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) (c : ℝ) : Submodule 𝕜 (L1Prod 𝕜 Z) :=
  LinearMap.ker (graphMap J c : L1Prod 𝕜 Z →ₗ[𝕜] Z)

theorem mem_graph (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) (c : ℝ) (m : L1Prod 𝕜 Z) :
    m ∈ graph J c ↔ (c : 𝕜) • m.snd + J m.fst = 0 := by
  simp [graph, graphMap]

instance isClosed_graph (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) (c : ℝ) :
    IsClosed (graph J c : Set (L1Prod 𝕜 Z)) :=
  (graphMap J c).isClosed_ker

theorem mk_eq_mk (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) (c : ℝ) (m m' : L1Prod 𝕜 Z) :
    (Submodule.Quotient.mk m : L1Prod 𝕜 Z ⧸ graph J c) = Submodule.Quotient.mk m' ↔
      (c : 𝕜) • (m.snd - m'.snd) + J (m.fst - m'.fst) = 0 := by
  rw [Submodule.Quotient.eq, mem_graph, WithLp.sub_snd, WithLp.sub_fst]

theorem le_norm_quot {M : Type*} [SeminormedAddCommGroup M] [Module 𝕜 M] {S : Submodule 𝕜 M}
    {r : ℝ} {x : M ⧸ S} (h : ∀ m : M, Submodule.Quotient.mk m = x → r ≤ ‖m‖) : r ≤ ‖x‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt x hε
  exact (h m hm).trans_lt hlt

/-- `a ↦ (a, 0)`. -/
def inl : lp (fun _ : ℕ => 𝕜) 1 →ₗ[𝕜] L1Prod 𝕜 Z where
  toFun a := WithLp.toLp 1 (a, 0)
  map_add' a b := by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' t a := by rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero]; rfl

/-- `z ↦ (0, z)`. -/
def inr : Z →ₗ[𝕜] L1Prod 𝕜 Z where
  toFun z := WithLp.toLp 1 (0, z)
  map_add' a b := by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' t a := by rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero]; rfl

theorem norm_inl_mk (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ a, c * ‖a‖ ≤ ‖J a‖) (a : lp (fun _ : ℕ => 𝕜) 1) :
    ‖(Submodule.Quotient.mk (inl a : L1Prod 𝕜 Z) : L1Prod 𝕜 Z ⧸ graph J c)‖ = ‖a‖ := by
  refine le_antisymm ?_ (le_norm_quot fun m hm => ?_)
  · refine (Submodule.Quotient.norm_mk_le _ _).trans (le_of_eq ?_)
    exact WithLp.norm_toLp_fst 1 _ Z a
  · rw [mk_eq_mk] at hm
    have h1 : J (m.fst - a) = -((c : 𝕜) • m.snd) := by
      have : (c : 𝕜) • (m.snd - 0) + J (m.fst - a) = 0 := hm
      rw [sub_zero] at this
      exact eq_neg_of_add_eq_zero_right this
    have h2 : c * ‖m.fst - a‖ ≤ c * ‖m.snd‖ := by
      have := hJ (m.fst - a)
      rwa [h1, norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hc] at this
    have h3 : ‖m.fst - a‖ ≤ ‖m.snd‖ := le_of_mul_le_mul_left h2 hc
    rw [WithLp.prod_norm_eq_of_L1]
    have h4 : ‖a‖ ≤ ‖m.fst‖ + ‖m.fst - a‖ := by
      calc ‖a‖ = ‖m.fst - (m.fst - a)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖m.fst‖ + ‖m.fst - a‖ := norm_sub_le _ _
    linarith

theorem le_norm_inr_mk (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) {c : ℝ} (hc : 0 < c) (z : Z) :
    c / max c ‖J‖ * ‖z‖ ≤ ‖(Submodule.Quotient.mk (inr z : L1Prod 𝕜 Z) : L1Prod 𝕜 Z ⧸ graph J c)‖ := by
  have hM : 0 < max c ‖J‖ := lt_max_of_lt_left hc
  refine le_norm_quot fun m hm => ?_
  rw [mk_eq_mk] at hm
  have h1 : (c : 𝕜) • z = (c : 𝕜) • m.snd + J m.fst := by
    have : (c : 𝕜) • (m.snd - z) + J (m.fst - 0) = 0 := hm
    rw [sub_zero, smul_sub] at this
    linear_combination (norm := module) -this
  have h2 : c * ‖z‖ ≤ max c ‖J‖ * ‖m‖ := by
    have := congrArg norm h1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc] at this
    rw [this, WithLp.prod_norm_eq_of_L1]
    calc ‖(c : 𝕜) • m.snd + J m.fst‖ ≤ c * ‖m.snd‖ + ‖J‖ * ‖m.fst‖ := by
          refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (J.le_opNorm _))
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
      _ ≤ max c ‖J‖ * ‖m.snd‖ + max c ‖J‖ * ‖m.fst‖ := by gcongr <;> simp
      _ = max c ‖J‖ * (‖m.fst‖ + ‖m.snd‖) := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  linarith

end Renorm

open Renorm in
/-- **Renorming.** An isomorphic copy of `ℓ₁(𝕜)` becomes isometric in an isomorphic space of the
same universe. -/
theorem exists_renorm_l1 {𝕜 : Type u} [RCLike 𝕜] {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ a, c * ‖a‖ ≤ ‖J a‖) :
    ∃ (Z' : Type u) (_ : NormedAddCommGroup Z') (_ : NormedSpace 𝕜 Z'),
      Nonempty (Z ≃L[𝕜] Z') ∧ Nonempty (lp (fun _ : ℕ => 𝕜) 1 →ₗᵢ[𝕜] Z') := by
  set G := graph J c
  have hM : 0 < max c ‖J‖ := lt_max_of_lt_left hc
  -- the isomorphism `z ↦ [(0, z)]`
  let e₀ : Z →ₗ[𝕜] L1Prod 𝕜 Z ⧸ G := G.mkQ ∘ₗ inr
  have he₀ : ∀ z, e₀ z = Submodule.Quotient.mk (inr z) := fun z => rfl
  have hlow : ∀ z, ‖z‖ ≤ max c ‖J‖ / c * ‖e₀ z‖ := fun z => by
    have := le_norm_inr_mk J hc z
    rw [he₀]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM] at this
    linarith
  have hinj : Function.Injective e₀ := by
    refine (injective_iff_map_eq_zero e₀).2 fun z hz => ?_
    have := hlow z
    rw [hz, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hsurj : Function.Surjective e₀ := by
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective G x
    refine ⟨m.snd + ((c⁻¹ : ℝ) : 𝕜) • J m.fst, ?_⟩
    rw [he₀, mk_eq_mk]
    have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
    change (c : 𝕜) • ((m.snd + ((c⁻¹ : ℝ) : 𝕜) • J m.fst) - m.snd) + J (0 - m.fst) = 0
    rw [add_sub_cancel_left, smul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hc', one_smul,
      zero_sub, map_neg, add_neg_cancel]
  let e : Z ≃L[𝕜] L1Prod 𝕜 Z ⧸ G :=
    (LinearEquiv.ofBijective e₀ ⟨hinj, hsurj⟩).toContinuousLinearEquivOfBounds 1 (max c ‖J‖ / c)
      (fun z => by
        rw [one_mul]
        refine (Submodule.Quotient.norm_mk_le _ _).trans (le_of_eq ?_)
        exact WithLp.norm_toLp_snd 1 _ Z z)
      (fun x => by
        obtain ⟨z, rfl⟩ := hsurj x
        have h1 : (LinearEquiv.ofBijective e₀ ⟨hinj, hsurj⟩).symm (e₀ z) = z :=
          (LinearEquiv.ofBijective e₀ ⟨hinj, hsurj⟩).symm_apply_apply z
        rw [h1]
        exact hlow z)
  -- the isometry `a ↦ [(a, 0)]`
  let j : lp (fun _ : ℕ => 𝕜) 1 →ₗᵢ[𝕜] L1Prod 𝕜 Z ⧸ G :=
    { toLinearMap := G.mkQ ∘ₗ inl
      norm_map' := fun a => norm_inl_mk J hc hJ a }
  exact ⟨L1Prod 𝕜 Z ⧸ G, inferInstance, inferInstance, ⟨e⟩, ⟨j⟩⟩

/-- **Transfer along an isomorphism** (constants of `UniformSPN` and `HasBadProjections`
multiplied by `‖e‖ ‖e⁻¹‖`). -/
theorem IsGood.of_equiv {𝕜 : Type*} [RCLike 𝕜] {Z Z' : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z'] (h : IsGood 𝕜 Z)
    (e : Z ≃L[𝕜] Z') : IsGood 𝕜 Z' := by
  have := h.complete
  have := h.separable
  set E : Z →L[𝕜] Z' := e.toContinuousLinearMap with hE
  set E' : Z' →L[𝕜] Z := e.symm.toContinuousLinearMap with hE'
  set A := ‖E‖ * ‖E'‖ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 h.complete,
    e.surjective.denseRange.separableSpace e.continuous, fun hfin => ?_, ?_, ?_, ?_⟩
  · have := hfin
    exact h.infinite e.symm.toLinearEquiv.finiteDimensional
  · -- Schur
    intro u z hw
    have h1 : Tendsto (fun n => e.symm (u n)) atTop (𝓝 (e.symm z)) :=
      h.schur _ _ fun f => by simpa [E'] using hw (f.comp E')
    have h2 := (e.continuous.tendsto _).comp h1
    simpa [Function.comp_def] using h2
  · -- uniform scalar-plus-nuclear bound
    obtain ⟨C, hC⟩ := h.uniform
    refine ⟨max 1 A * (max C 0 * A), fun T' => ?_⟩
    obtain ⟨c, f, y, hs, hsum, hcost⟩ := hC (E'.comp (T'.comp E))
    have hT : ‖E'.comp (T'.comp E)‖ ≤ A * ‖T'‖ := by
      calc ‖E'.comp (T'.comp E)‖ ≤ ‖E'‖ * (‖T'‖ * ‖E‖) :=
            (E'.opNorm_comp_le _).trans (by gcongr; exact T'.opNorm_comp_le E)
        _ = A * ‖T'‖ := by rw [hA]; ring
    have hle : ∀ j, ‖(f j).comp E'‖ * ‖E (y j)‖ ≤ A * (‖f j‖ * ‖y j‖) := fun j => by
      calc ‖(f j).comp E'‖ * ‖E (y j)‖ ≤ (‖f j‖ * ‖E'‖) * (‖E‖ * ‖y j‖) := by
            gcongr
            exacts [(f j).opNorm_comp_le E', E.le_opNorm _]
        _ = A * (‖f j‖ * ‖y j‖) := by rw [hA]; ring
    have hs' : Summable fun j => ‖(f j).comp E'‖ * ‖E (y j)‖ :=
      (hs.mul_left A).of_nonneg_of_le (fun j => by positivity) hle
    refine ⟨c, fun j => (f j).comp E', fun j => E (y j), hs', fun z => ?_, ?_⟩
    · have := E.hasSum (hsum (e.symm z))
      convert this using 1
      · funext j
        simp [E, E']
      · simp [E, E']
    · have h1 : ∑' j, ‖(f j).comp E'‖ * ‖E (y j)‖ ≤ A * ∑' j, ‖f j‖ * ‖y j‖ := by
        rw [← tsum_mul_left]
        exact hs'.tsum_le_tsum hle (hs.mul_left A)
      have h2 : 0 ≤ ∑' j, ‖f j‖ * ‖y j‖ := tsum_nonneg fun j => by positivity
      have h3 : ‖c‖ + ∑' j, ‖f j‖ * ‖y j‖ ≤ max C 0 * (A * ‖T'‖) :=
        hcost.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hT (le_max_right C 0)))
      calc ‖c‖ + ∑' j, ‖(f j).comp E'‖ * ‖E (y j)‖ ≤ ‖c‖ + A * ∑' j, ‖f j‖ * ‖y j‖ := by
            linarith
        _ ≤ max 1 A * (‖c‖ + ∑' j, ‖f j‖ * ‖y j‖) := by
            have := le_max_left 1 A
            have := le_max_right 1 A
            nlinarith [norm_nonneg c]
        _ ≤ max 1 A * (max C 0 * (A * ‖T'‖)) := by gcongr
        _ = max 1 A * (max C 0 * A) * ‖T'‖ := by ring
  · -- bad projections
    obtain ⟨K, hK⟩ := h.bad
    refine ⟨max K 0 * A, fun m => ?_⟩
    obtain ⟨f, y, hbi, hP⟩ := hK m
    refine ⟨fun i => (f i).comp E', fun i => E (y i), fun i j => ?_, fun z => ?_⟩
    · simp [E, E', hbi]
    · have h1 : ∑ i, ((f i).comp E') z • E (y i) = E (∑ i, f i (e.symm z) • y i) := by
        simp [E, E', map_sum, map_smul]
      rw [h1]
      calc ‖E (∑ i, f i (e.symm z) • y i)‖ ≤ ‖E‖ * ‖∑ i, f i (e.symm z) • y i‖ := E.le_opNorm _
        _ ≤ ‖E‖ * (max K 0 * Real.sqrt m * ‖E' z‖) := by
            gcongr
            refine (hP _).trans ?_
            rw [show E' z = e.symm z from rfl]
            gcongr
            exact le_max_left K 0
        _ ≤ ‖E‖ * (max K 0 * Real.sqrt m * (‖E'‖ * ‖z‖)) := by
            gcongr
            exact E'.le_opNorm z
        _ = max K 0 * A * Real.sqrt m * ‖z‖ := by rw [hA]; ring

end NormAttainment.Nuclear
