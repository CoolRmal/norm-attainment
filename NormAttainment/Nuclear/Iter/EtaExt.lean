module

public import NormAttainment.Nuclear.Iter.DirectLimit

/-!
# Composing `η`-extensions; slack; transfer lemmas for the stages

Blueprint `blueprint/Nuclear.md`, §3.4 and §5.3.

* `IsEtaExt.id`, `IsEtaExt.comp`: the identity is an `η`-extension, and for `η ≤ 1` the class
  is closed under composition. If `ι₁ : E → E'` and `ι₂ : E' → E''` are `η`-extensions and
  `‖f‖ ≤ 1`, let `f₁` extend `f` along `ι₁`. Splitting `z = ι₁ x + ∑ wᵢ` gives
  `|f₁ z| ≤ ‖x‖ + η ∑ cᵢ ≤ ‖z‖ + δ`, so `‖f₁‖ ≤ 1` and `f₁` extends along `ι₂` to `f₂`. To split
  `z ∈ E''`, split `z = ι₂ x' + ∑ w''ⱼ` up to `δ/2`, then `x' = ι₁ x + ∑ w'ᵢ` up to `δ/2`, and
  concatenate the pieces `ι₂ w'ᵢ` (weights `c'ᵢ`, and `f₂ (ι₂ w'ᵢ) = f₁ w'ᵢ`) and `w''ⱼ`.
* `DirectLimit.isEtaExt_trans`: the composite maps of a chain of `η`-extensions are
  `η`-extensions (induction with `IsEtaExt.comp`).
* `slack_of_isEtaExt` (the consequence *slack* of §3.4): let `e : E → X`, `e' : E' → X` be
  isometric with `e' ∘ t = e` and `t` an `η`-extension, `η ≤ 1`. Given `f` of norm `≤ 1` on
  `e E`, extend `f ∘ e` along `t` to `f''`, transport `f''` to the subspace `e' E'` and extend it to
  `X` by Hahn–Banach. For `h` of norm `≤ 1` on `e' E'` vanishing on `e E`, and `z = t x + ∑ wᵢ`
  split up to `δ`, `(f' ± (1 - η) h)(e' z) = f (e x) + ∑ (f'' wᵢ ± (1 - η) h (e' wᵢ))`, whose modulus
  is at most `‖x‖ + ∑ (η cᵢ + (1 - η) cᵢ) ≤ ‖z‖ + δ`.
* `HasG.of_linearIsometryEquiv`: `g` is invariant under linear isometric equivalence.
* `exists_comp_eq_of_mem_range`: an operator `ℓ₂ⁿ → X` whose columns lie in the range of an
  isometric embedding `e` factors through `e` (define it on the basis).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

section EtaExt

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {η : ℝ}

/-- The identity is an `η`-extension. -/
theorem IsEtaExt.id : IsEtaExt (LinearIsometry.id : E →ₗᵢ[ℝ] E) η := by
  intro f _
  refine ⟨f, fun x => rfl, fun z δ hδ => ⟨z, 0, Fin.elim0, Fin.elim0, by simp,
    fun i => i.elim0, by simpa using hδ.le⟩⟩

/-- The functional produced by an `η`-extension (`η ≤ 1`) has norm at most one. -/
theorem IsEtaExt.norm_le_one {ι : E →ₗᵢ[ℝ] E'} (hη1 : η ≤ 1) {f : StrongDual ℝ E}
    (hf : ‖f‖ ≤ 1) {f' : StrongDual ℝ E'} (hff' : ∀ x, f' (ι x) = f x)
    (hs : ∀ (z : E') (δ : ℝ), 0 < δ → ∃ (x : E) (k : ℕ) (w : Fin k → E') (c : Fin k → ℝ),
      z = ι x + ∑ i, w i ∧ (∀ i, ‖w i‖ ≤ c i ∧ |f' (w i)| ≤ η * c i) ∧
      ‖x‖ + ∑ i, c i ≤ ‖z‖ + δ) : ‖f'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨x, k, w, c, hz, hwc, hsum⟩ := hs z δ hδ
  have hfx : ‖f x‖ ≤ ‖x‖ := (f.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  have hw : ∀ i, ‖f' (w i)‖ ≤ c i := fun i => by
    rw [Real.norm_eq_abs]
    have h1 := (hwc i).1
    have h2 := (hwc i).2
    nlinarith [norm_nonneg (w i)]
  calc ‖f' z‖ = ‖f x + ∑ i, f' (w i)‖ := by rw [hz, map_add, map_sum, hff']
    _ ≤ ‖f x‖ + ∑ i, ‖f' (w i)‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖x‖ + ∑ i, c i := by gcongr with i; exact hw i
    _ ≤ ‖z‖ + δ := hsum

/-- For `η ≤ 1`, `η`-extensions compose. -/
theorem IsEtaExt.comp {ι₁ : E →ₗᵢ[ℝ] E'} {ι₂ : E' →ₗᵢ[ℝ] E''} (hη1 : η ≤ 1)
    (h₁ : IsEtaExt ι₁ η) (h₂ : IsEtaExt ι₂ η) : IsEtaExt (ι₂.comp ι₁) η := by
  intro f hf
  obtain ⟨f₁, hf₁, hs₁⟩ := h₁ f hf
  obtain ⟨f₂, hf₂, hs₂⟩ := h₂ f₁ (IsEtaExt.norm_le_one hη1 hf hf₁ hs₁)
  refine ⟨f₂, fun x => by simp [hf₂, hf₁], fun z δ hδ => ?_⟩
  obtain ⟨x', k₂, w₂, c₂, hz, hwc₂, hsum₂⟩ := hs₂ z (δ / 2) (half_pos hδ)
  obtain ⟨x, k₁, w₁, c₁, hx', hwc₁, hsum₁⟩ := hs₁ x' (δ / 2) (half_pos hδ)
  refine ⟨x, k₁ + k₂, Fin.append (fun i => ι₂ (w₁ i)) w₂, Fin.append c₁ c₂, ?_, ?_, ?_⟩
  · rw [hz, hx', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_add, map_sum, LinearIsometry.coe_comp,
      Function.comp_apply]
    abel
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, LinearIsometry.norm_map, hf₂]
      exact hwc₁ i
    · simp only [Fin.append_right]
      exact hwc₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith

/-- The composite maps of a chain of `η`-extensions are `η`-extensions. -/
theorem DirectLimit.isEtaExt_trans {F : ℕ → Type*} [∀ k, NormedAddCommGroup (F k)]
    [∀ k, NormedSpace ℝ (F k)] (ι : ∀ k, F k →ₗᵢ[ℝ] F (k + 1)) (hη1 : η ≤ 1)
    (h : ∀ k, IsEtaExt (ι k) η) {k j : ℕ} (hkj : k ≤ j) :
    IsEtaExt (DirectLimit.trans ι hkj) η := by
  induction j, hkj using Nat.le_induction with
  | base => rw [DirectLimit.trans_self]; exact IsEtaExt.id
  | succ j hkj ih => rw [DirectLimit.trans_succ ι hkj]; exact ih.comp hη1 (h j)

end EtaExt

section Slack

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- A functional on `E'` extends along an isometric embedding `e' : E' → X`. -/
theorem exists_extension_along (e' : E' →ₗᵢ[ℝ] X) (g : StrongDual ℝ E') :
    ∃ g' : StrongDual ℝ X, ∀ z, g' (e' z) = g z := by
  obtain ⟨g', hg', -⟩ := exists_extension_norm_eq (LinearMap.range e'.toLinearMap)
    (g.comp (e'.equivRange.symm : LinearMap.range e'.toLinearMap →L[ℝ] E'))
  refine ⟨g', fun z => ?_⟩
  have h1 : (e'.equivRange z : X) = e' z := e'.equivRange_apply_coe z
  have h2 := hg' (e'.equivRange z)
  rw [h1] at h2
  rw [h2]
  simp

private theorem abs_add_smul_le {a b c s η : ℝ} (hη1 : η ≤ 1) (hs : |s| ≤ 1) (ha : |a| ≤ η * c)
    (hb : |b| ≤ c) : |a + s * ((1 - η) * b)| ≤ c := by
  have h1 : |s * ((1 - η) * b)| ≤ (1 - η) * c := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hη1)]
    have : (1 - η) * |b| ≤ (1 - η) * c := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hη1)
    nlinarith [abs_nonneg s, abs_nonneg b, mul_nonneg (sub_nonneg.2 hη1) (abs_nonneg b)]
  calc |a + s * ((1 - η) * b)| ≤ |a| + |s * ((1 - η) * b)| := abs_add_le _ _
    _ ≤ η * c + (1 - η) * c := add_le_add ha h1
    _ = c := by ring

/-- **Slack** between two stages from an `η`-extension between them (blueprint §3.4). -/
theorem slack_of_isEtaExt (e : E →ₗᵢ[ℝ] X) (e' : E' →ₗᵢ[ℝ] X) (t : E →ₗᵢ[ℝ] E')
    (he : ∀ x, e' (t x) = e x) {η : ℝ} (hη1 : η ≤ 1) (ht : IsEtaExt t η) :
    Slack (LinearMap.range e.toLinearMap) (LinearMap.range e'.toLinearMap) η := by
  intro f hf
  set f₀ : StrongDual ℝ E := f.comp e.toContinuousLinearMap with hf₀_def
  have hf₀ : ‖f₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, Real.norm_eq_abs, ← e.norm_map x]
    exact hf (e x) ⟨x, rfl⟩
  obtain ⟨f'', hf'', hsplit⟩ := ht f₀ hf₀
  obtain ⟨f', hf'⟩ := exists_extension_along e' f''
  refine ⟨f', ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change f' (e x) = f (e x)
    rw [← he, hf', hf'', he]
    rfl
  · intro h hh0 hh1 x hx
    obtain ⟨z, rfl⟩ := hx
    change |f' (e' z) + (1 - η) * h (e' z)| ≤ ‖e' z‖ ∧ |f' (e' z) - (1 - η) * h (e' z)| ≤ ‖e' z‖
    have key : ∀ s : ℝ, |s| ≤ 1 → |f' (e' z) + s * ((1 - η) * h (e' z))| ≤ ‖e' z‖ := by
      intro s hs
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨x, k, w, c, hz, hwc, hsum⟩ := hsplit z δ hδ
      have hfx : |f (e x)| ≤ ‖x‖ := by rw [← e.norm_map x]; exact hf (e x) ⟨x, rfl⟩
      have hhx : h (e x) = 0 := hh0 (e x) ⟨x, rfl⟩
      have hhw : ∀ i, |h (e' (w i))| ≤ c i := fun i =>
        (hh1 (e' (w i)) ⟨w i, rfl⟩).trans (by rw [e'.norm_map]; exact (hwc i).1)
      have e1 : f' (e' z) = f (e x) + ∑ i, f'' (w i) := by
        rw [hf', hz, map_add, map_sum, hf'']
        rfl
      have e2 : h (e' z) = ∑ i, h (e' (w i)) := by
        simp only [hz, map_add, map_sum, he, hhx, zero_add]
      have hexp : f' (e' z) + s * ((1 - η) * h (e' z)) =
          f (e x) + ∑ i, (f'' (w i) + s * ((1 - η) * h (e' (w i)))) := by
        rw [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [hexp, e'.norm_map]
      calc |f (e x) + ∑ i, (f'' (w i) + s * ((1 - η) * h (e' (w i))))|
          ≤ |f (e x)| + ∑ i, |f'' (w i) + s * ((1 - η) * h (e' (w i)))| :=
            (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ‖x‖ + ∑ i, c i := by
            gcongr with i
            exact abs_add_smul_le hη1 hs (hwc i).2 (hhw i)
        _ ≤ ‖z‖ + δ := hsum
    refine ⟨by simpa using key 1 (by simp), ?_⟩
    have := key (-1) (by simp)
    rwa [neg_one_mul, ← sub_eq_add_neg] at this

end Slack

section Transfer

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- `g ≤ G` is invariant under linear isometric equivalence. -/
theorem HasG.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') {G : ℝ} (h : HasG E G) : HasG E' G := by
  intro n A x
  have h1 := h n (A.comp (e : E →L[ℝ] E')) (fun i => e.symm (x i))
  have h2 : radNorm (fun i => e.symm (x i)) = radNorm x := by
    unfold radNorm
    congr 1
    funext ε
    rw [← LinearIsometryEquiv.norm_map e]
    congr 1
    simp [map_sum, map_smul]
  rw [h2, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] at h1
  simpa using h1

/-- `g ≤ G` holds on a space with one point. -/
theorem hasG_of_subsingleton [Subsingleton E] (G : ℝ) : HasG E G := by
  intro n A x
  have hA : ‖A‖ = 0 := le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun y => by
    rw [Subsingleton.elim y 0, map_zero, norm_zero, norm_zero, mul_zero]) (norm_nonneg _)
  have hx : ∀ i, A (x i) = 0 := fun i => by rw [Subsingleton.elim (x i) 0, map_zero]
  simp [hx, hA]

/-- An operator on `ℓ₂ⁿ` whose columns lie in the range of an isometric embedding factors through
it. -/
theorem exists_comp_eq_of_mem_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E →ₗᵢ[ℝ] X) {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X)
    (hU : ∀ i, U (uvec i) ∈ LinearMap.range e.toLinearMap) :
    ∃ U' : EuclideanSpace ℝ (Fin n) →L[ℝ] E, e.toContinuousLinearMap.comp U' = U := by
  choose u hu using hU
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ⟨LinearMap.toContinuousLinearMap (b.constr ℝ u), ?_⟩
  apply ContinuousLinearMap.coe_injective
  refine b.ext fun i => ?_
  have hb : b i = uvec i := by simp [b]
  change e (b.constr ℝ u (b i)) = U (b i)
  rw [Module.Basis.constr_basis, hb]
  exact hu i

end Transfer

end NormAttainment.Nuclear
