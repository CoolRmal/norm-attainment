module

public import NormAttainment.Nuclear.Nuc.Euclid

/-!
# The Pietsch form of a 2-summing operator

Blueprint `blueprint/Nuclear.md`, §7.1 (draft, Section 7.1). Let `S : X → X` with `π₂(S) ≤ L`
(`HasPi2Bound S L`) and `L > 0`. We find a positive semidefinite symmetric bilinear form `a` with
`a(x, x) ≤ ‖x‖²` and `‖S x‖² ≤ L² a(x, x)` for all `x` (`exists_form_of_pi2`).

* Admissible forms (`AdmForm X`): symmetric, bilinear, `0 ≤ a(x, x) ≤ ‖x‖²`. They form a convex,
  closed subset of the product space `X → X → ℝ`, contained in the compact box
  `|a(x, y)| ≤ ‖x‖ ‖y‖` (Cauchy–Schwarz). The forms `f ⊗ f` with `‖f‖ ≤ 1` are admissible.
* Finite lists (`exists_adm_finite`): for `x₁, …, xₘ` and `ε > 0` there is an admissible `a` with
  `‖S xᵢ‖² ≤ L² a(xᵢ, xᵢ) + ε`. Otherwise `τ = (‖S xᵢ‖²)ᵢ` lies outside the open convex set
  `O = {v | ∃ a, vᵢ < L² a(xᵢ, xᵢ) + ε}` of `ℝᵐ`, and Hahn–Banach separation gives weights `wᵢ`,
  nonnegative because `O` is unbounded below in each coordinate, with
  `L² ∑ wᵢ f(xᵢ)² + (ε/2) ∑ wᵢ < ∑ wᵢ ‖S xᵢ‖²` for `‖f‖ ≤ 1` (test `a = f ⊗ f`). The weights
  are absorbed into the list: for `W eᵢ = √wᵢ xᵢ` this says `L² ‖W‖² ≤ ∑ wᵢ ‖S xᵢ‖² - (ε/2) ∑ wᵢ`,
  and `π₂(S) ≤ L` then forces `∑ wᵢ = 0`, contradicting the separation at `v = 0`.
* Limit: choose such forms `a_{F,k}` for every finite set `F` and `ε = 1/(k+1)`, and take a
  cluster point of the net `(a_{F,k})` in the compact box (`IsCompact.exists_clusterPt`). The
  admissible forms are closed, and so is each condition `‖S x‖² ≤ L² b(x, x) + 1/(k+1)`, which
  holds eventually; hence the cluster point works. No separability is needed here.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Admissible forms: symmetric bilinear forms with `0 ≤ a(x, x) ≤ ‖x‖²`. -/
structure IsAdmForm (a : X → X → ℝ) : Prop where
  add_left : ∀ x x' y, a (x + x') y = a x y + a x' y
  smul_left : ∀ (c : ℝ) x y, a (c • x) y = c * a x y
  symm : ∀ x y, a x y = a y x
  nonneg : ∀ x, 0 ≤ a x x
  le_norm : ∀ x, a x x ≤ ‖x‖ ^ 2

variable (X) in
/-- The set of admissible forms. -/
def AdmForm : Set (X → X → ℝ) := {a | IsAdmForm a}

section AdmForm

variable {a : X → X → ℝ}

lemma IsAdmForm.add_right (ha : IsAdmForm a) (x y y' : X) : a x (y + y') = a x y + a x y' := by
  rw [ha.symm, ha.add_left, ha.symm y, ha.symm y']

lemma IsAdmForm.smul_right (ha : IsAdmForm a) (c : ℝ) (x y : X) : a x (c • y) = c * a x y := by
  rw [ha.symm, ha.smul_left, ha.symm y]

lemma IsAdmForm.sub_left (ha : IsAdmForm a) (x x' y : X) : a (x - x') y = a x y - a x' y := by
  have h := ha.add_left (x - x') x' y
  rw [sub_add_cancel] at h
  linarith

lemma IsAdmForm.sub_right (ha : IsAdmForm a) (x y y' : X) : a x (y - y') = a x y - a x y' := by
  rw [ha.symm, ha.sub_left, ha.symm y, ha.symm y']

/-- Cauchy–Schwarz for an admissible form. -/
lemma IsAdmForm.sq_le (ha : IsAdmForm a) (x y : X) : a x y ^ 2 ≤ a x x * a y y := by
  have h : ∀ s : ℝ, 0 ≤ a y y * (s * s) + (-2 * a x y) * s + a x x := by
    intro s
    have h0 := ha.nonneg (x - s • y)
    rw [ha.sub_left, ha.sub_right, ha.sub_right, ha.smul_left, ha.smul_left, ha.smul_right,
      ha.smul_right, ha.symm y x] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

lemma IsAdmForm.abs_le (ha : IsAdmForm a) (x y : X) : |a x y| ≤ ‖x‖ * ‖y‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc a x y ^ 2 ≤ a x x * a y y := ha.sq_le x y
    _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul (ha.le_norm x) (ha.le_norm y) (ha.nonneg y) (sq_nonneg _)
    _ = (‖x‖ * ‖y‖) ^ 2 := by ring

end AdmForm

lemma zero_mem_admForm : (0 : X → X → ℝ) ∈ AdmForm X :=
  ⟨fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => rfl, fun _ => le_rfl,
    fun _ => by simp only [Pi.zero_apply]; positivity⟩

lemma rankOne_mem_admForm {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) :
    (fun x y => f x * f y) ∈ AdmForm X := by
  refine ⟨fun x x' y => ?_, fun c x y => ?_, fun x y => mul_comm _ _, fun x => mul_self_nonneg _,
    fun x => ?_⟩
  · simp [add_mul]
  · simp [mul_assoc]
  · have h1 : |f x| ≤ ‖x‖ := by
      have := f.le_opNorm x
      rw [Real.norm_eq_abs] at this
      exact this.trans (by nlinarith [norm_nonneg x])
    show f x * f x ≤ ‖x‖ ^ 2
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma convex_admForm : Convex ℝ (AdmForm X) := by
  intro a ha b hb s t hs ht hst
  refine ⟨fun x x' y => ?_, fun c x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha.add_left, hb.add_left]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha.smul_left, hb.smul_left]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha.symm x y, hb.symm x y]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := ha.nonneg x
    have := hb.nonneg x
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (ha.le_norm x) hs
    have h2 := mul_le_mul_of_nonneg_left (hb.le_norm x) ht
    nlinarith

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma continuous_eval₂ [TopologicalSpace X] (x y : X) : Continuous fun b : X → X → ℝ => b x y :=
  (continuous_apply y).comp (continuous_apply x)

lemma isClosed_admForm : IsClosed (AdmForm X) := by
  have e : AdmForm X =
      (⋂ x, ⋂ x', ⋂ y, {a : X → X → ℝ | a (x + x') y = a x y + a x' y}) ∩
      (⋂ (c : ℝ), ⋂ x, ⋂ y, {a : X → X → ℝ | a (c • x) y = c * a x y}) ∩
      (⋂ x, ⋂ y, {a : X → X → ℝ | a x y = a y x}) ∩
      (⋂ x, {a : X → X → ℝ | 0 ≤ a x x}) ∩ (⋂ x, {a : X → X → ℝ | a x x ≤ ‖x‖ ^ 2}) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro ha
      exact ⟨⟨⟨⟨ha.add_left, ha.smul_left⟩, ha.symm⟩, ha.nonneg⟩, ha.le_norm⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
  rw [e]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_iInter fun y =>
      isClosed_eq (continuous_eval₂ _ _) ((continuous_eval₂ _ _).add (continuous_eval₂ _ _))
  · exact isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_eval₂ _ _) (continuous_const.mul (continuous_eval₂ _ _))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_eval₂ _ _) (continuous_eval₂ _ _)
  · exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_eval₂ _ _)
  · exact isClosed_iInter fun x => isClosed_le (continuous_eval₂ _ _) continuous_const

lemma functional_fin_apply {m : ℕ} (f : StrongDual ℝ (Fin m → ℝ)) (v : Fin m → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (v i) : Fin m → ℝ) = v i • Pi.single i 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- **Pietsch's form on a finite list.** -/
theorem exists_adm_finite (S : X →L[ℝ] X) {L : ℝ} (hL : 0 < L) (h : HasPi2Bound S L)
    {m : ℕ} (x : Fin m → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ AdmForm X, ∀ i, ‖S (x i)‖ ^ 2 ≤ L ^ 2 * a (x i) (x i) + ε := by
  classical
  set τ : Fin m → ℝ := fun i => ‖S (x i)‖ ^ 2 with hτdef
  set O : Set (Fin m → ℝ) := {v | ∃ a ∈ AdmForm X, ∀ i, v i < L ^ 2 * a (x i) (x i) + ε}
    with hOdef
  by_cases hτ : τ ∈ O
  · obtain ⟨a, ha, hv⟩ := hτ
    exact ⟨a, ha, fun i => (hv i).le⟩
  exfalso
  have hOopen : IsOpen O := by
    have e : O = ⋃ a ∈ AdmForm X, ⋂ i, {v : Fin m → ℝ | v i < L ^ 2 * a (x i) (x i) + ε} := by
      ext v
      simp [hOdef]
    rw [e]
    exact isOpen_biUnion fun a _ => isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_apply i) continuous_const
  have hOconv : Convex ℝ O := by
    refine convex_iff_forall_pos.2 fun v₁ hv₁ v₂ hv₂ s t hs ht hst => ?_
    obtain ⟨a₁, ha₁, h₁⟩ := hv₁
    obtain ⟨a₂, ha₂, h₂⟩ := hv₂
    refine ⟨s • a₁ + t • a₂, convex_admForm ha₁ ha₂ hs.le ht.le hst, fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 := mul_lt_mul_of_pos_left (h₁ i) hs
    have e2 := mul_lt_mul_of_pos_left (h₂ i) ht
    have e3 : ε = s * ε + t * ε := by rw [← add_mul, hst, one_mul]
    nlinarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hOconv hOopen hτ
  set w : Fin m → ℝ := fun i => f (Pi.single i 1) with hwdef
  have hfw : ∀ v, f v = ∑ i, w i * v i := functional_fin_apply f
  -- the weights are nonnegative
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    by_contra hwi
    push Not at hwi
    set s : ℝ := (|f τ| + 1) / (-w i) with hs
    have hs0 : 0 < s := div_pos (by positivity) (by linarith)
    have hmem : (-s) • (Pi.single i 1 : Fin m → ℝ) ∈ O := by
      refine ⟨0, zero_mem_admForm, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp
        linarith
      · simp [hj, hε]
    have h1 := hf _ hmem
    rw [map_smul, smul_eq_mul] at h1
    have h2 : -s * w i = |f τ| + 1 := by
      have hwne : w i ≠ 0 := hwi.ne
      rw [hs]
      field_simp
    have h3 : f (Pi.single i 1) = w i := rfl
    rw [h3, h2] at h1
    linarith [le_abs_self (f τ)]
  -- the separation tested on the forms `g ⊗ g`
  have hmain : ∀ g : StrongDual ℝ X, ‖g‖ ≤ 1 →
      L ^ 2 * ∑ i, w i * g (x i) ^ 2 + ε / 2 * ∑ i, w i < ∑ i, w i * τ i := by
    intro g hg
    have hmem : (fun i => L ^ 2 * g (x i) ^ 2 + ε / 2) ∈ O :=
      ⟨_, rankOne_mem_admForm hg, fun i => by simp only [sq]; linarith⟩
    have h1 := hf _ hmem
    rw [hfw, hfw] at h1
    calc L ^ 2 * ∑ i, w i * g (x i) ^ 2 + ε / 2 * ∑ i, w i
        = ∑ i, w i * (L ^ 2 * g (x i) ^ 2 + ε / 2) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => by ring
      _ < ∑ i, w i * τ i := h1
  -- the list `√wᵢ xᵢ`
  set s' : ℝ := (∑ i, w i * τ i - ε / 2 * ∑ i, w i) / L ^ 2 with hs'
  have hL2 : 0 < L ^ 2 := by positivity
  have hgs : ∀ g : StrongDual ℝ X, ∑ i, w i * g (x i) ^ 2 ≤ s' * ‖g‖ ^ 2 := by
    intro g
    rcases eq_or_ne ‖g‖ 0 with hg0 | hg0
    · have : g = 0 := norm_eq_zero.1 hg0
      subst this
      simp
    · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      set g' : StrongDual ℝ X := ‖g‖⁻¹ • g
      have hg' : ‖g'‖ ≤ 1 := by
        simp only [g', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg0, le_refl]
      have h1 := hmain g' hg'
      have h2 : ∑ i, w i * g' (x i) ^ 2 = ‖g‖⁻¹ ^ 2 * ∑ i, w i * g (x i) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [g', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h2] at h1
      have h3 : ∑ i, w i * g (x i) ^ 2 ≤ s' * ‖g‖ ^ 2 := by
        rw [hs', div_mul_eq_mul_div, le_div_iff₀ hL2]
        have h4 : L ^ 2 * (‖g‖⁻¹ ^ 2 * ∑ i, w i * g (x i) ^ 2) ≤ ∑ i, w i * τ i - ε / 2 * ∑ i, w i := by
          linarith
        have h5 : ‖g‖ ^ 2 * (L ^ 2 * (‖g‖⁻¹ ^ 2 * ∑ i, w i * g (x i) ^ 2)) =
            (∑ i, w i * g (x i) ^ 2) * L ^ 2 := by
          field_simp
        nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖g‖)]
      exact h3
  have hs'0 : 0 ≤ s' := by
    have h0 := hmain 0 (by simp)
    have hz : ∑ i, w i * (0 : StrongDual ℝ X) (x i) ^ 2 = 0 := by simp
    rw [hz, mul_zero, zero_add] at h0
    rw [hs']
    apply div_nonneg _ hL2.le
    have : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
    nlinarith
  let Wop : EuclideanSpace ℝ (Fin m) →L[ℝ] X := ofCols fun i => Real.sqrt (w i) • x i
  have hW : ‖Wop‖ ≤ Real.sqrt s' := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun c => ?_
    refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun g => ?_
    rw [ofCols_apply, map_sum, Real.norm_eq_abs]
    simp only [map_smul, smul_eq_mul]
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc (∑ i, c i * (Real.sqrt (w i) * g (x i))) ^ 2
        ≤ (∑ i, c i ^ 2) * ∑ i, (Real.sqrt (w i) * g (x i)) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ‖c‖ ^ 2 * ∑ i, w i * g (x i) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (hw i)]
      _ ≤ ‖c‖ ^ 2 * (s' * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left (hgs g) (sq_nonneg _)
      _ = (Real.sqrt s' * ‖c‖ * ‖g‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hs'0]
          ring
  have hpi := h m Wop
  have hlhs : ∑ i, ‖S (Wop (uvec i))‖ ^ 2 = ∑ i, w i * τ i := by
    refine sum_congr rfl fun i _ => ?_
    simp only [Wop, ofCols_uvec, map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hw i), hτdef]
  have hWs : ‖Wop‖ ^ 2 ≤ s' := by
    calc ‖Wop‖ ^ 2 ≤ Real.sqrt s' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
      _ = s' := Real.sq_sqrt hs'0
  have hsum : ∑ i, w i * τ i ≤ L ^ 2 * s' := by
    rw [← hlhs]
    exact hpi.trans (mul_le_mul_of_nonneg_left hWs hL2.le)
  have hLs : L ^ 2 * s' = ∑ i, w i * τ i - ε / 2 * ∑ i, w i := by
    rw [hs']
    field_simp
  have hw0 : ∑ i, w i = 0 := by
    have : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
    nlinarith
  have hwz : ∀ i, w i = 0 := fun i =>
    (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 hw0 i (mem_univ i)
  have h0 := hmain 0 (by simp)
  simp [hwz] at h0

/-- **Pietsch's form**: a positive semidefinite symmetric bilinear form `a` with
`a(x, x) ≤ ‖x‖²` and `‖S x‖² ≤ L² a(x, x)`. -/
theorem exists_form_of_pi2 (S : X →L[ℝ] X) {L : ℝ} (hL : 0 < L) (h : HasPi2Bound S L) :
    ∃ a ∈ AdmForm X, ∀ x, ‖S x‖ ^ 2 ≤ L ^ 2 * a x x := by
  classical
  have hfin : ∀ (F : Finset X) (k : ℕ), ∃ a ∈ AdmForm X,
      ∀ x ∈ F, ‖S x‖ ^ 2 ≤ L ^ 2 * a x x + 1 / ((k : ℝ) + 1) := by
    intro F k
    obtain ⟨a, ha, hx⟩ := exists_adm_finite S hL h (fun i : Fin F.card => (F.equivFin.symm i : X))
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    refine ⟨a, ha, fun x hx' => ?_⟩
    simpa using hx (F.equivFin ⟨x, hx'⟩)
  choose φ hφA hφ using hfin
  let Φ : Finset X × ℕ → (X → X → ℝ) := fun p => φ p.1 p.2
  let K : Set (X → X → ℝ) :=
    Set.univ.pi fun x => Set.univ.pi fun y => Set.Icc (-(‖x‖ * ‖y‖)) (‖x‖ * ‖y‖)
  have hK : IsCompact K := isCompact_univ_pi fun x => isCompact_univ_pi fun y => isCompact_Icc
  have hAK : AdmForm X ⊆ K := by
    intro a ha
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact fun x y => abs_le.1 (ha.abs_le x y)
  have hAm : AdmForm X ∈ map Φ atTop :=
    Filter.mem_map.2 (Eventually.of_forall fun p => hφA p.1 p.2)
  obtain ⟨a, -, hcl⟩ := hK.exists_clusterPt (le_principal_iff.2 (mem_of_superset hAm hAK))
  have haA : a ∈ AdmForm X := isClosed_admForm.closure_subset (hcl.mem_closure_of_mem _ hAm)
  refine ⟨a, haA, fun x => ?_⟩
  have hk : ∀ k : ℕ, ‖S x‖ ^ 2 ≤ L ^ 2 * a x x + 1 / ((k : ℝ) + 1) := by
    intro k
    let T : Set (X → X → ℝ) := {b | ‖S x‖ ^ 2 ≤ L ^ 2 * b x x + 1 / ((k : ℝ) + 1)}
    have hT : IsClosed T :=
      isClosed_le continuous_const ((continuous_const.mul (continuous_eval₂ x x)).add
        continuous_const)
    have hTm : T ∈ map Φ atTop := by
      rw [Filter.mem_map]
      filter_upwards [Ici_mem_atTop (({x} : Finset X), k)] with p hp
      have h1 : x ∈ p.1 := hp.1 (Finset.mem_singleton_self x)
      have h2 : k ≤ p.2 := hp.2
      have h3 := hφ p.1 p.2 x h1
      have h4 : 1 / ((p.2 : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.succ_le_succ h2
      show ‖S x‖ ^ 2 ≤ L ^ 2 * Φ p x x + 1 / ((k : ℝ) + 1)
      linarith
    exact hT.closure_subset (hcl.mem_closure_of_mem _ hTm)
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (sub_pos.2 hcon)
  linarith [hk k]

end NormAttainment.Nuclear
