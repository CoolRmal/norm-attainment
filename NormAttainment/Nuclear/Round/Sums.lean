module

public import NormAttainment.Nuclear.Round.Khintchine

/-!
# `ℓ₁` sums: Pisier's quantity `g` and `η`-extensions

Blueprint `blueprint/Nuclear.md`, 2.2, 2.3 and 3.4.

* `hasG_piLp_one`: `g(ℓ₁(T)) ≤ √3` for finite `T` (the draft's `g(L₁) ≤ √3`). Expand
  `xᵢ = ∑_t xᵢ(t) δ_t`; then `∑ᵢ ⟨A xᵢ, eᵢ⟩ = ∑_t ⟨(xᵢ(t))ᵢ, A δ_t⟩`, and by Cauchy–Schwarz,
  `‖A δ_t‖ ≤ ‖A‖` and Khintchine's inequality its modulus is at most
  `√3 ‖A‖ ∑_t 𝔼 |∑ᵢ εᵢ xᵢ(t)| = √3 ‖A‖ 𝔼 ‖∑ᵢ εᵢ xᵢ‖₁`.
* `hasG_withLp_prod`: on an `ℓ₁` sum `X ⊕₁ Y`, `g ≤ G` if it holds on both summands. Split
  `xᵢ = (x'ᵢ, x''ᵢ)` and restrict `A` to both summands (norms `≤ ‖A‖`); the Rademacher average of an
  `ℓ₁` sum is the sum of the averages.
* `η`-extensions (`IsEtaExt`): the extended functional has norm `≤ 1` when `η ≤ 1`
  (`|f'(z)| ≤ ‖x‖ + η ∑ cₖ ≤ ‖z‖ + δ` for every splitting); the identity and the inclusion of the
  first summand of an `ℓ₁` sum (extend by `0` on the second summand, one piece `(0, y)` of weight
  `‖y‖`) are `η`-extensions; and `η`-extensions compose: extend in two steps and concatenate the
  splittings, splitting the error `δ` in halves.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Round

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-! ### The two summands of an `ℓ₁` sum -/

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem withLp_prod_ext [AddCommGroup X] [AddCommGroup Y] {z w : WithLp 1 (X × Y)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.ext_iff 1).2 (Prod.ext h1 h2)

variable (X Y) in
/-- The isometric inclusion of the first summand of an `ℓ₁` sum. -/
def inlL1 : X →ₗᵢ[ℝ] WithLp 1 (X × Y) where
  toFun x := WithLp.toLp 1 (x, 0)
  map_add' x y := withLp_prod_ext (by simp) (by simp)
  map_smul' c x := withLp_prod_ext (by simp) (by simp)
  norm_map' x := WithLp.norm_toLp_fst 1 X Y x

variable (X Y) in
/-- The isometric inclusion of the second summand of an `ℓ₁` sum. -/
def inrL1 : Y →ₗᵢ[ℝ] WithLp 1 (X × Y) where
  toFun y := WithLp.toLp 1 (0, y)
  map_add' x y := withLp_prod_ext (by simp) (by simp)
  map_smul' c x := withLp_prod_ext (by simp) (by simp)
  norm_map' y := WithLp.norm_toLp_snd 1 X Y y

@[simp] theorem inlL1_apply (x : X) : inlL1 X Y x = WithLp.toLp 1 (x, 0) := rfl

@[simp] theorem inrL1_apply (y : Y) : inrL1 X Y y = WithLp.toLp 1 (0, y) := rfl

theorem inlL1_add_inrL1 (z : WithLp 1 (X × Y)) : inlL1 X Y z.fst + inrL1 X Y z.snd = z :=
  withLp_prod_ext (by simp) (by simp)

theorem withLp_fst_sum {ι : Type*} (s : Finset ι) (f : ι → WithLp 1 (X × Y)) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (WithLp.fstₗ 1 ℝ X Y) f s

theorem withLp_snd_sum {ι : Type*} (s : Finset ι) (f : ι → WithLp 1 (X × Y)) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (WithLp.sndₗ 1 ℝ X Y) f s

/-- Composing with a linear isometry does not increase the operator norm. -/
theorem norm_comp_linearIsometry_le {Z W V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : W →L[ℝ] V) (ι : Z →ₗᵢ[ℝ] W) : ‖A.comp ι.toContinuousLinearMap‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => by
    simpa using A.le_opNorm (ι z)

/-! ### Pisier's quantity on `ℓ₁` sums -/

theorem radNorm_nonneg {n : ℕ} (x : Fin n → X) : 0 ≤ radNorm x :=
  avg_nonneg fun _ => norm_nonneg _

/-- `HasG` is monotone in the constant. -/
theorem hasG_mono {G G' : ℝ} (h : HasG X G) (hG : G ≤ G') : HasG X G' := by
  intro n A x
  have h2 : 0 ≤ ‖A‖ * radNorm x := mul_nonneg (norm_nonneg _) (radNorm_nonneg x)
  calc |∑ i, A (x i) i| ≤ G * ‖A‖ * radNorm x := h n A x
    _ = G * (‖A‖ * radNorm x) := by ring
    _ ≤ G' * (‖A‖ * radNorm x) := mul_le_mul_of_nonneg_right hG h2
    _ = G' * ‖A‖ * radNorm x := by ring

/-- The Rademacher average is additive on an `ℓ₁` sum. -/
theorem radNorm_withLp_prod {n : ℕ} (x : Fin n → WithLp 1 (X × Y)) :
    radNorm x = radNorm (fun i => (x i).fst) + radNorm (fun i => (x i).snd) := by
  unfold radNorm
  rw [← avg_add]
  congr 1
  funext ε
  rw [WithLp.prod_norm_eq_of_L1, withLp_fst_sum, withLp_snd_sum]
  simp

/-- `g` of an `ℓ₁` sum is at most the common bound of the summands (blueprint 2.3). -/
theorem hasG_withLp_prod {G : ℝ} (hG : 0 ≤ G) (hX : HasG X G) (hY : HasG Y G) :
    HasG (WithLp 1 (X × Y)) G := by
  intro n A x
  set A₁ := A.comp (inlL1 X Y).toContinuousLinearMap
  set A₂ := A.comp (inrL1 X Y).toContinuousLinearMap
  have hsplit : ∀ i, A (x i) i = A₁ (x i).fst i + A₂ (x i).snd i := by
    intro i
    conv_lhs => rw [← inlL1_add_inrL1 (x i)]
    simp [A₁, A₂]
  have h1 := hX n A₁ (fun i => (x i).fst)
  have h2 := hY n A₂ (fun i => (x i).snd)
  have hA₁ : ‖A₁‖ ≤ ‖A‖ := norm_comp_linearIsometry_le A _
  have hA₂ : ‖A₂‖ ≤ ‖A‖ := norm_comp_linearIsometry_le A _
  have hr₁ := radNorm_nonneg (fun i => (x i).fst)
  have hr₂ := radNorm_nonneg (fun i => (x i).snd)
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, radNorm_withLp_prod]
  calc |∑ i, A₁ (x i).fst i + ∑ i, A₂ (x i).snd i|
      ≤ |∑ i, A₁ (x i).fst i| + |∑ i, A₂ (x i).snd i| := abs_add_le _ _
    _ ≤ G * ‖A₁‖ * radNorm (fun i => (x i).fst) + G * ‖A₂‖ * radNorm (fun i => (x i).snd) :=
        add_le_add h1 h2
    _ ≤ G * ‖A‖ * radNorm (fun i => (x i).fst) + G * ‖A‖ * radNorm (fun i => (x i).snd) := by
        gcongr
    _ = G * ‖A‖ * (radNorm (fun i => (x i).fst) + radNorm (fun i => (x i).snd)) := by ring

/-- `g(ℓ₁(T)) ≤ √3` for a finite `T` (blueprint 2.2): Khintchine's inequality in each
coordinate. -/
theorem hasG_piLp_one (T : Type*) [Fintype T] :
    HasG (PiLp 1 (fun _ : T => ℝ)) (Real.sqrt 3) := by
  classical
  intro n A x
  set δ : T → PiLp 1 (fun _ : T => ℝ) := fun t => PiLp.single 1 t (1 : ℝ)
  have hx : ∀ i, x i = ∑ t, x i t • δ t := by
    intro i; ext s; simp [δ, Pi.single_apply]
  have hA : ∀ i, A (x i) i = ∑ t, x i t * A (δ t) i := by
    intro i
    conv_lhs => rw [hx i]
    simp
  have hδ : ∀ t, ‖A (δ t)‖ ≤ ‖A‖ := by
    intro t
    have := A.le_opNorm (δ t)
    rwa [show ‖δ t‖ = 1 by simp [δ], mul_one] at this
  have hcs : ∀ t, |∑ i, x i t * A (δ t) i| ≤ Real.sqrt (∑ i, x i t ^ 2) * ‖A‖ := by
    intro t
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i t) (fun i => A (δ t) i)
    have h2 : Real.sqrt (∑ i, A (δ t) i ^ 2) = ‖A (δ t)‖ := by
      rw [EuclideanSpace.norm_eq]; simp
    calc |∑ i, x i t * A (δ t) i| ≤ Real.sqrt ((∑ i, x i t ^ 2) * ∑ i, A (δ t) i ^ 2) :=
          Real.abs_le_sqrt h1
      _ = Real.sqrt (∑ i, x i t ^ 2) * ‖A (δ t)‖ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), h2]
      _ ≤ Real.sqrt (∑ i, x i t ^ 2) * ‖A‖ := by gcongr; exact hδ t
  have hrad : radNorm x = ∑ t, avg (fun ε : Fin n → Bool => |∑ i, rad i ε * x i t|) := by
    unfold radNorm
    rw [← avg_sum]
    congr 1
    funext ε
    rw [PiLp.norm_eq_of_L1]
    simp
  rw [Finset.sum_congr rfl fun i _ => hA i, Finset.sum_comm, hrad, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  calc |∑ i, x i t * A (δ t) i| ≤ Real.sqrt (∑ i, x i t ^ 2) * ‖A‖ := hcs t
    _ ≤ Real.sqrt 3 * avg (fun ε : Fin n → Bool => |∑ i, rad i ε * x i t|) * ‖A‖ := by
        gcongr; exact sqrt_sum_sq_le (fun i => x i t)
    _ = Real.sqrt 3 * ‖A‖ * avg (fun ε : Fin n → Bool => |∑ i, rad i ε * x i t|) := by ring

/-! ### `η`-extensions -/

section Eta

variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- A functional with the splitting property of an `η`-extension (`η ≤ 1`) that extends a
functional of norm at most one has norm at most one. -/
theorem norm_le_one_of_split {ι : E →ₗᵢ[ℝ] E₁} {η : ℝ} (hη1 : η ≤ 1) {f : StrongDual ℝ E}
    (hf : ‖f‖ ≤ 1) {f' : StrongDual ℝ E₁} (hf' : ∀ x, f' (ι x) = f x)
    (hs : ∀ (z : E₁) (δ : ℝ), 0 < δ → ∃ (x : E) (k : ℕ) (w : Fin k → E₁) (c : Fin k → ℝ),
      z = ι x + ∑ i, w i ∧ (∀ i, ‖w i‖ ≤ c i ∧ |f' (w i)| ≤ η * c i) ∧
      ‖x‖ + ∑ i, c i ≤ ‖z‖ + δ) : ‖f'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨x, k, w, c, hz, hw, hc⟩ := hs z δ hδ
  have hfx : |f x| ≤ ‖x‖ := by
    have := f.le_opNorm x
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg x]
  have hwc : ∀ i, |f' (w i)| ≤ c i := fun i => by
    have hc0 : 0 ≤ c i := (norm_nonneg _).trans (hw i).1
    nlinarith [(hw i).2]
  calc |f' z| = |f x + ∑ i, f' (w i)| := by rw [hz, map_add, map_sum, hf']
    _ ≤ |f x| + ∑ i, |f' (w i)| :=
        (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ‖x‖ + ∑ i, c i := by gcongr with i; exact hwc i
    _ ≤ ‖z‖ + δ := hc

/-- The extended functional of an `η`-extension (`η ≤ 1`) can be taken of norm at most one. -/
theorem isEtaExt_exists_norm_le {ι : E →ₗᵢ[ℝ] E₁} {η : ℝ} (h : IsEtaExt ι η) (hη1 : η ≤ 1)
    {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) : ∃ f' : StrongDual ℝ E₁, (∀ x, f' (ι x) = f x) ∧
      ‖f'‖ ≤ 1 ∧ ∀ (z : E₁) (δ : ℝ), 0 < δ →
        ∃ (x : E) (k : ℕ) (w : Fin k → E₁) (c : Fin k → ℝ),
          z = ι x + ∑ i, w i ∧ (∀ i, ‖w i‖ ≤ c i ∧ |f' (w i)| ≤ η * c i) ∧
          ‖x‖ + ∑ i, c i ≤ ‖z‖ + δ := by
  obtain ⟨f', hf', hs⟩ := h f hf
  exact ⟨f', hf', norm_le_one_of_split hη1 hf hf' hs, hs⟩

/-- The identity is an `η`-extension. -/
theorem isEtaExt_id (η : ℝ) : IsEtaExt (LinearIsometry.id : E →ₗᵢ[ℝ] E) η := by
  intro f _
  refine ⟨f, fun x => rfl, fun z δ hδ => ⟨z, 0, Fin.elim0, Fin.elim0, by simp,
    fun i => i.elim0, by simp; linarith⟩⟩

/-- `η`-extensions compose (for `η ≤ 1`). -/
theorem isEtaExt_comp {ι₁ : E →ₗᵢ[ℝ] E₁} {ι₂ : E₁ →ₗᵢ[ℝ] E₂} {η : ℝ} (hη1 : η ≤ 1)
    (h₁ : IsEtaExt ι₁ η) (h₂ : IsEtaExt ι₂ η) : IsEtaExt (ι₂.comp ι₁) η := by
  intro f hf
  obtain ⟨f₁, hf₁, hf₁n, hs₁⟩ := isEtaExt_exists_norm_le h₁ hη1 hf
  obtain ⟨f₂, hf₂, hs₂⟩ := h₂ f₁ hf₁n
  refine ⟨f₂, fun x => by simp [hf₂, hf₁], fun z δ hδ => ?_⟩
  obtain ⟨x₁, k₂, w₂, c₂, hz, hw₂, hc₂⟩ := hs₂ z (δ / 2) (by positivity)
  obtain ⟨x, k₁, w₁, c₁, hx₁, hw₁, hc₁⟩ := hs₁ x₁ (δ / 2) (by positivity)
  refine ⟨x, k₁ + k₂, Fin.append (fun i => ι₂ (w₁ i)) w₂, Fin.append c₁ c₂, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_add, hz, hx₁, map_add, map_sum]
    simp only [Fin.append_left, Fin.append_right, LinearIsometry.coe_comp, Function.comp_apply]
    abel
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, LinearIsometry.norm_map, hf₂]
      exact hw₁ i
    · simp only [Fin.append_right]
      exact hw₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith

/-- Adding an `ℓ₁` summand is an `η`-extension: extend the functional by `0`. -/
theorem isEtaExt_inlL1 {η : ℝ} (hη : 0 ≤ η) : IsEtaExt (inlL1 E E₁) η := by
  intro f _
  refine ⟨f.comp (WithLp.fstL 1 ℝ E E₁), fun x => by simp, fun z δ hδ => ?_⟩
  refine ⟨z.fst, 1, fun _ => inrL1 E E₁ z.snd, fun _ => ‖z.snd‖, ?_, fun _ => ?_, ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (inlL1_add_inrL1 z).symm
  · refine ⟨(LinearIsometry.norm_map _ _).le, ?_⟩
    simp only [inrL1_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      WithLp.fstL_apply, WithLp.toLp_fst, map_zero, abs_zero]
    positivity
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [WithLp.prod_norm_eq_of_L1]
    linarith

end Eta

end NormAttainment.Nuclear.Round
