module

public import NormAttainment.Nuclear.Defs

/-!
# Complexification: the decomposition `z = ι x + I ι y`

Blueprint `blueprint/Nuclear.md`, §9. `IsCxDecomp 𝕜 X Z ι` records the part of a
complexification `Z` of the real space `X` over `𝕜` that the transfer arguments use: `ι` is
real-linear and isometric, every `z` is `ι x + I ι y`, and `‖x‖ ≤ ‖ι x + I ι y‖`, together with
`‖y‖ ≤ ‖ι x + I ι y‖` when `I ≠ 0`. (When `I = 0`, that is over `ℝ`, the second summand
vanishes and `ι` is onto.)

## Main results

* `IsCxDecomp.rePart`, `IsCxDecomp.imPart`: the parts `x = Re z` and `y = Im z` (with
  `Im z = 0` when `I = 0`). They are additive, real-homogeneous and `1`-Lipschitz, and
  `Re (c z) = re c Re z - im c Im z`, `Im (c z) = im c Re z + re c Im z` for `c : 𝕜`
  (`IsCxDecomp.smul_decomp`: write `c = re c + im c I` and use `im c (I² + 1) = 0`, which holds
  both when `I² = -1` and when `I = 0`, since then `im c = 0`).
* `IsCxDecomp.exists_extend`: a real functional `f` extends to `g z = f (Re z) + I f (Im z)` with
  `‖g‖ ≤ ‖f‖`. Linearity follows from the formulas above. For the bound,
  `re (g v) = f (Re v)` for every `v`, hence
  `|g z|² = re (g (conj (g z) • z)) = f (Re (conj (g z) • z)) ≤ ‖f‖ ‖conj (g z) • z‖
  = ‖f‖ |g z| ‖z‖`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-! ### Scalar identities -/

section Scalar

variable {𝕜 : Type*} [RCLike 𝕜]

theorem norm_I_le_one : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]
  split_ifs <;> norm_num

/-- `im c (I * I) = - im c`, both when `I * I = -1` and when `I = 0` (then `im c = 0`). -/
theorem im_mul_I_mul_I (c : 𝕜) :
    ((RCLike.im c : ℝ) : 𝕜) * (RCLike.I * RCLike.I) = -((RCLike.im c : ℝ) : 𝕜) := by
  rcases RCLike.I_mul_I (K := 𝕜) with h | h
  · simp [h, RCLike.im_eq_zero h]
  · rw [h, mul_neg_one]

theorem re_ofReal_add_I_mul (a b : ℝ) :
    RCLike.re ((a : 𝕜) + RCLike.I * (b : 𝕜)) = a := by
  simp [RCLike.mul_re]

theorem im_ofReal_add_I_mul (hI : (RCLike.I : 𝕜) ≠ 0) (a b : ℝ) :
    RCLike.im ((a : 𝕜) + RCLike.I * (b : 𝕜)) = b := by
  have h1 : RCLike.im (RCLike.I : 𝕜) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
  simp [RCLike.mul_im, h1]

theorem norm_ofReal_add_I_mul_le (a b : ℝ) :
    ‖(a : 𝕜) + RCLike.I * (b : 𝕜)‖ ≤ |a| + |b| := by
  calc ‖(a : 𝕜) + RCLike.I * (b : 𝕜)‖ ≤ ‖(a : 𝕜)‖ + ‖(RCLike.I : 𝕜)‖ * ‖(b : 𝕜)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ |a| + 1 * |b| := by
        rw [RCLike.norm_ofReal, RCLike.norm_ofReal]
        gcongr
        exact norm_I_le_one
    _ = |a| + |b| := by ring

/-- `c (a + I b) = (re c a - im c b) + I (im c a + re c b)` for real `a, b`. -/
theorem mul_ofReal_add_I_mul (c : 𝕜) (a b : ℝ) :
    c * ((a : 𝕜) + RCLike.I * (b : 𝕜)) =
      ((RCLike.re c * a - RCLike.im c * b : ℝ) : 𝕜) +
        RCLike.I * ((RCLike.im c * a + RCLike.re c * b : ℝ) : 𝕜) := by
  have key := im_mul_I_mul_I c
  conv_lhs => rw [← RCLike.re_add_im c]
  push_cast
  linear_combination (b : 𝕜) * key

end Scalar

/-! ### The decomposition -/

/-- The decomposition part of a complexification `Z` of the real space `X` over `𝕜`: `ι` is
real-linear and isometric, every `z` is `ι x + I ι y`, `‖x‖ ≤ ‖ι x + I ι y‖`, and also
`‖y‖ ≤ ‖ι x + I ι y‖` when `I ≠ 0`. -/
structure IsCxDecomp (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (ι : X → Z) :
    Prop where
  map_add' : ∀ x y, ι (x + y) = ι x + ι y
  map_smul' : ∀ (r : ℝ) (x : X), ι (r • x) = (r : 𝕜) • ι x
  norm_map' : ∀ x, ‖ι x‖ = ‖x‖
  surj' : ∀ z : Z, ∃ x y : X, z = ι x + (RCLike.I : 𝕜) • ι y
  le_norm' : ∀ x y : X, ‖x‖ ≤ ‖ι x + (RCLike.I : 𝕜) • ι y‖ ∧
    ((RCLike.I : 𝕜) ≠ 0 → ‖y‖ ≤ ‖ι x + (RCLike.I : 𝕜) • ι y‖)

namespace IsCxDecomp

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : X → Z}

/-- `ι` as an additive homomorphism. -/
def addHom (hd : IsCxDecomp 𝕜 X Z ι) : X →+ Z := AddMonoidHom.mk' ι hd.map_add'

@[simp] theorem addHom_apply (hd : IsCxDecomp 𝕜 X Z ι) (x : X) : hd.addHom x = ι x := rfl

theorem zero (hd : IsCxDecomp 𝕜 X Z ι) : ι 0 = 0 := hd.addHom.map_zero

theorem neg (hd : IsCxDecomp 𝕜 X Z ι) (x : X) : ι (-x) = -ι x := hd.addHom.map_neg x

theorem sub (hd : IsCxDecomp 𝕜 X Z ι) (x y : X) : ι (x - y) = ι x - ι y :=
  hd.addHom.map_sub x y

theorem sum (hd : IsCxDecomp 𝕜 X Z ι) {α : Type*} (s : Finset α) (f : α → X) :
    ι (∑ i ∈ s, f i) = ∑ i ∈ s, ι (f i) :=
  map_sum hd.addHom f s

theorem lipschitz (hd : IsCxDecomp 𝕜 X Z ι) : LipschitzWith 1 ι :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← hd.sub, hd.norm_map']
    simp

theorem continuous (hd : IsCxDecomp 𝕜 X Z ι) : Continuous ι := hd.lipschitz.continuous

theorem hasSum (hd : IsCxDecomp 𝕜 X Z ι) {α : Type*} {f : α → X} {x : X} (h : HasSum f x) :
    HasSum (fun i => ι (f i)) (ι x) :=
  h.map hd.addHom hd.continuous

theorem norm_le (hd : IsCxDecomp 𝕜 X Z ι) (x y : X) :
    ‖ι x + (RCLike.I : 𝕜) • ι y‖ ≤ ‖x‖ + ‖y‖ := by
  calc ‖ι x + (RCLike.I : 𝕜) • ι y‖ ≤ ‖ι x‖ + ‖(RCLike.I : 𝕜)‖ * ‖ι y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul])
    _ ≤ ‖x‖ + 1 * ‖y‖ := by
        rw [hd.norm_map', hd.norm_map']
        gcongr
        exact norm_I_le_one
    _ = ‖x‖ + ‖y‖ := by ring

/-- Uniqueness of the decomposition. -/
theorem eq_of_decomp (hd : IsCxDecomp 𝕜 X Z ι) {x y x' y' : X}
    (h : ι x + (RCLike.I : 𝕜) • ι y = ι x' + (RCLike.I : 𝕜) • ι y') :
    x = x' ∧ ((RCLike.I : 𝕜) ≠ 0 → y = y') := by
  have h0 : ι (x - x') + (RCLike.I : 𝕜) • ι (y - y') = 0 := by
    rw [hd.sub, hd.sub, smul_sub, ← sub_eq_zero.2 h]
    abel
  have := hd.le_norm' (x - x') (y - y')
  rw [h0, norm_zero] at this
  exact ⟨sub_eq_zero.1 (norm_le_zero_iff.1 this.1),
    fun hI => sub_eq_zero.1 (norm_le_zero_iff.1 (this.2 hI))⟩

/-- The real part `x` of `z = ι x + I ι y`. -/
def rePart (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) : X := (hd.surj' z).choose

/-- The imaginary part `y` of `z = ι x + I ι y`, set to `0` when `I = 0`. -/
def imPart (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) : X :=
  if (RCLike.I : 𝕜) = 0 then 0 else (hd.surj' z).choose_spec.choose

theorem imPart_of_I_eq_zero (hd : IsCxDecomp 𝕜 X Z ι) (hI : (RCLike.I : 𝕜) = 0) (z : Z) :
    hd.imPart z = 0 := by
  simp [imPart, hI]

theorem decomp (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) :
    z = ι (hd.rePart z) + (RCLike.I : 𝕜) • ι (hd.imPart z) := by
  have h := (hd.surj' z).choose_spec.choose_spec
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have h0 : ∀ v : Z, (RCLike.I : 𝕜) • v = 0 := fun v => by rw [hI, zero_smul]
    rw [h0, add_zero] at h ⊢
    exact h
  · rw [imPart, ite_eq_right hI]
    exact h

theorem rePart_eq (hd : IsCxDecomp 𝕜 X Z ι) {z : Z} {x y : X}
    (h : z = ι x + (RCLike.I : 𝕜) • ι y) : hd.rePart z = x :=
  (hd.eq_of_decomp ((hd.decomp z).symm.trans h)).1

theorem imPart_eq (hd : IsCxDecomp 𝕜 X Z ι) (hI : (RCLike.I : 𝕜) ≠ 0) {z : Z} {x y : X}
    (h : z = ι x + (RCLike.I : 𝕜) • ι y) : hd.imPart z = y :=
  (hd.eq_of_decomp ((hd.decomp z).symm.trans h)).2 hI

@[simp] theorem rePart_decomp (hd : IsCxDecomp 𝕜 X Z ι) (x y : X) :
    hd.rePart (ι x + (RCLike.I : 𝕜) • ι y) = x :=
  hd.rePart_eq rfl

theorem imPart_decomp (hd : IsCxDecomp 𝕜 X Z ι) (x y : X) :
    hd.imPart (ι x + (RCLike.I : 𝕜) • ι y) = if (RCLike.I : 𝕜) = 0 then 0 else y := by
  split_ifs with hI
  · exact hd.imPart_of_I_eq_zero hI _
  · exact hd.imPart_eq hI rfl

/-- `I • ι (Im z)` only depends on `Im z` through the decomposition. -/
theorem I_smul_imPart_decomp (hd : IsCxDecomp 𝕜 X Z ι) (x y : X) :
    (RCLike.I : 𝕜) • ι (hd.imPart (ι x + (RCLike.I : 𝕜) • ι y)) = (RCLike.I : 𝕜) • ι y := by
  rw [hd.imPart_decomp]
  split_ifs with hI
  · simp [hI]
  · rfl

theorem I_mul_imPart_decomp (hd : IsCxDecomp 𝕜 X Z ι) (f : X → ℝ) (x y : X) :
    (RCLike.I : 𝕜) * (f (hd.imPart (ι x + (RCLike.I : 𝕜) • ι y)) : 𝕜) =
      (RCLike.I : 𝕜) * (f y : 𝕜) := by
  rw [hd.imPart_decomp]
  split_ifs with hI
  · simp [hI]
  · rfl

@[simp] theorem rePart_map (hd : IsCxDecomp 𝕜 X Z ι) (x : X) : hd.rePart (ι x) = x :=
  hd.rePart_eq (by rw [hd.zero, smul_zero, add_zero])

@[simp] theorem imPart_map (hd : IsCxDecomp 𝕜 X Z ι) (x : X) : hd.imPart (ι x) = 0 := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · exact hd.imPart_of_I_eq_zero hI _
  · exact hd.imPart_eq (x := x) hI (by rw [hd.zero, smul_zero, add_zero])

theorem norm_rePart_le (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) : ‖hd.rePart z‖ ≤ ‖z‖ := by
  conv_rhs => rw [hd.decomp z]
  exact (hd.le_norm' _ _).1

theorem norm_imPart_le (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) : ‖hd.imPart z‖ ≤ ‖z‖ := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · rw [hd.imPart_of_I_eq_zero hI, norm_zero]
    exact norm_nonneg _
  · conv_rhs => rw [hd.decomp z]
    exact (hd.le_norm' _ _).2 hI

theorem add_decomp (hd : IsCxDecomp 𝕜 X Z ι) (z w : Z) :
    z + w = ι (hd.rePart z + hd.rePart w) + (RCLike.I : 𝕜) • ι (hd.imPart z + hd.imPart w) := by
  conv_lhs => rw [hd.decomp z, hd.decomp w]
  rw [hd.map_add', hd.map_add', smul_add]
  abel

theorem rePart_add (hd : IsCxDecomp 𝕜 X Z ι) (z w : Z) :
    hd.rePart (z + w) = hd.rePart z + hd.rePart w :=
  hd.rePart_eq (hd.add_decomp z w)

theorem imPart_add (hd : IsCxDecomp 𝕜 X Z ι) (z w : Z) :
    hd.imPart (z + w) = hd.imPart z + hd.imPart w := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · simp [hd.imPart_of_I_eq_zero hI]
  · exact hd.imPart_eq hI (hd.add_decomp z w)

/-- `c (ι x + I ι y) = ι (re c x - im c y) + I ι (im c x + re c y)`. -/
theorem smul_decomp (hd : IsCxDecomp 𝕜 X Z ι) (c : 𝕜) (x y : X) :
    c • (ι x + (RCLike.I : 𝕜) • ι y) =
      ι (RCLike.re c • x - RCLike.im c • y) +
        (RCLike.I : 𝕜) • ι (RCLike.im c • x + RCLike.re c • y) := by
  have key := im_mul_I_mul_I c
  rw [hd.sub, hd.map_add', hd.map_smul', hd.map_smul', hd.map_smul', hd.map_smul']
  conv_lhs => rw [← RCLike.re_add_im c]
  linear_combination (norm := module) key • ι y

theorem rePart_smul (hd : IsCxDecomp 𝕜 X Z ι) (c : 𝕜) (z : Z) :
    hd.rePart (c • z) = RCLike.re c • hd.rePart z - RCLike.im c • hd.imPart z :=
  hd.rePart_eq (by conv_lhs => rw [hd.decomp z]; exact hd.smul_decomp c _ _)

theorem imPart_smul (hd : IsCxDecomp 𝕜 X Z ι) (c : 𝕜) (z : Z) :
    hd.imPart (c • z) = RCLike.im c • hd.rePart z + RCLike.re c • hd.imPart z := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · simp [hd.imPart_of_I_eq_zero hI, RCLike.im_eq_zero hI]
  · exact hd.imPart_eq hI (by conv_lhs => rw [hd.decomp z]; exact hd.smul_decomp c _ _)

@[simp] theorem rePart_ofReal_smul (hd : IsCxDecomp 𝕜 X Z ι) (r : ℝ) (z : Z) :
    hd.rePart ((r : 𝕜) • z) = r • hd.rePart z := by
  simp [hd.rePart_smul]

@[simp] theorem imPart_ofReal_smul (hd : IsCxDecomp 𝕜 X Z ι) (r : ℝ) (z : Z) :
    hd.imPart ((r : 𝕜) • z) = r • hd.imPart z := by
  simp [hd.imPart_smul]

theorem rePart_neg (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) : hd.rePart (-z) = -hd.rePart z := by
  have := hd.rePart_ofReal_smul (-1) z
  simpa using this

theorem imPart_neg (hd : IsCxDecomp 𝕜 X Z ι) (z : Z) : hd.imPart (-z) = -hd.imPart z := by
  have := hd.imPart_ofReal_smul (-1) z
  simpa using this

theorem rePart_sub (hd : IsCxDecomp 𝕜 X Z ι) (z w : Z) :
    hd.rePart (z - w) = hd.rePart z - hd.rePart w := by
  rw [sub_eq_add_neg, hd.rePart_add, hd.rePart_neg, sub_eq_add_neg]

theorem imPart_sub (hd : IsCxDecomp 𝕜 X Z ι) (z w : Z) :
    hd.imPart (z - w) = hd.imPart z - hd.imPart w := by
  rw [sub_eq_add_neg, hd.imPart_add, hd.imPart_neg, sub_eq_add_neg]

theorem lipschitz_rePart (hd : IsCxDecomp 𝕜 X Z ι) : LipschitzWith 1 hd.rePart :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, ← hd.rePart_sub]
    simpa using hd.norm_rePart_le (z - w)

theorem lipschitz_imPart (hd : IsCxDecomp 𝕜 X Z ι) : LipschitzWith 1 hd.imPart :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, ← hd.imPart_sub]
    simpa using hd.norm_imPart_le (z - w)

/-- **Extension of real functionals.** `g z = f (Re z) + I f (Im z)` defines `g ∈ Z*` with
`‖g‖ ≤ ‖f‖`. -/
theorem exists_extend (hd : IsCxDecomp 𝕜 X Z ι) (f : StrongDual ℝ X) :
    ∃ g : StrongDual 𝕜 Z, ‖g‖ ≤ ‖f‖ ∧
      (∀ z, g z = (f (hd.rePart z) : 𝕜) + RCLike.I * (f (hd.imPart z) : 𝕜)) ∧
      ∀ x y : X, g (ι x + (RCLike.I : 𝕜) • ι y) = (f x : 𝕜) + RCLike.I * (f y : 𝕜) := by
  let g₀ : Z →ₗ[𝕜] 𝕜 :=
    { toFun := fun z => (f (hd.rePart z) : 𝕜) + RCLike.I * (f (hd.imPart z) : 𝕜)
      map_add' := fun z w => by
        simp only [hd.rePart_add, hd.imPart_add, map_add]
        ring
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_ofReal_add_I_mul, hd.rePart_smul, hd.imPart_smul]
        simp only [map_sub, map_add, map_smul, smul_eq_mul] }
  have hre : ∀ z, RCLike.re (g₀ z) = f (hd.rePart z) := fun z => re_ofReal_add_I_mul _ _
  have hbound : ∀ z, ‖g₀ z‖ ≤ ‖f‖ * ‖z‖ := by
    intro z
    have key : ‖g₀ z‖ ^ 2 ≤ ‖f‖ * ‖g₀ z‖ * ‖z‖ := by
      have h1 : ‖g₀ z‖ ^ 2 = RCLike.re (g₀ ((starRingEnd 𝕜) (g₀ z) • z)) := by
        rw [map_smul, smul_eq_mul, RCLike.conj_mul]
        norm_cast
      rw [h1, hre]
      calc f (hd.rePart ((starRingEnd 𝕜) (g₀ z) • z))
          ≤ ‖f (hd.rePart ((starRingEnd 𝕜) (g₀ z) • z))‖ := Real.le_norm_self _
        _ ≤ ‖f‖ * ‖hd.rePart ((starRingEnd 𝕜) (g₀ z) • z)‖ := f.le_opNorm _
        _ ≤ ‖f‖ * ‖(starRingEnd 𝕜) (g₀ z) • z‖ := by
            gcongr
            exact hd.norm_rePart_le _
        _ = ‖f‖ * ‖g₀ z‖ * ‖z‖ := by rw [norm_smul, RCLike.norm_conj]; ring
    rcases (norm_nonneg (g₀ z)).eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · nlinarith
  refine ⟨g₀.mkContinuous ‖f‖ hbound, LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _,
    fun z => rfl, fun x y => ?_⟩
  change (f (hd.rePart _) : 𝕜) + RCLike.I * (f (hd.imPart _) : 𝕜) = _
  rw [hd.rePart_decomp, hd.I_mul_imPart_decomp (fun v => f v)]

end IsCxDecomp

/-! ### Monotonicity of the constants -/

section Mono

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem UniformSPN.mono {C C' : ℝ} (h : UniformSPN 𝕜 X C) (hC : C ≤ C') :
    UniformSPN 𝕜 X C' := by
  intro T
  obtain ⟨c, f, y, hs, hsum, hcost⟩ := h T
  exact ⟨c, f, y, hs, hsum, hcost.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg T))⟩

theorem HasBadProjections.mono {K K' : ℝ} (h : HasBadProjections 𝕜 X K) (hK : K ≤ K') :
    HasBadProjections 𝕜 X K' := by
  intro m
  obtain ⟨f, y, hbi, hP⟩ := h m
  refine ⟨f, y, hbi, fun x => (hP x).trans ?_⟩
  gcongr

end Mono

end NormAttainment.Nuclear
