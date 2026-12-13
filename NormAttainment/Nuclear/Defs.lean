module

public import NormAttainment.Defs

/-!
# Definitions for the scalar-plus-nuclear space (Theorem 2)

Blueprint: `blueprint/Nuclear.md`. The draft is *A proposed construction of a Banach space with
the scalar-plus-nuclear property* (unpublished). All definitions here are honest predicates; the
statements to be proved live in the other files of `NormAttainment/Nuclear/`.

## Over any `RCLike 𝕜`
* `IsNuclearRep f y S`: `S x = ∑ⱼ fⱼ(x) yⱼ` with `∑ ‖fⱼ‖ ‖yⱼ‖ < ∞`.
* `HasSchur 𝕜 X`, `UniformSPN 𝕜 X C` (every `T` is `c I` plus a nuclear operator with
  `|c| + ν ≤ C ‖T‖`), `HasBadProjections 𝕜 X K` (biorthogonal systems of length `m` whose
  projections have norm `≤ K √m`), and `IsGood 𝕜 X`, the isomorphism-invariant part of
  Theorem 2.

## Over `ℝ` (Sections 2–7 of the draft)
* `sgn`, `rad`, `avg`, `radNorm`: the uniform sign cube `{±1}ⁿ = Fin n → Bool`.
* `uvec i`: the unit vector `eᵢ` of `ℓ₂ⁿ = EuclideanSpace ℝ (Fin n)`.
* `HasG E G`: Pisier's quantity `g(E) ≤ G` (draft, (g)).
* `HasRep Z L`: property (rep) with constant `L` (draft, (rep)).
* `Norms b`, `HasTarget b M` (draft, (target), bilinear-form version), `HasDistBound X M`
  (draft, (dist)), `HasPi2Bound S L` (`π₂(S) ≤ L`).
* `Slack E E' η` (draft, (slack)), `IsEtaExt ι η` (composable form of the `η`-extension
  property of pushouts).
* `IsConstruction b E F J G M L η`: what Section 5 delivers about the limit pair `X, Y`.
* `SimProperty`, `RoundProperty`: Proposition `sim` and one round of Section 5, as statements
  about all finite-dimensional inputs.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-! ### The general part, over any `RCLike 𝕜` -/

section General

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `∑ⱼ fⱼ(·) yⱼ` is an absolutely summable (nuclear) representation of `S`. -/
def IsNuclearRep (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X) (S : X → X) : Prop :=
  Summable (fun j => ‖f j‖ * ‖y j‖) ∧ ∀ x, HasSum (fun j => f j x • y j) (S x)

variable (𝕜 X)

/-- The Schur property, in the form of `ChallengeNuclear.lean`: weakly convergent sequences converge
in norm. -/
def HasSchur : Prop :=
  ∀ (u : ℕ → X) (x : X), (∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) →
    Tendsto u atTop (𝓝 x)

/-- Every operator is a scalar plus a nuclear operator, with `|c| + ν(T - c I) ≤ C ‖T‖`
(the nuclear norm being bounded by the cost of an explicit representation). -/
def UniformSPN (C : ℝ) : Prop :=
  ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X),
    Summable (fun j => ‖f j‖ * ‖y j‖) ∧ (∀ x, HasSum (fun j => f j x • y j) (T x - c • x)) ∧
    ‖c‖ + ∑' j, ‖f j‖ * ‖y j‖ ≤ C * ‖T‖

/-- Biorthogonal systems `(fᵢ, yᵢ)ᵢ<ₘ` of every length whose associated projections
`x ↦ ∑ fᵢ(x) yᵢ` (of trace `m`) have norm at most `K √m`. With `UniformSPN` this forces the
failure of the approximation property (`General.lean`). -/
def HasBadProjections (K : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (f : Fin m → StrongDual 𝕜 X) (y : Fin m → X),
    (∀ i j, f i (y j) = if i = j then 1 else 0) ∧
    ∀ x, ‖∑ i, f i x • y i‖ ≤ K * Real.sqrt m * ‖x‖

/-- The isomorphism-invariant properties of the space of Theorem 2, from which every clause
of `ChallengeNuclear.lean` except the isometric copy of `ℓ₁` follows (`IsGood.challenge`). -/
structure IsGood : Prop where
  complete : CompleteSpace X
  separable : TopologicalSpace.SeparableSpace X
  infinite : ¬ FiniteDimensional 𝕜 X
  schur : HasSchur 𝕜 X
  uniform : ∃ C : ℝ, UniformSPN 𝕜 X C
  bad : ∃ K : ℝ, HasBadProjections 𝕜 X K

end General

/-! ### The real construction -/

/-- The sign `±1` of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The `i`-th Rademacher function on the sign cube `Fin n → Bool`. -/
def rad {n : ℕ} (i : Fin n) (ε : Fin n → Bool) : ℝ := sgn (ε i)

/-- The uniform average over a finite type. -/
def avg {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E] (f : Ω → E) : E :=
  (Fintype.card Ω : ℝ)⁻¹ • ∑ ω, f ω

/-- The unit vector `eᵢ` of `ℓ₂ⁿ`. -/
abbrev uvec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Rademacher average `𝔼 ‖∑ εᵢ xᵢ‖` (the draft's `Rad_E(x)`). -/
def radNorm {n : ℕ} (x : Fin n → X) : ℝ :=
  avg (fun ε : Fin n → Bool => ‖∑ i, rad i ε • x i‖)

variable (X) in
/-- Pisier's quantity, `g(X) ≤ G` (draft, (g)): for every `A : X → ℓ₂ⁿ` and `x : Fin n → X`,
`|∑ᵢ ⟨A xᵢ, eᵢ⟩| ≤ G ‖A‖ 𝔼 ‖∑ εᵢ xᵢ‖`. -/
def HasG (G : ℝ) : Prop :=
  ∀ (n : ℕ) (A : X →L[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → X),
    |∑ i, A (x i) i| ≤ G * ‖A‖ * radNorm x

variable (X) in
/-- Property (rep) with constant `L`: the columns of every `U : ℓ₂ⁿ → X` are the first Walsh
coefficients `Ueᵢ = 𝔼 εᵢ p(ε)` of a function `p` on the cube with `‖p‖_∞ ≤ L ‖U‖`. -/
def HasRep (L : ℝ) : Prop :=
  ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X), ∃ p : (Fin n → Bool) → X,
    (∀ ε, ‖p ε‖ ≤ L * ‖U‖) ∧ ∀ i, U (uvec i) = avg (fun ε => rad i ε • p ε)

/-- `Y` norms `X` through the pairing `b`: `‖x‖ = sup_{‖y‖ ≤ 1} b(x, y)`. -/
def Norms (b : X →L[ℝ] Y →L[ℝ] ℝ) : Prop :=
  ∀ x : X, ∀ c < ‖x‖, ∃ y : Y, ‖y‖ ≤ 1 ∧ c < b x y

/-- Estimate (target) of the draft, in its bilinear-form version: if `b(ran U, ran V) = 0` then
every bounded bilinear form `β` satisfies `|∑ᵢ β(Ueᵢ, Veᵢ)| ≤ M ‖β‖ ‖U‖ ‖V‖` (this is what the
projective-norm bound is used for). -/
def HasTarget (b : X →L[ℝ] Y →L[ℝ] ℝ) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y),
    (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
    ∀ β : X →L[ℝ] Y →L[ℝ] ℝ, |∑ i, β (U (uvec i)) (V (uvec i))| ≤ M * ‖β‖ * ‖U‖ * ‖V‖

variable (X) in
/-- Estimate (dist) of the draft (Lemma `distance`): for every contraction `T` and every
`W : ℓ₂ⁿ → X`, `∑ᵢ dist(T W eᵢ, ran W)² ≤ M² ‖W‖²`. -/
def HasDistBound (M : ℝ) : Prop :=
  ∀ T : X →L[ℝ] X, ‖T‖ ≤ 1 → ∀ (n : ℕ) (W : EuclideanSpace ℝ (Fin n) →L[ℝ] X),
    ∑ i, Metric.infDist (T (W (uvec i))) (Set.range W) ^ 2 ≤ M ^ 2 * ‖W‖ ^ 2

/-- `π₂(S) ≤ L`: `∑ᵢ ‖S W eᵢ‖² ≤ L² ‖W‖²` for every `W : ℓ₂ⁿ → X`. -/
def HasPi2Bound (S : X →L[ℝ] X) (L : ℝ) : Prop :=
  ∀ (n : ℕ) (W : EuclideanSpace ℝ (Fin n) →L[ℝ] X), ∑ i, ‖S (W (uvec i))‖ ^ 2 ≤ L ^ 2 * ‖W‖ ^ 2

/-- The slack property (draft, (slack)) between subspaces `E ≤ E'` of `X`: functionals of norm
`≤ 1` on `E` extend to `f'` with `‖f' ± (1 - η) h‖ ≤ 1` on `E'` for every `h` of norm `≤ 1` on
`E'` vanishing on `E`. Functionals are taken on `X`; only their values on `E, E'` matter. -/
def Slack (E E' : Submodule ℝ X) (η : ℝ) : Prop :=
  ∀ f : StrongDual ℝ X, (∀ x ∈ E, |f x| ≤ ‖x‖) →
    ∃ f' : StrongDual ℝ X, (∀ x ∈ E, f' x = f x) ∧
      ∀ h : StrongDual ℝ X, (∀ x ∈ E, h x = 0) → (∀ x ∈ E', |h x| ≤ ‖x‖) →
        ∀ x ∈ E', |f' x + (1 - η) * h x| ≤ ‖x‖ ∧ |f' x - (1 - η) * h x| ≤ ‖x‖

/-- `ι : E → E'` is an `η`-extension: every functional of norm `≤ 1` on `E` extends to `E'` so
that each `z ∈ E'` splits, up to `δ`, as `ι x` plus finitely many pieces `wₖ` with weights
`cₖ ≥ ‖wₖ‖`, `|f'(wₖ)| ≤ η cₖ` and `‖x‖ + ∑ cₖ ≤ ‖z‖ + δ`. Pushouts with attaching maps of norm
`≤ η` (the pieces being images of the new summand) and `ℓ₁` additions (with `f' = 0` there) are
`η`-extensions, the class is closed under composition, and it yields `Slack`. -/
def IsEtaExt {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (ι : E →ₗᵢ[ℝ] E') (η : ℝ) : Prop :=
  ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → ∃ f' : StrongDual ℝ E', (∀ x, f' (ι x) = f x) ∧
    ∀ (z : E') (δ : ℝ), 0 < δ → ∃ (x : E) (k : ℕ) (w : Fin k → E') (c : Fin k → ℝ),
      z = ι x + ∑ i, w i ∧ (∀ i, ‖w i‖ ≤ c i ∧ |f' (w i)| ≤ η * c i) ∧
      ‖x‖ + ∑ i, c i ≤ ‖z‖ + δ

/-- What Section 5 of the draft delivers: a pairing `b` of the limit spaces `X, Y`, the
increasing finite stages `E m, F m` (the spaces at the start of round `m`), and the maps `J m`
onto the free `L₁({±1}ᵐ)` summand added in round `m` (coordinate signs). The `request` field is
the output of round `m` for the centre `(U₀, V₀)` of a `2⁻ᵐ`-net: the bilinear bound coming from
the four simultaneous extensions, and the coefficient function `p` with `‖p‖ ≤ L`. -/
structure IsConstruction (b : X →L[ℝ] Y →L[ℝ] ℝ) (E : ℕ → Submodule ℝ X)
    (F : ℕ → Submodule ℝ Y) (J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (G M L η : ℝ) : Prop where
  bound : ∀ x y, |b x y| ≤ ‖x‖ * ‖y‖
  norms : Norms b
  norms_flip : Norms b.flip
  mono : Monotone E
  mono_flip : Monotone F
  finiteDimensional : ∀ m, FiniteDimensional ℝ (E m)
  finiteDimensional_flip : ∀ m, FiniteDimensional ℝ (F m)
  dense : Dense (⋃ m, (E m : Set X))
  dense_flip : Dense (⋃ m, (F m : Set Y))
  hasG : ∀ m, HasG (E m) G
  request : ∀ m n, n ≤ m → ∀ (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y), ‖U‖ ≤ 1 → ‖V‖ ≤ 1 →
    (∀ i, U (uvec i) ∈ E m) → (∀ i, V (uvec i) ∈ F m) →
    (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
    ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] Y),
      ‖U₀‖ ≤ 1 ∧ ‖V₀‖ ≤ 1 ∧ (∀ i, U₀ (uvec i) ∈ E m) ∧ (∀ i, V₀ (uvec i) ∈ F m) ∧
      (∀ i j, b (U₀ (uvec i)) (V₀ (uvec j)) = 0) ∧
      ‖U - U₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧ ‖V - V₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧
      (∀ β : X →L[ℝ] Y →L[ℝ] ℝ, |∑ i, β (U₀ (uvec i)) (V₀ (uvec i))| ≤ M * ‖β‖) ∧
      ∃ p : (Fin n → Bool) → X, (∀ ε, ‖p ε‖ ≤ L) ∧
        ∀ i, U₀ (uvec i) = avg (fun ε => rad i ε • p ε)
  slack : ∀ m m', m ≤ m' → Slack (E m) (E m') η
  J_mem : ∀ m h, J m h ∈ E (m + 1)
  J_bound : ∀ m h, ‖h‖ / Real.sqrt 3 ≤ ‖J m h‖ ∧ ‖J m h‖ ≤ ‖h‖
  J_sum : ∀ m, ∀ x ∈ E m, ∀ h, ‖x + J m h‖ = ‖x‖ + ‖J m h‖
  J_unit : ∀ m (hm : 0 < m), ‖J m (uvec ⟨0, hm⟩)‖ = 1

end Real

/-- **Proposition `sim`** of the draft (simultaneous extension), for given constants, in the
form used by the iteration: for finite-dimensional `E, F` with `g ≤ G`, a contractive pairing
`b` and contractions `U, V` bounded below by `1/4` with `b(ran U, ran V) = 0`, there are
`η`-extensions `E', F'` with `g ≤ G`, a contractive extension `b'` of `b`, functions `p, q` on the
cube with values in the unit balls and first coefficients `α Ueᵢ`, `α Veᵢ`, and the bilinear
bound `|∑ β(Ueᵢ, Veᵢ)| ≤ α⁻² ‖β‖` (from `𝔼 p ⊗ q = α² ∑ Ueᵢ ⊗ Veᵢ`). -/
def SimProperty (G α η : ℝ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : E →L[ℝ] F →L[ℝ] ℝ), ‖b‖ ≤ 1 → HasG E G → HasG F G →
    ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F),
      ‖U‖ ≤ 1 → ‖V‖ ≤ 1 → (∀ h, ‖h‖ / 4 ≤ ‖U h‖) → (∀ h, ‖h‖ / 4 ≤ ‖V h‖) →
      (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
      ∃ (E' F' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
        (_ : FiniteDimensional ℝ E') (_ : NormedAddCommGroup F') (_ : NormedSpace ℝ F')
        (_ : FiniteDimensional ℝ F') (ι : E →ₗᵢ[ℝ] E') (ι' : F →ₗᵢ[ℝ] F')
        (b' : E' →L[ℝ] F' →L[ℝ] ℝ),
        ‖b'‖ ≤ 1 ∧ (∀ x y, b' (ι x) (ι' y) = b x y) ∧ HasG E' G ∧ HasG F' G ∧
        IsEtaExt ι η ∧ IsEtaExt ι' η ∧
        (∃ p : (Fin n → Bool) → E', (∀ ε, ‖p ε‖ ≤ 1) ∧
          ∀ i, avg (fun ε => rad i ε • p ε) = α • ι (U (uvec i))) ∧
        (∃ q : (Fin n → Bool) → F', (∀ ε, ‖q ε‖ ≤ 1) ∧
          ∀ i, avg (fun ε => rad i ε • q ε) = α • ι' (V (uvec i))) ∧
        ∀ β : E' →L[ℝ] F' →L[ℝ] ℝ,
          |∑ i, β (ι (U (uvec i))) (ι' (V (uvec i)))| ≤ α⁻¹ ^ 2 * ‖β‖

/-- **One round** of Section 5 (round `m`), for given constants: free summand `L₁({±1}ᵐ)`
(the map `J`), norming `ℓ₁` summands on both sides, and, for every annihilating pair of
contractions `ℓ₂ⁿ → E, F` with `n ≤ m`, a `2⁻ᵐ`-close centre whose tensor is certified in the
new stage (four simultaneous extensions). The extension of the first side is an
`η`-extension. -/
def RoundProperty (G M L η : ℝ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : E →L[ℝ] F →L[ℝ] ℝ), ‖b‖ ≤ 1 → HasG E G → HasG F G → ∀ m : ℕ,
    ∃ (E' F' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
      (_ : FiniteDimensional ℝ E') (_ : NormedAddCommGroup F') (_ : NormedSpace ℝ F')
      (_ : FiniteDimensional ℝ F') (ι : E →ₗᵢ[ℝ] E') (ι' : F →ₗᵢ[ℝ] F')
      (b' : E' →L[ℝ] F' →L[ℝ] ℝ) (J : EuclideanSpace ℝ (Fin m) →L[ℝ] E'),
      ‖b'‖ ≤ 1 ∧ (∀ x y, b' (ι x) (ι' y) = b x y) ∧ HasG E' G ∧ HasG F' G ∧
      IsEtaExt ι η ∧
      (∀ x, ∃ y, ‖y‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ m) * ‖x‖ ≤ b' (ι x) y) ∧
      (∀ y, ∃ x, ‖x‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ m) * ‖y‖ ≤ b' x (ι' y)) ∧
      (∀ h, ‖h‖ / Real.sqrt 3 ≤ ‖J h‖ ∧ ‖J h‖ ≤ ‖h‖) ∧
      (∀ x h, ‖ι x + J h‖ = ‖x‖ + ‖J h‖) ∧
      (∀ hm : 0 < m, ‖J (uvec ⟨0, hm⟩)‖ = 1) ∧
      ∀ n, n ≤ m → ∀ (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
        (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F), ‖U‖ ≤ 1 → ‖V‖ ≤ 1 →
        (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
        ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] F),
          ‖U₀‖ ≤ 1 ∧ ‖V₀‖ ≤ 1 ∧ (∀ i j, b (U₀ (uvec i)) (V₀ (uvec j)) = 0) ∧
          ‖U - U₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧ ‖V - V₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧
          (∀ β : E' →L[ℝ] F' →L[ℝ] ℝ,
            |∑ i, β (ι (U₀ (uvec i))) (ι' (V₀ (uvec i)))| ≤ M * ‖β‖) ∧
          ∃ p : (Fin n → Bool) → E', (∀ ε, ‖p ε‖ ≤ L) ∧
            ∀ i, ι (U₀ (uvec i)) = avg (fun ε => rad i ε • p ε)

end NormAttainment.Nuclear
