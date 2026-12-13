module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Pushouts and `η`-extensions (blueprint §3.3–§3.4)

For a subspace `S ⊆ B` and a linear map `u : B → E` (only `u|_S` matters), the pushout is
`E' = (E ⊕₁ B) / {(-u s, s) : s ∈ S}` (`Pushout S u`), with the maps `inl : E → E'` and
`inr : B → E'`. Real definitions: `pushoutRel`, `Pushout`, `Pushout.inl`, `Pushout.inr`,
`Pushout.inlₗᵢ`.

Leaves: the basic identities and norm estimates, and `Pushout.isEtaExt` (a pushout along `u`
with `‖u|_S‖ ≤ η ≤ 1` is an `η`-extension).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- The relation `{(-u s, s) : s ∈ S}` in `E ⊕₁ B = WithLp 1 (E × B)`. -/
def pushoutRel (S : Submodule ℝ B) (u : B →ₗ[ℝ] E) : Submodule ℝ (WithLp 1 (E × B)) :=
  S.map ((WithLp.linearEquiv 1 ℝ (E × B)).symm.toLinearMap ∘ₗ (LinearMap.prod (-u) LinearMap.id))

instance pushoutRel.isClosed [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    (S : Submodule ℝ B) (u : B →ₗ[ℝ] E) : IsClosed (pushoutRel S u : Set (WithLp 1 (E × B))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- The pushout `(E ⊕₁ B) / {(-u s, s) : s ∈ S}`, a normed space when `E, B` are
finite-dimensional (by `pushoutRel.isClosed`). It is a `def` with its own instances, so that the
only topology on it is the one of the quotient norm (with an `abbrev`, instance search finds the
quotient topology first and fails to see the norm of `Pushout S u →L[ℝ] Pushout S' v →L[ℝ] ℝ`). -/
def Pushout (S : Submodule ℝ B) (u : B →ₗ[ℝ] E) : Type _ :=
  WithLp 1 (E × B) ⧸ pushoutRel S u

namespace Pushout

variable (S : Submodule ℝ B) (u : B →ₗ[ℝ] E)

instance : AddCommGroup (Pushout S u) :=
  inferInstanceAs (AddCommGroup (WithLp 1 (E × B) ⧸ pushoutRel S u))

instance : Module ℝ (Pushout S u) :=
  inferInstanceAs (Module ℝ (WithLp 1 (E × B) ⧸ pushoutRel S u))

instance [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] : NormedAddCommGroup (Pushout S u) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 (E × B) ⧸ pushoutRel S u))

instance [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] : NormedSpace ℝ (Pushout S u) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 1 (E × B) ⧸ pushoutRel S u))

instance [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] : FiniteDimensional ℝ (Pushout S u) :=
  inferInstanceAs (FiniteDimensional ℝ (WithLp 1 (E × B) ⧸ pushoutRel S u))

/-- The quotient map `E ⊕₁ B → E'`. -/
def mk : WithLp 1 (E × B) →ₗ[ℝ] Pushout S u := (pushoutRel S u).mkQ

/-- The quotient norm: `‖mk z‖ = dist(z, relations)`. -/
theorem norm_mk [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] (z : WithLp 1 (E × B)) :
    ‖mk S u z‖ = Metric.infDist z (pushoutRel S u : Set (WithLp 1 (E × B))) := by
  sorry

/-- `x ↦ [(x, 0)]`. -/
def inl : E →ₗ[ℝ] Pushout S u :=
  mk S u ∘ₗ (WithLp.linearEquiv 1 ℝ (E × B)).symm.toLinearMap ∘ₗ
    LinearMap.inl ℝ E B

/-- `s ↦ [(0, s)]`. -/
def inr : B →ₗ[ℝ] Pushout S u :=
  mk S u ∘ₗ (WithLp.linearEquiv 1 ℝ (E × B)).symm.toLinearMap ∘ₗ
    LinearMap.inr ℝ E B

/-- On `S`, `inr` factors through `u`: `[(0, s)] = [(u s, 0)]` since `(-u s, s)` is a
relation. -/
theorem inr_eq_inl_of_mem {s : B} (hs : s ∈ S) : inr S u s = inl S u (u s) := by
  sorry

/-- Every element is `inl x + inr s`. -/
theorem exists_eq_inl_add_inr (z : Pushout S u) : ∃ x s, z = inl S u x + inr S u s := by
  sorry

section FiniteDimensional

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

/-- `‖[(x, s)]‖ ≤ ‖x‖ + ‖s‖` (quotient norm and `‖(x, s)‖₁ = ‖x‖ + ‖s‖`). -/
theorem norm_inl_add_inr_le (x : E) (s : B) : ‖inl S u x + inr S u s‖ ≤ ‖x‖ + ‖s‖ := by
  sorry

/-- Near-optimal representatives: `z = [(x, s)]` with `‖x‖ + ‖s‖ < ‖z‖ + δ`
(`Submodule.Quotient.norm_mk_lt` and `WithLp.prod_norm_eq_of_L1`). -/
theorem exists_near (z : Pushout S u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x s, z = inl S u x + inr S u s ∧ ‖x‖ + ‖s‖ < ‖z‖ + δ := by
  sorry

/-- `inl` is isometric when `‖u s‖ ≤ ‖s‖` on `S`:
`‖x - u s‖ + ‖s‖ ≥ ‖x‖ - ‖u s‖ + ‖s‖ ≥ ‖x‖` for every representative `(x - u s, s)`. -/
theorem norm_inl (hu : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) (x : E) : ‖inl S u x‖ = ‖x‖ := by
  sorry

/-- `inl` as a linear isometry. -/
def inlₗᵢ (hu : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) : E →ₗᵢ[ℝ] Pushout S u :=
  { inl S u with norm_map' := norm_inl S u hu }

/-- **Pushouts are `η`-extensions** (blueprint §3.4).

*Proof.* Given `f` with `‖f‖ ≤ 1`, `|f(u s)| ≤ η ‖s‖` on `S`; let `g` be a Hahn–Banach
extension of `f ∘ u|_S` to `B` with `‖g‖ ≤ η` (`exists_extension_norm_eq`). Then
`f'([(x, s)]) = f(x) + g(s)` is well defined (it kills `(-u s, s)`), has norm `≤ 1`
(`|f(x) + g(s)| ≤ ‖x‖ + η‖s‖`) and extends `f`. For `z` and `δ > 0` take
`z = inl x + inr s` with `‖x‖ + ‖s‖ < ‖z‖ + δ` (`exists_near`) and the single piece
`w₀ = inr s` with weight `c₀ = ‖s‖`: `‖inr s‖ ≤ ‖s‖` and `|f'(inr s)| = |g(s)| ≤ η ‖s‖`. -/
theorem isEtaExt {η : ℝ} (hu1 : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) (hu : ∀ s ∈ S, ‖u s‖ ≤ η * ‖s‖)
    (hη : 0 ≤ η) : IsEtaExt (inlₗᵢ S u hu1) η := by
  sorry

end FiniteDimensional

end Pushout

end NormAttainment.Nuclear.Sim
