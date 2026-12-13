module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Pushouts and `η`-extensions (blueprint §3.3–§3.4)

For a subspace `S ⊆ B` and a linear map `u : B → E` (only `u|_S` matters), the pushout is
`E' = (E ⊕₁ B) / {(-u s, s) : s ∈ S}` (`Pushout S u`), with the maps `inl : E → E'` and
`inr : B → E'`. Real definitions: `pushoutRel`, `Pushout`, `Pushout.inl`, `Pushout.inr`,
`Pushout.inlₗᵢ`.

Leaves: the basic identities and norm estimates, and `Pushout.isEtaExt` (a pushout along `u`
with `‖u|_S‖ ≤ η ≤ 1` is an `η`-extension). Helpers: `mem_pushoutRel`, `mk_eq_mk_iff`,
`mk_eq_zero`, `mk_surjective`, `norm_mk_le`, `inl_add_inr` (`inl x + inr s = [(x, s)]`) and
`eq_of_inl_add_inr_eq` (two representatives of one class differ by a relation).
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
    ‖mk S u z‖ = Metric.infDist z (pushoutRel S u : Set (WithLp 1 (E × B))) :=
  QuotientAddGroup.norm_mk (S := (pushoutRel S u).toAddSubgroup) z

/-- The relations are the pairs `(-u t, t)` with `t ∈ S`. -/
theorem mem_pushoutRel {S : Submodule ℝ B} {u : B →ₗ[ℝ] E} {z : WithLp 1 (E × B)} :
    z ∈ pushoutRel S u ↔ ∃ t ∈ S, WithLp.toLp 1 (-u t, t) = z :=
  Submodule.mem_map

/-- `[z] = [z']` iff `z - z'` is a relation. -/
theorem mk_eq_mk_iff (z z' : WithLp 1 (E × B)) : mk S u z = mk S u z' ↔ z - z' ∈ pushoutRel S u :=
  Submodule.Quotient.eq (pushoutRel S u)

/-- `[z] = 0` iff `z` is a relation. -/
theorem mk_eq_zero (z : WithLp 1 (E × B)) : mk S u z = 0 ↔ z ∈ pushoutRel S u :=
  Submodule.Quotient.mk_eq_zero (pushoutRel S u)

/-- Every class has a representative. -/
theorem mk_surjective : Function.Surjective (mk S u) :=
  (pushoutRel S u).mkQ_surjective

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
  rw [← sub_eq_zero, inr, inl, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ← map_sub, mk_eq_zero, mem_pushoutRel]
  exact ⟨s, hs, by simp [WithLp.ext_iff]⟩

/-- `inl x + inr s = [(x, s)]`. -/
theorem inl_add_inr (x : E) (s : B) : inl S u x + inr S u s = mk S u (WithLp.toLp 1 (x, s)) := by
  rw [inl, inr, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ← map_add]
  congr 1
  simp [WithLp.ext_iff]

/-- Two representatives of the same class differ by a relation:
`[(x, s)] = [(x', s')]` gives `s' - s ∈ S` and `x' = x - u (s' - s)`. -/
theorem eq_of_inl_add_inr_eq {x x' : E} {s s' : B}
    (h : inl S u x + inr S u s = inl S u x' + inr S u s') :
    s' - s ∈ S ∧ x' = x - u (s' - s) := by
  rw [inl_add_inr, inl_add_inr, mk_eq_mk_iff, mem_pushoutRel] at h
  obtain ⟨t, ht, hts⟩ := h
  have h1 := congrArg (fun z => (WithLp.ofLp z).1) hts
  have h2 := congrArg (fun z => (WithLp.ofLp z).2) hts
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at h1 h2
  have h3 : s' - s = -t := by rw [h2]; abel
  refine ⟨h3 ▸ S.neg_mem ht, ?_⟩
  rw [h3, map_neg, sub_neg_eq_add, ← neg_neg (u t), h1]
  abel

/-- Every element is `inl x + inr s`. -/
theorem exists_eq_inl_add_inr (z : Pushout S u) : ∃ x s, z = inl S u x + inr S u s := by
  obtain ⟨m, rfl⟩ := mk_surjective S u z
  exact ⟨m.fst, m.snd, by rw [inl_add_inr]; rfl⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

/-- The quotient map is contractive. -/
theorem norm_mk_le (z : WithLp 1 (E × B)) : ‖mk S u z‖ ≤ ‖z‖ :=
  Submodule.Quotient.norm_mk_le (pushoutRel S u) z

/-- `‖[(x, s)]‖ ≤ ‖x‖ + ‖s‖` (quotient norm and `‖(x, s)‖₁ = ‖x‖ + ‖s‖`). -/
theorem norm_inl_add_inr_le (x : E) (s : B) : ‖inl S u x + inr S u s‖ ≤ ‖x‖ + ‖s‖ := by
  rw [inl_add_inr]
  refine (norm_mk_le S u _).trans_eq ?_
  rw [WithLp.prod_norm_eq_of_L1]
  rfl

/-- Near-optimal representatives: `z = [(x, s)]` with `‖x‖ + ‖s‖ < ‖z‖ + δ`
(`Submodule.Quotient.norm_mk_lt` and `WithLp.prod_norm_eq_of_L1`). -/
theorem exists_near (z : Pushout S u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x s, z = inl S u x + inr S u s ∧ ‖x‖ + ‖s‖ < ‖z‖ + δ := by
  obtain ⟨m, hm, hlt⟩ :=
    Submodule.Quotient.norm_mk_lt (S := pushoutRel S u) (z : WithLp 1 (E × B) ⧸ pushoutRel S u) hδ
  refine ⟨m.fst, m.snd, ?_, ?_⟩
  · rw [inl_add_inr, ← hm]
    rfl
  · rw [← WithLp.prod_norm_eq_of_L1]
    exact hlt

/-- `inl` is isometric when `‖u s‖ ≤ ‖s‖` on `S`:
`‖x - u s‖ + ‖s‖ ≥ ‖x‖ - ‖u s‖ + ‖s‖ ≥ ‖x‖` for every representative `(x - u s, s)`. -/
theorem norm_inl (hu : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) (x : E) : ‖inl S u x‖ = ‖x‖ := by
  refine le_antisymm ?_ (le_of_forall_pos_lt_add fun δ hδ => ?_)
  · simpa using norm_inl_add_inr_le S u x 0
  · obtain ⟨x', s', h, hlt⟩ := exists_near S u (inl S u x) hδ
    obtain ⟨hs', hx'⟩ := eq_of_inl_add_inr_eq S u (s := 0) (by simpa using h)
    rw [sub_zero] at hs' hx'
    calc ‖x‖ = ‖x' + u s'‖ := by rw [hx']; abel_nf
      _ ≤ ‖x'‖ + ‖s'‖ := (norm_add_le _ _).trans (add_le_add le_rfl (hu s' hs'))
      _ < ‖inl S u x‖ + δ := hlt

/-- `inl` as a linear isometry. -/
def inlₗᵢ (hu : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) : E →ₗᵢ[ℝ] Pushout S u :=
  { inl S u with norm_map' := norm_inl S u hu }

@[simp]
theorem inlₗᵢ_apply (hu : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) (x : E) : inlₗᵢ S u hu x = inl S u x := rfl

/-- **Pushouts are `η`-extensions** (blueprint §3.4).

*Proof.* Given `f` with `‖f‖ ≤ 1`, `|f(u s)| ≤ η ‖s‖` on `S`; let `g` be a Hahn–Banach
extension of `f ∘ u|_S` to `B` with `‖g‖ ≤ η` (`exists_extension_norm_eq`). Then
`f'([(x, s)]) = f(x) + g(s)` is well defined (it kills `(-u s, s)`), has norm `≤ 1`
(`|f(x) + g(s)| ≤ ‖x‖ + η‖s‖`) and extends `f`. For `z` and `δ > 0` take
`z = inl x + inr s` with `‖x‖ + ‖s‖ < ‖z‖ + δ` (`exists_near`) and the single piece
`w₀ = inr s` with weight `c₀ = ‖s‖`: `‖inr s‖ ≤ ‖s‖` and `|f'(inr s)| = |g(s)| ≤ η ‖s‖`. -/
theorem isEtaExt {η : ℝ} (hu1 : ∀ s ∈ S, ‖u s‖ ≤ ‖s‖) (hu : ∀ s ∈ S, ‖u s‖ ≤ η * ‖s‖)
    (hη : 0 ≤ η) : IsEtaExt (inlₗᵢ S u hu1) η := by
  intro f hf
  -- the functional `f ∘ u` on `S`, of norm `≤ η`
  let φ : S →ₗ[ℝ] ℝ := f.toLinearMap ∘ₗ u ∘ₗ S.subtype
  have hφ : ∀ s : S, ‖φ s‖ ≤ η * ‖s‖ := fun s =>
    (f.le_opNorm _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hf).trans (hu s s.2)
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq S (φ.mkContinuous η hφ)
  have hgle : ‖g‖ ≤ η := hgn ▸ LinearMap.mkContinuous_norm_le _ hη _
  -- `f'([(x, s)]) = f x + g s`
  let F₀ : WithLp 1 (E × B) →ₗ[ℝ] ℝ :=
    f.toLinearMap ∘ₗ WithLp.fstₗ 1 ℝ E B + g.toLinearMap ∘ₗ WithLp.sndₗ 1 ℝ E B
  have hF₀ : ∀ x s, F₀ (WithLp.toLp 1 (x, s)) = f x + g s := fun x s => rfl
  have hker : pushoutRel S u ≤ LinearMap.ker F₀ := by
    rintro _ ⟨s, hs, rfl⟩
    have := hg ⟨s, hs⟩
    simp only [LinearMap.mkContinuous_apply] at this
    simp [F₀, this, φ]
  let f' : StrongDual ℝ (Pushout S u) :=
    LinearMap.toContinuousLinearMap ((pushoutRel S u).liftQ F₀ hker)
  have hf' : ∀ x s, f' (inl S u x + inr S u s) = f x + g s := fun x s => by
    rw [inl_add_inr]
    exact hF₀ x s
  refine ⟨f', fun x => ?_, fun z δ hδ => ?_⟩
  · simpa using hf' x 0
  · obtain ⟨x, s, rfl, hlt⟩ := exists_near S u z hδ
    refine ⟨x, 1, fun _ => inr S u s, fun _ => ‖s‖, by simp, fun _ => ⟨?_, ?_⟩, ?_⟩
    · simpa using norm_inl_add_inr_le S u 0 s
    · have := hf' 0 s
      simp only [map_zero, zero_add] at this
      rw [this]
      exact (g.le_opNorm s).trans (mul_le_mul_of_nonneg_right hgle (norm_nonneg _))
    · simpa using hlt.le

end FiniteDimensional

end Pushout

end NormAttainment.Nuclear.Sim
