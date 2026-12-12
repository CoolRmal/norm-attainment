module

public import NormAttainment.Construction.AtomBounds

/-!
# The space `X` (Section 2.2 of the draft)

`X` is the completion of the finitely supported vectors for `‖x‖ = sup_{v ∈ V} |v(x)|`. We
realise it concretely inside `ℓ^∞(V)`: `ιℓ x = (v(x))_{v ∈ V}` (bounded by `‖x‖_{ℓ¹}` since
`|v(e_j)| ≤ 1`), and `X = Space 𝕜 S` is the closure of the range of `ιℓ`, a closed subspace of a
Banach space. When `𝕜 : Type u`, `Space 𝕜 S : Type u`.

* `ι : (ℕ →₀ 𝕜) →ₗ[𝕜] Space 𝕜 S`, injective with dense range; `‖ι x‖ = sup_{v ∈ V} |v(x)|`.
* `atomEval a`: an atom `a ∈ V` as a functional of norm at most `1` on `X` (the coordinate of
  `ℓ^∞(V)` at `a`); `‖y‖ = sup_a |atomEval a y|` for all `y ∈ X`.
* `toDual f`: the functional `∑_j f_j e_j^*` extending `x ↦ pair f x`; for atoms
  `toDual a.f = atomEval a`, so atoms extend to functionals of norm at most `1`.
* `X` is complete, separable and infinite-dimensional; `e_j` and `u_{ti}` lie in the unit ball.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace NormAttainment.Construction

variable (𝕜 : Type*) [RCLike 𝕜] (S : Setup)

/-- The space `ℓ^∞(V)`. -/
abbrev Linf := lp (fun _ : ↥(V 𝕜 S) => 𝕜) ∞

/-- The finitely supported vectors in `ℓ^∞(V)`: `x ↦ (v(x))_{v ∈ V}`. -/
def ιℓ : (ℕ →₀ 𝕜) →ₗ[𝕜] Linf 𝕜 S where
  toFun x := ⟨fun v => pair v.1.f x, memℓp_infty_iff.2 ⟨∑ j ∈ x.support, ‖x j‖, by
    rintro _ ⟨v, rfl⟩; exact norm_pair_le_sum S v.2 x⟩⟩
  map_add' x y := lp.ext (funext fun v => pair_add_right _ _ _)
  map_smul' c x := lp.ext (funext fun v => pair_smul_right _ _ _)

/-- The closure in `ℓ^∞(V)` of the finitely supported vectors, as a submodule. -/
def spaceSubmodule : Submodule 𝕜 (Linf 𝕜 S) := (LinearMap.range (ιℓ 𝕜 S)).topologicalClosure

/-- **The space `X`**: the closure in `ℓ^∞(V)` of the finitely supported vectors. -/
def Space : Type _ := ↥(spaceSubmodule 𝕜 S)

instance : NormedAddCommGroup (Space 𝕜 S) :=
  inferInstanceAs (NormedAddCommGroup ↥(spaceSubmodule 𝕜 S))

instance : NormedSpace 𝕜 (Space 𝕜 S) := inferInstanceAs (NormedSpace 𝕜 ↥(spaceSubmodule 𝕜 S))

instance : CompleteSpace (Space 𝕜 S) :=
  inferInstanceAs (CompleteSpace ↥(LinearMap.range (ιℓ 𝕜 S)).topologicalClosure)

/-- The inclusion of `X` into `ℓ^∞(V)`. -/
def Space.val : Space 𝕜 S →L[𝕜] Linf 𝕜 S := (spaceSubmodule 𝕜 S).subtypeL

/-- The finitely supported vectors as elements of `X`. -/
def ι : (ℕ →₀ 𝕜) →ₗ[𝕜] Space 𝕜 S :=
  (ιℓ 𝕜 S).codRestrict (spaceSubmodule 𝕜 S) fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)

/-- An atom as a functional on `X`: the coordinate of `ℓ^∞(V)` at the atom. -/
def atomEval (a : ↥(V 𝕜 S)) : StrongDual 𝕜 (Space 𝕜 S) :=
  (lp.evalCLM 𝕜 (fun _ : ↥(V 𝕜 S) => 𝕜) ∞ a).comp (Space.val 𝕜 S)

/-- The coordinate functional `e_j^*` on `X`. -/
def coordFun (j : ℕ) : StrongDual 𝕜 (Space 𝕜 S) :=
  atomEval 𝕜 S ⟨coordAtom 𝕜 S j, coordAtom_mem_V j⟩

/-- The functional `∑_j f_j e_j^*` on `X`, extending `x ↦ pair f x` (`toDual_ι`). -/
def toDual : (ℕ →₀ 𝕜) →ₗ[𝕜] StrongDual 𝕜 (Space 𝕜 S) :=
  Finsupp.linearCombination 𝕜 (coordFun 𝕜 S)

variable {𝕜 S}

@[simp] theorem val_ι (x : ℕ →₀ 𝕜) : Space.val 𝕜 S (ι 𝕜 S x) = ιℓ 𝕜 S x := rfl

theorem norm_val (y : Space 𝕜 S) : ‖Space.val 𝕜 S y‖ = ‖y‖ := rfl

theorem val_injective : Function.Injective (Space.val 𝕜 S) := Subtype.val_injective

theorem val_mem_closure (y : Space 𝕜 S) :
    Space.val 𝕜 S y ∈ closure (Set.range (ιℓ 𝕜 S)) := (show ↥(spaceSubmodule 𝕜 S) from y).2

theorem ιℓ_apply (x : ℕ →₀ 𝕜) (v : ↥(V 𝕜 S)) : (ιℓ 𝕜 S x : Linf 𝕜 S) v = pair v.1.f x := rfl

theorem atomEval_apply (a : ↥(V 𝕜 S)) (y : Space 𝕜 S) :
    atomEval 𝕜 S a y = Space.val 𝕜 S y a :=
  rfl

@[simp] theorem atomEval_ι (a : ↥(V 𝕜 S)) (x : ℕ →₀ 𝕜) :
    atomEval 𝕜 S a (ι 𝕜 S x) = pair a.1.f x := rfl

@[simp] theorem coordFun_ι (j : ℕ) (x : ℕ →₀ 𝕜) : coordFun 𝕜 S j (ι 𝕜 S x) = x j := by
  simp [coordFun, coordAtom]

/-! ### The norm -/

theorem norm_eq_iSup (y : Space 𝕜 S) : ‖y‖ = ⨆ a, ‖atomEval 𝕜 S a y‖ :=
  lp.norm_eq_ciSup (Space.val 𝕜 S y)

theorem norm_atomEval_apply_le (a : ↥(V 𝕜 S)) (y : Space 𝕜 S) : ‖atomEval 𝕜 S a y‖ ≤ ‖y‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (Space.val 𝕜 S y) a

theorem norm_le_of_forall {y : Space 𝕜 S} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, ‖atomEval 𝕜 S a y‖ ≤ C) : ‖y‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

theorem norm_atomEval_le (a : ↥(V 𝕜 S)) : ‖atomEval 𝕜 S a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_atomEval_apply_le a y

/-- `‖x‖ = sup_{v ∈ V} |v(x)|` for finitely supported `x`. -/
theorem norm_ι (x : ℕ →₀ 𝕜) : ‖ι 𝕜 S x‖ = ⨆ v : ↥(V 𝕜 S), ‖pair v.1.f x‖ :=
  norm_eq_iSup _

theorem norm_pair_le_norm_ι {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (x : ℕ →₀ 𝕜) :
    ‖pair a.f x‖ ≤ ‖ι 𝕜 S x‖ :=
  norm_atomEval_apply_le ⟨a, ha⟩ (ι 𝕜 S x)

theorem norm_ι_le {x : ℕ →₀ 𝕜} {C : ℝ} (hC : 0 ≤ C) (h : ∀ a ∈ V 𝕜 S, ‖pair a.f x‖ ≤ C) :
    ‖ι 𝕜 S x‖ ≤ C :=
  norm_le_of_forall hC fun a => h a.1 a.2

theorem norm_ι_le_sum (x : ℕ →₀ 𝕜) : ‖ι 𝕜 S x‖ ≤ ∑ j ∈ x.support, ‖x j‖ :=
  norm_ι_le (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun _ ha => norm_pair_le_sum S ha x

/-- `|x_j| ≤ ‖x‖`. -/
theorem norm_apply_le_norm_ι (x : ℕ →₀ 𝕜) (j : ℕ) : ‖x j‖ ≤ ‖ι 𝕜 S x‖ := by
  have := norm_pair_le_norm_ι (S := S) (coordAtom_mem_V j) x
  simpa [coordAtom] using this

/-- The unit vectors `e_j` have norm one. -/
theorem norm_ι_single (j : ℕ) : ‖ι 𝕜 S (Finsupp.single j 1)‖ = 1 := by
  refine le_antisymm (norm_ι_le zero_le_one fun a ha => ?_) ?_
  · rw [pair_single_right, mul_one]; exact norm_apply_le_one S ha j
  · simpa using norm_apply_le_norm_ι (S := S) (Finsupp.single j (1 : 𝕜)) j

/-- The initial vectors `u_{ti}` lie in the unit ball. -/
theorem norm_ι_walshVec_le_one {t : ℕ} (ht : S.t₀ ≤ t) (i : Fin (8 * 4 ^ t)) :
    ‖ι 𝕜 S (walshVec S t i)‖ ≤ 1 :=
  norm_ι_le zero_le_one fun _ ha => norm_pair_walshVec_le_one S ha ht i

/-! ### Density, injectivity, separability, dimension -/

theorem ι_injective : Function.Injective (ι 𝕜 S) := by
  intro x y h
  ext j
  have := congrArg (coordFun 𝕜 S j) h
  simpa using this

theorem isometry_val : Isometry (Space.val 𝕜 S) :=
  Isometry.of_dist_eq fun y y' => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; rfl

theorem denseRange_ι : DenseRange (ι 𝕜 S) := by
  intro y
  rw [isometry_val.isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Set.range_comp]
  exact val_mem_closure y

theorem isSeparable_range_ιℓ :
    TopologicalSpace.IsSeparable (LinearMap.range (ιℓ 𝕜 S) : Set (Linf 𝕜 S)) := by
  have hC : TopologicalSpace.IsSeparable
      (Submodule.span 𝕜 (Set.range fun j => ιℓ 𝕜 S (Finsupp.single j 1)) : Set (Linf 𝕜 S)) :=
    (Set.countable_range _).isSeparable.span
  refine hC.mono ?_
  rintro _ ⟨x, rfl⟩
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single j a =>
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

instance : TopologicalSpace.SeparableSpace (Space 𝕜 S) := by
  have h : TopologicalSpace.IsSeparable (spaceSubmodule 𝕜 S : Set (Linf 𝕜 S)) := by
    rw [spaceSubmodule, Submodule.topologicalClosure_coe]
    exact isSeparable_range_ιℓ.closure
  exact h.separableSpace

theorem linearIndependent_ι_single :
    LinearIndependent 𝕜 fun j : ℕ => ι 𝕜 S (Finsupp.single j 1) :=
  (Finsupp.linearIndependent_single_one 𝕜 ℕ).map' (ι 𝕜 S) (LinearMap.ker_eq_bot.2 ι_injective)

theorem not_finiteDimensional : ¬ FiniteDimensional 𝕜 (Space 𝕜 S) := fun _ =>
  Module.Finite.not_linearIndependent_of_infinite (R := 𝕜) _
    (linearIndependent_ι_single (S := S))

/-! ### Atoms and finitely supported functionals on `X` -/

@[simp] theorem toDual_ι (f x : ℕ →₀ 𝕜) : toDual 𝕜 S f (ι 𝕜 S x) = pair f x := by
  rw [toDual, Finsupp.linearCombination_apply, Finsupp.sum, pair_eq_sum_of_subset_left f x
    subset_rfl]
  simp

theorem ext_ι {g₁ g₂ : StrongDual 𝕜 (Space 𝕜 S)} (h : ∀ x, g₁ (ι 𝕜 S x) = g₂ (ι 𝕜 S x)) :
    g₁ = g₂ :=
  ContinuousLinearMap.ext (congrFun (denseRange_ι.equalizer g₁.continuous g₂.continuous
    (funext h)))

/-- An atom, as a functional on `X`, is the extension of its pairing. -/
theorem toDual_eq_atomEval {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) :
    toDual 𝕜 S a.f = atomEval 𝕜 S ⟨a, ha⟩ :=
  ext_ι fun x => by simp

/-- **Atoms extend to functionals of norm at most `1`.** -/
theorem norm_toDual_le_one {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) : ‖toDual 𝕜 S a.f‖ ≤ 1 := by
  rw [toDual_eq_atomEval ha]; exact norm_atomEval_le _

theorem coordFun_eq_toDual (j : ℕ) : coordFun 𝕜 S j = toDual 𝕜 S (Finsupp.single j 1) :=
  ext_ι fun x => by simp

/-! ### The atoms as a countable norming set -/

variable (𝕜 S) in
/-- **The set of atoms is countable**: an atom is determined by its two intervals and its array
of coefficients, which lie in the countable field `F₀`. -/
theorem countable_V : (V 𝕜 S).Countable := by
  refine Set.MapsTo.countable_of_injOn
    (Set.mapsTo_univ (fun a : Atom 𝕜 => (arrayToF₀ S a.f, a.I, a.J)) _) ?_ Set.countable_univ
  intro a ha b hb hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨hf, hI, hJ⟩ := hab
  have hf' : a.f = b.f := by
    rw [← arrayOfF₀_arrayToF₀ S (mem_F₀_of_mem_V S ha), hf,
      arrayOfF₀_arrayToF₀ S (mem_F₀_of_mem_V S hb)]
  cases a
  cases b
  simp only at hf' hI hJ
  subst hf' hI hJ
  rfl

instance : Countable ↥(V 𝕜 S) := (countable_V 𝕜 S).to_subtype

instance : Nonempty ↥(V 𝕜 S) := ⟨⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩⟩

/-- **The atoms norm `X`**: `‖y‖ = sup_v |v(y)|`, so some atom is within `ε` of the norm. -/
theorem exists_atomEval_norming (y : Space 𝕜 S) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ↥(V 𝕜 S), ‖y‖ - ε < ‖atomEval 𝕜 S a y‖ :=
  exists_lt_of_lt_ciSup (by rw [← norm_eq_iSup]; linarith)

/-- The space is complete. -/
example : CompleteSpace (Space 𝕜 S) := inferInstance

universe u in
/-- The space lives in the universe of the scalar field. -/
example (𝕜 : Type u) [RCLike 𝕜] (S : Setup) : Type u := Space 𝕜 S

end NormAttainment.Construction
