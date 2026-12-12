module

public import NormAttainment.Construction.Records

/-!
# The norming set `V` of atoms (Section 2.2 of the draft)

An atom is a datum `a : Atom 𝕜` (functional `a.f`, assigned interval `a.I`, footprint `a.J`)
in the set `V 𝕜 S`, the union of the finite stages `stage 𝕜 S s`:

* stage `0` (`initialAtoms`): the coordinate functionals `e_j^*` (`coordAtom`, both intervals
  the level of `j`), the initial functionals `v_{ti}`, `t ≥ t₀` (`walshAtom`, both intervals
  `[t, t + 1]`), and the zero functional with any intervals (`J ⊆ I`, `t₀ ≤ I.lo`);
* stage `s + 1`: stage `s`, the record atoms over stage `s` (`recordAtoms`) and the group atoms
  over stage `s` (`groupAtoms`).

**Record atoms** (low:record). `RecordAtomData` describes
`v = ∑_{n ∈ A} α_n w_n Q_n` with `Q_n = D_n^{-1} r_n^{-p_n} ∑_{j ∈ R_n} θ_{nj} d_{nj}`: for each
label `n ∈ A` a record `record n` and the index `blk n` of its block of label `n` (so the block has
`n` entries and `d_{nj}` is the functional of its entry `j`), the parameters `1 ≤ r_n ≤ n`, the
retained entries `R_n ⊆ {0, …, n-1}` with `|R_n| ≤ r_n`, the signs `θ_{nj} = ±1` and the
coefficients `α_n ∈ F₀` with `‖α‖_{4/3} ≤ 1`. The weight is `w_n = s_{K(n)}` (strong rule,
`strong = true`; all used blocks of one root then come from the same record) or `t_{K(n)}` (weak
rule), where `K(n)` is the root of `record n`. The intervals (`RecordAtomData.Admissible`): the
assigned interval contains all retained entry intervals and the footprint and starts at or after
`t₀` and at or before every `τ_n`, `n ∈ A`; the footprint contains the footprints of the
constituent atoms (with nonzero coefficient) of the retained entries. Records used must be
valid over the earlier stage, *including their unused blocks and entries*.

**Group atoms** (low:group). `GroupAtomData` describes `v = c_* ∑_{l ∈ s} α_l v_l` for earlier
atoms `v_l` with strictly successive footprints (in the order of the indices `l ∈ s ⊆ ℕ`),
nonzero `α_l ∈ F₀` with `‖α‖_{q'} ≤ 1`. The footprint contains the children's footprints, the
assigned interval contains the footprint, starts at or after `t₀` and satisfies (low:left),
written as `|α_l| ≤ exp (t₀ - min I_v)` for all `l`.

**Deviations from the draft** (all harmless, see `PLAN.md`): footprints are only required to
*contain* the hull of the constituents' footprints (the draft: equal to it), and records, labels
and retained entries are not required to be nonzero ("omit zero entries / inactive labels").
Each such atom has the same functional as an atom of the draft and larger intervals, and every
statement of Section 2 only gets weaker for larger intervals. Conversely every atom of the draft
is an element of `V`.

**Induction on the height of atoms** is `V_induction`; the operations applied to atoms of `V`
give atoms of `V` (`recordAtoms_V_subset`, `groupAtoms_V_subset`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable (𝕜 : Type*) [RCLike 𝕜] (S : Setup)

/-! ### Initial atoms -/

/-- The coordinate functional `e_j^*`, with both intervals the level of `j`. -/
def coordAtom (j : ℕ) : Atom 𝕜 :=
  ⟨Finsupp.single j 1, .single (lev S.t₀ j), .single (lev S.t₀ j)⟩

/-- The initial functional `v_{ti}`, with both intervals `[t, t + 1]`. -/
def walshAtom (t : ℕ) (i : Fin (8 * 4 ^ t)) : Atom 𝕜 :=
  ⟨walshFun S t i, .pairOf t, .pairOf t⟩

/-- The initial atoms: coordinate functionals, the functionals `v_{ti}` for `t ≥ t₀`, and the
zero functional with any intervals. -/
def initialAtoms : Set (Atom 𝕜) :=
  Set.range (coordAtom 𝕜 S) ∪ {a | ∃ t i, S.t₀ ≤ t ∧ a = walshAtom 𝕜 S t i} ∪
    {a | a.f = 0 ∧ a.J ⊆ a.I ∧ S.t₀ ≤ a.I.lo}

/-! ### Record atoms -/

/-- The data of a record atom `v = ∑_{n ∈ A} α_n w_n Q_n` (low:record). -/
structure RecordAtomData where
  /-- `true` for the strong rule (`w_n = s_{K(n)}`), `false` for the weak rule
  (`w_n = t_{K(n)}`). -/
  strong : Bool
  /-- The labels. -/
  A : Finset ℕ
  /-- The record providing the block of label `n`. -/
  record : ℕ → Record 𝕜
  /-- The index of the block of label `n` in `record n`. -/
  blk : ℕ → ℕ
  /-- The parameter `r_n`. -/
  r : ℕ → ℕ
  /-- The retained entries `R_n` (indices in the block). -/
  R : ℕ → Finset ℕ
  /-- The signs `θ_{nj} = ±1`. -/
  θ : ℕ → ℕ → 𝕜
  /-- The coefficients `α_n`. -/
  α : ℕ → 𝕜

/-- The data of a group atom `v = c_* ∑_{l ∈ s} α_l v_l` (low:group). -/
structure GroupAtomData where
  /-- The indices of the children; footprints are successive in this order. -/
  s : Finset ℕ
  /-- The coefficients. -/
  α : ℕ → 𝕜
  /-- The children. -/
  ch : ℕ → Atom 𝕜

variable {𝕜}

namespace RecordAtomData

variable (D : RecordAtomData 𝕜)

/-- Entry `j` of the block of label `n`. -/
def entry (n j : ℕ) : Entry 𝕜 := (D.record n).entry (D.blk n) j

/-- The weight `w_n`: `s_{K(n)}` under the strong rule, `t_{K(n)}` under the weak rule. -/
def weight (n : ℕ) : ℝ := if D.strong then sL (D.record n).root else tL (D.record n).root

/-- The block functional `Q_n = D_n^{-1} r_n^{-p_n} ∑_{j ∈ R_n} θ_{nj} d_{nj}`. -/
def Q (n : ℕ) : ℕ →₀ 𝕜 :=
  ((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ D.R n, D.θ n j • (D.entry n j).d

/-- The functional `∑_{n ∈ A} α_n w_n Q_n`. -/
def f : ℕ →₀ 𝕜 := ∑ n ∈ D.A, (D.α n * (D.weight n : 𝕜)) • D.Q n

/-- The rules of (low:record) relative to the set `T` of earlier atoms. -/
structure Valid (T : Set (Atom 𝕜)) : Prop where
  record_valid : ∀ n ∈ D.A, (D.record n).Valid S T
  blk_lt : ∀ n ∈ D.A, D.blk n < (D.record n).root
  label_eq : ∀ n ∈ D.A, (D.record n).label S (D.blk n) = n
  strong_rule : D.strong = true → ∀ n ∈ D.A, ∀ n' ∈ D.A,
    (D.record n).root = (D.record n').root → D.record n = D.record n'
  r_pos : ∀ n ∈ D.A, 1 ≤ D.r n
  r_le : ∀ n ∈ D.A, D.r n ≤ n
  R_sub : ∀ n ∈ D.A, D.R n ⊆ Finset.range n
  card_R : ∀ n ∈ D.A, (D.R n).card ≤ D.r n
  θ_sign : ∀ n ∈ D.A, ∀ j ∈ D.R n, D.θ n j = 1 ∨ D.θ n j = -1
  α_mem : ∀ n ∈ D.A, D.α n ∈ F₀ 𝕜 S
  α_norm : ∑ n ∈ D.A, ‖D.α n‖ ^ (4 / 3 : ℝ) ≤ 1

/-- The admissible assigned intervals `I` and footprints `J` of the record atom. -/
structure Admissible (I J : LevelInterval) : Prop where
  J_sub : J ⊆ I
  t₀_le : S.t₀ ≤ I.lo
  entry_sub : ∀ n ∈ D.A, ∀ j ∈ D.R n, (D.entry n j).I ⊆ I
  footprint_sub : ∀ n ∈ D.A, ∀ j ∈ D.R n, ∀ k, (D.entry n j).coef k ≠ 0 →
    ((D.entry n j).atom k).J ⊆ J
  lo_le_tauN : ∀ n ∈ D.A, I.lo ≤ tauN n

variable {D}

theorem Valid.mono {T T' : Set (Atom 𝕜)} (hT : T ⊆ T') (h : D.Valid S T) : D.Valid S T' :=
  { h with record_valid := fun n hn => (h.record_valid n hn).mono hT }

end RecordAtomData

namespace GroupAtomData

variable (G : GroupAtomData 𝕜)

/-- The functional `c_* ∑_{l ∈ s} α_l v_l`. -/
def f : ℕ →₀ 𝕜 := ((cStar : ℝ) : 𝕜) • ∑ l ∈ G.s, G.α l • (G.ch l).f

/-- The rules of (low:group) relative to the set `T` of earlier atoms. -/
structure Valid (T : Set (Atom 𝕜)) : Prop where
  ch_mem : ∀ l ∈ G.s, G.ch l ∈ T
  α_mem : ∀ l ∈ G.s, G.α l ∈ F₀ 𝕜 S
  α_ne : ∀ l ∈ G.s, G.α l ≠ 0
  α_norm : ∑ l ∈ G.s, ‖G.α l‖ ^ qDual ≤ 1
  successive : ∀ l ∈ G.s, ∀ l' ∈ G.s, l < l' → (G.ch l).J.Precedes (G.ch l').J

/-- The admissible assigned intervals `I` and footprints `J` of the group atom; `left` is
(low:left): `min I_v ≤ t₀ + log (1 / max_l |α_l|)`. -/
structure Admissible (I J : LevelInterval) : Prop where
  J_sub : J ⊆ I
  t₀_le : S.t₀ ≤ I.lo
  footprint_sub : ∀ l ∈ G.s, (G.ch l).J ⊆ J
  left : ∀ l ∈ G.s, ‖G.α l‖ ≤ Real.exp ((S.t₀ : ℝ) - I.lo)

variable {G}

theorem Valid.mono {T T' : Set (Atom 𝕜)} (hT : T ⊆ T') (h : G.Valid S T) : G.Valid S T' :=
  { h with ch_mem := fun l hl => hT (h.ch_mem l hl) }

end GroupAtomData

/-- The record atoms over the set `T` of earlier atoms. -/
def recordAtoms (T : Set (Atom 𝕜)) : Set (Atom 𝕜) :=
  {a | ∃ D : RecordAtomData 𝕜, D.Valid S T ∧ a.f = D.f ∧ D.Admissible S a.I a.J}

/-- The group atoms over the set `T` of earlier atoms. -/
def groupAtoms (T : Set (Atom 𝕜)) : Set (Atom 𝕜) :=
  {a | ∃ G : GroupAtomData 𝕜, G.Valid S T ∧ a.f = G.f ∧ G.Admissible S a.I a.J}

variable (𝕜)

/-- The stages of the construction. -/
def stage : ℕ → Set (Atom 𝕜)
  | 0 => initialAtoms 𝕜 S
  | s + 1 => stage s ∪ recordAtoms S (stage s) ∪ groupAtoms S (stage s)

/-- **The norming set `V`**: the union of all finite stages. -/
def V : Set (Atom 𝕜) := ⋃ s, stage 𝕜 S s

variable {𝕜 S}

theorem recordAtoms_mono {T T' : Set (Atom 𝕜)} (hT : T ⊆ T') :
    recordAtoms S T ⊆ recordAtoms S T' := by
  rintro a ⟨D, hD, hf, hI⟩; exact ⟨D, hD.mono S hT, hf, hI⟩

theorem groupAtoms_mono {T T' : Set (Atom 𝕜)} (hT : T ⊆ T') :
    groupAtoms S T ⊆ groupAtoms S T' := by
  rintro a ⟨G, hG, hf, hI⟩; exact ⟨G, hG.mono S hT, hf, hI⟩

theorem stage_succ (s : ℕ) :
    stage 𝕜 S (s + 1) = stage 𝕜 S s ∪ recordAtoms S (stage 𝕜 S s) ∪ groupAtoms S (stage 𝕜 S s) :=
  rfl

theorem stage_subset_succ (s : ℕ) : stage 𝕜 S s ⊆ stage 𝕜 S (s + 1) := fun _ h =>
  Or.inl (Or.inl h)

theorem stage_mono : Monotone (stage 𝕜 S) := monotone_nat_of_le_succ stage_subset_succ

theorem stage_subset_V (s : ℕ) : stage 𝕜 S s ⊆ V 𝕜 S := Set.subset_iUnion (stage 𝕜 S) s

theorem mem_V_iff {a : Atom 𝕜} : a ∈ V 𝕜 S ↔ ∃ s, a ∈ stage 𝕜 S s := Set.mem_iUnion

theorem initialAtoms_subset_V : initialAtoms 𝕜 S ⊆ V 𝕜 S := stage_subset_V 0

theorem recordAtoms_stage_subset (s : ℕ) : recordAtoms S (stage 𝕜 S s) ⊆ V 𝕜 S :=
  fun _ h => stage_subset_V (s + 1) (Or.inl (Or.inr h))

theorem groupAtoms_stage_subset (s : ℕ) : groupAtoms S (stage 𝕜 S s) ⊆ V 𝕜 S :=
  fun _ h => stage_subset_V (s + 1) (Or.inr h)

theorem coordAtom_mem_V (j : ℕ) : coordAtom 𝕜 S j ∈ V 𝕜 S :=
  initialAtoms_subset_V (Or.inl (Or.inl ⟨j, rfl⟩))

theorem walshAtom_mem_V {t : ℕ} (ht : S.t₀ ≤ t) (i : Fin (8 * 4 ^ t)) :
    walshAtom 𝕜 S t i ∈ V 𝕜 S :=
  initialAtoms_subset_V (Or.inl (Or.inr ⟨t, i, ht, rfl⟩))

theorem zero_atom_mem_V {I J : LevelInterval} (hJ : J ⊆ I) (hI : S.t₀ ≤ I.lo) :
    (⟨0, I, J⟩ : Atom 𝕜) ∈ V 𝕜 S :=
  initialAtoms_subset_V (Or.inr ⟨rfl, hJ, hI⟩)

/-- **Induction on the height of atoms.** A property holding for initial atoms, and for record
and group atoms over any set of atoms of `V` on which it holds, holds for all atoms. -/
theorem V_induction {P : Atom 𝕜 → Prop} (initial : ∀ a ∈ initialAtoms 𝕜 S, P a)
    (record : ∀ T ⊆ V 𝕜 S, (∀ b ∈ T, P b) → ∀ a ∈ recordAtoms S T, P a)
    (group : ∀ T ⊆ V 𝕜 S, (∀ b ∈ T, P b) → ∀ a ∈ groupAtoms S T, P a) :
    ∀ a ∈ V 𝕜 S, P a := by
  have key : ∀ s, ∀ a ∈ stage 𝕜 S s, P a := by
    intro s
    induction s with
    | zero => exact initial
    | succ s ih =>
      rintro a ((ha | ha) | ha)
      · exact ih a ha
      · exact record _ (stage_subset_V s) ih a ha
      · exact group _ (stage_subset_V s) ih a ha
  intro a ha
  obtain ⟨s, hs⟩ := mem_V_iff.1 ha
  exact key s a hs

/-- Finitely many atoms lie in a common stage. -/
theorem exists_stage_of_finite {U : Set (Atom 𝕜)} (hU : U.Finite) (hUV : U ⊆ V 𝕜 S) :
    ∃ s, U ⊆ stage 𝕜 S s := by
  induction U, hU using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a U _ _ ih =>
    obtain ⟨s, hs⟩ := ih (fun b hb => hUV (Set.mem_insert_of_mem a hb))
    obtain ⟨s', hs'⟩ := mem_V_iff.1 (hUV (Set.mem_insert a U))
    refine ⟨max s s', Set.insert_subset_iff.2 ⟨stage_mono (le_max_right _ _) hs', ?_⟩⟩
    exact hs.trans (stage_mono (le_max_left _ _))

/-- The atoms with nonzero coefficient used in the entries of a record. -/
def Record.usedAtoms (ρ : Record 𝕜) : Set (Atom 𝕜) :=
  {a | ∃ e ∈ ρ.entries, ∃ k, e.coef k ≠ 0 ∧ e.atom k = a}

theorem Record.usedAtoms_finite (ρ : Record 𝕜) : ρ.usedAtoms.Finite := by
  refine Set.Finite.subset (s := {a | a ∈ ρ.entries.flatMap fun e => [e.atom 0, e.atom 1]})
    (List.finite_toSet _) ?_
  rintro a ⟨e, he, k, -, rfl⟩
  simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨e, he, by fin_cases k <;> simp⟩

theorem Record.Valid.usedAtoms_subset {T : Set (Atom 𝕜)} {ρ : Record 𝕜} (h : ρ.Valid S T) :
    ρ.usedAtoms ⊆ T := by
  rintro a ⟨e, he, k, hk, rfl⟩; exact (h.entry_valid e he).atom_mem k hk

theorem Record.Valid.of_usedAtoms_subset {T T' : Set (Atom 𝕜)} {ρ : Record 𝕜} (h : ρ.Valid S T)
    (hT' : ρ.usedAtoms ⊆ T') : ρ.Valid S T' :=
  { h with
    entry_valid := fun e he =>
      { h.entry_valid e he with atom_mem := fun k hk => hT' ⟨e, he, k, hk, rfl⟩ } }

/-- The record atoms over `V` are atoms. -/
theorem recordAtoms_V_subset : recordAtoms S (V 𝕜 S) ⊆ V 𝕜 S := by
  rintro a ⟨D, hD, hf, hI⟩
  let U : Set (Atom 𝕜) := ⋃ n ∈ D.A, (D.record n).usedAtoms
  have hUfin : U.Finite := Set.Finite.biUnion D.A.finite_toSet fun n _ => (D.record n).usedAtoms_finite
  have hUV : U ⊆ V 𝕜 S := Set.iUnion₂_subset fun n hn => (hD.record_valid n hn).usedAtoms_subset
  obtain ⟨s, hs⟩ := exists_stage_of_finite hUfin hUV
  have hD' : D.Valid S (stage 𝕜 S s) :=
    { hD with
      record_valid := fun n hn => (hD.record_valid n hn).of_usedAtoms_subset
        ((Set.subset_biUnion_of_mem (u := fun n => (D.record n).usedAtoms) hn).trans hs) }
  exact recordAtoms_stage_subset s ⟨D, hD', hf, hI⟩

/-- The group atoms over `V` are atoms. -/
theorem groupAtoms_V_subset : groupAtoms S (V 𝕜 S) ⊆ V 𝕜 S := by
  rintro a ⟨G, hG, hf, hI⟩
  have hUfin : (G.ch '' ↑G.s).Finite := G.s.finite_toSet.image _
  have hUV : G.ch '' ↑G.s ⊆ V 𝕜 S := by
    rintro b ⟨l, hl, rfl⟩; exact hG.ch_mem l hl
  obtain ⟨s, hs⟩ := exists_stage_of_finite hUfin hUV
  have hG' : G.Valid S (stage 𝕜 S s) :=
    { hG with ch_mem := fun l hl => hs ⟨l, hl, rfl⟩ }
  exact groupAtoms_stage_subset s ⟨G, hG', hf, hI⟩

end NormAttainment.Construction
