module

public import NormAttainment.Construction.Levels

/-!
# Records, formal prefixes and the code on prefixes

This file contains everything about records that does not depend on the norming set itself.

* `Atom 𝕜`: the *data* of a candidate atom: a finitely supported functional `f`, its assigned
  interval `I` and its footprint `J`. The norming set `V` of the draft (`Construction/Atoms.lean`)
  is a set of such data; "the representation and both intervals are part of the atom".
* `Entry 𝕜`: an entry `(I, x, d)` of a record, with `d = ∑ k, coef k • (atom k).f` given by its
  representation as a combination of (at most) two earlier atoms. Terms with zero coefficient are
  omitted: their `atom` is irrelevant.
* `Record 𝕜`: a root `L` and the list of its blocks, each a list of entries.
* `Prefix 𝕜`: a *formal* prefix: a root and a list of blocks of formal entries `(I, x, d)` (only
  the interval and the two arrays of each entry enter the code).
* `code S P`: the injective code `σ` on formal prefixes over `F₀`, defined before atoms. It is a
  block label larger than every number of `P` (root, block lengths, right endpoints) and `τ` of
  it is at least every right endpoint of `P` (`bound_lt_code`, `bound_le_tauN_code`).
* `Entry.Valid S T e`, `Record.Valid S T ρ`: the rules of the record operation, relative to a
  set `T` of earlier atoms. In a valid record block `k` has length `ρ.label S k`, the code of the
  prefix before it; this length is the label of the block.
* `rootOf 𝕜 S n`: the root `K(n)` determined by a used block label `n`.

The main consequence of injectivity is `Record.Valid.prefixAt_eq_of_label_eq`: a used block label
determines the root and the entire preceding prefix (entry intervals and arrays).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The data of a candidate atom: a finitely supported functional `f` (the pairing with vectors
is `pair`), its *assigned interval* `I` and its *footprint* `J`. Only the elements of the norming
set `V` (`Construction/Atoms.lean`) are atoms in the sense of the draft. -/
structure Atom where
  /-- The functional, as an array of coefficients. -/
  f : ℕ →₀ 𝕜
  /-- The assigned interval `I_v`. -/
  I : LevelInterval
  /-- The footprint `J(v)`. -/
  J : LevelInterval

instance : Inhabited (Atom 𝕜) := ⟨⟨0, default, default⟩⟩

/-- An entry `(I, x, d)` of a record: an interval `I`, a vector `x` supported in it, and a
functional `d = ∑ k, coef k • (atom k).f`, a combination of at most two earlier atoms; terms with
zero coefficient are omitted (their `atom` is irrelevant). -/
structure Entry where
  /-- The entry interval. -/
  I : LevelInterval
  /-- The vector of the entry. -/
  x : ℕ →₀ 𝕜
  /-- The two coefficients of the functional of the entry. -/
  coef : Fin 2 → 𝕜
  /-- The two constituent atoms of the functional of the entry. -/
  atom : Fin 2 → Atom 𝕜

/-- The formal data of an entry entering the code: its interval and its two arrays. -/
structure FormalEntry where
  I : LevelInterval
  x : ℕ →₀ 𝕜
  d : ℕ →₀ 𝕜

/-- A formal prefix: a root and a list of blocks of formal entries. -/
abbrev Prefix := ℕ × List (List (FormalEntry 𝕜))

/-- A record: a root `L` and its blocks (lists of entries). In a valid record (`Record.Valid`)
there are `L` blocks and block `k` has length `ρ.label S k`. -/
structure Record where
  /-- The root `L`. -/
  root : ℕ
  /-- The blocks. -/
  blocks : List (List (Entry 𝕜))

variable {𝕜}

namespace Entry

/-- The functional `d = ∑ k, coef k • (atom k).f` of the entry. -/
def d (e : Entry 𝕜) : ℕ →₀ 𝕜 := ∑ k, e.coef k • (e.atom k).f

instance : Inhabited (Entry 𝕜) := ⟨⟨default, 0, 0, fun _ => default⟩⟩

theorem d_eq (e : Entry 𝕜) : e.d = e.coef 0 • (e.atom 0).f + e.coef 1 • (e.atom 1).f := by
  simp [d, Fin.sum_univ_two]

@[simp] theorem default_d : (default : Entry 𝕜).d = 0 := by
  simp [d, default]

@[simp] theorem default_x : (default : Entry 𝕜).x = 0 := rfl

/-- The formal data of the entry. -/
def formal (e : Entry 𝕜) : FormalEntry 𝕜 := ⟨e.I, e.x, e.d⟩

end Entry

namespace Record

/-- Block `k` (empty if `k` is out of range). -/
def block (ρ : Record 𝕜) (k : ℕ) : List (Entry 𝕜) := ρ.blocks.getD k []

/-- Entry `j` of block `k` (the default entry, with zero arrays, if out of range). -/
def entry (ρ : Record 𝕜) (k j : ℕ) : Entry 𝕜 := (ρ.block k).getD j default

/-- All entries of the record, in order. -/
def entries (ρ : Record 𝕜) : List (Entry 𝕜) := ρ.blocks.flatten

/-- The formal prefix before block `k`: the root and the formal data of the blocks
`0, …, k - 1`. -/
def prefixAt (ρ : Record 𝕜) (k : ℕ) : Prefix 𝕜 :=
  (ρ.root, (ρ.blocks.take k).map (List.map Entry.formal))

theorem entry_mem_entries {ρ : Record 𝕜} {k j : ℕ} (hk : k < ρ.blocks.length)
    (hj : j < (ρ.block k).length) : ρ.entry k j ∈ ρ.entries := by
  unfold entry entries
  rw [List.getD_eq_getElem _ _ hj]
  refine List.mem_flatten.2 ⟨ρ.block k, ?_, List.getElem_mem hj⟩
  unfold block
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem block_mem_blocks {ρ : Record 𝕜} {k : ℕ} (hk : k < ρ.blocks.length) :
    ρ.block k ∈ ρ.blocks := by
  unfold block; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

end Record

/-! ### The code on formal prefixes -/

variable (S : Setup)

/-- An element of `𝕜` as an element of `F₀` (junk `0` outside `F₀`). -/
def elemF₀ (a : 𝕜) : F₀ 𝕜 S := by
  classical exact if h : a ∈ F₀ 𝕜 S then ⟨a, h⟩ else 0

theorem elemF₀_zero : elemF₀ S (0 : 𝕜) = 0 := by
  classical
  unfold elemF₀
  simp only [zero_mem, dite_true]
  rfl

theorem coe_elemF₀ {a : 𝕜} (h : a ∈ F₀ 𝕜 S) : (elemF₀ S a : 𝕜) = a := by
  classical
  unfold elemF₀; simp [h]

/-- An array as an array over `F₀`. -/
def arrayToF₀ (x : ℕ →₀ 𝕜) : ℕ →₀ F₀ 𝕜 S := Finsupp.mapRange (elemF₀ S) (elemF₀_zero S) x

/-- An array over `F₀` as an array over `𝕜`. -/
def arrayOfF₀ (x : ℕ →₀ F₀ 𝕜 S) : ℕ →₀ 𝕜 :=
  Finsupp.mapRange (fun a : F₀ 𝕜 S => (a : 𝕜)) rfl x

theorem arrayOfF₀_arrayToF₀ {x : ℕ →₀ 𝕜} (h : ∀ j, x j ∈ F₀ 𝕜 S) :
    arrayOfF₀ S (arrayToF₀ S x) = x := by
  ext j
  simp [arrayOfF₀, arrayToF₀, coe_elemF₀ S (h j)]

variable (𝕜) in
/-- The countable type of formal prefixes over `F₀`. -/
abbrev PrefixF₀ := ℕ × List (List (LevelInterval × (ℕ →₀ F₀ 𝕜 S) × (ℕ →₀ F₀ 𝕜 S)))

variable {S}

namespace Prefix

/-- A formal prefix as a prefix over `F₀`. -/
def toPrefixF₀ (S : Setup) (P : Prefix 𝕜) : PrefixF₀ 𝕜 S :=
  (P.1, P.2.map (List.map fun e => (e.I, arrayToF₀ S e.x, arrayToF₀ S e.d)))

/-- A prefix over `F₀` as a formal prefix. -/
def ofPrefixF₀ (S : Setup) (P : PrefixF₀ 𝕜 S) : Prefix 𝕜 :=
  (P.1, P.2.map (List.map fun e => ⟨e.1, arrayOfF₀ S e.2.1, arrayOfF₀ S e.2.2⟩))

/-- All arrays of the prefix have coefficients in `F₀`. -/
def IsOverF₀ (S : Setup) (P : Prefix 𝕜) : Prop :=
  ∀ b ∈ P.2, ∀ e ∈ b, (∀ j, e.x j ∈ F₀ 𝕜 S) ∧ ∀ j, e.d j ∈ F₀ 𝕜 S

theorem ofPrefixF₀_toPrefixF₀ {P : Prefix 𝕜} (h : P.IsOverF₀ S) :
    ofPrefixF₀ S (toPrefixF₀ S P) = P := by
  obtain ⟨L, bs⟩ := P
  simp only [ofPrefixF₀, toPrefixF₀, List.map_map, Prod.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id bs]
  refine List.map_congr_left fun b hb => ?_
  simp only [Function.comp_apply, List.map_map, id]
  conv_rhs => rw [← List.map_id b]
  refine List.map_congr_left fun e he => ?_
  obtain ⟨hx, hd⟩ := h b hb e he
  simp only [Function.comp_apply, id, arrayOfF₀_arrayToF₀ S hx, arrayOfF₀_arrayToF₀ S hd]

theorem toPrefixF₀_injective {P P' : Prefix 𝕜} (h : P.IsOverF₀ S) (h' : P'.IsOverF₀ S)
    (heq : toPrefixF₀ S P = toPrefixF₀ S P') : P = P' := by
  rw [← ofPrefixF₀_toPrefixF₀ h, ← ofPrefixF₀_toPrefixF₀ h', heq]

/-- A bound for all numbers in the prefix: the root, the block lengths and the right endpoints
of the entry intervals. -/
def bound (P : Prefix 𝕜) : ℕ :=
  P.1 + (P.2.map fun b => b.length + (b.map fun e => e.I.hi).sum).sum

theorem root_le_bound (P : Prefix 𝕜) : P.1 ≤ P.bound := Nat.le_add_right _ _

theorem length_le_bound (P : Prefix 𝕜) {b : List (FormalEntry 𝕜)} (hb : b ∈ P.2) :
    b.length ≤ P.bound := by
  unfold bound
  have : b.length + (b.map fun e => e.I.hi).sum ≤
      (P.2.map fun b => b.length + (b.map fun e => e.I.hi).sum).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩)
  omega

theorem hi_le_bound (P : Prefix 𝕜) {b : List (FormalEntry 𝕜)} (hb : b ∈ P.2)
    {e : FormalEntry 𝕜} (he : e ∈ b) : e.I.hi ≤ P.bound := by
  unfold bound
  have h1 : e.I.hi ≤ (b.map fun e => e.I.hi).sum := List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  have h2 : b.length + (b.map fun e => e.I.hi).sum ≤
      (P.2.map fun b => b.length + (b.map fun e => e.I.hi).sum).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩)
  omega

end Prefix

variable (S)

/-- The code `σ` on formal prefixes: a block label, injective on prefixes over `F₀`
(`code_injective`), exceeding every number of the prefix (`bound_lt_code`) and with
`τ_{σ P}` at least every right endpoint of the prefix (`bound_le_tauN_code`). It is fixed in
advance, before atoms are defined: `σ P = blockLabel (Nat.pair (encode P) (bound P))`. -/
def code (P : Prefix 𝕜) : ℕ :=
  letI := Encodable.ofCountable (PrefixF₀ 𝕜 S)
  blockLabel S.t₀ (Nat.pair (Encodable.encode (Prefix.toPrefixF₀ S P)) P.bound)

theorem code_isBlockLabel (P : Prefix 𝕜) : IsBlockLabel S.t₀ (code S P) := ⟨_, rfl⟩

theorem bound_lt_code (P : Prefix 𝕜) : P.bound < code S P :=
  lt_of_le_of_lt (Nat.right_le_pair _ _) (lt_blockLabel _ _)

theorem bound_le_tauN_code (P : Prefix 𝕜) : P.bound ≤ tauN (code S P) :=
  le_trans (Nat.right_le_pair _ _) (le_tauN_blockLabel _ _)

theorem root_lt_code (P : Prefix 𝕜) : P.1 < code S P :=
  lt_of_le_of_lt P.root_le_bound (bound_lt_code S P)

theorem length_lt_code (P : Prefix 𝕜) {b : List (FormalEntry 𝕜)} (hb : b ∈ P.2) :
    b.length < code S P :=
  lt_of_le_of_lt (P.length_le_bound hb) (bound_lt_code S P)

theorem hi_le_tauN_code (P : Prefix 𝕜) {b : List (FormalEntry 𝕜)} (hb : b ∈ P.2)
    {e : FormalEntry 𝕜} (he : e ∈ b) : e.I.hi ≤ tauN (code S P) :=
  le_trans (P.hi_le_bound hb he) (bound_le_tauN_code S P)

theorem code_injective {P P' : Prefix 𝕜} (h : P.IsOverF₀ S) (h' : P'.IsOverF₀ S)
    (heq : code S P = code S P') : P = P' := by
  let _ := Encodable.ofCountable (PrefixF₀ 𝕜 S)
  have h1 := label_injective S.t₀ heq
  have h2 := Nat.pair_eq_pair.1 (by omega :
    Nat.pair (Encodable.encode (Prefix.toPrefixF₀ S P)) P.bound =
      Nat.pair (Encodable.encode (Prefix.toPrefixF₀ S P')) P'.bound)
  exact Prefix.toPrefixF₀_injective h h' (Encodable.encode_injective h2.1)

/-- The root `K(n)` of a used block label `n` (and `0` if `n` is not the code of a prefix over
`F₀`). -/
def rootOf (𝕜 : Type*) [RCLike 𝕜] (S : Setup) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ P : Prefix 𝕜, P.IsOverF₀ S ∧ code S P = n then h.choose.1 else 0

theorem rootOf_code {P : Prefix 𝕜} (h : P.IsOverF₀ S) : rootOf 𝕜 S (code S P) = P.1 := by
  classical
  have hex : ∃ P' : Prefix 𝕜, P'.IsOverF₀ S ∧ code S P' = code S P := ⟨P, h, rfl⟩
  unfold rootOf
  simp only [hex, dite_true]
  have := hex.choose_spec
  rw [code_injective S this.1 h this.2]

/-! ### Validity of entries and records -/

/-- The rules for an entry `(I, x, d)` of a record, relative to the set `T` of earlier atoms:
the interval starts at or after `t₀`; `x` is a vector over `F₀` supported in `I`; `d` is a
combination over `F₀` of at most two atoms of `T`, with sum of absolute coefficients at most one
and assigned intervals contained in `I`; and `d(x) = 0`. -/
structure Entry.Valid (T : Set (Atom 𝕜)) (e : Entry 𝕜) : Prop where
  t₀_le : S.t₀ ≤ e.I.lo
  x_support : e.x.support ⊆ e.I.coords S.t₀
  x_mem : ∀ j, e.x j ∈ F₀ 𝕜 S
  coef_mem : ∀ k, e.coef k ∈ F₀ 𝕜 S
  coef_norm : ‖e.coef 0‖ + ‖e.coef 1‖ ≤ 1
  atom_mem : ∀ k, e.coef k ≠ 0 → e.atom k ∈ T
  atom_I : ∀ k, e.coef k ≠ 0 → (e.atom k).I ⊆ e.I
  annihilates : pair e.d e.x = 0

namespace Record

/-- The label of block `k` of a record: the code of the prefix before it. In a valid record it
is the length of the block. -/
def label (ρ : Record 𝕜) (k : ℕ) : ℕ := code S (ρ.prefixAt k)

end Record

/-- The rules of a record relative to the set `T` of earlier atoms: the root is a root label;
there are `root` blocks; block `k` has length `ρ.label S k` (the code of the root and all
preceding blocks); the entry intervals are strictly successive throughout the record; every entry
is valid. -/
structure Record.Valid (T : Set (Atom 𝕜)) (ρ : Record 𝕜) : Prop where
  isRoot : IsRoot S.t₀ ρ.root
  length_blocks : ρ.blocks.length = ρ.root
  length_block : ∀ k < ρ.root, (ρ.block k).length = ρ.label S k
  successive : ρ.entries.Pairwise fun e e' => e.I.Precedes e'.I
  entry_valid : ∀ e ∈ ρ.entries, e.Valid S T

variable {S}

theorem Entry.Valid.mono {T T' : Set (Atom 𝕜)} (hT : T ⊆ T') {e : Entry 𝕜}
    (h : e.Valid S T) : e.Valid S T' :=
  { h with atom_mem := fun k hk => hT (h.atom_mem k hk) }

theorem Record.Valid.mono {T T' : Set (Atom 𝕜)} (hT : T ⊆ T') {ρ : Record 𝕜}
    (h : ρ.Valid S T) : ρ.Valid S T' :=
  { h with entry_valid := fun e he => (h.entry_valid e he).mono hT }

/-- `d` is supported in the entry interval, given that the constituent atoms are supported in
their assigned intervals. -/
theorem Entry.Valid.d_apply_eq_zero {T : Set (Atom 𝕜)} {e : Entry 𝕜} (h : e.Valid S T)
    (hT : ∀ a ∈ T, ∀ j ∉ a.I.coords S.t₀, a.f j = 0) {j : ℕ} (hj : j ∉ e.I.coords S.t₀) :
    e.d j = 0 := by
  rw [Entry.d]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : e.coef k = 0
  · rw [hk, zero_mul]
  · rw [hT _ (h.atom_mem k hk) j fun hj' => hj (LevelInterval.coords_mono (h.atom_I k hk) hj'),
      mul_zero]

theorem Entry.Valid.d_mem {T : Set (Atom 𝕜)} {e : Entry 𝕜} (h : e.Valid S T)
    (hT : ∀ a ∈ T, ∀ j, a.f j ∈ F₀ 𝕜 S) (j : ℕ) : e.d j ∈ F₀ 𝕜 S := by
  rw [Entry.d]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine sum_mem fun k _ => ?_
  by_cases hk : e.coef k = 0
  · rw [hk, zero_mul]; exact zero_mem _
  · exact mul_mem (h.coef_mem k) (hT _ (h.atom_mem k hk) j)

namespace Record

variable {T : Set (Atom 𝕜)} {ρ : Record 𝕜}

theorem Valid.isBlockLabel_label (_h : ρ.Valid S T) (k : ℕ) : IsBlockLabel S.t₀ (ρ.label S k) :=
  code_isBlockLabel S _

theorem Valid.root_lt_label (_h : ρ.Valid S T) (k : ℕ) : ρ.root < ρ.label S k :=
  root_lt_code S (ρ.prefixAt k)

theorem prefixAt_block_mem {ρ : Record 𝕜} {k k' : ℕ} (hk : k < k') (hk' : k < ρ.blocks.length) :
    (ρ.block k).map Entry.formal ∈ (ρ.prefixAt k').2 := by
  unfold prefixAt block
  rw [List.getD_eq_getElem _ _ hk']
  refine List.mem_map.2 ⟨ρ.blocks[k], ?_, rfl⟩
  exact List.mem_iff_getElem.2 ⟨k, by simp [List.length_take]; omega, by simp⟩

/-- Block labels increase along a valid record. -/
theorem Valid.label_lt_label (h : ρ.Valid S T) {k k' : ℕ} (hkk' : k < k') (hk' : k' < ρ.root) :
    ρ.label S k < ρ.label S k' := by
  have hk : k < ρ.blocks.length := by rw [h.length_blocks]; omega
  have hmem := prefixAt_block_mem hkk' hk
  have := length_lt_code S _ hmem
  rw [List.length_map, h.length_block k (by omega)] at this
  exact this

theorem Valid.label_strictMonoOn (h : ρ.Valid S T) :
    StrictMonoOn (ρ.label S) (Set.Iio ρ.root) :=
  fun _ _ _ hk' hkk' => h.label_lt_label hkk' hk'

/-- The prefix code bounds the earlier right endpoints: if `k < k'`, every entry interval of
block `k` ends by `τ` of the label of block `k'`. -/
theorem Valid.hi_le_tauN_label (h : ρ.Valid S T) {k k' : ℕ} (hkk' : k < k') (hk' : k' < ρ.root)
    {e : Entry 𝕜} (he : e ∈ ρ.block k) : e.I.hi ≤ tauN (ρ.label S k') := by
  have hk : k < ρ.blocks.length := by rw [h.length_blocks]; omega
  exact hi_le_tauN_code S _ (prefixAt_block_mem hkk' hk) (List.mem_map.2 ⟨e, he, rfl⟩)

/-- The prefixes of a record valid over atoms with coefficients in `F₀` are over `F₀`. -/
theorem Valid.prefixAt_isOverF₀ (h : ρ.Valid S T) (hT : ∀ a ∈ T, ∀ j, a.f j ∈ F₀ 𝕜 S)
    (k : ℕ) : (ρ.prefixAt k).IsOverF₀ S := by
  intro b hb e he
  simp only [prefixAt, List.mem_map] at hb
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  have hmem : e' ∈ ρ.entries := List.mem_flatten.2 ⟨b', List.mem_of_mem_take hb', he'⟩
  exact ⟨(h.entry_valid e' hmem).x_mem, (h.entry_valid e' hmem).d_mem hT⟩

/-- **A used block label determines the root and the entire preceding prefix** (injectivity of
the code). -/
theorem Valid.prefixAt_eq_of_label_eq {T' : Set (Atom 𝕜)} {ρ' : Record 𝕜} (h : ρ.Valid S T)
    (h' : ρ'.Valid S T') (hT : ∀ a ∈ T, ∀ j, a.f j ∈ F₀ 𝕜 S)
    (hT' : ∀ a ∈ T', ∀ j, a.f j ∈ F₀ 𝕜 S) {k k' : ℕ}
    (heq : ρ.label S k = ρ'.label S k') : ρ.prefixAt k = ρ'.prefixAt k' :=
  code_injective S (h.prefixAt_isOverF₀ hT k) (h'.prefixAt_isOverF₀ hT' k') heq

theorem Valid.rootOf_label (h : ρ.Valid S T) (hT : ∀ a ∈ T, ∀ j, a.f j ∈ F₀ 𝕜 S) (k : ℕ) :
    rootOf 𝕜 S (ρ.label S k) = ρ.root :=
  rootOf_code S (h.prefixAt_isOverF₀ hT k)

/-- Within a block, the entry intervals are strictly successive. -/
theorem Valid.precedes_of_lt (h : ρ.Valid S T) {k j j' : ℕ} (hk : k < ρ.root)
    (hjj' : j < j') (hj' : j' < (ρ.block k).length) :
    (ρ.entry k j).I.Precedes (ρ.entry k j').I := by
  have hk' : k < ρ.blocks.length := by rw [h.length_blocks]; exact hk
  have hpw := (List.pairwise_flatten.1 h.successive).1 (ρ.block k) (block_mem_blocks hk')
  unfold entry
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj']
  exact List.pairwise_iff_getElem.1 hpw j j' (by omega) hj' hjj'

/-- Entries of earlier blocks precede entries of later blocks. -/
theorem Valid.precedes_of_block_lt (h : ρ.Valid S T) {k k' j j' : ℕ} (hkk' : k < k')
    (hk' : k' < ρ.root) (hj : j < (ρ.block k).length) (hj' : j' < (ρ.block k').length) :
    (ρ.entry k j).I.Precedes (ρ.entry k' j').I := by
  have hlen : ρ.blocks.length = ρ.root := h.length_blocks
  have hpw := (List.pairwise_flatten.1 h.successive).2
  have hb := List.pairwise_iff_getElem.1 hpw k k' (by omega) (by omega) hkk'
  have e1 : ρ.entry k j ∈ ρ.blocks[k] := by
    have : ρ.entry k j ∈ ρ.block k := by
      unfold entry; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    unfold block at this; rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have e2 : ρ.entry k' j' ∈ ρ.blocks[k'] := by
    have : ρ.entry k' j' ∈ ρ.block k' := by
      unfold entry; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    unfold block at this; rwa [List.getD_eq_getElem _ _ (by omega)] at this
  exact hb _ e1 _ e2

theorem Valid.entry_valid' (h : ρ.Valid S T) {k j : ℕ} (hk : k < ρ.root)
    (hj : j < (ρ.block k).length) : (ρ.entry k j).Valid S T :=
  h.entry_valid _ (entry_mem_entries (by rw [h.length_blocks]; exact hk) hj)

end Record

end NormAttainment.Construction
