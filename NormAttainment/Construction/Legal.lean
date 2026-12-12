module

public import NormAttainment.Construction.Blocks
public import NormAttainment.Construction.Reflexive

/-!
# Legal entries are asymptotically annihilated (low:legal)

Let `T` be an operator on `X` and `(e_i) = (I_i, x_i, d_i)` entries valid over `V` (*legal
entries*) with `‖x_i‖ ≤ 1` and `min I_i → ∞`. Then `d_i(T x_i) → 0`
(`tendsto_entry_apply_of_valid`, the statement `tendsto_legal` of `Construction/Operators.lean`).

## Proof, adapted to the definitions of this development

Suppose not. For some `ε > 0` and one of the phases `c ∈ {1, -1, -i, i}` (all in `F₀`, so no
approximation of the phase is needed; `quadrant`) we have `Re (c d_i(T x_i)) ≥ ε / 2` for
infinitely many `i`. Pass to these `i` and replace `x_i` by `c x_i` (`Entry.smulX`: the entry
stays valid, `d_i(c x_i) = 0`, and `c x_i` stays in the unit ball). It remains to refute
`Re d_i(T x_i) ≥ r > 0` for all `i` (`false_of_le_re`):

1. *Successive intervals* (`exists_strictMono_precedes`): pass to a subsequence whose entry
   intervals are strictly successive; every further subsequence keeps this, so entries chosen with
   increasing indices always have successive intervals (the remark (m3) of the audit).
2. *Selection*: apply (low:select) (`exists_select`) to the vectors `x_i`: after a further
   subsequence there are cuts `P(m) > τ_m + t₀ + m^{10}` at the block labels `m` such that from
   every tail one can choose `m` terms in order satisfying (low:select). At the other numbers `m`
   put `P(m) = τ_m + t₀ + m^{10} + 1`, as (low:ind) asks for the inequality at every `m`.
3. *Gliding hump* (`exists_record_of_chooser`): fix a root label `L`. Build a record of root `L`
   block by block. The label of block `k` is the code `m_k` of the root and of the blocks
   already built; its `m_k` entries are chosen, satisfying (low:select), beyond all entries used
   so far and beyond the index after which all entry intervals start after `P(m_k)`. Entries
   with increasing indices have successive intervals, so the record is valid, and block `k` has
   length `m_k`, the label of block `k`, by construction (`Gliding.build`, `Gliding.record`).
4. *Signed sums* (`le_norm_of_record`): for all signs `θ`, (low:ind) gives `‖u_θ‖ ≤ 1` for
   `u_θ = ∑_m b_L m^{-1/2} ∑_j θ_{mj} x_{mj}` (`norm_signedSum_le_one`) and (low:full) gives the
   atom `v_θ = b_L ∑_m m^{-1/2} ∑_j θ_{mj} d_{mj}` (`exists_atom_full`), so `|v_θ(T u_θ)| ≤ ‖T‖`.
   Now `v_θ(T u_θ) = ∑_{a,b} θ_a θ_b M_{ab}` with diagonal `M_{aa} = b_L² m^{-1} d_a(T x_a)`.
   Instead of averaging over all signs as in the draft, choose the signs one at a time
   (`exists_signs_le_re`): some `θ` has `Re ∑_{a,b} θ_a θ_b M_{ab} ≥ Re ∑_a M_{aa}
   ≥ r b_L² ∑_m m^{-1} m = r b_L² L`. Hence `‖T‖ ≥ r b_L² L = r D_L^{1/4}` (`bL_sq_mul`).
5. `D_L → ∞` along the root labels (`exists_isRoot_lt`): a contradiction.

Nothing about `T` beyond boundedness is used.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Signs beating the diagonal -/

/-- **Signs beating the diagonal.** For a finite family and any matrix `M`, some choice of signs
`θ_a = ±1` makes the real part of `∑_{a,b} θ_a θ_b M_{ab}` at least the real part of the trace
`∑_a M_{aa}`. (The average over all signs is the trace; here the signs are chosen one at a
time, each making the new cross terms have nonnegative real part.) -/
theorem exists_signs_le_re {ι : Type*} [DecidableEq ι] (A : Finset ι) (M : ι → ι → 𝕜) :
    ∃ θ : ι → 𝕜, (∀ a, θ a = 1 ∨ θ a = -1) ∧
      ∑ a ∈ A, RCLike.re (M a a) ≤ RCLike.re (∑ a ∈ A, ∑ b ∈ A, θ a * θ b * M a b) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert a₀ A ha₀ ih =>
    obtain ⟨θ, hθ, hle⟩ := ih
    set X : 𝕜 := ∑ b ∈ A, θ b * (M a₀ b + M b a₀) with hXdef
    set s : 𝕜 := if 0 ≤ RCLike.re X then 1 else -1 with hsdef
    have hss : s * s = 1 := by rw [hsdef]; split_ifs <;> norm_num
    have hsX : 0 ≤ RCLike.re (s * X) := by
      rw [hsdef]
      split_ifs with h
      · rwa [one_mul]
      · rw [neg_one_mul, map_neg]; push Not at h; linarith
    set θ' := Function.update θ a₀ s with hθ'def
    have hA : ∀ b ∈ A, θ' b = θ b := fun b hb =>
      Function.update_of_ne (by rintro rfl; exact ha₀ hb) _ _
    have h0 : θ' a₀ = s := Function.update_self _ _ _
    refine ⟨θ', fun a => ?_, ?_⟩
    · by_cases h : a = a₀
      · rw [h, h0, hsdef]; split_ifs <;> simp
      · rw [hθ'def, Function.update_of_ne h]; exact hθ a
    · have key : ∑ a ∈ insert a₀ A, ∑ b ∈ insert a₀ A, θ' a * θ' b * M a b =
          M a₀ a₀ + s * X + ∑ a ∈ A, ∑ b ∈ A, θ a * θ b * M a b := by
        simp only [Finset.sum_insert ha₀, Finset.sum_add_distrib, h0]
        have e1 : ∑ b ∈ A, s * θ' b * M a₀ b = ∑ b ∈ A, s * θ b * M a₀ b :=
          Finset.sum_congr rfl fun b hb => by rw [hA b hb]
        have e2 : ∑ a ∈ A, θ' a * s * M a a₀ = ∑ a ∈ A, θ a * s * M a a₀ :=
          Finset.sum_congr rfl fun a ha => by rw [hA a ha]
        have e3 : ∑ a ∈ A, ∑ b ∈ A, θ' a * θ' b * M a b = ∑ a ∈ A, ∑ b ∈ A, θ a * θ b * M a b :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
            rw [hA a ha, hA b hb]
        rw [e1, e2, e3, hXdef, Finset.mul_sum, hss, one_mul]
        simp only [mul_add, Finset.sum_add_distrib]
        have e4 : ∑ i ∈ A, s * (θ i * M i a₀) = ∑ i ∈ A, θ i * s * M i a₀ :=
          Finset.sum_congr rfl fun i _ => by ring
        have e5 : ∑ i ∈ A, s * (θ i * M a₀ i) = ∑ i ∈ A, s * θ i * M a₀ i :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [e4, e5]
        ring
      rw [key, Finset.sum_insert ha₀, map_add, map_add]
      linarith

/-! ### Successive entry intervals -/

/-- A sequence of intervals whose left endpoints tend to infinity has a subsequence of strictly
successive intervals. -/
theorem exists_strictMono_precedes {I : ℕ → LevelInterval}
    (h : Tendsto (fun i => (I i).lo) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i i', i < i' → (I (φ i)).Precedes (I (φ i')) := by
  have hnext : ∀ n, ∃ i, n < i ∧ (I n).hi < (I i).lo := fun n => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h ((I n).hi + 1))
    exact ⟨max N (n + 1), by omega, by have := hN (max N (n + 1)) (le_max_left _ _); omega⟩
  choose next hnext_lt hnext_prec using hnext
  let φ : ℕ → ℕ := fun k => Nat.rec 0 (fun _ v => next v) k
  have hφs : ∀ k, φ (k + 1) = next (φ k) := fun k => rfl
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => by rw [hφs]; exact hnext_lt _, ?_⟩
  intro i i' hii'
  induction i' with
  | zero => omega
  | succ i' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hii' with h' | rfl
    · have h1 := ih h'
      have h2 := hnext_prec (φ i')
      rw [← hφs] at h2
      unfold LevelInterval.Precedes at h1 ⊢
      have := (I (φ i')).lo_le_hi
      omega
    · rw [hφs]; exact hnext_prec _

/-! ### Rotated entries -/

/-- The entry `(I, c x, d)` obtained from `(I, x, d)` by multiplying the vector by `c`. -/
def Entry.smulX (c : 𝕜) (e : Entry 𝕜) : Entry 𝕜 := { e with x := c • e.x }

@[simp] theorem Entry.smulX_x (c : 𝕜) (e : Entry 𝕜) : (e.smulX c).x = c • e.x := rfl

@[simp] theorem Entry.smulX_d (c : 𝕜) (e : Entry 𝕜) : (e.smulX c).d = e.d := rfl

@[simp] theorem Entry.smulX_I (c : 𝕜) (e : Entry 𝕜) : (e.smulX c).I = e.I := rfl

variable (S : Setup)

/-- Multiplying the vector of a valid entry by a scalar of `F₀` gives a valid entry. -/
theorem Entry.Valid.smulX {T : Set (Atom 𝕜)} {e : Entry 𝕜} (he : e.Valid S T) {c : 𝕜}
    (hc : c ∈ F₀ 𝕜 S) : (e.smulX c).Valid S T where
  t₀_le := he.t₀_le
  x_support := Finsupp.support_smul.trans he.x_support
  x_mem j := by
    rw [Entry.smulX_x, Finsupp.smul_apply, smul_eq_mul]; exact mul_mem hc (he.x_mem j)
  coef_mem := he.coef_mem
  coef_norm := he.coef_norm
  atom_mem := he.atom_mem
  atom_I := he.atom_I
  annihilates := by
    rw [Entry.smulX_d, Entry.smulX_x, pair_smul_right, he.annihilates, mul_zero]

/-! ### The gliding hump: a record built block by block -/

namespace Gliding

variable (L : ℕ) (s : ℕ → Entry 𝕜) (N : ℕ → ℕ) (ch : (m : ℕ) → ℕ → Fin m → ℕ)

/-- The blocks given by lists of indices into the sequence of entries `s`. -/
def blocksOf (bs : List (List ℕ)) : List (List (Entry 𝕜)) := bs.map (List.map s)

/-- The label of the block following the blocks `bs` in a record of root `L`: the code of the
formal prefix. -/
def label (bs : List (List ℕ)) : ℕ :=
  code S ((L, (blocksOf s bs).map (List.map Entry.formal)) : Prefix 𝕜)

/-- The first index allowed for the block following `bs`, given the first free index `i₀`:
beyond `i₀` and beyond the index `N m` attached to the label `m` of that block. -/
def start (bs : List (List ℕ)) (i₀ : ℕ) : ℕ := max i₀ (N (label S L s bs))

/-- The indices of the block following `bs`: the choice `ch m i₁` for its label `m` and the
first allowed index `i₁`. -/
def block (bs : List (List ℕ)) (i₀ : ℕ) : List ℕ :=
  List.ofFn (ch (label S L s bs) (start S L s N bs i₀))

/-- The first free index after the block following `bs`. -/
def next (bs : List (List ℕ)) (i₀ : ℕ) : ℕ :=
  start S L s N bs i₀ + 1 + ∑ j, ch (label S L s bs) (start S L s N bs i₀) j

/-- The index lists of the first `k` blocks and the first free index after them. -/
def build : ℕ → List (List ℕ) × ℕ
  | 0 => ([], 0)
  | k + 1 => ((build k).1 ++ [block S L s N ch (build k).1 (build k).2],
      next S L s N ch (build k).1 (build k).2)

/-- The record of root `L` with the `L` blocks built. -/
def record : Record 𝕜 := ⟨L, blocksOf s (build S L s N ch L).1⟩

variable {S L s N ch}

theorem build_succ (k : ℕ) : build S L s N ch (k + 1) =
    ((build S L s N ch k).1 ++ [block S L s N ch (build S L s N ch k).1 (build S L s N ch k).2],
      next S L s N ch (build S L s N ch k).1 (build S L s N ch k).2) := rfl

theorem length_build (k : ℕ) : (build S L s N ch k).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [build_succ, List.length_append, ih, List.length_singleton]

theorem build_prefix {k k' : ℕ} (h : k ≤ k') :
    (build S L s N ch k).1 <+: (build S L s N ch k').1 := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (by rw [build_succ]; exact List.prefix_append _ _)

theorem take_build {k k' : ℕ} (h : k ≤ k') :
    (build S L s N ch k').1.take k = (build S L s N ch k).1 := by
  have := List.prefix_iff_eq_take.1 (build_prefix (S := S) (L := L) (s := s) (N := N) (ch := ch) h)
  rw [length_build] at this
  exact this.symm

theorem getElem_build {k k' : ℕ} (h : k < k') (hk : k < (build S L s N ch k').1.length) :
    (build S L s N ch k').1[k] =
      block S L s N ch (build S L s N ch k).1 (build S L s N ch k).2 := by
  have hp := build_prefix (S := S) (L := L) (s := s) (N := N) (ch := ch) (show k + 1 ≤ k' from h)
  rw [← hp.getElem (by rw [length_build]; omega)]
  simp only [build_succ]
  rw [List.getElem_append_right (by rw [length_build])]
  simp [length_build]

/-- The indices used are strictly increasing along the record and smaller than the first free
index. -/
theorem build_flatten (hmono : ∀ m i₀, StrictMono (ch m i₀)) (hge : ∀ m i₀ j, i₀ ≤ ch m i₀ j)
    (k : ℕ) : (build S L s N ch k).1.flatten.Pairwise (· < ·) ∧
      ∀ i ∈ (build S L s N ch k).1.flatten, i < (build S L s N ch k).2 := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [build_succ]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    set m := label S L s (build S L s N ch k).1
    set i₁ := start S L s N (build S L s N ch k).1 (build S L s N ch k).2 with hi₁def
    have hi₁ : (build S L s N ch k).2 ≤ i₁ := le_max_left _ _
    have hblk : block S L s N ch (build S L s N ch k).1 (build S L s N ch k).2 =
        List.ofFn (ch m i₁) := rfl
    have hnext : i₁ + 1 + ∑ j, ch m i₁ j =
        next S L s N ch (build S L s N ch k).1 (build S L s N ch k).2 := rfl
    have hlt : ∀ j, ch m i₁ j < next S L s N ch (build S L s N ch k).1 (build S L s N ch k).2 :=
      fun j => by
        have := Finset.single_le_sum (f := ch m i₁) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
        omega
    refine ⟨List.pairwise_append.2 ⟨ih1, ?_, ?_⟩, ?_⟩
    · rw [hblk, List.pairwise_ofFn]; exact fun i j hij => hmono _ _ hij
    · intro a ha b hb
      rw [hblk, List.mem_ofFn] at hb
      obtain ⟨j, rfl⟩ := hb
      exact lt_of_lt_of_le (ih2 a ha) (hi₁.trans (hge _ _ _))
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact lt_of_lt_of_le (ih2 a ha) (by omega)
      · rw [hblk, List.mem_ofFn] at ha
        obtain ⟨j, rfl⟩ := ha
        exact hlt j

theorem record_blocks_take {k : ℕ} (hk : k ≤ L) :
    (record S L s N ch).blocks.take k = blocksOf s (build S L s N ch k).1 := by
  simp only [record, blocksOf, ← List.map_take, take_build hk]

theorem record_label {k : ℕ} (hk : k ≤ L) :
    (record S L s N ch).label S k = label S L s (build S L s N ch k).1 := by
  simp only [Record.label, Record.prefixAt, record_blocks_take hk]
  rfl

theorem record_block {k : ℕ} (hk : k < L) : (record S L s N ch).block k =
    (block S L s N ch (build S L s N ch k).1 (build S L s N ch k).2).map s := by
  have hlen : k < (build S L s N ch L).1.length := by rw [length_build]; exact hk
  simp only [Record.block, record, blocksOf]
  rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map, getElem_build hk]

theorem record_valid (hL : IsRoot S.t₀ L) (hs : ∀ i, (s i).Valid S (V 𝕜 S))
    (hsucc : ∀ i i', i < i' → (s i).I.Precedes (s i').I)
    (hmono : ∀ m i₀, StrictMono (ch m i₀)) (hge : ∀ m i₀ j, i₀ ≤ ch m i₀ j) :
    (record S L s N ch).Valid S (V 𝕜 S) where
  isRoot := hL
  length_blocks := by simp [record, blocksOf, length_build]
  length_block k hk := by
    have hk' : k < L := hk
    rw [record_block hk', List.length_map, block, List.length_ofFn, record_label hk'.le]
  successive := by
    have h := (build_flatten (S := S) (L := L) (s := s) (N := N) hmono hge L).1
    simp only [Record.entries, record, blocksOf, ← List.map_flatten]
    exact h.map s hsucc
  entry_valid e he := by
    simp only [Record.entries, record, blocksOf, ← List.map_flatten, List.mem_map] at he
    obtain ⟨i, -, rfl⟩ := he
    exact hs i

theorem record_entry {k : ℕ} (hk : k < L) (j : Fin (label S L s (build S L s N ch k).1)) :
    (record S L s N ch).entry k j =
      s (ch _ (start S L s N (build S L s N ch k).1 (build S L s N ch k).2) j) := by
  rw [Record.entry, record_block hk, block, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_ofFn]

end Gliding

/-- **The gliding hump.** Let `s` be a sequence of entries valid over `V` with strictly
successive intervals, and let `ch m i₀ : Fin m → ℕ` be strictly increasing choices of `m`
indices, all at least `i₀`. For every root label `L` there is a valid record of root `L` whose
block `k` consists of the entries `s (ch m i₁ j)`, `j < m`, where `m` is the label of block `k`
and `i₁ ≥ N m`. -/
theorem exists_record_of_chooser {L : ℕ} (hL : IsRoot S.t₀ L) (s : ℕ → Entry 𝕜)
    (hs : ∀ i, (s i).Valid S (V 𝕜 S)) (hsucc : ∀ i i', i < i' → (s i).I.Precedes (s i').I)
    (N : ℕ → ℕ) (ch : (m : ℕ) → ℕ → Fin m → ℕ) (hmono : ∀ m i₀, StrictMono (ch m i₀))
    (hge : ∀ m i₀ j, i₀ ≤ ch m i₀ j) :
    ∃ ρ : Record 𝕜, ρ.Valid S (V 𝕜 S) ∧ ρ.root = L ∧ ∀ k < L, ∃ m i₁, ρ.label S k = m ∧
      N m ≤ i₁ ∧ ∀ j : Fin m, ρ.entry k j = s (ch m i₁ j) :=
  ⟨Gliding.record S L s N ch, Gliding.record_valid hL hs hsucc hmono hge, rfl, fun _ hk =>
    ⟨_, _, Gliding.record_label hk.le, le_max_right _ _, fun j => Gliding.record_entry hk j⟩⟩

/-! ### The lower bound from the signed sums -/

omit [RCLike 𝕜] in
/-- Expansion of `(∑_p α_p f_p)(T (∑_q β_q w_q))`. -/
theorem sum_smul_apply_sum_smul {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : Finset ι) (α β : ι → 𝕜) (f : ι → StrongDual 𝕜 E) (w : ι → E)
    (T : E →L[𝕜] E) :
    (∑ p ∈ A, α p • f p) (T (∑ q ∈ A, β q • w q)) =
      ∑ p ∈ A, ∑ q ∈ A, α p * β q * f p (T (w q)) := by
  rw [sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_apply, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  ring

/-- **The lower bound of (low:legal).** If a valid record of root `L` satisfies the hypotheses
of (low:ind) and `Re d(T x) ≥ r` for all its entries, then `r b_L² L ≤ ‖T‖`: for suitable signs
the signed sum `u` of (low:ind) (in the unit ball) and the full-record atom `v` of (low:full)
(of norm at most one) with the same signs have `Re v(T u) ≥ r b_L² L`. -/
theorem le_norm_of_record (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (P : ℕ → ℕ)
    (hP : ∀ m, tauN m + S.t₀ + m ^ 10 < P m) {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S))
    (hx : ∀ k < ρ.root, ∀ j < ρ.label S k, ‖ι 𝕜 S (ρ.entry k j).x‖ ≤ 1)
    (hsel : ∀ k < ρ.root, SelectCondition S (ρ.label S k) (P (ρ.label S k))
      fun j => ι 𝕜 S (ρ.entry k j).x)
    (hcut : ∀ k < ρ.root, ∀ j < ρ.label S k, P (ρ.label S k) < (ρ.entry k j).I.lo)
    {r : ℝ} (hre : ∀ k < ρ.root, ∀ j < ρ.label S k,
      r ≤ RCLike.re (toDual 𝕜 S (ρ.entry k j).d (T (ι 𝕜 S (ρ.entry k j).x)))) :
    r * (bL ρ.root ^ 2 * ρ.root) ≤ ‖T‖ := by
  classical
  set L := ρ.root with hLdef
  set A : Finset (Σ _ : ℕ, ℕ) := (Finset.range L).sigma fun k => Finset.range (ρ.label S k)
    with hAdef
  set c : (Σ _ : ℕ, ℕ) → ℝ := fun p => bL L * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) with hcdef
  set D : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → 𝕜 := fun p q =>
    toDual 𝕜 S (ρ.entry p.1 p.2).d (T (ι 𝕜 S (ρ.entry q.1 q.2).x)) with hDdef
  obtain ⟨θ, hθ, hle⟩ := exists_signs_le_re A (fun p q => ((c p * c q : ℝ) : 𝕜) * D p q)
  set θ' : ℕ → ℕ → 𝕜 := fun k j => θ ⟨k, j⟩ with hθ'def
  have hθ' : ∀ k j, θ' k j = 1 ∨ θ' k j = -1 := fun k j => hθ _
  obtain ⟨a, ha, haf⟩ := exists_atom_full S hρ θ' hθ'
  rw [← hLdef] at haf
  set H : ℕ → Finset ℕ := fun k => Finset.range (ρ.label S k) with hHdef
  have hu := norm_signedSum_le_one S P hP hρ hx hsel hcut H (fun k => subset_rfl) θ' hθ'
  -- the functional and the vector as sums over `A`
  have hf : toDual 𝕜 S a.f =
      ∑ p ∈ A, (((c p : ℝ) : 𝕜) * θ p) • toDual 𝕜 S (ρ.entry p.1 p.2).d := by
    rw [haf, hAdef, Finset.sum_sigma]
    simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hcdef, hθ'def, RCLike.ofReal_mul]
    congr 1
    ring
  have hv : ι 𝕜 S (signedSum S ρ H θ') =
      ∑ q ∈ A, (((c q : ℝ) : 𝕜) * θ q) • ι 𝕜 S (ρ.entry q.1 q.2).x := by
    rw [signedSum, hAdef, Finset.sum_sigma]
    simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
    rfl
  have hval : toDual 𝕜 S a.f (T (ι 𝕜 S (signedSum S ρ H θ'))) =
      ∑ p ∈ A, ∑ q ∈ A, θ p * θ q * (((c p * c q : ℝ) : 𝕜) * D p q) := by
    rw [hf, hv, sum_smul_apply_sum_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [hDdef, RCLike.ofReal_mul]
    ring
  have hnorm : ‖toDual 𝕜 S a.f (T (ι 𝕜 S (signedSum S ρ H θ')))‖ ≤ ‖T‖ :=
    calc _ ≤ ‖toDual 𝕜 S a.f‖ * ‖T (ι 𝕜 S (signedSum S ρ H θ'))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖T‖ * 1) := mul_le_mul (norm_toDual_le_one ha) (T.le_opNorm_of_le hu)
          (norm_nonneg _) zero_le_one
      _ = ‖T‖ := by ring
  have hlab : ∀ k, (0 : ℝ) < ρ.label S k := fun k => by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (hρ.isBlockLabel_label k).isLabel.two_le
  have hdiag : r * (bL L ^ 2 * L) ≤ ∑ p ∈ A, RCLike.re (((c p * c p : ℝ) : 𝕜) * D p p) := by
    have hterm : ∀ p ∈ A, r * (bL L ^ 2 * ((ρ.label S p.1 : ℝ))⁻¹) ≤
        RCLike.re (((c p * c p : ℝ) : 𝕜) * D p p) := by
      intro p hp
      rw [hAdef, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      have hm := hlab p.1
      have hcc : c p * c p = bL L ^ 2 * ((ρ.label S p.1 : ℝ))⁻¹ := by
        simp only [hcdef]
        rw [show bL L * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (bL L * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ))) = bL L ^ 2 *
            ((ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
          ← Real.rpow_add hm]
        norm_num [Real.rpow_neg_one]
      rw [hcc, RCLike.re_ofReal_mul, mul_comm r]
      exact mul_le_mul_of_nonneg_left (hre p.1 hp.1 p.2 hp.2)
        (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hm.le))
    have hsum : ∑ p ∈ A, r * (bL L ^ 2 * ((ρ.label S p.1 : ℝ))⁻¹) = r * (bL L ^ 2 * L) := by
      rw [hAdef, Finset.sum_sigma]
      have : ∀ k ∈ Finset.range L, ∑ j ∈ H k, r * (bL L ^ 2 * ((ρ.label S k : ℝ))⁻¹) =
          r * bL L ^ 2 := by
        intro k _
        have hm := (hlab k).ne'
        rw [Finset.sum_const, hHdef, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum hterm
  calc r * (bL L ^ 2 * L) ≤ ∑ p ∈ A, RCLike.re (((c p * c p : ℝ) : 𝕜) * D p p) := hdiag
    _ ≤ RCLike.re (∑ p ∈ A, ∑ q ∈ A, θ p * θ q * (((c p * c q : ℝ) : 𝕜) * D p q)) := hle
    _ = RCLike.re (toDual 𝕜 S a.f (T (ι 𝕜 S (signedSum S ρ H θ')))) := by rw [hval]
    _ ≤ ‖toDual 𝕜 S a.f (T (ι 𝕜 S (signedSum S ρ H θ')))‖ := RCLike.re_le_norm _
    _ ≤ ‖T‖ := hnorm

/-- `b_L² L = D_L^{1/4}`. -/
theorem bL_sq_mul {L : ℕ} (hL : 0 < L) : bL L ^ 2 * L = DN L ^ (1 / 4 : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : ((L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (L : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL'.le]; norm_num [Real.rpow_neg_one]
  have h2 : (DN L ^ (1 / 8 : ℝ)) ^ 2 = DN L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (DN_pos L).le]; norm_num
  rw [bL, mul_pow, h1, h2]
  field_simp

/-- `D_L` is unbounded along the root labels: some root label has `C < r D_L^{1/4}`. -/
theorem exists_isRoot_lt (t₀ : ℕ) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ L, IsRoot t₀ L ∧ C < r * DN L ^ (1 / 4 : ℝ) := by
  have h1 : Tendsto (rootLabel t₀) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      show k ≤ label t₀ (2 * k)
      have := lt_label t₀ (2 * k)
      omega) tendsto_id
  have h2 : Tendsto (fun k => r * DN (rootLabel t₀ k) ^ (1 / 4 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hr
      ((tendsto_rpow_atTop (by norm_num)).comp (tendsto_DN_atTop.comp h1))
  obtain ⟨k, hk⟩ := (h2.eventually_gt_atTop C).exists
  exact ⟨rootLabel t₀ k, ⟨k, rfl⟩, hk⟩

/-- **The core of (low:legal)**: legal entries with `‖x_i‖ ≤ 1` and entry intervals going to
infinity cannot have `Re d_i(T x_i) ≥ r > 0` for all `i`. -/
theorem false_of_le_re (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (s₀ : ℕ → Entry 𝕜)
    (hv : ∀ i, (s₀ i).Valid S (V 𝕜 S)) (hx : ∀ i, ‖ι 𝕜 S (s₀ i).x‖ ≤ 1)
    (hI : Tendsto (fun i => (s₀ i).I.lo) atTop atTop) {r : ℝ} (hr : 0 < r)
    (hre : ∀ i, r ≤ RCLike.re (toDual 𝕜 S (s₀ i).d (T (ι 𝕜 S (s₀ i).x)))) : False := by
  classical
  -- 1. successive entry intervals
  obtain ⟨φ₁, hφ₁, hsucc₁⟩ := exists_strictMono_precedes hI
  -- 2. the selection (low:select)
  obtain ⟨φ₂, hφ₂, P, hP⟩ := exists_select S (fun i => ι 𝕜 S (s₀ (φ₁ i)).x) (fun i => hx _)
  set s : ℕ → Entry 𝕜 := fun i => s₀ (φ₁ (φ₂ i)) with hsdef
  have hs_succ : ∀ i i', i < i' → (s i).I.Precedes (s i').I := fun i i' h =>
    hsucc₁ _ _ (hφ₂ h)
  have hs_lo : Tendsto (fun i => (s i).I.lo) atTop atTop :=
    hI.comp (hφ₁.comp hφ₂).tendsto_atTop
  set P' : ℕ → ℕ := fun m => if IsBlockLabel S.t₀ m then P m else tauN m + S.t₀ + m ^ 10 + 1
    with hP'def
  have hP' : ∀ m, tauN m + S.t₀ + m ^ 10 < P' m := fun m => by
    by_cases h : IsBlockLabel S.t₀ m
    · simp only [hP'def, ite_eq_left h]; exact (hP m h).1
    · simp only [hP'def, ite_eq_right h]; omega
  -- 3. the choices of the blocks, and the indices after which the cuts are passed
  choose ψ hψmono hψge hψsel using fun m (h : IsBlockLabel S.t₀ m) i₀ => (hP m h).2 i₀
  set ch : (m : ℕ) → ℕ → Fin m → ℕ := fun m i₀ =>
    if h : IsBlockLabel S.t₀ m then ψ m h i₀ else fun j => i₀ + j with hchdef
  have hch_mono : ∀ m i₀, StrictMono (ch m i₀) := fun m i₀ => by
    by_cases h : IsBlockLabel S.t₀ m
    · simp only [hchdef, dite_eq_left h]; exact hψmono m h i₀
    · simp only [hchdef, dite_eq_right h]
      intro a b hab
      have : (a : ℕ) < b := hab
      show i₀ + (a : ℕ) < i₀ + b
      omega
  have hch_ge : ∀ m i₀ j, i₀ ≤ ch m i₀ j := fun m i₀ j => by
    by_cases h : IsBlockLabel S.t₀ m
    · simp only [hchdef, dite_eq_left h]; exact hψge m h i₀ j
    · simp only [hchdef, dite_eq_right h]; omega
  choose N hN using fun m => eventually_atTop.1 (hs_lo.eventually_gt_atTop (P' m))
  -- 4. a root label with `‖T‖ < r D_L^{1/4}`
  obtain ⟨L, hL, hLT⟩ := exists_isRoot_lt S.t₀ ‖T‖ hr
  -- 5. the record, and the lower bound
  obtain ⟨ρ, hρ, hroot, hent⟩ :=
    exists_record_of_chooser S hL s (fun i => hv _) hs_succ N ch hch_mono hch_ge
  have hbound := le_norm_of_record S T P' hP' hρ ?_ ?_ ?_ ?_ (r := r)
  · rw [hroot, bL_sq_mul (lt_of_lt_of_le two_pos hL.isLabel.two_le)] at hbound
    linarith
  · intro k hk j hj
    obtain ⟨m, i₁, hm, -, hj'⟩ := hent k (hroot ▸ hk)
    rw [hm] at hj
    rw [show ρ.entry k j = _ from hj' ⟨j, hj⟩]
    exact hx _
  · intro k hk
    obtain ⟨m, i₁, hm, -, hj'⟩ := hent k (hroot ▸ hk)
    have hb : IsBlockLabel S.t₀ m := hm ▸ hρ.isBlockLabel_label k
    rw [hm]
    have hP'm : P' m = P m := ite_eq_left hb
    have hfun : (fun j : Fin m => ι 𝕜 S (ρ.entry k j).x) =
        fun j => ι 𝕜 S (s₀ (φ₁ (φ₂ (ψ m hb i₁ j)))).x := by
      funext j
      rw [hj' j]
      simp only [hsdef, hchdef, dite_eq_left hb]
    rw [hP'm, hfun]
    exact hψsel m hb i₁
  · intro k hk j hj
    obtain ⟨m, i₁, hm, hNm, hj'⟩ := hent k (hroot ▸ hk)
    rw [hm] at hj ⊢
    rw [show ρ.entry k j = _ from hj' ⟨j, hj⟩]
    exact hN m _ (hNm.trans (hch_ge m i₁ _))
  · intro k hk j hj
    obtain ⟨m, i₁, hm, -, hj'⟩ := hent k (hroot ▸ hk)
    rw [hm] at hj
    rw [show ρ.entry k j = _ from hj' ⟨j, hj⟩]
    exact hre _

/-- **(low:legal)**: for every operator `T` and every sequence of legal entries `(x_i, d_i)`
(entries valid over `V`) with `‖x_i‖ ≤ 1` and entry intervals going to infinity,
`d_i(T x_i) → 0`. This is `tendsto_legal` of `Construction/Operators.lean`. -/
theorem tendsto_entry_apply_of_valid (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (e : ℕ → Entry 𝕜)
    (he : ∀ i, (e i).Valid S (V 𝕜 S)) (hx : ∀ i, ‖ι 𝕜 S (e i).x‖ ≤ 1)
    (hI : Tendsto (fun i => (e i).I.lo) atTop atTop) :
    Tendsto (fun i => toDual 𝕜 S (e i).d (T (ι 𝕜 S (e i).x))) atTop (𝓝 0) := by
  set f : ℕ → 𝕜 := fun i => toDual 𝕜 S (e i).d (T (ι 𝕜 S (e i).x)) with hfdef
  -- no phase in `F₀` makes the real parts frequently large
  have key : ∀ c : 𝕜, c ∈ F₀ 𝕜 S → ‖c‖ ≤ 1 → ∀ ε > 0,
      ¬ ∃ᶠ i in atTop, ε ≤ RCLike.re (c * f i) := by
    intro c hc hc1 ε hε hfr
    obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfr
    refine false_of_le_re S T (fun i => (e (φ i)).smulX c) (fun i => (he (φ i)).smulX S hc)
      (fun i => ?_) (hI.comp hφ.tendsto_atTop) hε (fun i => ?_)
    · rw [Entry.smulX_x, map_smul, norm_smul]
      exact (mul_le_mul hc1 (hx _) (norm_nonneg _) zero_le_one).trans (by norm_num)
    · simp only [Entry.smulX_x, Entry.smulX_d, map_smul, smul_eq_mul]
      exact hφP i
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hfr : ∃ᶠ i in atTop, ε ≤ ‖f i‖ := frequently_atTop.2 fun N => by
    obtain ⟨n, hn, hd⟩ := hcon N
    exact ⟨n, hn, by rwa [dist_zero_right] at hd⟩
  have h4 := hfr.mono fun i hi => quadrant hε hi
  rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at h4
  have hI1 : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  rcases h4 with h | h | h | h
  · exact key 1 (one_mem _) (by rw [norm_one]) _ (half_pos hε) h
  · exact key (-1) (neg_mem (one_mem _)) (by rw [norm_neg, norm_one]) _ (half_pos hε) h
  · exact key (-RCLike.I) (neg_mem (I_mem_F₀ S)) (by rw [norm_neg]; exact hI1) _ (half_pos hε) h
  · exact key RCLike.I (I_mem_F₀ S) hI1 _ (half_pos hε) h

end NormAttainment.Construction
