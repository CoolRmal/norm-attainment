module

public import NormAttainment.Construction.Estimates

/-!
# The escape decomposition: informal proof and basic tools

This file and `EscapeRem`, `EscapeStep`, `EscapeGroup`, `EscapeRecord`, `EscapeRecordStep` and
`Escape` prove the second part of
Lemma (low:escape) of the draft (`exists_escape_decomposition` in `Reflexive.lean`): every
sequence of atoms has a subsequence `u_i` such that for every `η > 0`,
`‖u_i - y - ∑_k a_k w_k(i)‖ ≤ η` eventually, for some `y ∈ Y` (the norm-closed span of the atoms
in `X*`), fixed scalars `a_k` and escaping sequences of atoms `w_k` (the left endpoints of the
assigned intervals tend to infinity).

## Informal proof, adapted to the definitions of this development

We write `a` also for the functional `atomEval a` of an atom, `C₀ = 2 · 10⁻⁹` (`remConst`),
`c_* = 1/10`, `q' = 32/31`, and "disjoint" for intervals that do not meet.

**Escaping combinations** (`EscComb`): sequences `E_i = ∑_{k < K} a_k w_k(i)` with fixed scalars
and escaping sequences of atoms. They are closed under sums, scalar multiples and reindexing along
sequences tending to infinity, and they are bounded.

**Remainders** (`Rem k g J`, file `EscapeRem`): `Rem 0 g J` says that `g` is an atom with
footprint in `J`; `Rem (k + 1) g J` says that `g = c_* ∑_{l ∈ L} α_l g_l + ∑_{c ∈ C} γ_c g_c`
with `Rem k g_l J_l`, `Rem k g_c J_c`, all `J_l, J_c ⊆ J`, the `J_l` pairwise disjoint,
`∑_l |α_l|^{q'} ≤ 1` and `∑_c |γ_c| ≤ C₀`.

**Bound** (`Rem.sum_le`): if `Rem k g_p J_p` for `p` in a finite set, the `J_p` are pairwise
disjoint, `b_p ≥ 0` and `∑_p b_p^{q'} ≤ 1`, then `∑_p b_p |g_p(y)| ≤ c_*⁻¹ (c_* + C₀)^k ‖y‖`.
For `k = 0` this is Hölder's inequality and (low:q) (`sum_rpow_atomEval_le`, after ordering the
atoms by their footprints). For `k + 1`, the group parts of all `g_p` form one family indexed by
the pairs `(p, l)`, with coefficients `b_p |α_{pl}|` and pairwise disjoint footprints; it
contributes `c_* · c_*⁻¹ (c_* + C₀)^k ‖y‖`. In the record part of `g_p` we bound
`∑_c |γ_{pc}| |g_{pc}(y)| ≤ C₀ |g_{p c(p)}(y)|` where `c(p)` maximises `|g_{pc}(y)|`; the family
`(g_{p c(p)})_p` contributes `C₀ c_*⁻¹ (c_* + C₀)^k ‖y‖`. (This deterministic choice replaces the
random selection of one constituent per entry in the draft.) In particular
`‖g‖ ≤ c_*⁻¹ (c_* + C₀)^k`, which tends to `0`.

**One step** (`exists_step`; files `EscapeStep`, `EscapeGroup`, `EscapeRecord`,
`EscapeRecordStep`, `Escape`): for every sequence of
atoms `u` and `ε > 0` there are a subsequence, `y ∈ Y`, an escaping combination `E`, finitely
many sequences of atoms `u_l` (`l ∈ L`) and `u_c` (`c ∈ C`) with fixed coefficients
(`∑ |α_l|^{q'} ≤ 1`, `∑ |γ_c| ≤ C₀`), footprints in the footprint of `u_i`, the `u_l(i)` with
pairwise disjoint footprints, such that eventually
`‖u_i - y - E_i - (c_* ∑_l α_l u_l(i) + ∑_c γ_c u_c(i))‖ ≤ ε`. First pass to a subsequence of
atoms of one type (`mem_initial_or_record_or_group`).

* *Initial atoms*: a subsequence on which `min I` tends to infinity (`E_i = u_i`) or is bounded;
  then the functionals are supported in a fixed finite set of coordinates with coefficients of
  modulus at most one, and a further subsequence converges in norm to some `y` in the span of the
  `e_j^*` (`exists_subseq_tendsto_atomEval`).
* *Group atoms* `u_i = c_* ∑_{l ∈ s_i} α_l v_l`. The masses
  `μ_i(m) = ∑_{|α_l| ≥ e^{-m}} |α_l|^{q'} ∈ [0, 1]` increase with `m`; a subsequence has
  `μ_i(m) → μ(m)` for all `m` (compactness of `[0, 1]^ℕ`); with `m₀` such that
  `sup μ - μ(m₀) < δ / 2`, a further subsequence has `μ_i(σ_i) - μ_i(m₀) ≤ δ` for scales
  `σ_i ≥ m₀` tending to infinity (`exists_subseq_mass`). *Head*: the children with
  `|α_l| ≥ e^{-m₀}`; there are at most `e^{q' m₀}` of them, so a subsequence has a constant number
  `h` of them and convergent coefficients; in increasing order of `l` they are the `u_l`, `l < h`
  (successive footprints). *Middle*: `e^{-σ_i} ≤ |α_l| < e^{-m₀}`, of norm at most
  `c_* · δ^{1/q'} c_*⁻¹` by the bound for `k = 0`. *Tail*: `|α_l| < e^{-σ_i}`. At most `σ_i` tail
  children have a footprint starting before `t₀ + σ_i` (successive footprints start at or after
  `t₀`); they have norm at most `c_* σ_i e^{-σ_i} → 0`. The other tail children form a group atom
  with `I = J = [t₀ + σ_i, max (t₀ + σ_i) (max J(u_i))]` ((low:left) holds as
  `|α_l| < e^{-σ_i}`), which escapes.
* *Record atoms* `u_i = ∑_{n ∈ A_i} α_n w_n Q_n`. The same mass argument with
  `ν_i(m) = ∑_{n ≤ λ_m} |α_n|^{4/3}` (`λ_m = label t₀ m`). *Head*: labels `n ≤ N₀ = λ_{m₀}`.
  *Middle*: `N₀ < n ≤ λ_{σ_i}`, of norm at most `δ^{3/4}` by (low:four) and Hölder's inequality.
  *Tail*: `n > L_i = λ_{σ_i}`. In each tail block at most `τ_n` entries start before
  `ℓ_i = τ_{L_i} ≥ σ_i`; they have total norm at most `∑_{n > L_i} s_{K(n)} τ_n / D_n ≤ L_i^{-20}`.
  The other tail entries form a record atom with `I = J = [ℓ_i, max ℓ_i (max I(u_i))]`
  (`ℓ_i ≤ τ_n` for tail labels), which escapes. The head is `∑_t c_t(i) a_t(i)` over the fixed
  finite set of triples `t = (n, j, κ)`, `n ≤ N₀`, `j < N₀`, `κ < 2` (constituent atom `κ` of
  entry `j` of the block of label `n`; zero coefficient and the zero atom with intervals `J(u_i)`
  if absent), with `|c_t(i)| ≤ 1`. A subsequence has convergent coefficients and, for each `t`,
  the sequence `a_t` escapes, or converges in norm to an element of `Y` (bounded intervals:
  finite dimension), or has `min I` bounded and `max I → ∞` (*unresolved*: these are the `u_c`).
  Eventually the assigned intervals of all unresolved constituents contain one level `B`; the
  entry intervals of a block are successive and contain the assigned intervals of their
  constituents, so in each block at most one entry contributes, whence
  `∑_{unresolved} |c_t(i)| ≤ ∑_n s_{K(n)}/D_n ≤ C₀` (`sum_norm_rCoef_le_of_meets`), and the same
  holds for the limits of the coefficients.

**Iteration** (`exists_approx`): by induction on `k`, for every `u` and `ε > 0` there are a
subsequence, `y ∈ Y`, `E` and `R_i` with `Rem k R_i J(u_i)` and `‖u_i - y - E_i - R_i‖ ≤ ε`
eventually. For `k + 1` apply one step with precision `ε / 2`, then the induction hypothesis to
the finitely many child sequences along a common subsequence (`exists_extraction_finset`) with
precision `ε / (2 (|L| + |C| + 1))`, and substitute.

**Conclusion**: for `η > 0` take `k` with `c_*⁻¹ (c_* + C₀)^k ≤ η / 2` and `ε = η / 2`; the
remainder has norm at most `η / 2`. A diagonal subsequence (`exists_diagonal`) serves all
`η = 1 / (m + 1)` at once.

## This file

Extraction lemmas for sequences (`exists_extraction_finset`, `exists_subseq_le_or_tendsto`,
`exists_subseq_const`, `exists_subseq_tendsto_pi`, `exists_subseq_mass`, `exists_diagonal`),
escaping combinations (`EscComb`), the three types of atoms (`mem_initial_or_record_or_group`)
and the finite-dimensional case (`exists_subseq_tendsto_atomEval`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Escape

/-! ### Extractions -/

/-- Finitely many properties of extractions, each stable under further extraction and each
achievable by a further extraction, hold for a single further extraction. -/
theorem exists_extraction_finset {ι : Type*} (T : Finset ι) (Q : ι → (ℕ → ℕ) → Prop)
    (her : ∀ t ∈ T, ∀ φ ψ : ℕ → ℕ, StrictMono ψ → Q t φ → Q t (φ ∘ ψ))
    (ext : ∀ t ∈ T, ∀ φ : ℕ → ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q t (φ ∘ ψ)) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ t ∈ T, Q t (φ ∘ ψ) := by
  classical
  induction T using Finset.induction_on generalizing φ with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert t T _ ih =>
    obtain ⟨ψ₁, hψ₁, h₁⟩ := ih (fun t' ht' => her t' (Finset.mem_insert_of_mem ht'))
      (fun t' ht' => ext t' (Finset.mem_insert_of_mem ht')) φ
    obtain ⟨ψ₂, hψ₂, h₂⟩ := ext t (Finset.mem_insert_self t T) (φ ∘ ψ₁)
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact h₂
    · exact her t' (Finset.mem_insert_of_mem ht') _ ψ₂ hψ₂ (h₁ t' ht')

/-- A sequence of natural numbers has a bounded subsequence or tends to infinity. -/
theorem exists_subseq_le_or_tendsto (x : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∃ B, ∀ i, x (ψ i) ≤ B) ∨ Tendsto (x ∘ ψ) atTop atTop) := by
  by_cases h : ∃ B, ∃ᶠ i in atTop, x i ≤ B
  · obtain ⟨B, hB⟩ := h
    obtain ⟨ψ, hψ, hψB⟩ := extraction_of_frequently_atTop hB
    exact ⟨ψ, hψ, Or.inl ⟨B, hψB⟩⟩
  · push Not at h
    refine ⟨id, strictMono_id, Or.inr (tendsto_atTop.2 fun B => ?_)⟩
    exact (h B).mono fun i hi => hi.le

/-- A bounded sequence of natural numbers has a constant subsequence. -/
theorem exists_subseq_const {x : ℕ → ℕ} {B : ℕ} (hx : ∀ i, x i ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c, ∀ i, x (ψ i) = c := by
  have : ∃ c, ∃ᶠ i in atTop, x i = c := by
    by_contra h
    push Not at h
    have h' : ∀ᶠ i in atTop, ∀ c ∈ Finset.range (B + 1), x i ≠ c :=
      (eventually_all_finset _).2 fun c _ => h c
    obtain ⟨i, hi⟩ := h'.exists
    exact hi (x i) (Finset.mem_range.2 (Nat.lt_succ_of_le (hx i))) rfl
  obtain ⟨c, hc⟩ := this
  obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hc
  exact ⟨ψ, hψ, c, hψc⟩

/-- A countable family of sequences in a compact set has a pointwise convergent subsequence
(sequential compactness of countable products). -/
theorem exists_subseq_tendsto_pi {ι E : Type*} [Countable ι] [TopologicalSpace E]
    [FirstCountableTopology E] {K : Set E} (hK : IsCompact K) {x : ℕ → ι → E}
    (hx : ∀ i t, x i t ∈ K) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ lim : ι → E,
      ∀ t, Tendsto (fun i => x (ψ i) t) atTop (𝓝 (lim t)) := by
  have hc : IsCompact (Set.univ.pi fun _ : ι => K) := isCompact_univ_pi fun _ => hK
  obtain ⟨lim, -, ψ, hψ, hlim⟩ := hc.tendsto_subseq (x := x) fun i =>
    Set.mem_univ_pi.2 fun t => hx i t
  exact ⟨ψ, hψ, lim, fun t => tendsto_pi_nhds.1 hlim t⟩

/-- **Masses.** For functions `μ_i : ℕ → [0, 1]` and `δ > 0`, a subsequence has
`μ_i(σ_i) - μ_i(m₀) ≤ δ` for a fixed `m₀` and scales `σ_i ≥ m₀` tending to infinity. -/
theorem exists_subseq_mass {μ : ℕ → ℕ → ℝ} (h0 : ∀ i m, 0 ≤ μ i m) (h1 : ∀ i m, μ i m ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (m₀ : ℕ) (σ : ℕ → ℕ), Tendsto σ atTop atTop ∧ (∀ i, m₀ ≤ σ i) ∧
      ∀ i, μ (ψ i) (σ i) - μ (ψ i) m₀ ≤ δ := by
  obtain ⟨ψ₁, hψ₁, lim, hlim⟩ := exists_subseq_tendsto_pi (ι := ℕ) (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (x := μ) fun i m => ⟨h0 i m, h1 i m⟩
  have hlim1 : ∀ m, lim m ≤ 1 := fun m => le_of_tendsto' (hlim m) fun i => h1 _ m
  have hbdd : BddAbove (Set.range lim) := ⟨1, by rintro _ ⟨m, rfl⟩; exact hlim1 m⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, (⨆ m, lim m) - δ / 2 < lim m₀ :=
    exists_lt_of_lt_ciSup (by linarith)
  have hev : ∀ p, ∀ᶠ i in atTop, μ (ψ₁ i) (max p m₀) - μ (ψ₁ i) m₀ < δ := by
    intro p
    have ht := (hlim (max p m₀)).sub (hlim m₀)
    have hle : lim (max p m₀) - lim m₀ < δ := by
      have := le_ciSup hbdd (max p m₀); linarith
    exact ht.eventually (gt_mem_nhds hle)
  obtain ⟨ψ₂, hψ₂, h⟩ := extraction_forall_of_eventually hev
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, m₀, fun i => max i m₀, ?_, fun i => le_max_right _ _,
    fun i => (h i).le⟩
  exact tendsto_atTop_mono (fun i => le_max_left i m₀) tendsto_id

/-- **Diagonal extraction.** Properties `P m` of extractions which can be achieved by a further
extraction, are stable under reindexing along sequences tending to infinity and only depend on
the eventual values, hold simultaneously for one extraction. -/
theorem exists_diagonal {P : ℕ → (ℕ → ℕ) → Prop}
    (hext : ∀ m (φ : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ))
    (hher : ∀ m (φ χ : ℕ → ℕ), P m φ → Tendsto χ atTop atTop → P m (φ ∘ χ))
    (hev : ∀ m (φ φ' : ℕ → ℕ), P m φ → (∀ᶠ i in atTop, φ' i = φ i) → P m φ') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  choose ψ hψ hP using hext
  let Φ : ℕ → ℕ → ℕ := fun m => Nat.rec (ψ 0 id) (fun m Φm => Φm ∘ ψ (m + 1) Φm) m
  have hΦs : ∀ m, Φ (m + 1) = Φ m ∘ ψ (m + 1) (Φ m) := fun m => rfl
  have hPΦ : ∀ m, P m (Φ m) := by
    intro m
    cases m with
    | zero => exact hP 0 id
    | succ m => rw [hΦs]; exact hP (m + 1) (Φ m)
  have hC : ∀ m n, m ≤ n → ∃ C : ℕ → ℕ, StrictMono C ∧ Φ n = Φ m ∘ C := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n _ ih =>
      obtain ⟨C, hC, hn⟩ := ih
      exact ⟨C ∘ ψ (n + 1) (Φ n), hC.comp (hψ _ _), by rw [hΦs, hn]; rfl⟩
  have hmono : ∀ m, StrictMono (Φ m) := by
    intro m
    obtain ⟨C, hC, h⟩ := hC 0 m (Nat.zero_le m)
    rw [h]
    exact (hψ 0 id).comp hC
  refine ⟨fun i => Φ i i, strictMono_nat_of_lt_succ fun i => ?_, fun m => ?_⟩
  · show Φ i i < Φ (i + 1) (i + 1)
    rw [hΦs]
    exact hmono i (lt_of_lt_of_le (Nat.lt_succ_self i) ((hψ (i + 1) (Φ i)).id_le (i + 1)))
  · choose C hCmono hCeq using hC m
    let χ : ℕ → ℕ := fun i => if h : m ≤ i then C i h i else i
    have hχ : Tendsto χ atTop atTop := by
      refine tendsto_atTop_mono (fun i => ?_) tendsto_id
      simp only [χ]
      split_ifs with h
      · exact (hCmono i h).id_le i
      · exact le_rfl
    refine hev m _ _ (hher m (Φ m) χ (hPΦ m) hχ) ?_
    filter_upwards [eventually_ge_atTop m] with i hi
    simp only [Function.comp_apply, χ, hi, ↓reduceDIte]
    rw [hCeq i hi]
    rfl

/-! ### Escaping combinations -/

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- An *escaping combination*: `E i = ∑_k a_k w_k(i)` for finitely many fixed scalars `a_k` and
escaping sequences of atoms `w_k`. -/
def EscComb (E : ℕ → StrongDual 𝕜 (Space 𝕜 S)) : Prop :=
  ∃ (K : ℕ) (a : Fin K → 𝕜) (w : Fin K → ℕ → ↥(V 𝕜 S)), (∀ k, Escaping S (w k)) ∧
    ∀ i, E i = ∑ k, a k • atomEval 𝕜 S (w k i)

variable {S}

namespace EscComb

theorem zero : EscComb S (fun _ => (0 : StrongDual 𝕜 (Space 𝕜 S))) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun _ => by simp⟩

theorem atom {w : ℕ → ↥(V 𝕜 S)} (hw : Escaping S w) :
    EscComb S (fun i => atomEval 𝕜 S (w i)) :=
  ⟨1, fun _ => 1, fun _ => w, fun _ => hw, fun i => by simp⟩

theorem add {E E' : ℕ → StrongDual 𝕜 (Space 𝕜 S)} (hE : EscComb S E) (hE' : EscComb S E') :
    EscComb S (fun i => E i + E' i) := by
  obtain ⟨K, a, w, hw, hE⟩ := hE
  obtain ⟨K', a', w', hw', hE'⟩ := hE'
  refine ⟨K + K', Fin.append a a', Fin.append w w', fun k => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]; exact hw k
    · rw [Fin.append_right]; exact hw' k
  · show E i + E' i = _
    rw [Fin.sum_univ_add, hE i, hE' i]
    simp only [Fin.append_left, Fin.append_right]

theorem const_smul {E : ℕ → StrongDual 𝕜 (Space 𝕜 S)} (hE : EscComb S E) (c : 𝕜) :
    EscComb S (fun i => c • E i) := by
  obtain ⟨K, a, w, hw, hE⟩ := hE
  refine ⟨K, fun k => c * a k, w, hw, fun i => ?_⟩
  show c • E i = _
  rw [hE i, Finset.smul_sum]
  simp only [smul_smul]

theorem sum {ι : Type*} (s : Finset ι) {E : ι → ℕ → StrongDual 𝕜 (Space 𝕜 S)}
    (hE : ∀ t ∈ s, EscComb S (E t)) : EscComb S (fun i => ∑ t ∈ s, E t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (S := S))
  | insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact add (hE t (Finset.mem_insert_self t s))
      (ih fun t' ht' => hE t' (Finset.mem_insert_of_mem ht'))

theorem comp {E : ℕ → StrongDual 𝕜 (Space 𝕜 S)} (hE : EscComb S E) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : EscComb S (E ∘ χ) := by
  obtain ⟨K, a, w, hw, hE⟩ := hE
  exact ⟨K, a, fun k => w k ∘ χ, fun k => (hw k).comp hχ, fun i => hE (χ i)⟩

theorem exists_bound {E : ℕ → StrongDual 𝕜 (Space 𝕜 S)} (hE : EscComb S E) :
    ∃ C, ∀ i, ‖E i‖ ≤ C := by
  obtain ⟨K, a, w, -, hE⟩ := hE
  refine ⟨∑ k, ‖a k‖, fun i => ?_⟩
  rw [hE i]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_atomEval_le _)

end EscComb

/-! ### Atoms -/

variable (S)

/-- Every atom is an initial atom, a record atom over `V` or a group atom over `V`. -/
theorem mem_initial_or_record_or_group {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) :
    a ∈ initialAtoms 𝕜 S ∨ a ∈ recordAtoms S (V 𝕜 S) ∨ a ∈ groupAtoms S (V 𝕜 S) := by
  obtain ⟨s, hs⟩ := mem_V_iff.1 ha
  induction s with
  | zero => exact Or.inl hs
  | succ s ih =>
    rcases hs with (hs | hs) | hs
    · exact ih hs
    · exact Or.inr (Or.inl (recordAtoms_mono (stage_subset_V s) hs))
    · exact Or.inr (Or.inr (groupAtoms_mono (stage_subset_V s) hs))

/-- A subsequence of a sequence of atoms consists of atoms of one type. -/
theorem exists_subseq_type (u : ℕ → ↥(V 𝕜 S)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∀ i, (u (ψ i)).1 ∈ initialAtoms 𝕜 S) ∨
      (∀ i, (u (ψ i)).1 ∈ recordAtoms S (V 𝕜 S)) ∨ (∀ i, (u (ψ i)).1 ∈ groupAtoms S (V 𝕜 S))) := by
  have h : ∃ᶠ i in atTop, (u i).1 ∈ initialAtoms 𝕜 S ∨ (u i).1 ∈ recordAtoms S (V 𝕜 S) ∨
      (u i).1 ∈ groupAtoms S (V 𝕜 S) :=
    Frequently.of_forall fun i => mem_initial_or_record_or_group S (u i).2
  rw [frequently_or_distrib, frequently_or_distrib] at h
  rcases h with h | h | h
  · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop h
    exact ⟨ψ, hψ, Or.inl h⟩
  · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop h
    exact ⟨ψ, hψ, Or.inr (Or.inl h)⟩
  · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop h
    exact ⟨ψ, hψ, Or.inr (Or.inr h)⟩

variable {S}

theorem atomEval_eq_toDual (a : ↥(V 𝕜 S)) : atomEval 𝕜 S a = toDual 𝕜 S a.1.f :=
  (toDual_eq_atomEval a.2).symm

/-- The functional of a finitely supported array, supported in `{0, …, N - 1}`, is a combination
of the coordinate functionals `e_j^*`, `j < N`. -/
theorem toDual_eq_sum_of_support {f : ℕ →₀ 𝕜} {N : ℕ} (hf : ∀ j, N ≤ j → f j = 0) :
    toDual 𝕜 S f = ∑ j ∈ Finset.range N, f j • coordFun 𝕜 S j := by
  rw [toDual, Finsupp.linearCombination_apply]
  refine Finsupp.sum_of_support_subset f (fun j hj => ?_) _ (fun j _ => zero_smul _ _)
  rw [Finset.mem_range]
  by_contra h
  exact Finsupp.mem_support_iff.1 hj (hf j (not_lt.1 h))

theorem coordFun_mem_atomSpan (j : ℕ) : coordFun 𝕜 S j ∈ atomSpan S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨coordAtom 𝕜 S j, coordAtom_mem_V j⟩,
    rfl⟩)

theorem atomEval_mem_atomSpan (a : ↥(V 𝕜 S)) : atomEval 𝕜 S a ∈ atomSpan S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **The finite-dimensional case.** Atoms supported in a fixed finite set of coordinates have a
subsequence converging in norm to an element of `Y` (coefficients of modulus at most one). -/
theorem exists_subseq_tendsto_atomEval {a : ℕ → ↥(V 𝕜 S)} {N : ℕ}
    (ha : ∀ i j, N ≤ j → (a i).1.f j = 0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y ∈ atomSpan S,
      Tendsto (fun i => atomEval 𝕜 S (a (ψ i))) atTop (𝓝 y) := by
  obtain ⟨ψ, hψ, b, hb⟩ := exists_subseq_tendsto_pi (ι := ℕ) (isCompact_closedBall (0 : 𝕜) 1)
    (x := fun i j => (a i).1.f j) fun i j => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_apply_le_one S (a i).2 j
  refine ⟨ψ, hψ, ∑ j ∈ Finset.range N, b j • coordFun 𝕜 S j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (coordFun_mem_atomSpan j), ?_⟩
  have e : ∀ i, atomEval 𝕜 S (a (ψ i)) =
      ∑ j ∈ Finset.range N, (a (ψ i)).1.f j • coordFun 𝕜 S j := fun i => by
    rw [atomEval_eq_toDual, toDual_eq_sum_of_support (ha (ψ i))]
  simp only [e]
  exact tendsto_finsetSum _ fun j _ => (hb j).smul_const _

end Escape

end NormAttainment.Construction
