module

public import NormAttainment.Construction.OneBlock

/-!
# The signed sums of one record: setup, initial and group atoms (Section 2.5 of the draft)

We prove (low:ind) by induction on the testing atom (`V_induction`). Fix a record `ρ` of root
`L`, valid over `V`, whose vectors `x_p`, `p = (k, j)` (`k < L`, `j < m_k = ρ.label S k`), are
in the unit ball, satisfy (low:select) in each block with cuts `P(m) > τ_m + t₀ + m^{10}`, and
whose entry intervals `I_p` start after `P(m_k)` (`Primal`). Fix signs `θ` with `‖θ‖ ≤ 1`.
For a finite set `s` of primal entries let `u(s) = ∑_{p ∈ s} c_p x_p`, `c_p = b_L m_p^{-1/2} θ_p`
(`evalOn f s` is the value of `f` on `u(s)`), `mass(s) = ∑_{p ∈ s} 1/m_p` and
`R(s) = mass(s)^{1/q}` (`dens`); the signed sums of the statement are the `u(s)` with
`s = {(k, j) : j ∈ H_k}`. The claim `IndBound` for an atom `v`: for every `s`,
`|v(u(s))| ≤ B_0 R(s)`, and `|v(u(s))| ≤ A_0 R(s)` if `min I_v > τ_L` or `s` lies in one block,
where `A_0 = 100 b_L s_L` and `B_0 = D_L^{1/25} A_0`.

**Basic facts.** The intervals `I_p` are pairwise disjoint; `|c_p| ≤ b_L R(s)` for `p ∈ s`, as
`m_p^{-1/2} ≤ m_p^{-1/q} ≤ mass(s)^{1/q}`; a functional supported in the coordinates of an
interval `K` vanishes on the `x_p` with `I_p` not meeting `K`. For an entry with
`d = c_0 v_0 + c_1 v_1`, `|c_0| + |c_1| ≤ 1`, every bound valid for the constituents `v_i` with
`c_i ≠ 0` holds for `d` (`norm_evalOn_d_le`).

**Initial atoms** are supported in at most two consecutive levels and have modulus at most
`‖x_p‖ ≤ 1` on each `x_p`; at most two `I_p` meet these levels, so
`|v(u(s))| ≤ 2 b_L R(s) ≤ A_0 R(s)`.

**Group atoms** `v = c_* ∑_l α_l v_l` with successive footprints `J_l`. Call `p ∈ s` crossing
if `I_p` meets two footprints, and let `s_l` be the set of non-crossing `p` with `I_p` meeting
`J_l`. Then `v_l(u(s)) = v_l(u(s_cross)) + v_l(u(s_l))`.
* Crossing part: each `J_l` meets at most two crossing `I_p`, so by the two-term power bound and
  (low:q) on each `x_p`, `∑_l |v_l(u(s_cross))|^q ≤ 2^{q-1} c_*^{-q} ∑_{p ∈ s_cross} |c_p|^q`.
  As `|c_p|^q ≤ b_L^q / m_p`, Hölder's inequality bounds this part of `v(u(s))` by `2 b_L R(s)`.
* Non-crossing part: the `s_l` are disjoint subsets of `s`; by Hölder's inequality,
  `|c_* ∑_l α_l v_l(u(s_l))| ≤ c_* X R(s)` if `|v_l(u(s_l))| ≤ X R(s_l)` for all `l`, with
  `X = B_0` in general and `X = A_0` if `s` lies in one block (induction hypothesis). If
  `min I_v > τ_L`, then `|α_l| ≤ e^{t₀ - min I_v} ≤ L^{-10}` by (low:left); the children with
  `s_l` in one block cost at most `c_* A_0 R(s)`, and there are at most `L` others (the first
  block of `s_l` determines `l` among them, by the order of the footprints and of the
  entries), costing at most `c_* L ⬝ L^{-10} B_0 R(s)`.
* Totals: `2 b_L + c_* B_0 ≤ B_0`, `2 b_L + c_* A_0 ≤ A_0`, `2 b_L + c_* A_0 + c_* L^{-9} B_0 ≤ A_0`.

**Record atoms**: see `Construction/RecordTests.lean` and `Construction/Induction.lean`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The constant `A_0 = 100 b_L s_L` of (low:ind). -/
def indA (L : ℕ) : ℝ := 100 * bL L * sL L

/-- The constant `B_0 = D_L^{1/25} A_0` of (low:ind). -/
def indB (L : ℕ) : ℝ := DN L ^ (1 / 25 : ℝ) * indA L

/-- A set of primal entries `p = (k, j)` of a record: `k < L` and `j < m_k`. -/
def InRecord (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, p.1 < ρ.root ∧ p.2 < ρ.label S p.1

/-- A set of primal entries within one block. -/
def SingleBlock (s : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1

instance (s : Finset (ℕ × ℕ)) : Decidable (SingleBlock s) := by
  unfold SingleBlock; infer_instance

/-- The coefficient `b_L m_k^{-1/2} θ_{kj}` of `x_{kj}` in the signed sum. -/
def sgnCoef (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (p : ℕ × ℕ) : 𝕜 :=
  ((bL ρ.root * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) * θ p.1 p.2

/-- The value of `f` on the partial signed sum `u(s)` over the primal entries in `s`. -/
def evalOn (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (f : ℕ →₀ 𝕜) (s : Finset (ℕ × ℕ)) : 𝕜 :=
  ∑ p ∈ s, sgnCoef S ρ θ p * pair f (ρ.entry p.1 p.2).x

/-- The mass `∑_{p ∈ s} 1/m_p` of a set of primal entries. -/
def mass (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) : ℝ := ∑ p ∈ s, ((ρ.label S p.1 : ℝ))⁻¹

/-- The density `R(s) = mass(s)^{1/q}`. -/
def dens (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) : ℝ := mass S ρ s ^ (1 / qExp)

/-- The assumptions of (low:ind) on the primal record and the signs. -/
structure Primal (P : ℕ → ℕ) (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) : Prop where
  valid : ρ.Valid S (V 𝕜 S)
  cutP : ∀ m, tauN m + S.t₀ + m ^ 10 < P m
  norm_x : ∀ k < ρ.root, ∀ j < ρ.label S k, ‖ι 𝕜 S (ρ.entry k j).x‖ ≤ 1
  sel : ∀ k < ρ.root, SelectCondition S (ρ.label S k) (P (ρ.label S k))
    fun j => ι 𝕜 S (ρ.entry k j).x
  cut : ∀ k < ρ.root, ∀ j < ρ.label S k, P (ρ.label S k) < (ρ.entry k j).I.lo
  norm_θ : ∀ k j, ‖θ k j‖ ≤ 1

/-- The claim (low:ind) for one testing atom. -/
def IndBound (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (a : Atom 𝕜) : Prop :=
  ∀ s, InRecord S ρ s →
    ‖evalOn S ρ θ a.f s‖ ≤ indB ρ.root * dens S ρ s ∧
    (tauN ρ.root < a.I.lo ∨ SingleBlock s → ‖evalOn S ρ θ a.f s‖ ≤ indA ρ.root * dens S ρ s)

/-- The primal entries of block `k` in `s`, indexed by `Fin m_k`. -/
def blockSet (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) (k : ℕ) : Finset (Fin (ρ.label S k)) :=
  Finset.univ.filter fun j => (k, (j : ℕ)) ∈ s

variable {S}

/-! ### Linearity and splitting -/

section Basic

variable {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

theorem evalOn_add (f g : ℕ →₀ 𝕜) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ (f + g) s = evalOn S ρ θ f s + evalOn S ρ θ g s := by
  simp only [evalOn, pair_add_left, mul_add, Finset.sum_add_distrib]

theorem evalOn_smul (c : 𝕜) (f : ℕ →₀ 𝕜) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ (c • f) s = c * evalOn S ρ θ f s := by
  simp only [evalOn, pair_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem evalOn_sum {ι : Type*} (t : Finset ι) (f : ι → ℕ →₀ 𝕜) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ (∑ i ∈ t, f i) s = ∑ i ∈ t, evalOn S ρ θ (f i) s := by
  simp only [evalOn, pair_sum_left, Finset.mul_sum]
  exact Finset.sum_comm

theorem evalOn_zero (s : Finset (ℕ × ℕ)) : evalOn S ρ θ 0 s = 0 := by simp [evalOn]

theorem evalOn_empty (f : ℕ →₀ 𝕜) : evalOn S ρ θ f ∅ = 0 := by simp [evalOn]

theorem evalOn_d (e : Entry 𝕜) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ e.d s =
      e.coef 0 * evalOn S ρ θ (e.atom 0).f s + e.coef 1 * evalOn S ρ θ (e.atom 1).f s := by
  rw [Entry.d_eq, evalOn_add, evalOn_smul, evalOn_smul]

theorem evalOn_Q (D : RecordAtomData 𝕜) (n : ℕ) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ (D.Q n) s = ((qCoef n (D.r n) : ℝ) : 𝕜) *
      ∑ j ∈ D.R n, D.θ n j * evalOn S ρ θ (D.entry n j).d s := by
  rw [RecordAtomData.Q, evalOn_smul, evalOn_sum]
  simp only [evalOn_smul]

theorem evalOn_recordF (D : RecordAtomData 𝕜) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ D.f s = ∑ n ∈ D.A, (D.α n * (D.weight n : 𝕜)) * evalOn S ρ θ (D.Q n) s := by
  rw [RecordAtomData.f, evalOn_sum]
  simp only [evalOn_smul]

theorem evalOn_groupF (G : GroupAtomData 𝕜) (s : Finset (ℕ × ℕ)) :
    evalOn S ρ θ G.f s = ((cStar : ℝ) : 𝕜) * ∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f s := by
  rw [GroupAtomData.f, evalOn_smul, evalOn_sum]
  simp only [evalOn_smul]

theorem evalOn_filter_add (f : ℕ →₀ 𝕜) (s : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    evalOn S ρ θ f (s.filter P) + evalOn S ρ θ f (s.filter fun p => ¬ P p) = evalOn S ρ θ f s :=
  Finset.sum_filter_add_sum_filter_not s P _

theorem evalOn_eq_of_forall {f g : ℕ →₀ 𝕜} {s : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ s, pair f (ρ.entry p.1 p.2).x = pair g (ρ.entry p.1 p.2).x) :
    evalOn S ρ θ f s = evalOn S ρ θ g s :=
  Finset.sum_congr rfl fun p hp => by rw [h p hp]

theorem InRecord.mono {s s' : Finset (ℕ × ℕ)} (h : InRecord S ρ s') (hs : s ⊆ s') :
    InRecord S ρ s := fun p hp => h p (hs hp)

theorem InRecord.filter {s : Finset (ℕ × ℕ)} (h : InRecord S ρ s) (P : ℕ × ℕ → Prop)
    [DecidablePred P] : InRecord S ρ (s.filter P) := h.mono (Finset.filter_subset _ _)

theorem SingleBlock.mono {s s' : Finset (ℕ × ℕ)} (h : SingleBlock s') (hs : s ⊆ s') :
    SingleBlock s := fun p hp p' hp' => h p (hs hp) p' (hs hp')

/-! ### Mass and density -/

theorem mass_nonneg (s : Finset (ℕ × ℕ)) : 0 ≤ mass S ρ s :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)

theorem mass_mono {s s' : Finset (ℕ × ℕ)} (h : s ⊆ s') : mass S ρ s ≤ mass S ρ s' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => inv_nonneg.2 (Nat.cast_nonneg _)

theorem dens_nonneg (s : Finset (ℕ × ℕ)) : 0 ≤ dens S ρ s := Real.rpow_nonneg (mass_nonneg s) _

theorem dens_mono {s s' : Finset (ℕ × ℕ)} (h : s ⊆ s') : dens S ρ s ≤ dens S ρ s' :=
  Real.rpow_le_rpow (mass_nonneg s) (mass_mono h) (by norm_num [qExp])

theorem dens_rpow (s : Finset (ℕ × ℕ)) : dens S ρ s ^ qExp = mass S ρ s := by
  rw [dens, ← Real.rpow_mul (mass_nonneg s), one_div_mul_cancel qExp_pos.ne', Real.rpow_one]

end Basic

/-! ### The primal record -/

section Primal

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

namespace Primal

theorem entry_valid (hpr : Primal S P ρ θ) {k j : ℕ} (hk : k < ρ.root) (hj : j < ρ.label S k) :
    (ρ.entry k j).Valid S (V 𝕜 S) :=
  hpr.valid.entry_valid' hk (by rw [hpr.valid.length_block k hk]; exact hj)

theorem isBlockLabel (hpr : Primal S P ρ θ) (k : ℕ) : IsBlockLabel S.t₀ (ρ.label S k) :=
  hpr.valid.isBlockLabel_label k

theorem isLabel (hpr : Primal S P ρ θ) (k : ℕ) : IsLabel S.t₀ (ρ.label S k) :=
  (hpr.isBlockLabel k).isLabel

theorem isLabel_root (hpr : Primal S P ρ θ) : IsLabel S.t₀ ρ.root := hpr.valid.isRoot.isLabel

theorem root_lt_label (hpr : Primal S P ρ θ) (k : ℕ) : ρ.root < ρ.label S k :=
  hpr.valid.root_lt_label k

theorem label_lt_label (hpr : Primal S P ρ θ) {k k' : ℕ} (hkk' : k < k') (hk' : k' < ρ.root) :
    ρ.label S k < ρ.label S k' :=
  hpr.valid.label_lt_label hkk' hk'

theorem label_inj (hpr : Primal S P ρ θ) {k k' : ℕ} (hk : k < ρ.root) (hk' : k' < ρ.root)
    (h : ρ.label S k = ρ.label S k') : k = k' := by
  rcases lt_trichotomy k k' with hkk' | rfl | hkk'
  · exact absurd h (hpr.label_lt_label hkk' hk').ne
  · rfl
  · exact absurd h (hpr.label_lt_label hkk' hk).ne'

theorem label_lt_iff (hpr : Primal S P ρ θ) {k k' : ℕ} (hk : k < ρ.root) (hk' : k' < ρ.root) :
    ρ.label S k < ρ.label S k' ↔ k < k' := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rcases h'.lt_or_eq with h'' | rfl
    · exact absurd (hpr.label_lt_label h'' hk) (not_lt.2 h.le)
    · exact lt_irrefl _ h
  · exact fun h => hpr.label_lt_label h hk'

/-- Primal entries in lexicographic order have successive intervals. -/
theorem precedes (hpr : Primal S P ρ θ) {p p' : ℕ × ℕ} (hp : p.1 < ρ.root ∧ p.2 < ρ.label S p.1)
    (hp' : p'.1 < ρ.root ∧ p'.2 < ρ.label S p'.1) (h : p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2 < p'.2) :
    (ρ.entry p.1 p.2).I.Precedes (ρ.entry p'.1 p'.2).I := by
  rcases h with h | ⟨h1, h2⟩
  · exact hpr.valid.precedes_of_block_lt h hp'.1
      (by rw [hpr.valid.length_block _ hp.1]; exact hp.2)
      (by rw [hpr.valid.length_block _ hp'.1]; exact hp'.2)
  · rw [h1]
    exact hpr.valid.precedes_of_lt hp'.1 h2
      (by rw [hpr.valid.length_block _ hp'.1]; exact hp'.2)

/-- Distinct primal entries have disjoint intervals. -/
theorem not_meets (hpr : Primal S P ρ θ) {p p' : ℕ × ℕ} (hp : p.1 < ρ.root ∧ p.2 < ρ.label S p.1)
    (hp' : p'.1 < ρ.root ∧ p'.2 < ρ.label S p'.1) (hne : p ≠ p') :
    ¬ (ρ.entry p.1 p.2).I.Meets (ρ.entry p'.1 p'.2).I := by
  rcases lt_trichotomy p.1 p'.1 with h | h | h
  · exact (hpr.precedes hp hp' (Or.inl h)).not_meets
  · have h2 : p.2 ≠ p'.2 := fun h2 => hne (Prod.ext h h2)
    rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact (hpr.precedes hp hp' (Or.inr ⟨h, h2⟩)).not_meets
    · exact (hpr.precedes hp' hp (Or.inr ⟨h.symm, h2⟩)).not_meets'
  · exact (hpr.precedes hp' hp (Or.inl h)).not_meets'

/-- A functional supported in `K` vanishes on the `x_p` with `I_p` not meeting `K`. -/
theorem pair_eq_zero (hpr : Primal S P ρ θ) {p : ℕ × ℕ} (hp : p.1 < ρ.root ∧ p.2 < ρ.label S p.1)
    {f : ℕ →₀ 𝕜} {K : LevelInterval} (hf : f.support ⊆ K.coords S.t₀)
    (hK : ¬ (ρ.entry p.1 p.2).I.Meets K) : pair f (ρ.entry p.1 p.2).x = 0 := by
  apply pair_eq_zero_of_disjoint
  exact Finset.disjoint_of_subset_left hf (Finset.disjoint_of_subset_right
    (hpr.entry_valid hp.1 hp.2).x_support (LevelInterval.disjoint_coords fun h => hK h.symm))

/-- Only the primal entries meeting the support interval of `f` contribute. -/
theorem evalOn_eq_filter (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    {f : ℕ →₀ 𝕜} {K : LevelInterval} (hf : f.support ⊆ K.coords S.t₀) :
    evalOn S ρ θ f s = evalOn S ρ θ f (s.filter fun p => (ρ.entry p.1 p.2).I.Meets K) := by
  unfold evalOn
  rw [Finset.sum_filter_of_ne]
  intro p hp hne
  by_contra hm
  exact hne (by rw [hpr.pair_eq_zero (hs p hp) hf hm, mul_zero])

theorem evalOn_eq_zero (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    {f : ℕ →₀ 𝕜} {K : LevelInterval} (hf : f.support ⊆ K.coords S.t₀)
    (hK : ∀ p ∈ s, ¬ (ρ.entry p.1 p.2).I.Meets K) : evalOn S ρ θ f s = 0 :=
  Finset.sum_eq_zero fun p hp => by rw [hpr.pair_eq_zero (hs p hp) hf (hK p hp), mul_zero]

theorem two_le_label (hpr : Primal S P ρ θ) (k : ℕ) : (2 : ℝ) ≤ ρ.label S k := by
  exact_mod_cast (hpr.isLabel k).two_le

/-- `m_p^{-1/2} ≤ R(s)` for `p ∈ s`. -/
theorem rpow_neg_half_le_dens (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ s) : (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ dens S ρ s := by
  have hm1 : (1 : ℝ) ≤ ρ.label S p.1 := le_trans (by norm_num) (hpr.two_le_label p.1)
  have hm0 : (0 : ℝ) < ρ.label S p.1 := by linarith
  have h1 : (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (ρ.label S p.1 : ℝ) ^ (-(1 / qExp)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num [qExp])
  have h2 : (ρ.label S p.1 : ℝ) ^ (-(1 / qExp)) = ((ρ.label S p.1 : ℝ))⁻¹ ^ (1 / qExp) := by
    rw [Real.rpow_neg hm0.le, Real.inv_rpow hm0.le]
  have h3 : ((ρ.label S p.1 : ℝ))⁻¹ ≤ mass S ρ s := by
    unfold mass
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ => ((ρ.label S p.1 : ℝ))⁻¹)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hp
  have h4 : ((ρ.label S p.1 : ℝ))⁻¹ ^ (1 / qExp) ≤ mass S ρ s ^ (1 / qExp) :=
    Real.rpow_le_rpow (inv_nonneg.2 hm0.le) h3 (by norm_num [qExp])
  unfold dens
  rw [← h2] at h4
  exact h1.trans h4

theorem norm_sgnCoef_le (hpr : Primal S P ρ θ) (p : ℕ × ℕ) :
    ‖sgnCoef S ρ θ p‖ ≤ bL ρ.root * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h0 : 0 ≤ bL ρ.root * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (bL_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sgnCoef, norm_mul, RCLike.norm_ofReal, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (hpr.norm_θ _ _)

theorem norm_sgnCoef_le_dens (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ s) : ‖sgnCoef S ρ θ p‖ ≤ bL ρ.root * dens S ρ s :=
  (hpr.norm_sgnCoef_le p).trans
    (mul_le_mul_of_nonneg_left (hpr.rpow_neg_half_le_dens hp) (bL_nonneg _))

/-- `|v(x_p)| ≤ 1` for atoms. -/
theorem norm_pair_le_one (hpr : Primal S P ρ θ) {p : ℕ × ℕ}
    (hp : p.1 < ρ.root ∧ p.2 < ρ.label S p.1) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) :
    ‖pair a.f (ρ.entry p.1 p.2).x‖ ≤ 1 :=
  (norm_pair_le_norm_ι ha _).trans (hpr.norm_x _ hp.1 _ hp.2)

end Primal

/-- **Constituents**: a bound valid for the atoms of an entry (with nonzero coefficients)
holds for its functional `d`. -/
theorem norm_evalOn_d_le {T : Set (Atom 𝕜)} {e : Entry 𝕜} (he : e.Valid S T)
    {s : Finset (ℕ × ℕ)} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ k, e.coef k ≠ 0 → ‖evalOn S ρ θ (e.atom k).f s‖ ≤ X) :
    ‖evalOn S ρ θ e.d s‖ ≤ X := by
  rw [evalOn_d]
  have hk : ∀ k, ‖e.coef k * evalOn S ρ θ (e.atom k).f s‖ ≤ ‖e.coef k‖ * X := fun k => by
    by_cases hk : e.coef k = 0
    · simp [hk]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)
  calc _ ≤ ‖e.coef 0 * evalOn S ρ θ (e.atom 0).f s‖ + ‖e.coef 1 * evalOn S ρ θ (e.atom 1).f s‖ :=
        norm_add_le _ _
    _ ≤ ‖e.coef 0‖ * X + ‖e.coef 1‖ * X := add_le_add (hk 0) (hk 1)
    _ = (‖e.coef 0‖ + ‖e.coef 1‖) * X := by ring
    _ ≤ 1 * X := mul_le_mul_of_nonneg_right he.coef_norm hX
    _ = X := one_mul X

end Primal

/-! ### One block -/

section Block

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

theorem map_blockSet {s : Finset (ℕ × ℕ)} {k : ℕ} (hs : InRecord S ρ s)
    (hk : ∀ p ∈ s, p.1 = k) :
    (blockSet S ρ s k).map ⟨fun j : Fin (ρ.label S k) => (k, (j : ℕ)),
      fun j j' h => Fin.ext (by simpa using congrArg Prod.snd h)⟩ = s := by
  ext p
  simp only [Finset.mem_map, blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hp
    have h1 := hk p hp
    have h2 := (hs p hp).2
    rw [h1] at h2
    have e : (k, p.2) = p := Prod.ext h1.symm rfl
    exact ⟨⟨p.2, h2⟩, by simpa [e] using hp, e⟩

theorem sum_blockSet {β : Type*} [AddCommMonoid β] {s : Finset (ℕ × ℕ)} {k : ℕ}
    (hs : InRecord S ρ s) (hk : ∀ p ∈ s, p.1 = k) (g : ℕ × ℕ → β) :
    ∑ p ∈ s, g p = ∑ j ∈ blockSet S ρ s k, g (k, j) := by
  conv_lhs => rw [← map_blockSet hs hk]
  rw [Finset.sum_map]
  rfl

theorem card_blockSet {s : Finset (ℕ × ℕ)} {k : ℕ} (hs : InRecord S ρ s)
    (hk : ∀ p ∈ s, p.1 = k) : (blockSet S ρ s k).card = s.card := by
  conv_rhs => rw [← map_blockSet hs hk]
  rw [Finset.card_map]

theorem card_le_label {s : Finset (ℕ × ℕ)} {k : ℕ} (hs : InRecord S ρ s)
    (hk : ∀ p ∈ s, p.1 = k) : s.card ≤ ρ.label S k := by
  rw [← card_blockSet hs hk]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le

theorem evalOn_eq_block {s : Finset (ℕ × ℕ)} {k : ℕ} (hs : InRecord S ρ s)
    (hk : ∀ p ∈ s, p.1 = k) (f : ℕ →₀ 𝕜) :
    evalOn S ρ θ f s = ((bL ρ.root : ℝ) : 𝕜) * pair f
      ((((ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) •
        ∑ j ∈ blockSet S ρ s k, θ k j • (ρ.entry k j).x) := by
  rw [evalOn, sum_blockSet hs hk, pair_smul_right, pair_sum_right, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sgnCoef, pair_smul_right]
  push_cast
  ring

theorem mass_eq_block {s : Finset (ℕ × ℕ)} {k : ℕ} (hk : ∀ p ∈ s, p.1 = k) :
    mass S ρ s = s.card / ρ.label S k := by
  unfold mass
  rw [Finset.sum_congr rfl (g := fun _ => ((ρ.label S k : ℝ))⁻¹) fun p hp => by rw [hk p hp],
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem Primal.mass_le_one (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)} {k : ℕ}
    (hs : InRecord S ρ s) (hk : ∀ p ∈ s, p.1 = k) : mass S ρ s ≤ 1 := by
  rw [mass_eq_block hk]
  have h0 : (0 : ℝ) < ρ.label S k := lt_of_lt_of_le (by norm_num) (hpr.two_le_label k)
  rw [div_le_one h0]
  exact_mod_cast card_le_label hs hk

/-- The vectors of block `k` form a successive family. -/
theorem Primal.succFamily (hpr : Primal S P ρ θ) {k : ℕ} (hk : k < ρ.root)
    (H : Finset (Fin (ρ.label S k))) :
    SuccFamily S H (fun j : Fin (ρ.label S k) => (ρ.entry k j).x) fun j => (ρ.entry k j).I :=
  ⟨fun j _ => hpr.norm_x k hk j j.2, fun j _ => (hpr.entry_valid hk j.2).x_support,
    fun j _ j' _ hjj' => hpr.valid.precedes_of_lt hk hjj'
      (by rw [hpr.valid.length_block k hk]; exact j'.2)⟩

/-- **Lemma (low:one)** on a block of the primal record. -/
theorem Primal.norm_evalOn_block_le (hpr : Primal S P ρ θ) {k : ℕ} (hk : k < ρ.root)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) (hsk : ∀ p ∈ s, p.1 = k) {a : Atom 𝕜}
    (ha : a ∈ V 𝕜 S) (haI : P (ρ.label S k) < a.I.lo) :
    ‖evalOn S ρ θ a.f s‖ ≤ bL ρ.root * min (dN (ρ.label S k) *
      ((s.card : ℝ) / ρ.label S k) ^ pN (ρ.label S k)) (6 * √((s.card : ℝ) / ρ.label S k)) := by
  have h := norm_pair_block_le_of_succFamily (hpr.isBlockLabel k) (hpr.cutP _)
    (hpr.succFamily hk (blockSet S ρ s k)) (hpr.sel k hk) (θ := fun j => θ k j)
    (fun j _ => hpr.norm_θ k j) ha haI
  rw [card_blockSet hs hsk] at h
  rw [evalOn_eq_block hs hsk, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (bL_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (bL_nonneg _)

/-- The first bound of Lemma (low:one) in terms of the density: `b_L d_m R(s)`. -/
theorem Primal.norm_evalOn_block_le_dens (hpr : Primal S P ρ θ) {k : ℕ} (hk : k < ρ.root)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) (hsk : ∀ p ∈ s, p.1 = k) {a : Atom 𝕜}
    (ha : a ∈ V 𝕜 S) (haI : P (ρ.label S k) < a.I.lo) :
    ‖evalOn S ρ θ a.f s‖ ≤ bL ρ.root * dN (ρ.label S k) * dens S ρ s := by
  refine (hpr.norm_evalOn_block_le hk hs hsk ha haI).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ?_) (bL_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (DN_pos _).le _)
  rw [← mass_eq_block hsk]
  have hp : 1 / qExp ≤ pN (ρ.label S k) := by
    have := (hpr.isLabel k).epsN_lt
    rw [pN]; norm_num [qExp]; linarith
  exact Real.rpow_le_rpow_of_exponent_ge' (mass_nonneg _) (hpr.mass_le_one hs hsk)
    (by norm_num [qExp]) hp

/-- The second bound of Lemma (low:one): `6 b_L √(h/m)`. -/
theorem Primal.norm_evalOn_block_le_sqrt (hpr : Primal S P ρ θ) {k : ℕ} (hk : k < ρ.root)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) (hsk : ∀ p ∈ s, p.1 = k) {a : Atom 𝕜}
    (ha : a ∈ V 𝕜 S) (haI : P (ρ.label S k) < a.I.lo) :
    ‖evalOn S ρ θ a.f s‖ ≤ bL ρ.root * (6 * √((s.card : ℝ) / ρ.label S k)) :=
  (hpr.norm_evalOn_block_le hk hs hsk ha haI).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (bL_nonneg _))

end Block

/-! ### The constants -/

section Constants

theorem one_le_sL {t₀ L : ℕ} (hL : IsLabel t₀ L) : 1 ≤ sL L :=
  Real.one_le_rpow (by exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L))
    (by norm_num)

theorem indA_nonneg (L : ℕ) : 0 ≤ indA L :=
  mul_nonneg (mul_nonneg (by norm_num) (bL_nonneg L)) (sL_nonneg L)

theorem one_le_DN_rpow (L : ℕ) : 1 ≤ DN L ^ (1 / 25 : ℝ) :=
  Real.one_le_rpow (one_le_DN L) (by norm_num)

theorem indA_le_indB (L : ℕ) : indA L ≤ indB L :=
  le_mul_of_one_le_left (indA_nonneg L) (one_le_DN_rpow L)

theorem indB_nonneg (L : ℕ) : 0 ≤ indB L := (indA_nonneg L).trans (indA_le_indB L)

theorem two_bL_le_indA {t₀ L : ℕ} (hL : IsLabel t₀ L) : 2 * bL L ≤ indA L / 50 := by
  have h := one_le_sL hL
  have hb := bL_nonneg L
  unfold indA
  nlinarith

/-- `D_L^{1/25} ≤ L`. -/
theorem DN_rpow_le_self {t₀ L : ℕ} (hL : IsLabel t₀ L) : DN L ^ (1 / 25 : ℝ) ≤ L := by
  have hD1 := one_le_DN L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L)
  calc DN L ^ (1 / 25 : ℝ) ≤ DN L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    _ = DN L := Real.rpow_one _
    _ ≤ (L : ℝ) ^ (1 / 100 : ℝ) := hL.DN_le_rpow
    _ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    _ = L := Real.rpow_one _

/-- `L ⬝ L^{-10} B_0 ≤ A_0`. -/
theorem mul_rpow_mul_indB_le {t₀ L : ℕ} (hL : IsLabel t₀ L) :
    (L : ℝ) * ((L : ℝ) ^ (-(10 : ℝ)) * indB L) ≤ indA L := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hA := indA_nonneg L
  have h1 : (L : ℝ) * (L : ℝ) ^ (-(10 : ℝ)) * DN L ^ (1 / 25 : ℝ) ≤ 1 := by
    have e : (L : ℝ) * (L : ℝ) ^ (-(10 : ℝ)) * (L : ℝ) = (L : ℝ) ^ (-(8 : ℝ)) := by
      rw [show (-(8 : ℝ)) = 1 + (-(10 : ℝ)) + 1 by norm_num, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_one]
    calc (L : ℝ) * (L : ℝ) ^ (-(10 : ℝ)) * DN L ^ (1 / 25 : ℝ)
        ≤ (L : ℝ) * (L : ℝ) ^ (-(10 : ℝ)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left (DN_rpow_le_self hL) (by positivity)
      _ = (L : ℝ) ^ (-(8 : ℝ)) := e
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  calc (L : ℝ) * ((L : ℝ) ^ (-(10 : ℝ)) * indB L)
      = ((L : ℝ) * (L : ℝ) ^ (-(10 : ℝ)) * DN L ^ (1 / 25 : ℝ)) * indA L := by
        rw [indB]; ring
    _ ≤ 1 * indA L := mul_le_mul_of_nonneg_right h1 hA
    _ = indA L := one_mul _

end Constants

/-! ### Initial atoms -/

section Initial

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

/-- Atoms supported in the coordinates of `K` cost at most `b_L R(s)` per primal interval
meeting `K`. -/
theorem Primal.norm_evalOn_le_card (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)}
    (hs : InRecord S ρ s) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) :
    ‖evalOn S ρ θ a.f s‖ ≤
      ((s.filter fun p => (ρ.entry p.1 p.2).I.Meets a.I).card : ℝ) *
        (bL ρ.root * dens S ρ s) := by
  rw [hpr.evalOn_eq_filter hs (basic_of_mem_V S a ha).support_subset_I]
  unfold evalOn
  have h0 : 0 ≤ bL ρ.root * dens S ρ s := mul_nonneg (bL_nonneg _) (dens_nonneg _)
  calc _ ≤ ∑ p ∈ s.filter (fun p => (ρ.entry p.1 p.2).I.Meets a.I),
        ‖sgnCoef S ρ θ p * pair a.f (ρ.entry p.1 p.2).x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ s.filter (fun p => (ρ.entry p.1 p.2).I.Meets a.I), bL ρ.root * dens S ρ s := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hps := (Finset.mem_filter.1 hp).1
        rw [norm_mul]
        calc _ ≤ (bL ρ.root * dens S ρ s) * 1 :=
              mul_le_mul (hpr.norm_sgnCoef_le_dens hps) (hpr.norm_pair_le_one (hs p hps) ha)
                (norm_nonneg _) h0
          _ = _ := mul_one _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem Primal.norm_evalOn_le_two (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)}
    (hs : InRecord S ρ s) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (hI : a.I.hi ≤ a.I.lo + 1) :
    ‖evalOn S ρ θ a.f s‖ ≤ 2 * bL ρ.root * dens S ρ s := by
  refine (hpr.norm_evalOn_le_card hs ha).trans ?_
  have hc := LevelInterval.card_filter_meets_le_of_pairwise (s := s)
    (I := fun p => (ρ.entry p.1 p.2).I)
    (fun p hp p' hp' hne => hpr.not_meets (hs p hp) (hs p' hp') hne) a.I
  have hc' : ((s.filter fun p => (ρ.entry p.1 p.2).I.Meets a.I).card : ℝ) ≤ 2 := by
    exact_mod_cast hc.trans (by omega)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (bL_nonneg _) (dens_nonneg _))

/-- **(low:ind) for initial atoms.** -/
theorem Primal.indBound_initial (hpr : Primal S P ρ θ) {a : Atom 𝕜}
    (ha : a ∈ initialAtoms 𝕜 S) : IndBound S ρ θ a := by
  have haV : a ∈ V 𝕜 S := initialAtoms_subset_V ha
  have key : ∀ s, InRecord S ρ s → ‖evalOn S ρ θ a.f s‖ ≤ 2 * bL ρ.root * dens S ρ s := by
    intro s hs
    rcases ha with ((⟨j, rfl⟩ | ⟨t, i, ht, rfl⟩) | ⟨hf0, -, -⟩)
    · exact hpr.norm_evalOn_le_two hs haV (by simp [coordAtom, LevelInterval.single])
    · exact hpr.norm_evalOn_le_two hs haV (by simp [walshAtom, LevelInterval.pairOf])
    · rw [hf0, evalOn_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (bL_nonneg _)) (dens_nonneg _)
  intro s hs
  have h2 := key s hs
  have hA := two_bL_le_indA hpr.isLabel_root
  have hA0 := indA_nonneg ρ.root
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hstrong : ‖evalOn S ρ θ a.f s‖ ≤ indA ρ.root * dens S ρ s :=
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hR)
  exact ⟨hstrong.trans (mul_le_mul_of_nonneg_right (indA_le_indB _) hR), fun _ => hstrong⟩

end Initial

/-! ### Group atoms -/

section Group

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

/-- **Hölder's inequality with densities**: if `|z_l| ≤ X R(s_l)` for disjoint subsets `s_l`
of `s` and `∑ |α_l|^{q'} ≤ 1`, then `|∑ α_l z_l| ≤ X R(s)`. -/
theorem norm_sum_mul_le_dens {ι : Type*} (t : Finset ι) (α z : ι → 𝕜)
    (hα : ∑ l ∈ t, ‖α l‖ ^ qDual ≤ 1) (sl : ι → Finset (ℕ × ℕ)) {s : Finset (ℕ × ℕ)}
    (hsub : ∀ l ∈ t, sl l ⊆ s)
    (hdisj : ∀ l ∈ t, ∀ l' ∈ t, l ≠ l' → Disjoint (sl l) (sl l')) {X : ℝ} (hX : 0 ≤ X)
    (hz : ∀ l ∈ t, ‖z l‖ ≤ X * dens S ρ (sl l)) :
    ‖∑ l ∈ t, α l * z l‖ ≤ X * dens S ρ s := by
  classical
  have h1 := norm_sum_mul_le_of_sum_rpow_le_one t α z holderConjugate_qExp hα
  have hq0 : (0 : ℝ) ≤ qExp := qExp_pos.le
  have h2 : ∑ l ∈ t, ‖z l‖ ^ qExp ≤ X ^ qExp * mass S ρ s := by
    calc ∑ l ∈ t, ‖z l‖ ^ qExp ≤ ∑ l ∈ t, X ^ qExp * mass S ρ (sl l) := by
          refine Finset.sum_le_sum fun l hl => ?_
          calc ‖z l‖ ^ qExp ≤ (X * dens S ρ (sl l)) ^ qExp :=
                Real.rpow_le_rpow (norm_nonneg _) (hz l hl) hq0
            _ = X ^ qExp * mass S ρ (sl l) := by
                rw [Real.mul_rpow hX (dens_nonneg _), dens_rpow]
      _ = X ^ qExp * mass S ρ (t.biUnion sl) := by
          rw [← Finset.mul_sum]
          congr 1
          unfold mass
          rw [Finset.sum_biUnion]
          intro l hl l' hl' hne
          exact hdisj l hl l' hl' hne
      _ ≤ X ^ qExp * mass S ρ s :=
          mul_le_mul_of_nonneg_left (mass_mono (Finset.biUnion_subset.2 hsub))
            (Real.rpow_nonneg hX _)
  have h3 : (∑ l ∈ t, ‖z l‖ ^ qExp) ^ (1 / qExp) ≤ (X ^ qExp * mass S ρ s) ^ (1 / qExp) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) h2
      (by norm_num [qExp])
  have h4 : (X ^ qExp * mass S ρ s) ^ (1 / qExp) = X * dens S ρ s := by
    rw [Real.mul_rpow (Real.rpow_nonneg hX _) (mass_nonneg _), ← Real.rpow_mul hX,
      mul_one_div_cancel qExp_pos.ne', Real.rpow_one, dens]
  exact h1.trans (h3.trans h4.le)

/-- **(low:q) on a primal vector**: `∑_l |v_l(x_p)|^q ≤ c_*^{-q}` for the children of a group
atom. -/
theorem Primal.sum_rpow_pair_le (hpr : Primal S P ρ θ) {G : GroupAtomData 𝕜}
    (hG : G.Valid S (V 𝕜 S)) {p : ℕ × ℕ} (hp : p.1 < ρ.root ∧ p.2 < ρ.label S p.1) :
    ∑ l ∈ G.s, ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qExp ≤ cStar⁻¹ ^ qExp := by
  classical
  let v : ℕ → ↥(V 𝕜 S) := fun l =>
    if hl : l ∈ G.s then ⟨G.ch l, hG.ch_mem l hl⟩ else ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩
  have hv : ∀ l ∈ G.s, (v l).1 = G.ch l := fun l hl => by simp [v, hl]
  have h := sum_rpow_atomEval_le S (s := G.s) v (fun l hl l' hl' h => by
    rw [hv l hl, hv l' hl']; exact hG.successive l hl l' hl' h) (ι 𝕜 S (ρ.entry p.1 p.2).x)
  have e : ∀ l ∈ G.s, ‖atomEval 𝕜 S (v l) (ι 𝕜 S (ρ.entry p.1 p.2).x)‖ =
      ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ := fun l hl => by rw [atomEval_ι, hv l hl]
  rw [Finset.sum_congr rfl fun l hl => by rw [e l hl]] at h
  have hc : (0 : ℝ) ≤ cStar⁻¹ := inv_nonneg.2 cStar_pos.le
  have h' : (∑ l ∈ G.s, ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qExp) ^ (1 / qExp) ≤
      cStar⁻¹ :=
    h.trans (mul_le_of_le_one_right hc (hpr.norm_x _ hp.1 _ hp.2))
  have hS0 : 0 ≤ ∑ l ∈ G.s, ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qExp :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  calc ∑ l ∈ G.s, ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qExp
      = ((∑ l ∈ G.s, ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qExp) ^ (1 / qExp)) ^ qExp := by
        rw [← Real.rpow_mul hS0, one_div_mul_cancel qExp_pos.ne', Real.rpow_one]
    _ ≤ cStar⁻¹ ^ qExp := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h' qExp_pos.le

/-- `(b_L m^{-1/2})^q ≤ b_L^q / m`. -/
theorem Primal.coef_rpow_le (hpr : Primal S P ρ θ) (k : ℕ) :
    (bL ρ.root * (ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ))) ^ qExp ≤
      bL ρ.root ^ qExp * ((ρ.label S k : ℝ))⁻¹ := by
  have hm1 : (1 : ℝ) ≤ ρ.label S k := le_trans (by norm_num) (hpr.two_le_label k)
  have hm0 : (0 : ℝ) < ρ.label S k := by linarith
  rw [Real.mul_rpow (bL_nonneg _) (Real.rpow_nonneg hm0.le _), ← Real.rpow_mul hm0.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (bL_nonneg _) _)
  calc (ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ) * qExp) ≤ (ρ.label S k : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num [qExp])
    _ = ((ρ.label S k : ℝ))⁻¹ := Real.rpow_neg_one _

/-- **The crossing entries of a group atom**: if every footprint meets at most two of the
intervals `I_p`, `p ∈ s`, then `|∑_l α_l v_l(u(s))| ≤ 2 c_*^{-1} b_L R(s)`. -/
theorem Primal.norm_sum_evalOn_cross_le (hpr : Primal S P ρ θ) {G : GroupAtomData 𝕜}
    (hG : G.Valid S (V 𝕜 S)) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    (h2 : ∀ l ∈ G.s, (s.filter fun p => (ρ.entry p.1 p.2).I.Meets (G.ch l).J).card ≤ 2) :
    ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f s‖ ≤ 2 * cStar⁻¹ * bL ρ.root * dens S ρ s := by
  classical
  set L := ρ.root
  set C : ℕ → Finset (ℕ × ℕ) := fun l =>
    s.filter fun p => (ρ.entry p.1 p.2).I.Meets (G.ch l).J with hC
  set y : ℕ × ℕ → ℕ → ℝ := fun p l =>
    bL L * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ with hy
  have hc0 : ∀ p : ℕ × ℕ, 0 ≤ bL L * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ)) := fun p =>
    mul_nonneg (bL_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hy0 : ∀ p l, 0 ≤ y p l := fun p l => mul_nonneg (hc0 p) (norm_nonneg _)
  have hq1 : (1 : ℝ) ≤ qExp := by norm_num [qExp]
  have hq0 : (0 : ℝ) ≤ qExp := by norm_num [qExp]
  -- each child
  have hz : ∀ l ∈ G.s, ‖evalOn S ρ θ (G.ch l).f s‖ ^ qExp ≤
      2 ^ (qExp - 1) * ∑ p ∈ s, y p l ^ qExp := by
    intro l hl
    have hsupp := (basic_of_mem_V S _ (hG.ch_mem l hl)).support_subset
    rw [hpr.evalOn_eq_filter hs hsupp]
    have hle : ‖evalOn S ρ θ (G.ch l).f (C l)‖ ≤ ∑ p ∈ C l, y p l := by
      unfold evalOn
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hpr.norm_sgnCoef_le p) (norm_nonneg _)
    have hcard : ((C l).card : ℝ) ^ (qExp - 1) ≤ 2 ^ (qExp - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2 l hl) (by linarith)
    calc ‖evalOn S ρ θ (G.ch l).f (C l)‖ ^ qExp ≤ (∑ p ∈ C l, y p l) ^ qExp :=
          Real.rpow_le_rpow (norm_nonneg _) hle hq0
      _ ≤ ((C l).card : ℝ) ^ (qExp - 1) * ∑ p ∈ C l, y p l ^ qExp :=
          Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (C l) hq1 fun p _ => hy0 p l
      _ ≤ 2 ^ (qExp - 1) * ∑ p ∈ s, y p l ^ qExp :=
          mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => Real.rpow_nonneg (hy0 p l) _)
            (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (hy0 p l) _)
            (Real.rpow_nonneg (by norm_num) _)
  -- sum over the children, with (low:q) on each `x_p`
  have hsum : ∑ l ∈ G.s, ‖evalOn S ρ θ (G.ch l).f s‖ ^ qExp ≤
      (2 * cStar⁻¹ * bL L * dens S ρ s) ^ qExp := by
    have hp : ∀ p ∈ s, ∑ l ∈ G.s, y p l ^ qExp ≤ bL L ^ qExp * ((ρ.label S p.1 : ℝ))⁻¹ *
        cStar⁻¹ ^ qExp := by
      intro p hp
      calc ∑ l ∈ G.s, y p l ^ qExp = (bL L * (ρ.label S p.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ qExp *
            ∑ l ∈ G.s, ‖pair (G.ch l).f (ρ.entry p.1 p.2).x‖ ^ qExp := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => Real.mul_rpow (hc0 p) (norm_nonneg _)
        _ ≤ bL L ^ qExp * ((ρ.label S p.1 : ℝ))⁻¹ * cStar⁻¹ ^ qExp :=
            mul_le_mul (hpr.coef_rpow_le p.1) (hpr.sum_rpow_pair_le hG (hs p hp))
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg (bL_nonneg _) _) (inv_nonneg.2 (Nat.cast_nonneg _)))
    have h2q : (2 : ℝ) ^ (qExp - 1) ≤ 2 ^ qExp :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ∑ l ∈ G.s, ‖evalOn S ρ θ (G.ch l).f s‖ ^ qExp
        ≤ ∑ l ∈ G.s, 2 ^ (qExp - 1) * ∑ p ∈ s, y p l ^ qExp := Finset.sum_le_sum hz
      _ = 2 ^ (qExp - 1) * ∑ p ∈ s, ∑ l ∈ G.s, y p l ^ qExp := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 ^ qExp * ∑ p ∈ s, bL L ^ qExp * ((ρ.label S p.1 : ℝ))⁻¹ * cStar⁻¹ ^ qExp :=
          mul_le_mul h2q (Finset.sum_le_sum hp)
            (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun l _ =>
              Real.rpow_nonneg (hy0 p l) _) (Real.rpow_nonneg (by norm_num) _)
      _ = 2 ^ qExp * cStar⁻¹ ^ qExp * bL L ^ qExp * mass S ρ s := by
          rw [mass, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = (2 * cStar⁻¹ * bL L * dens S ρ s) ^ qExp := by
          have hc' : (0 : ℝ) ≤ cStar⁻¹ := inv_nonneg.2 cStar_pos.le
          rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) hc') (bL_nonneg _))
              (dens_nonneg _),
            Real.mul_rpow (mul_nonneg (by norm_num) hc') (bL_nonneg _),
            Real.mul_rpow (by norm_num) hc', dens_rpow]
  have hX : 0 ≤ 2 * cStar⁻¹ * bL L * dens S ρ s :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 cStar_pos.le))
      (bL_nonneg _)) (dens_nonneg _)
  have h1 := norm_sum_mul_le_of_sum_rpow_le_one G.s G.α (fun l => evalOn S ρ θ (G.ch l).f s)
    holderConjugate_qExp hG.α_norm
  refine h1.trans ?_
  calc (∑ l ∈ G.s, ‖evalOn S ρ θ (G.ch l).f s‖ ^ qExp) ^ (1 / qExp)
      ≤ ((2 * cStar⁻¹ * bL L * dens S ρ s) ^ qExp) ^ (1 / qExp) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hsum (by norm_num [qExp])
    _ = 2 * cStar⁻¹ * bL L * dens S ρ s := by
        rw [← Real.rpow_mul hX, mul_one_div_cancel qExp_pos.ne', Real.rpow_one]

/-- **Counting the children receiving entries from several blocks**: at most `L` of them, since
the first block of `s_l` determines `l` among them. -/
theorem Primal.card_filter_not_singleBlock_le (hpr : Primal S P ρ θ) {s : Finset (ℕ × ℕ)}
    (hs : InRecord S ρ s) {t : Finset ℕ} {J : ℕ → LevelInterval}
    (hJ : ∀ l ∈ t, ∀ l' ∈ t, l < l' → (J l).Precedes (J l')) (sl : ℕ → Finset (ℕ × ℕ))
    (hsl : ∀ l ∈ t, sl l ⊆ s)
    (hmeet : ∀ l ∈ t, ∀ p ∈ sl l, (ρ.entry p.1 p.2).I.Meets (J l)) :
    (t.filter fun l => ¬ SingleBlock (sl l)).card ≤ ρ.root := by
  classical
  -- the order of the blocks used by successive children
  have hord : ∀ l ∈ t, ∀ l' ∈ t, l < l' → ∀ p ∈ sl l, ∀ p' ∈ sl l', p.1 ≤ p'.1 := by
    intro l hl l' hl' hll' p hp p' hp'
    by_contra h
    push Not at h
    have h1 := hpr.precedes (hs p' (hsl l' hl' hp')) (hs p (hsl l hl hp)) (Or.inl h)
    have h2 := hmeet l hl p hp
    have h3 := hmeet l' hl' p' hp'
    have h4 := hJ l hl l' hl' hll'
    unfold LevelInterval.Precedes at h1 h4
    unfold LevelInterval.Meets at h2 h3
    omega
  set φ : ℕ → ℕ := fun l => sInf {k | ∃ p ∈ sl l, p.1 = k} with hφ
  have hφmem : ∀ l, (sl l).Nonempty → ∃ p ∈ sl l, p.1 = φ l := by
    intro l ⟨p, hp⟩
    have hne : ({k | ∃ p ∈ sl l, p.1 = k} : Set ℕ).Nonempty := ⟨p.1, p, hp, rfl⟩
    exact Nat.sInf_mem hne
  have hφle : ∀ l, ∀ p ∈ sl l, φ l ≤ p.1 := fun l p hp =>
    Nat.sInf_le (s := {k | ∃ p ∈ sl l, p.1 = k})
      (show ∃ p' ∈ sl l, p'.1 = p.1 from ⟨p, hp, rfl⟩)
  -- a child using two blocks uses a block after its first one
  have hnext : ∀ l, ¬ SingleBlock (sl l) → ∃ p ∈ sl l, φ l < p.1 := by
    intro l hl
    unfold SingleBlock at hl
    push Not at hl
    obtain ⟨p, hp, p', hp', hne⟩ := hl
    rcases eq_or_ne p.1 (φ l) with h | h
    · exact ⟨p', hp', lt_of_le_of_ne (hφle l p' hp') (fun h' => hne (h.trans h'))⟩
    · exact ⟨p, hp, lt_of_le_of_ne (hφle l p hp) (Ne.symm h)⟩
  have hmaps : ∀ l ∈ t.filter (fun l => ¬ SingleBlock (sl l)), φ l ∈ Finset.range ρ.root := by
    intro l hl
    obtain ⟨hlt, hl2⟩ := Finset.mem_filter.1 hl
    obtain ⟨p, hp, _⟩ := hnext l hl2
    obtain ⟨p₀, hp₀, hp₀φ⟩ := hφmem l ⟨p, hp⟩
    rw [Finset.mem_range, ← hp₀φ]
    exact (hs p₀ (hsl l hlt hp₀)).1
  have hinj : Set.InjOn φ (t.filter fun l => ¬ SingleBlock (sl l) : Finset ℕ) := by
    intro l hl l' hl' heq
    obtain ⟨hlt, hl2⟩ := Finset.mem_filter.1 hl
    obtain ⟨hlt', hl2'⟩ := Finset.mem_filter.1 hl'
    by_contra hne
    have key : ∀ a ∈ t, ∀ b ∈ t, a < b → ¬ SingleBlock (sl a) → ¬ SingleBlock (sl b) →
        φ a ≠ φ b := by
      intro a ha b hb hab hna hnb hφab
      obtain ⟨p, hp, hpφ⟩ := hnext a hna
      obtain ⟨p', hp', _⟩ := hnext b hnb
      obtain ⟨p₀, hp₀, hp₀φ⟩ := hφmem b ⟨p', hp'⟩
      have := hord a ha b hb hab p hp p₀ hp₀
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l hlt l' hlt' h hl2 hl2' heq
    · exact key l' hlt' l hlt h hl2' hl2 heq.symm
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  rwa [Finset.card_range] at this

/-- **(low:ind) for group atoms.** -/
theorem Primal.indBound_group (hpr : Primal S P ρ θ) {T : Set (Atom 𝕜)} (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) {a : Atom 𝕜} (ha : a ∈ groupAtoms S T) :
    IndBound S ρ θ a := by
  classical
  obtain ⟨G, hG, hf, hadm⟩ := ha
  have hGV := hG.mono S hT
  intro s hs
  set L := ρ.root
  have hL := hpr.isLabel_root
  -- crossing and non-crossing entries
  set cr : ℕ × ℕ → Prop := fun p => ∃ l ∈ G.s, ∃ l' ∈ G.s, l ≠ l' ∧
    (ρ.entry p.1 p.2).I.Meets (G.ch l).J ∧ (ρ.entry p.1 p.2).I.Meets (G.ch l').J with hcr
  set sc := s.filter cr with hsc
  set sl : ℕ → Finset (ℕ × ℕ) := fun l =>
    s.filter fun p => (ρ.entry p.1 p.2).I.Meets (G.ch l).J ∧ ¬ cr p with hsl
  have hscs : sc ⊆ s := Finset.filter_subset _ _
  have hsls : ∀ l ∈ G.s, sl l ⊆ s := fun l _ => Finset.filter_subset _ _
  have hdisj : ∀ l ∈ G.s, ∀ l' ∈ G.s, l ≠ l' → Disjoint (sl l) (sl l') := by
    intro l hl l' hl' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨-, hpl, hpc⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hpl', -⟩ := Finset.mem_filter.1 hp'
    exact hpc ⟨l, hl, l', hl', hne, hpl, hpl'⟩
  have hdec : ∀ l ∈ G.s, evalOn S ρ θ (G.ch l).f s =
      evalOn S ρ θ (G.ch l).f sc + evalOn S ρ θ (G.ch l).f (sl l) := by
    intro l hl
    have hsupp := (basic_of_mem_V S _ (hGV.ch_mem l hl)).support_subset
    rw [← evalOn_filter_add (G.ch l).f s cr,
      hpr.evalOn_eq_filter (hs.filter _) hsupp (f := (G.ch l).f) (s := s.filter fun p => ¬ cr p),
      Finset.filter_filter]
    congr 2
    exact Finset.filter_congr fun p _ => and_comm
  have e : evalOn S ρ θ a.f s = ((cStar : ℝ) : 𝕜) * ∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f sc +
      ((cStar : ℝ) : 𝕜) * ∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f (sl l) := by
    rw [hf, evalOn_groupF, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l hl => by rw [hdec l hl, mul_add]
  -- the crossing part
  have hcross : ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f sc‖ ≤
      2 * cStar⁻¹ * bL L * dens S ρ s := by
    refine (hpr.norm_sum_evalOn_cross_le hGV (hs.mono hscs) fun l hl => ?_).trans
      (mul_le_mul_of_nonneg_left (dens_mono hscs)
        (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 cStar_pos.le)) (bL_nonneg _)))
    refine le_trans (Finset.card_le_card ?_) (LevelInterval.card_crossing_le_two (s := s)
      (t := G.s) (I := fun p => (ρ.entry p.1 p.2).I) (K := fun l => (G.ch l).J)
      (fun p hp p' hp' hne => hpr.not_meets (hs p hp) (hs p' hp') hne) hGV.successive hl)
    intro p hp
    obtain ⟨hpsc, hpl⟩ := Finset.mem_filter.1 hp
    obtain ⟨hps, l₁, hl₁, l₂, hl₂, hne, h₁, h₂⟩ := Finset.mem_filter.1 hpsc
    refine Finset.mem_filter.2 ⟨hps, hpl, ?_⟩
    by_cases h : l₁ = l
    · exact ⟨l₂, hl₂, fun h' => hne (h.trans h'.symm), h₂⟩
    · exact ⟨l₁, hl₁, h, h₁⟩
  -- the non-crossing part, by the induction hypothesis
  have hsl_rec : ∀ l ∈ G.s, InRecord S ρ (sl l) := fun l hl => hs.mono (hsls l hl)
  have hmeet : ∀ l ∈ G.s, ∀ p ∈ sl l, (ρ.entry p.1 p.2).I.Meets (G.ch l).J :=
    fun l _ p hp => (Finset.mem_filter.1 hp).2.1
  have hgen : ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ ≤ indB L * dens S ρ s :=
    norm_sum_mul_le_dens G.s G.α _ hG.α_norm sl hsls hdisj (indB_nonneg L)
      fun l hl => (ih _ (hG.ch_mem l hl) (sl l) (hsl_rec l hl)).1
  have hc := cStar_pos
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hb := bL_nonneg L
  have hA2 := two_bL_le_indA hL
  have hAB := indA_le_indB L
  have hA0 := indA_nonneg L
  have htotal : ∀ X : ℝ, ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ ≤ X →
      ‖evalOn S ρ θ a.f s‖ ≤ 2 * bL L * dens S ρ s + cStar * X := by
    intro X hX
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hc]
    have h1 : cStar * ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f sc‖ ≤
        2 * bL L * dens S ρ s := by
      calc cStar * ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f sc‖
          ≤ cStar * (2 * cStar⁻¹ * bL L * dens S ρ s) := mul_le_mul_of_nonneg_left hcross hc.le
        _ = 2 * bL L * dens S ρ s := by field_simp
    linarith [mul_le_mul_of_nonneg_left hX hc.le]
  refine ⟨?_, fun hcase => ?_⟩
  · -- the general bound
    refine (htotal _ hgen).trans ?_
    have : 2 * bL L * dens S ρ s ≤ indB L * dens S ρ s / 2 := by
      have := mul_le_mul_of_nonneg_right (hA2.trans (by linarith : indA L / 50 ≤ indB L / 2)) hR
      linarith
    have h' : cStar * (indB L * dens S ρ s) ≤ indB L * dens S ρ s / 2 := by
      rw [cStar]; nlinarith [indB_nonneg L]
    linarith
  · by_cases hsingle : SingleBlock s
    · -- one block: every `s_l` lies in one block
      have hone : ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ ≤ indA L * dens S ρ s :=
        norm_sum_mul_le_dens G.s G.α _ hG.α_norm sl hsls hdisj hA0 fun l hl =>
          (ih _ (hG.ch_mem l hl) (sl l) (hsl_rec l hl)).2 (Or.inr (hsingle.mono (hsls l hl)))
      refine (htotal _ hone).trans ?_
      have : 2 * bL L * dens S ρ s ≤ indA L * dens S ρ s / 50 := by
        have := mul_le_mul_of_nonneg_right hA2 hR
        linarith
      have h' : cStar * (indA L * dens S ρ s) ≤ indA L * dens S ρ s / 10 := by
        rw [cStar]; nlinarith
      nlinarith
    · -- `min I_v > τ_L`: small coefficients
      have hτ : tauN L < a.I.lo := by
        rcases hcase with h | h
        · exact h
        · exact absurd h hsingle
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L)
      have hα : ∀ l ∈ G.s, ‖G.α l‖ ≤ (L : ℝ) ^ (-(10 : ℝ)) := fun l hl => by
        refine (hadm.left l hl).trans ((Real.exp_le_exp.2 ?_).trans hL.exp_le)
        have : (tauN L : ℝ) ≤ a.I.lo := by exact_mod_cast hτ.le
        linarith
      set t1 := G.s.filter fun l => SingleBlock (sl l)
      set t2 := G.s.filter fun l => ¬ SingleBlock (sl l)
      have hsub1 : t1 ⊆ G.s := Finset.filter_subset _ _
      have hsub2 : t2 ⊆ G.s := Finset.filter_subset _ _
      have h1 : ‖∑ l ∈ t1, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ ≤ indA L * dens S ρ s :=
        norm_sum_mul_le_dens t1 G.α _ (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub1
          fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _) hG.α_norm) sl
          (fun l hl => hsls l (hsub1 hl)) (fun l hl l' hl' => hdisj l (hsub1 hl) l' (hsub1 hl'))
          hA0 fun l hl => (ih _ (hG.ch_mem l (hsub1 hl)) (sl l) (hsl_rec l (hsub1 hl))).2
            (Or.inr (Finset.mem_filter.1 hl).2)
      have hcard : (t2.card : ℝ) ≤ L := by
        exact_mod_cast hpr.card_filter_not_singleBlock_le hs hGV.successive sl hsls hmeet
      have h2 : ‖∑ l ∈ t2, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ ≤
          (L : ℝ) * ((L : ℝ) ^ (-(10 : ℝ)) * indB L) * dens S ρ s := by
        calc ‖∑ l ∈ t2, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖
            ≤ ∑ l ∈ t2, ‖G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ t2, (L : ℝ) ^ (-(10 : ℝ)) * indB L * dens S ρ s := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hlG := hsub2 hl
              rw [norm_mul, mul_assoc]
              exact mul_le_mul (hα l hlG) ((ih _ (hG.ch_mem l hlG) (sl l)
                (hsl_rec l hlG)).1.trans (mul_le_mul_of_nonneg_left (dens_mono (hsls l hlG))
                  (indB_nonneg L))) (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
          _ = (t2.card : ℝ) * ((L : ℝ) ^ (-(10 : ℝ)) * indB L * dens S ρ s) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (L : ℝ) * ((L : ℝ) ^ (-(10 : ℝ)) * indB L * dens S ρ s) :=
              mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg
                (Real.rpow_nonneg (by linarith) _) (indB_nonneg L)) hR)
          _ = (L : ℝ) * ((L : ℝ) ^ (-(10 : ℝ)) * indB L) * dens S ρ s := by ring
      have h12 : ‖∑ l ∈ G.s, G.α l * evalOn S ρ θ (G.ch l).f (sl l)‖ ≤
          indA L * dens S ρ s + indA L * dens S ρ s := by
        rw [← Finset.sum_filter_add_sum_filter_not G.s (fun l => SingleBlock (sl l))]
        refine (norm_add_le _ _).trans (add_le_add h1 (h2.trans ?_))
        exact mul_le_mul_of_nonneg_right (mul_rpow_mul_indB_le hL) hR
      refine (htotal _ h12).trans ?_
      have : 2 * bL L * dens S ρ s ≤ indA L * dens S ρ s / 50 := by
        have := mul_le_mul_of_nonneg_right hA2 hR
        linarith
      have h' : cStar * (indA L * dens S ρ s + indA L * dens S ρ s) ≤
          indA L * dens S ρ s / 5 := by
        rw [cStar]; nlinarith
      nlinarith

end Group

end NormAttainment.Construction
