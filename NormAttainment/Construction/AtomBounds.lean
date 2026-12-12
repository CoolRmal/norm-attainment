module

public import NormAttainment.Construction.Initial

/-!
# Basic properties of atoms

By induction on the height of atoms (`V_induction`):

* `basic_of_mem_V`: every atom `a` has `J(a) ⊆ I_a`, `min I_a ≥ t₀`, is supported in the
  coordinates of its footprint and has coefficients in `F₀`;
* `norm_pair_le_one`: if `x` is supported in at most two consecutive levels and every initial
  functional is at most `1` in modulus on `x`, then so is every atom. Records contribute at most
  `2 ∑_n s_{K(n)} / D_n ≤ 4 · 10^{-9}` (at most two entries of a block meet two levels) and group
  atoms at most `2 c_* = 1/5` (at most two children meet two levels);
* consequently `|v(e_j)| ≤ 1` (`norm_apply_le_one`), `|v(u_{ti})| ≤ 1`
  (`norm_pair_walshVec_le_one`) and `|v(x)| ≤ ‖x‖_{ℓ¹}` (`norm_pair_le_sum`) for all atoms `v`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Coordinates and pairings of the operations -/

theorem Entry.d_apply (e : Entry 𝕜) (j : ℕ) : e.d j = ∑ k, e.coef k * (e.atom k).f j := by
  simp [Entry.d]

theorem Entry.pair_d (e : Entry 𝕜) (x : ℕ →₀ 𝕜) :
    pair e.d x = ∑ k, e.coef k * pair (e.atom k).f x := by
  rw [Entry.d, pair_sum_left]
  simp only [pair_smul_left]

namespace RecordAtomData

variable (D : RecordAtomData 𝕜)

theorem Q_apply (n j : ℕ) : D.Q n j =
    ((qCoef n (D.r n) : ℝ) : 𝕜) * ∑ j' ∈ D.R n, D.θ n j' * (D.entry n j').d j := by
  simp only [Q, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]

theorem f_apply (j : ℕ) : D.f j = ∑ n ∈ D.A, D.α n * (D.weight n : 𝕜) * D.Q n j := by
  simp only [f, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]

theorem pair_Q (n : ℕ) (x : ℕ →₀ 𝕜) : pair (D.Q n) x =
    ((qCoef n (D.r n) : ℝ) : 𝕜) * ∑ j' ∈ D.R n, D.θ n j' * pair (D.entry n j').d x := by
  rw [Q, pair_smul_left, pair_sum_left]
  simp only [pair_smul_left]

theorem pair_f (x : ℕ →₀ 𝕜) :
    pair D.f x = ∑ n ∈ D.A, D.α n * (D.weight n : 𝕜) * pair (D.Q n) x := by
  rw [f, pair_sum_left]
  simp only [pair_smul_left]

theorem weight_nonneg (n : ℕ) : 0 ≤ D.weight n := by
  unfold weight; split_ifs; exacts [sL_nonneg _, tL_nonneg _]

theorem weight_le_sL (n : ℕ) : D.weight n ≤ sL (D.record n).root := by
  unfold weight; split_ifs; exacts [le_rfl, tL_le_sL _]

theorem weight_mem (S : Setup) (n : ℕ) : ((D.weight n : ℝ) : 𝕜) ∈ F₀ 𝕜 S := by
  unfold weight; split_ifs; exacts [sL_mem_F₀ S _, tL_mem_F₀ S _]

variable {D} {S : Setup} {T : Set (Atom 𝕜)}

theorem Valid.length_block (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) :
    ((D.record n).block (D.blk n)).length = n := by
  rw [(hD.record_valid n hn).length_block _ (hD.blk_lt n hn), hD.label_eq n hn]

theorem Valid.entry_valid (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j : ℕ} (hj : j < n) :
    (D.entry n j).Valid S T :=
  (hD.record_valid n hn).entry_valid' (hD.blk_lt n hn) (by rw [hD.length_block hn]; exact hj)

theorem Valid.entry_valid_of_mem (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j : ℕ}
    (hj : j ∈ D.R n) : (D.entry n j).Valid S T :=
  hD.entry_valid hn (Finset.mem_range.1 (hD.R_sub n hn hj))

theorem Valid.precedes (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j j' : ℕ} (hjj' : j < j')
    (hj' : j' < n) : (D.entry n j).I.Precedes (D.entry n j').I :=
  (hD.record_valid n hn).precedes_of_lt (hD.blk_lt n hn) hjj' (by rw [hD.length_block hn]; exact hj')

theorem Valid.isBlockLabel (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) : IsBlockLabel S.t₀ n := by
  rw [← hD.label_eq n hn]; exact code_isBlockLabel S _

theorem Valid.isRoot (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) :
    IsRoot S.t₀ (D.record n).root :=
  (hD.record_valid n hn).isRoot

theorem Valid.root_lt (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) : (D.record n).root < n := by
  have := (hD.record_valid n hn).root_lt_label (D.blk n)
  rwa [hD.label_eq n hn] at this

theorem Valid.θ_mem (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j : ℕ} (hj : j ∈ D.R n) :
    D.θ n j ∈ F₀ 𝕜 S := by
  rcases hD.θ_sign n hn j hj with h | h <;> rw [h]
  · exact one_mem _
  · exact neg_mem (one_mem _)

theorem Valid.norm_θ (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j : ℕ} (hj : j ∈ D.R n) :
    ‖D.θ n j‖ = 1 := by
  rcases hD.θ_sign n hn j hj with h | h <;> simp [h]

end RecordAtomData

theorem GroupAtomData.f_apply (G : GroupAtomData 𝕜) (j : ℕ) :
    G.f j = ((cStar : ℝ) : 𝕜) * ∑ l ∈ G.s, G.α l * (G.ch l).f j := by
  simp only [GroupAtomData.f, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]

theorem GroupAtomData.pair_f (G : GroupAtomData 𝕜) (x : ℕ →₀ 𝕜) :
    pair G.f x = ((cStar : ℝ) : 𝕜) * ∑ l ∈ G.s, G.α l * pair (G.ch l).f x := by
  rw [GroupAtomData.f, pair_smul_left, pair_sum_left]
  simp only [pair_smul_left]

/-- A family with `∑ ‖f i‖^p ≤ 1`, `p > 0`, has `‖f i‖ ≤ 1`. -/
theorem norm_le_one_of_sum_rpow_le_one {ι : Type*} {s : Finset ι} {f : ι → 𝕜} {p : ℝ}
    (hp : 0 < p) (h : ∑ i ∈ s, ‖f i‖ ^ p ≤ 1) {i : ι} (hi : i ∈ s) : ‖f i‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖f i‖ ^ p := Real.one_lt_rpow hlt hp
  have h2 : ‖f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p :=
    Finset.single_le_sum (f := fun i => ‖f i‖ ^ p)
      (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hi
  linarith

theorem RecordAtomData.Valid.norm_α_le_one {D : RecordAtomData 𝕜} {S : Setup}
    {T : Set (Atom 𝕜)} (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) : ‖D.α n‖ ≤ 1 :=
  norm_le_one_of_sum_rpow_le_one (by norm_num) hD.α_norm hn

theorem GroupAtomData.Valid.norm_α_le_one {G : GroupAtomData 𝕜} {S : Setup}
    {T : Set (Atom 𝕜)} (hG : G.Valid S T) {l : ℕ} (hl : l ∈ G.s) : ‖G.α l‖ ≤ 1 :=
  norm_le_one_of_sum_rpow_le_one qDual_pos hG.α_norm hl

/-! ### Basic properties -/

variable (S : Setup)

/-- The basic properties of an atom, proved for all atoms in `basic_of_mem_V`: the footprint is
contained in the assigned interval, which starts at or after `t₀`; the functional is supported
in the coordinates of the footprint and has coefficients in `F₀`. -/
structure Atom.Basic (a : Atom 𝕜) : Prop where
  J_sub : a.J ⊆ a.I
  t₀_le : S.t₀ ≤ a.I.lo
  support : ∀ j ∉ a.J.coords S.t₀, a.f j = 0
  mem : ∀ j, a.f j ∈ F₀ 𝕜 S

variable {S}

theorem Atom.Basic.support_I {a : Atom 𝕜} (h : a.Basic S) {j : ℕ} (hj : j ∉ a.I.coords S.t₀) :
    a.f j = 0 :=
  h.support j fun hj' => hj (LevelInterval.coords_mono h.J_sub hj')

theorem Atom.Basic.support_subset {a : Atom 𝕜} (h : a.Basic S) :
    a.f.support ⊆ a.J.coords S.t₀ := by
  intro j hj
  by_contra h'
  exact Finsupp.mem_support_iff.1 hj (h.support j h')

theorem Atom.Basic.support_subset_I {a : Atom 𝕜} (h : a.Basic S) :
    a.f.support ⊆ a.I.coords S.t₀ :=
  h.support_subset.trans (LevelInterval.coords_mono h.J_sub)

variable (S)

theorem basic_of_initial {a : Atom 𝕜} (ha : a ∈ initialAtoms 𝕜 S) : a.Basic S := by
  rcases ha with ((⟨j, rfl⟩ | ⟨t, i, ht, rfl⟩) | ⟨hf, hJ, hI⟩)
  · refine ⟨LevelInterval.subset_refl _, t₀_le_lev S.t₀ j, fun j' hj' => ?_, fun j' => ?_⟩
    · have hne : j ≠ j' := by
        rintro rfl; exact hj' (LevelInterval.mem_coords_single S.t₀ j)
      simp [coordAtom, hne]
    · simp only [coordAtom, Finsupp.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
  · refine ⟨LevelInterval.subset_refl _, ht, fun j' hj' => ?_, walshFun_apply_mem_F₀ S t i⟩
    by_contra h
    exact hj' (support_walshFun_subset S ht i (Finsupp.mem_support_iff.2 h))
  · refine ⟨hJ, hI, fun j _ => by rw [hf]; rfl, fun j => by rw [hf]; exact zero_mem _⟩

theorem basic_of_record {T : Set (Atom 𝕜)} (hT : ∀ b ∈ T, b.Basic S) {a : Atom 𝕜}
    (ha : a ∈ recordAtoms S T) : a.Basic S := by
  obtain ⟨D, hD, hf, hI⟩ := ha
  refine ⟨hI.J_sub, hI.t₀_le, fun j hj => ?_, fun j => ?_⟩
  · rw [hf, D.f_apply]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [D.Q_apply, Finset.sum_eq_zero (fun j' hj' => ?_), mul_zero, mul_zero]
    rw [Entry.d_apply, Finset.sum_eq_zero (fun k _ => ?_), mul_zero]
    by_cases hk : (D.entry n j').coef k = 0
    · rw [hk, zero_mul]
    · have hv := hD.entry_valid_of_mem hn hj'
      rw [(hT _ (hv.atom_mem k hk)).support j fun hj'' =>
        hj (LevelInterval.coords_mono (hI.footprint_sub n hn j' hj' k hk) hj''), mul_zero]
  · rw [hf, D.f_apply]
    refine sum_mem fun n hn => mul_mem (mul_mem (hD.α_mem n hn) (D.weight_mem S n)) ?_
    rw [D.Q_apply]
    refine mul_mem (qCoef_mem_F₀ S _ _) (sum_mem fun j' hj' => mul_mem (hD.θ_mem hn hj') ?_)
    exact (hD.entry_valid_of_mem hn hj').d_mem (fun b hb => (hT b hb).mem) j

theorem basic_of_group {T : Set (Atom 𝕜)} (hT : ∀ b ∈ T, b.Basic S) {a : Atom 𝕜}
    (ha : a ∈ groupAtoms S T) : a.Basic S := by
  obtain ⟨G, hG, hf, hI⟩ := ha
  refine ⟨hI.J_sub, hI.t₀_le, fun j hj => ?_, fun j => ?_⟩
  · rw [hf, G.f_apply, Finset.sum_eq_zero (fun l hl => ?_), mul_zero]
    rw [(hT _ (hG.ch_mem l hl)).support j fun hj' =>
      hj (LevelInterval.coords_mono (hI.footprint_sub l hl) hj'), mul_zero]
  · rw [hf, G.f_apply]
    exact mul_mem (cStar_mem_F₀ S)
      (sum_mem fun l hl => mul_mem (hG.α_mem l hl) ((hT _ (hG.ch_mem l hl)).mem j))

/-- **Basic properties of atoms.** -/
theorem basic_of_mem_V : ∀ a ∈ V 𝕜 S, a.Basic S :=
  V_induction (fun _ ha => basic_of_initial S ha)
    (fun _ _ hT _ ha => basic_of_record S hT ha) (fun _ _ hT _ ha => basic_of_group S hT ha)

theorem mem_F₀_of_mem_V {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (j : ℕ) : a.f j ∈ F₀ 𝕜 S :=
  (basic_of_mem_V S a ha).mem j

/-! ### Pairings with vectors supported in two consecutive levels -/

variable {S}

/-- The functional of a valid entry is supported in the entry interval. -/
theorem Entry.Valid.pair_d_eq_zero {T : Set (Atom 𝕜)} (hT : ∀ b ∈ T, b.Basic S) {e : Entry 𝕜}
    (he : e.Valid S T) {x : ℕ →₀ 𝕜} {K : LevelInterval} (hx : x.support ⊆ K.coords S.t₀)
    (hK : ¬ e.I.Meets K) : pair e.d x = 0 := by
  apply pair_eq_zero_of_disjoint
  refine Finset.disjoint_of_subset_left ?_
    (Finset.disjoint_of_subset_right hx (LevelInterval.disjoint_coords hK))
  intro j hj
  by_contra h
  exact Finsupp.mem_support_iff.1 hj (he.d_apply_eq_zero (fun b hb _ hj => (hT b hb).support_I hj) h)

/-- An entry over atoms of modulus at most `1` on `x` has modulus at most `1` on `x`. -/
theorem Entry.Valid.norm_pair_d_le_one {T : Set (Atom 𝕜)} {e : Entry 𝕜} (he : e.Valid S T)
    {x : ℕ →₀ 𝕜} (hT : ∀ b ∈ T, ‖pair b.f x‖ ≤ 1) : ‖pair e.d x‖ ≤ 1 := by
  rw [Entry.pair_d, Fin.sum_univ_two]
  have hk : ∀ k, ‖e.coef k * pair (e.atom k).f x‖ ≤ ‖e.coef k‖ := fun k => by
    by_cases hk : e.coef k = 0
    · simp [hk]
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hT _ (he.atom_mem k hk))
  calc _ ≤ ‖e.coef 0 * pair (e.atom 0).f x‖ + ‖e.coef 1 * pair (e.atom 1).f x‖ := norm_add_le _ _
    _ ≤ ‖e.coef 0‖ + ‖e.coef 1‖ := add_le_add (hk 0) (hk 1)
    _ ≤ 1 := he.coef_norm

theorem pair_record_le {T : Set (Atom 𝕜)} (hTB : ∀ b ∈ T, b.Basic S) {x : ℕ →₀ 𝕜}
    (hT : ∀ b ∈ T, ‖pair b.f x‖ ≤ 1) {K : LevelInterval} (hK : K.hi ≤ K.lo + 1)
    (hx : x.support ⊆ K.coords S.t₀) {D : RecordAtomData 𝕜} (hD : D.Valid S T) :
    ‖pair D.f x‖ ≤ 4 / 10 ^ 9 := by
  classical
  -- each block contributes at most `2 / D_n`
  have hblock : ∀ n ∈ D.A, ‖pair (D.Q n) x‖ ≤ 2 * (DN n)⁻¹ := by
    intro n hn
    have hlab := (hD.isBlockLabel hn).isLabel
    rw [D.pair_Q, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (qCoef_nonneg _ _)]
    have hsum : ‖∑ j' ∈ D.R n, D.θ n j' * pair (D.entry n j').d x‖ ≤ 2 := by
      have hterm : ∀ j' ∈ D.R n, ‖D.θ n j' * pair (D.entry n j').d x‖ ≤
          if (D.entry n j').I.Meets K then 1 else 0 := by
        intro j' hj'
        have hv := hD.entry_valid_of_mem hn hj'
        split_ifs with hm
        · rw [norm_mul, hD.norm_θ hn hj', one_mul]; exact hv.norm_pair_d_le_one hT
        · rw [hv.pair_d_eq_zero hTB hx hm, mul_zero, norm_zero]
      have hcard := LevelInterval.card_filter_meets_le (s := D.R n) (I := fun j => (D.entry n j).I)
        (fun j _ j' hj' hjj' => hD.precedes hn hjj' (Finset.mem_range.1 (hD.R_sub n hn hj'))) K
      calc _ ≤ ∑ j' ∈ D.R n, ‖D.θ n j' * pair (D.entry n j').d x‖ := norm_sum_le _ _
        _ ≤ ∑ j' ∈ D.R n, if (D.entry n j').I.Meets K then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hterm
        _ = ((D.R n).filter fun j => (D.entry n j).I.Meets K).card := by
          rw [Finset.natCast_card_filter]
        _ ≤ 2 := by
          have : ((D.R n).filter fun j => (D.entry n j).I.Meets K).card ≤ 2 := by omega
          exact_mod_cast this
    calc qCoef n (D.r n) * ‖∑ j' ∈ D.R n, D.θ n j' * pair (D.entry n j').d x‖
        ≤ (DN n)⁻¹ * 2 := mul_le_mul (qCoef_le_inv_DN (hD.r_pos n hn) hlab.pN_nonneg) hsum
          (norm_nonneg _) (inv_nonneg.2 (DN_pos n).le)
      _ = 2 * (DN n)⁻¹ := mul_comm _ _
  rw [D.pair_f]
  have hlabels : ∀ n ∈ D.A, IsLabel S.t₀ n := fun n hn => (hD.isBlockLabel hn).isLabel
  have hroots : ∀ n ∈ D.A, IsLabel S.t₀ (D.record n).root ∧ (D.record n).root < n :=
    fun n hn => ⟨(hD.isRoot hn).isLabel, hD.root_lt hn⟩
  calc _ ≤ ∑ n ∈ D.A, ‖D.α n * (D.weight n : 𝕜) * pair (D.Q n) x‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ D.A, 2 * (sL (D.record n).root / DN n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.weight_nonneg n)]
      calc ‖D.α n‖ * D.weight n * ‖pair (D.Q n) x‖
          ≤ 1 * sL (D.record n).root * (2 * (DN n)⁻¹) :=
            mul_le_mul (mul_le_mul (hD.norm_α_le_one hn) (D.weight_le_sL n) (D.weight_nonneg n)
              zero_le_one) (hblock n hn) (norm_nonneg _) (by rw [one_mul]; exact sL_nonneg _)
        _ = 2 * (sL (D.record n).root / DN n) := by ring
    _ = 2 * ∑ n ∈ D.A, sL (D.record n).root / DN n := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 / 10 ^ 9) := by
      gcongr; exact sum_sL_div_DN_le D.A (fun n => (D.record n).root) hlabels hroots
    _ = 4 / 10 ^ 9 := by norm_num

theorem pair_group_le {T : Set (Atom 𝕜)} (hTB : ∀ b ∈ T, b.Basic S) {x : ℕ →₀ 𝕜}
    (hT : ∀ b ∈ T, ‖pair b.f x‖ ≤ 1) {K : LevelInterval} (hK : K.hi ≤ K.lo + 1)
    (hx : x.support ⊆ K.coords S.t₀) {G : GroupAtomData 𝕜} (hG : G.Valid S T) :
    ‖pair G.f x‖ ≤ 1 / 5 := by
  classical
  have hterm : ∀ l ∈ G.s, ‖G.α l * pair (G.ch l).f x‖ ≤ if (G.ch l).J.Meets K then 1 else 0 := by
    intro l hl
    split_ifs with hm
    · rw [norm_mul]
      calc ‖G.α l‖ * ‖pair (G.ch l).f x‖ ≤ 1 * 1 :=
            mul_le_mul (hG.norm_α_le_one hl) (hT _ (hG.ch_mem l hl)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have : pair (G.ch l).f x = 0 := by
        apply pair_eq_zero_of_disjoint
        exact Finset.disjoint_of_subset_left (hTB _ (hG.ch_mem l hl)).support_subset
          (Finset.disjoint_of_subset_right hx (LevelInterval.disjoint_coords hm))
      rw [this, mul_zero, norm_zero]
  have hcard := LevelInterval.card_filter_meets_le (s := G.s) (I := fun l => (G.ch l).J)
    (fun l hl l' hl' hll' => hG.successive l hl l' hl' hll') K
  have hsum : ‖∑ l ∈ G.s, G.α l * pair (G.ch l).f x‖ ≤ 2 := by
    calc _ ≤ ∑ l ∈ G.s, ‖G.α l * pair (G.ch l).f x‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ G.s, if (G.ch l).J.Meets K then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
      _ = (G.s.filter fun l => (G.ch l).J.Meets K).card := by rw [Finset.natCast_card_filter]
      _ ≤ 2 := by
        have : (G.s.filter fun l => (G.ch l).J.Meets K).card ≤ 2 := by omega
        exact_mod_cast this
  rw [G.pair_f, norm_mul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
  calc cStar * ‖∑ l ∈ G.s, G.α l * pair (G.ch l).f x‖ ≤ cStar * 2 :=
        mul_le_mul_of_nonneg_left hsum cStar_pos.le
    _ = 1 / 5 := by norm_num [cStar]

variable (S)

/-- **Atoms on vectors supported in two consecutive levels.** If `x` is supported in at most two
consecutive levels and every initial functional has modulus at most `1` on `x`, then every atom
has modulus at most `1` on `x`. -/
theorem norm_pair_le_one {x : ℕ →₀ 𝕜} {K : LevelInterval} (hK : K.hi ≤ K.lo + 1)
    (hx : x.support ⊆ K.coords S.t₀) (h0 : ∀ a ∈ initialAtoms 𝕜 S, ‖pair a.f x‖ ≤ 1) :
    ∀ a ∈ V 𝕜 S, ‖pair a.f x‖ ≤ 1 := by
  apply V_induction h0
  · rintro T hTV hT a ⟨D, hD, hf, -⟩
    rw [hf]
    exact (pair_record_le (fun b hb => basic_of_mem_V S b (hTV hb)) hT hK hx hD).trans
      (by norm_num)
  · rintro T hTV hT a ⟨G, hG, hf, -⟩
    rw [hf]
    exact (pair_group_le (fun b hb => basic_of_mem_V S b (hTV hb)) hT hK hx hG).trans
      (by norm_num)

/-- **The coefficients of atoms are at most `1` in modulus**: `|v(e_j)| ≤ 1`. -/
theorem norm_apply_le_one {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (j : ℕ) : ‖a.f j‖ ≤ 1 := by
  have := norm_pair_le_one S (x := Finsupp.single j 1) (K := .single (lev S.t₀ j)) le_self_add
    (fun j' hj' => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj')]
      exact LevelInterval.mem_coords_single S.t₀ j)
    (fun b hb => norm_pair_initial_coord_le_one S hb j) a ha
  rwa [pair_single_right, mul_one] at this

/-- `|v(u_{ti})| ≤ 1` for all atoms `v`. -/
theorem norm_pair_walshVec_le_one {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) {t : ℕ} (ht : S.t₀ ≤ t)
    (i : Fin (8 * 4 ^ t)) : ‖pair a.f (walshVec S t i)‖ ≤ 1 :=
  norm_pair_le_one S (K := .pairOf t) le_rfl (support_walshVec_subset S ht i)
    (fun _ hb => norm_pair_initial_walshVec_le_one S hb ht i) a ha

/-- `|v(x)| ≤ ‖x‖_{ℓ¹}` for all atoms `v`. -/
theorem norm_pair_le_sum {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (x : ℕ →₀ 𝕜) :
    ‖pair a.f x‖ ≤ ∑ j ∈ x.support, ‖x j‖ :=
  (norm_pair_le a.f x).trans (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (norm_nonneg _) (norm_apply_le_one S ha j))

end NormAttainment.Construction
