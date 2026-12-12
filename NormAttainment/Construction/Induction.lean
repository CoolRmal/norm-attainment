module

public import NormAttainment.Construction.RecordTests

/-!
# The induction (low:ind) for the signed sums of one record

Notation of `Construction/SignedSums.lean` and `Construction/RecordTests.lean`; `L` is the root
of the primal record, `R = R(s)`, `R_k = R(s ∩ block k)`, `A_0 = 100 b_L s_L`,
`B_0 = D_L^{1/25} A_0`. We prove `IndBound` for every atom by `V_induction`; the initial and
group atoms are done in `SignedSums.lean`. For a record atom `v = ∑_{n ∈ A} α_n w_n Q_n`,
`|v(u(s))| ≤ ∑_n |α_n| w_n |Q_n(u(s))|`, and the labels `n ∈ A` are never `L` (block labels
are not root labels).

**Test labels `n > L`.** Split `s` into the entries of blocks with labels `> n`, `= n`, `< n`
(`evalOn_split3`). The first part is a sum over its blocks of the bound for earlier test labels:
`L (w_n / D_n) A_0 R + E_n` with `E_n = ∑_{k : n < m_k} b_L w_n √n d_{m_k} R_k`
(`earlierVal`). The second is the coincident value `C_n` (`coincVal`). In the third, the last
block `k^*(n)` (`kstar`) is either short (`2 b_L (w_n τ_n / D_n) R`) or long (the value
`G_n`, `longVal`), and the blocks before it end by `τ_{m_{k^*}} ≤ τ_n` (prefix-code rule), costing
`(w_n τ_n / D_n) B_0 R`. As `L ≤ τ_n`, `w_n |Q_n(u)| ≤ (w_n τ_n / D_n)(A_0 + B_0 + 2 b_L) R +
E_n + C_n + G_n` (`Primal.hi_le`). Summing with `|α_n| ≤ 1`, `‖α‖_{4/3} ≤ 1`:

* `∑_{n > L} w_n τ_n / D_n ≤ L^{-20}` (low:C);
* `∑_n E_n ≤ ∑_k b_L d_{m_k} R_k ∑_{n < m_k} w_n √n ≤ ∑_k 2 b_L d_{m_k} D_{m_k}^{1/50} R ≤
  2 b_L L^{-22} R`;
* `∑_n |α_n| G_n ≤ 3 b_L L^{1/4} R`: grouping by `k^*(n)`, `∑_n G_n^4 ≤ ∑_k (3 b_L R_k)^4 ≤
  L (3 b_L R)^4`, and Hölder;
* `∑_n |α_n| C_n ≤ (∑_{n > L} w_n τ_n / D_n) A_0 R + 20 b_L s_L R`: under the strong rule only the
  largest coincident label contributes (`Primal.evalOn_Q_eq_zero_of_strong`) and `w_n = s_L`;
  under the weak rule `w_n = t_L`, at most `L` labels are coincident and Hölder gives
  `20 b_L t_L L^{1/4} R = 20 b_L s_L R`.

In total at most `A_0 R / 2` (`Primal.sum_hi_le`).

**Test labels `n < L`.** There are none if `min I_v > τ_L` (`I_v.lo ≤ τ_n`). In general,
cutting at `τ_L` gives `∑_{n < L} ((w_n / D_n) B_0 + w_n √n A_0) R ≤ (2·10^{-9} B_0 +
2 D_L^{1/50} A_0) R`; for a single block `k₀` the earlier-label bound gives
`(2·10^{-9} A_0 + 2 b_L L^{-23}) R`. The totals are at most `B_0 R`, resp. `A_0 R`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-! ### The parts of a set of primal entries relative to a test label -/

/-- The primal entries of `s` in block `k`. -/
def blkOf (s : Finset (ℕ × ℕ)) (k : ℕ) : Finset (ℕ × ℕ) := s.filter fun p => p.1 = k

/-- The primal entries of `s` in blocks with label `> n`. -/
def sgtOf (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) (n : ℕ) : Finset (ℕ × ℕ) :=
  s.filter fun p => n < ρ.label S p.1

/-- The primal entries of `s` in the block with label `n`. -/
def seqOf (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) (n : ℕ) : Finset (ℕ × ℕ) :=
  s.filter fun p => ρ.label S p.1 = n

/-- The primal entries of `s` in blocks with label `< n`. -/
def sltOf (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) (n : ℕ) : Finset (ℕ × ℕ) :=
  s.filter fun p => ρ.label S p.1 < n

/-- The last block of `s` with label `< n`. -/
def kstar (ρ : Record 𝕜) (s : Finset (ℕ × ℕ)) (n : ℕ) : ℕ := (sltOf S ρ s n).sup Prod.fst

/-- The long value `G_n`: the test label `n` on the last block before it, if that block is
long (`m ≤ r_n`). -/
def longVal (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (D : RecordAtomData 𝕜) (s : Finset (ℕ × ℕ))
    (n : ℕ) : ℝ :=
  if (sltOf S ρ s n).Nonempty ∧ ρ.label S (kstar S ρ s n) ≤ D.r n then
    D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s (kstar S ρ s n))‖ else 0

/-- The regular part `E_n` of the test label `n` on the later blocks. -/
def earlierVal (ρ : Record 𝕜) (D : RecordAtomData 𝕜) (s : Finset (ℕ × ℕ)) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range ρ.root, if n < ρ.label S k then
    bL ρ.root * D.weight n * √(n : ℝ) * dN (ρ.label S k) * dens S ρ (blkOf s k) else 0

/-- The coincident value `C_n`. -/
def coincVal (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (D : RecordAtomData 𝕜) (s : Finset (ℕ × ℕ))
    (n : ℕ) : ℝ :=
  D.weight n * ‖evalOn S ρ θ (D.Q n) (seqOf S ρ s n)‖

variable {S}

section Parts

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜} {T : Set (Atom 𝕜)}
  {D : RecordAtomData 𝕜}

theorem evalOn_split3 (f : ℕ →₀ 𝕜) (s : Finset (ℕ × ℕ)) (n : ℕ) :
    evalOn S ρ θ f s = evalOn S ρ θ f (sgtOf S ρ s n) + evalOn S ρ θ f (seqOf S ρ s n) +
      evalOn S ρ θ f (sltOf S ρ s n) := by
  classical
  unfold evalOn sgtOf seqOf sltOf
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases lt_trichotomy n (ρ.label S p.1) with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne, not_lt.2 h.le]

theorem evalOn_eq_sum_blocks {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) (f : ℕ →₀ 𝕜) :
    evalOn S ρ θ f s = ∑ k ∈ Finset.range ρ.root, evalOn S ρ θ f (blkOf s k) := by
  classical
  unfold evalOn blkOf
  exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_range.2 (hs p hp).1) _).symm

theorem blkOf_subset (s : Finset (ℕ × ℕ)) (k : ℕ) : blkOf s k ⊆ s := Finset.filter_subset _ _

theorem mem_blkOf {s : Finset (ℕ × ℕ)} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ blkOf s k) : p.1 = k :=
  (Finset.mem_filter.1 hp).2

theorem Primal.entry_mem_block (hpr : Primal S P ρ θ) {p : ℕ × ℕ}
    (hp : p.1 < ρ.root ∧ p.2 < ρ.label S p.1) : ρ.entry p.1 p.2 ∈ ρ.block p.1 := by
  unfold Record.entry
  have hj : p.2 < (ρ.block p.1).length := by rw [hpr.valid.length_block p.1 hp.1]; exact hp.2
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- The root of a test record sharing a label with the primal record is `L`. -/
theorem Primal.record_root_eq (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S) (hD : D.Valid S T)
    {n k : ℕ} (hn : n ∈ D.A) (hnk : ρ.label S k = n) : (D.record n).root = ρ.root := by
  have hV : ∀ a ∈ V 𝕜 S, ∀ j, a.f j ∈ F₀ 𝕜 S := fun a ha j => mem_F₀_of_mem_V S ha j
  have hTF : ∀ a ∈ T, ∀ j, a.f j ∈ F₀ 𝕜 S := fun a ha => hV a (hT ha)
  rw [← (hD.record_valid n hn).rootOf_label hTF (D.blk n), hD.label_eq n hn, ← hnk,
    hpr.valid.rootOf_label hV k]

/-- The entries of `s` in blocks with label `> n`: a sum over these blocks of the bound for
earlier test labels. -/
theorem Primal.sgt_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) (sgtOf S ρ s n)‖ ≤
      ρ.root * (D.weight n / DN n * indA ρ.root * dens S ρ s) + earlierVal S ρ D s n := by
  classical
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hX : 0 ≤ D.weight n / DN n * indA ρ.root * dens S ρ s :=
    mul_nonneg (mul_nonneg (div_nonneg (D.weight_nonneg n) (DN_pos n).le) (indA_nonneg _)) hR
  have hsgt : sgtOf S ρ s n ⊆ s := Finset.filter_subset _ _
  have hterm : ∀ k ∈ Finset.range ρ.root,
      D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf (sgtOf S ρ s n) k)‖ ≤
        D.weight n / DN n * indA ρ.root * dens S ρ s +
          (if n < ρ.label S k then bL ρ.root * D.weight n * √(n : ℝ) * dN (ρ.label S k) *
            dens S ρ (blkOf s k) else 0) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hts : blkOf (sgtOf S ρ s n) k ⊆ s := (blkOf_subset _ _).trans hsgt
    have htk : blkOf (sgtOf S ρ s n) k ⊆ blkOf s k := fun p hp =>
      Finset.mem_filter.2 ⟨hts hp, mem_blkOf hp⟩
    have ht : InRecord S ρ (blkOf (sgtOf S ρ s n) k) := hs.mono hts
    split_ifs with h
    · refine (hpr.earlier_le hT ih hD hn hk' ht fun p hp => mem_blkOf hp).trans
        (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (dens_mono hts)
          (mul_nonneg (div_nonneg (D.weight_nonneg n) (DN_pos n).le) (indA_nonneg _))
      · exact mul_le_mul_of_nonneg_left (dens_mono htk) (mul_nonneg (mul_nonneg (mul_nonneg
          (bL_nonneg _) (D.weight_nonneg n)) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (DN_pos _).le _))
    · have he : blkOf (sgtOf S ρ s n) k = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => h ?_
        have h1 := mem_blkOf hp
        have h2 := (Finset.mem_filter.1 ((blkOf_subset _ _) hp)).2
        rwa [h1] at h2
      rw [he, evalOn_empty, norm_zero, mul_zero, add_zero]
      exact hX
  rw [evalOn_eq_sum_blocks (hs.mono hsgt)]
  calc D.weight n * ‖∑ k ∈ Finset.range ρ.root, evalOn S ρ θ (D.Q n) (blkOf (sgtOf S ρ s n) k)‖
      ≤ ∑ k ∈ Finset.range ρ.root,
          D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf (sgtOf S ρ s n) k)‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (D.weight_nonneg n)
    _ ≤ ∑ k ∈ Finset.range ρ.root, (D.weight n / DN n * indA ρ.root * dens S ρ s +
          (if n < ρ.label S k then bL ρ.root * D.weight n * √(n : ℝ) * dN (ρ.label S k) *
            dens S ρ (blkOf s k) else 0)) := Finset.sum_le_sum hterm
    _ = ρ.root * (D.weight n / DN n * indA ρ.root * dens S ρ s) + earlierVal S ρ D s n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl

/-- The entries of `s` in blocks with label `< n`: the blocks before the last one, and the last
block (short or long). -/
theorem Primal.slt_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) (sltOf S ρ s n)‖ ≤
      D.weight n * tauN n / DN n * (indB ρ.root + 2 * bL ρ.root) * dens S ρ s +
        longVal S ρ θ D s n := by
  classical
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hw := D.weight_nonneg n
  have hb := bL_nonneg ρ.root
  have hB := indB_nonneg ρ.root
  have hY : 0 ≤ D.weight n * tauN n / DN n := by
    have := DN_pos n
    positivity
  have hlong0 : 0 ≤ longVal S ρ θ D s n := by
    unfold longVal
    split_ifs
    · exact mul_nonneg hw (norm_nonneg _)
    · exact le_rfl
  have hslt : sltOf S ρ s n ⊆ s := Finset.filter_subset _ _
  rcases (sltOf S ρ s n).eq_empty_or_nonempty with he | hne
  · rw [he, evalOn_empty, norm_zero, mul_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg hY (add_nonneg hB (by positivity))) hR) hlong0
  obtain ⟨p₀, hp₀, hp₀k⟩ := Finset.exists_mem_eq_sup _ hne Prod.fst
  set k := kstar S ρ s n with hk
  have hkp : p₀.1 = k := hp₀k.symm
  have hp₀s := hslt hp₀
  have hkL : k < ρ.root := hkp ▸ (hs p₀ hp₀s).1
  have hmk : ρ.label S k < n := hkp ▸ (Finset.mem_filter.1 hp₀).2
  -- the last block
  have hlast : (sltOf S ρ s n).filter (fun p => p.1 = k) = blkOf s k := by
    ext p
    simp only [sltOf, blkOf, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hpk⟩
      exact ⟨hp, hpk⟩
    · rintro ⟨hp, hpk⟩
      exact ⟨⟨hp, hpk ▸ hmk⟩, hpk⟩
  -- the blocks before it end by `τ_n`
  have hpre : ∀ p ∈ (sltOf S ρ s n).filter (fun p => ¬ p.1 = k),
      (ρ.entry p.1 p.2).I.hi ≤ tauN n := by
    intro p hp
    obtain ⟨hpslt, hpk⟩ := Finset.mem_filter.1 hp
    have hple : p.1 ≤ k := Finset.le_sup (f := Prod.fst) hpslt
    have hplt : p.1 < k := lt_of_le_of_ne hple hpk
    have hrec := hs p (hslt hpslt)
    have h1 := hpr.valid.hi_le_tauN_label hplt hkL (hpr.entry_mem_block hrec)
    exact h1.trans (tauN_mono hmk.le)
  have hpreS : InRecord S ρ ((sltOf S ρ s n).filter (fun p => ¬ p.1 = k)) :=
    hs.mono ((Finset.filter_subset _ _).trans hslt)
  have hpreB := hpr.pre_le hT ih hD hn hpreS hpre
  have hpreB' : D.weight n * ‖evalOn S ρ θ (D.Q n) ((sltOf S ρ s n).filter
      (fun p => ¬ p.1 = k))‖ ≤ D.weight n * tauN n / DN n * indB ρ.root * dens S ρ s :=
    hpreB.trans (mul_le_mul_of_nonneg_left (dens_mono ((Finset.filter_subset _ _).trans hslt))
      (mul_nonneg hY hB))
  have hlastB : D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s k)‖ ≤
      D.weight n * tauN n / DN n * (2 * bL ρ.root) * dens S ρ s + longVal S ρ θ D s n := by
    by_cases hr : ρ.label S k ≤ D.r n
    · have : longVal S ρ θ D s n = D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s k)‖ := by
        unfold longVal
        rw [ite_eq_left ⟨hne, hr⟩]
      rw [this]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hY (by positivity)) hR)
    · push Not at hr
      have h1 := hpr.later_short_le hT hD hn hkL hmk hr (hs.mono (blkOf_subset s k))
        fun p hp => mem_blkOf hp
      refine le_add_of_le_of_nonneg (h1.trans ?_) hlong0
      calc 2 * bL ρ.root * (D.weight n * tauN n / DN n) * dens S ρ (blkOf s k)
          ≤ 2 * bL ρ.root * (D.weight n * tauN n / DN n) * dens S ρ s :=
            mul_le_mul_of_nonneg_left (dens_mono (blkOf_subset s k)) (by positivity)
        _ = D.weight n * tauN n / DN n * (2 * bL ρ.root) * dens S ρ s := by ring
  rw [← evalOn_filter_add (D.Q n) (sltOf S ρ s n) (fun p => p.1 = k), hlast]
  calc D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s k) +
        evalOn S ρ θ (D.Q n) ((sltOf S ρ s n).filter (fun p => ¬ p.1 = k))‖
      ≤ D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s k)‖ +
          D.weight n * ‖evalOn S ρ θ (D.Q n) ((sltOf S ρ s n).filter (fun p => ¬ p.1 = k))‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ ≤ (D.weight n * tauN n / DN n * (2 * bL ρ.root) * dens S ρ s + longVal S ρ θ D s n) +
          D.weight n * tauN n / DN n * indB ρ.root * dens S ρ s := add_le_add hlastB hpreB'
    _ = _ := by ring

/-- **The bound for one test label `n > L`.** -/
theorem Primal.hi_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    (hLn : ρ.root < n) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      D.weight n * tauN n / DN n * (indA ρ.root + indB ρ.root + 2 * bL ρ.root) * dens S ρ s +
        earlierVal S ρ D s n + coincVal S ρ θ D s n + longVal S ρ θ D s n := by
  have hw := D.weight_nonneg n
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have h1 := hpr.sgt_le hT ih hD hn hs
  have h3 := hpr.slt_le hT ih hD hn hs
  have hLτ : (ρ.root : ℝ) ≤ tauN n := by
    exact_mod_cast le_tauN_of_lt hpr.isLabel_root (hD.isBlockLabel hn).isLabel hLn
  have h1' : (ρ.root : ℝ) * (D.weight n / DN n * indA ρ.root * dens S ρ s) ≤
      D.weight n * tauN n / DN n * indA ρ.root * dens S ρ s := by
    have hX : 0 ≤ D.weight n / DN n * indA ρ.root * dens S ρ s :=
      mul_nonneg (mul_nonneg (div_nonneg hw (DN_pos n).le) (indA_nonneg _)) hR
    calc (ρ.root : ℝ) * (D.weight n / DN n * indA ρ.root * dens S ρ s)
        ≤ tauN n * (D.weight n / DN n * indA ρ.root * dens S ρ s) :=
          mul_le_mul_of_nonneg_right hLτ hX
      _ = D.weight n * tauN n / DN n * indA ρ.root * dens S ρ s := by ring
  rw [evalOn_split3 (D.Q n) s n]
  calc D.weight n * ‖evalOn S ρ θ (D.Q n) (sgtOf S ρ s n) +
        evalOn S ρ θ (D.Q n) (seqOf S ρ s n) + evalOn S ρ θ (D.Q n) (sltOf S ρ s n)‖
      ≤ D.weight n * ‖evalOn S ρ θ (D.Q n) (sgtOf S ρ s n)‖ + coincVal S ρ θ D s n +
          D.weight n * ‖evalOn S ρ θ (D.Q n) (sltOf S ρ s n)‖ := by
        unfold coincVal
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) hw
    _ ≤ (ρ.root * (D.weight n / DN n * indA ρ.root * dens S ρ s) + earlierVal S ρ D s n) +
          coincVal S ρ θ D s n + (D.weight n * tauN n / DN n * (indB ρ.root + 2 * bL ρ.root) *
            dens S ρ s + longVal S ρ θ D s n) := add_le_add (add_le_add h1 le_rfl) h3
    _ ≤ (D.weight n * tauN n / DN n * indA ρ.root * dens S ρ s + earlierVal S ρ D s n) +
          coincVal S ρ θ D s n + (D.weight n * tauN n / DN n * (indB ρ.root + 2 * bL ρ.root) *
            dens S ρ s + longVal S ρ θ D s n) := by gcongr
    _ = _ := by ring

end Parts

/-! ### Sums over the test labels -/

section Sums

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜} {T : Set (Atom 𝕜)}
  {D : RecordAtomData 𝕜}

/-- Root labels are huge: `L ≥ D_L ≥ 10^{100}`. -/
theorem IsLabel.thousand_le {t₀ L : ℕ} (hL : IsLabel t₀ L) : (1000 : ℝ) ≤ L := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L)
  have h1 : (10 : ℝ) ^ 100 ≤ DN L := hL.DN_ge
  have h2 : DN L ≤ (L : ℝ) ^ (1 / 100 : ℝ) := hL.DN_le_rpow
  have h3 : (L : ℝ) ^ (1 / 100 : ℝ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have h4 : (1000 : ℝ) ≤ 10 ^ 100 := by norm_num
  linarith

theorem IsLabel.rpow_neg_le {t₀ L : ℕ} (hL : IsLabel t₀ L) {c : ℝ} (hc : 1 ≤ c) :
    (L : ℝ) ^ (-c) ≤ 1 / 1000 := by
  have h := hL.thousand_le
  have hL1 : (1 : ℝ) ≤ L := le_trans (by norm_num) h
  calc (L : ℝ) ^ (-c) ≤ (L : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ = (L : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 1000 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h

/-- (low:C): `∑_{n > L} w_n τ_n / D_n ≤ L^{-20}`. -/
theorem sum_weight_tauN_le (hD : D.Valid S T) {L : ℕ} (hL : IsLabel S.t₀ L) (A' : Finset ℕ)
    (hA' : A' ⊆ D.A) (hgt : ∀ n ∈ A', L < n) :
    ∑ n ∈ A', D.weight n * tauN n / DN n ≤ (L : ℝ) ^ (-(20 : ℝ)) := by
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_sL_mul_tauN_div_DN_le hL A'
    (fun n => (D.record n).root) (fun n hn => ⟨(hD.isBlockLabel (hA' hn)).isLabel, hgt n hn⟩)
    (fun n hn => ⟨(hD.isRoot (hA' hn)).isLabel, hD.root_lt (hA' hn)⟩))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (D.weight_le_sL n)
    (Nat.cast_nonneg _)) (DN_pos n).le

theorem sum_weight_div_le (hD : D.Valid S T) (A' : Finset ℕ) (hA' : A' ⊆ D.A) :
    ∑ n ∈ A', D.weight n / DN n ≤ 2 / 10 ^ 9 := by
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_sL_div_DN_le A'
    (fun n => (D.record n).root) (fun n hn => (hD.isBlockLabel (hA' hn)).isLabel)
    (fun n hn => ⟨(hD.isRoot (hA' hn)).isLabel, hD.root_lt (hA' hn)⟩))
  exact div_le_div_of_nonneg_right (D.weight_le_sL n) (DN_pos n).le

/-- `∑_n E_n ≤ 2 b_L L^{-22} R`. -/
theorem Primal.sum_earlierVal_le (hpr : Primal S P ρ θ) (hD : D.Valid S T) (A' : Finset ℕ)
    (hA' : A' ⊆ D.A) (s : Finset (ℕ × ℕ)) :
    ∑ n ∈ A', earlierVal S ρ D s n ≤
      2 * bL ρ.root * (ρ.root : ℝ) ^ (-(22 : ℝ)) * dens S ρ s := by
  classical
  set L := ρ.root
  have hL := hpr.isLabel_root
  have hL0 : (0 : ℝ) < L := by
    have := hL.two_le
    exact_mod_cast (by omega : 0 < L)
  have hb := bL_nonneg L
  unfold earlierVal
  rw [Finset.sum_comm]
  calc ∑ k ∈ Finset.range L, ∑ n ∈ A', (if n < ρ.label S k then bL L * D.weight n *
        √(n : ℝ) * dN (ρ.label S k) * dens S ρ (blkOf s k) else 0)
      = ∑ k ∈ Finset.range L, bL L * dN (ρ.label S k) * dens S ρ (blkOf s k) *
          ∑ n ∈ A'.filter (· < ρ.label S k), D.weight n * √(n : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ k ∈ Finset.range L, bL L * dN (ρ.label S k) * dens S ρ (blkOf s k) *
          (2 * DN (ρ.label S k) ^ (1 / 50 : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (sum_mul_sqrt_le (hpr.isLabel k) A' D.weight
            (fun n hn => (hD.isBlockLabel (hA' hn)).isLabel)
            (fun n hn => hD.weight_le_sqrt (hA' hn))) ?_
        exact mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (DN_pos _).le _)) (dens_nonneg _)
    _ ≤ ∑ k ∈ Finset.range L, 2 * bL L * (L : ℝ) ^ (-(23 : ℝ)) * dens S ρ s := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := dN_mul_DN_rpow_le hL (hpr.isLabel k) (hpr.root_lt_label k)
        have h2 : dens S ρ (blkOf s k) ≤ dens S ρ s := dens_mono (blkOf_subset s k)
        calc bL L * dN (ρ.label S k) * dens S ρ (blkOf s k) *
              (2 * DN (ρ.label S k) ^ (1 / 50 : ℝ))
            = 2 * bL L * (dN (ρ.label S k) * DN (ρ.label S k) ^ (1 / 50 : ℝ)) *
                dens S ρ (blkOf s k) := by ring
          _ ≤ 2 * bL L * (L : ℝ) ^ (-(23 : ℝ)) * dens S ρ s :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (dens_nonneg _)
                (mul_nonneg (by positivity) (Real.rpow_nonneg hL0.le _))
    _ = 2 * bL L * (L : ℝ) ^ (-(22 : ℝ)) * dens S ρ s := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show (-(22 : ℝ)) = 1 + (-(23 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
        ring

theorem coincVal_nonneg (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (D : RecordAtomData 𝕜)
    (s : Finset (ℕ × ℕ)) (n : ℕ) : 0 ≤ coincVal S ρ θ D s n :=
  mul_nonneg (D.weight_nonneg n) (norm_nonneg _)

theorem longVal_nonneg (ρ : Record 𝕜) (θ : ℕ → ℕ → 𝕜) (D : RecordAtomData 𝕜)
    (s : Finset (ℕ × ℕ)) (n : ℕ) : 0 ≤ longVal S ρ θ D s n := by
  unfold longVal
  split_ifs
  · exact mul_nonneg (D.weight_nonneg n) (norm_nonneg _)
  · exact le_rfl

theorem earlierVal_nonneg (ρ : Record 𝕜) (D : RecordAtomData 𝕜) (s : Finset (ℕ × ℕ))
    (n : ℕ) : 0 ≤ earlierVal S ρ D s n := by
  unfold earlierVal
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bL_nonneg _) (D.weight_nonneg n))
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (DN_pos _).le _)) (dens_nonneg _)
  · exact le_rfl

/-- The coincident value of one label. -/
theorem Primal.coincVal_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    coincVal S ρ θ D s n ≤ D.weight n / DN n * indA ρ.root * dens S ρ s +
      20 * bL ρ.root * D.weight n * dens S ρ (seqOf S ρ s n) := by
  have hw := D.weight_nonneg n
  have hseq : seqOf S ρ s n ⊆ s := Finset.filter_subset _ _
  have hX : 0 ≤ D.weight n / DN n * indA ρ.root :=
    mul_nonneg (div_nonneg hw (DN_pos n).le) (indA_nonneg _)
  rcases (seqOf S ρ s n).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · unfold coincVal
    rw [he, evalOn_empty, norm_zero, mul_zero]
    exact add_nonneg (mul_nonneg hX (dens_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bL_nonneg _)) hw) (dens_nonneg _))
  have hp₀s := hseq hp₀
  have hk₀ := (hs p₀ hp₀s).1
  have hnk : ρ.label S p₀.1 = n := (Finset.mem_filter.1 hp₀).2
  have hsk : ∀ p ∈ seqOf S ρ s n, p.1 = p₀.1 := fun p hp =>
    hpr.label_inj (hs p (hseq hp)).1 hk₀ (((Finset.mem_filter.1 hp).2).trans hnk.symm)
  have h := hpr.coincident_le hT ih hD hn hk₀ hnk (hs.mono hseq) hsk
  unfold coincVal
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (dens_mono hseq) hX) le_rfl)

/-- **The coincident labels**: `∑_n |α_n| C_n ≤ (∑_n w_n τ_n / D_n) A_0 R + 20 b_L s_L R`.
Under the strong rule only the largest coincident label contributes; under the weak rule
Hölder's inequality over at most `L` coincident labels. -/
theorem Primal.sum_coincVal_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) (A' : Finset ℕ) (hA' : A' ⊆ D.A)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    ∑ n ∈ A', ‖D.α n‖ * coincVal S ρ θ D s n ≤
      (∑ n ∈ A', D.weight n * tauN n / DN n) * indA ρ.root * dens S ρ s +
        20 * bL ρ.root * sL ρ.root * dens S ρ s := by
  classical
  set L := ρ.root
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg L
  have hb := bL_nonneg L
  have hτD : ∀ n ∈ A', D.weight n / DN n ≤ D.weight n * tauN n / DN n := fun n hn => by
    have hτ : (1 : ℝ) ≤ tauN n := by
      have := (hD.isBlockLabel (hA' hn)).isLabel.two_t₀_le_tauN
      have := S.four_le_t₀
      exact_mod_cast (by omega : 1 ≤ tauN n)
    rw [mul_div_right_comm]
    exact le_mul_of_one_le_right (div_nonneg (D.weight_nonneg n) (DN_pos n).le) hτ
  have hτD0 : ∀ n, 0 ≤ D.weight n * tauN n / DN n := fun n => by
    have := DN_pos n
    have := D.weight_nonneg n
    positivity
  have hsumτ0 : 0 ≤ ∑ n ∈ A', D.weight n * tauN n / DN n := Finset.sum_nonneg fun n _ => hτD0 n
  have hRHS0 : 0 ≤ (∑ n ∈ A', D.weight n * tauN n / DN n) * indA L * dens S ρ s +
      20 * bL L * sL L * dens S ρ s :=
    add_nonneg (mul_nonneg (mul_nonneg hsumτ0 hA) hR)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) (sL_nonneg _)) hR)
  set Nc := A'.filter fun n => (seqOf S ρ s n).Nonempty with hNc
  have hNcA : Nc ⊆ A' := Finset.filter_subset _ _
  have hsplit : ∑ n ∈ A', ‖D.α n‖ * coincVal S ρ θ D s n =
      ∑ n ∈ Nc, ‖D.α n‖ * coincVal S ρ θ D s n := by
    rw [hNc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · have he : seqOf S ρ s n = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
      unfold coincVal
      rw [he, evalOn_empty, norm_zero, mul_zero, mul_zero]
  have hblock : ∀ n ∈ Nc, ∃ k < L, ρ.label S k = n := fun n hn => by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hn).2
    exact ⟨p.1, (hs p (Finset.filter_subset _ _ hp)).1, (Finset.mem_filter.1 hp).2⟩
  have hroot : ∀ n ∈ Nc, (D.record n).root = L := fun n hn => by
    obtain ⟨k, _, hkn⟩ := hblock n hn
    exact hpr.record_root_eq hT hD (hA' (hNcA hn)) hkn
  rw [hsplit]
  rcases Nc.eq_empty_or_nonempty with hNe | hNne
  · rw [hNe, Finset.sum_empty]
    exact hRHS0
  cases hstr : D.strong with
  | true =>
    set n₁ := Nc.max' hNne with hn₁def
    have hn₁ : n₁ ∈ Nc := Finset.max'_mem _ _
    have hothers : ∀ n ∈ Nc, n ≠ n₁ → ‖D.α n‖ * coincVal S ρ θ D s n = 0 := by
      intro n hn hne
      have hlt : n < n₁ := lt_of_le_of_ne (Finset.le_max' _ _ hn) hne
      obtain ⟨k, hk, hkn⟩ := hblock n hn
      obtain ⟨k', hk', hkn'⟩ := hblock n₁ hn₁
      have hkk' : k < k' := (hpr.label_lt_iff hk hk').1 (by rw [hkn, hkn']; exact hlt)
      have hseq : ∀ p ∈ seqOf S ρ s n, p.1 = k := fun p hp =>
        hpr.label_inj (hs p (Finset.filter_subset _ _ hp)).1 hk
          ((Finset.mem_filter.1 hp).2.trans hkn.symm)
      unfold coincVal
      rw [hpr.evalOn_Q_eq_zero_of_strong hT hD hstr (hA' (hNcA hn)) (hA' (hNcA hn₁)) hkk' hk'
        hkn hkn' (s := seqOf S ρ s n) (hs.mono (Finset.filter_subset _ _)) hseq, norm_zero,
        mul_zero, mul_zero]
    rw [Finset.sum_eq_single_of_mem n₁ hn₁ hothers]
    have hw₁ : D.weight n₁ = sL L := by
      unfold RecordAtomData.weight
      rw [hstr, hroot n₁ hn₁]
      rfl
    have h1 := hpr.coincVal_le hT ih hD (hA' (hNcA hn₁)) hs
    have hα := hD.norm_α_le_one (hA' (hNcA hn₁))
    have hsingle : D.weight n₁ * tauN n₁ / DN n₁ ≤ ∑ n ∈ A', D.weight n * tauN n / DN n :=
      Finset.single_le_sum (f := fun n => D.weight n * tauN n / DN n) (fun n _ => hτD0 n)
        (hNcA hn₁)
    calc ‖D.α n₁‖ * coincVal S ρ θ D s n₁ ≤ 1 * coincVal S ρ θ D s n₁ :=
          mul_le_mul_of_nonneg_right hα (coincVal_nonneg _ _ _ _ _)
      _ = coincVal S ρ θ D s n₁ := one_mul _
      _ ≤ D.weight n₁ / DN n₁ * indA L * dens S ρ s +
            20 * bL L * D.weight n₁ * dens S ρ (seqOf S ρ s n₁) := h1
      _ ≤ (∑ n ∈ A', D.weight n * tauN n / DN n) * indA L * dens S ρ s +
            20 * bL L * sL L * dens S ρ s := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((hτD n₁ (hNcA hn₁)).trans hsingle) hA) hR
          · rw [hw₁]
            exact mul_le_mul_of_nonneg_left (dens_mono (Finset.filter_subset _ _))
              (mul_nonneg (mul_nonneg (by norm_num) hb) (sL_nonneg _))
  | false =>
    have hw : ∀ n ∈ Nc, D.weight n = tL L := fun n hn => by
      unfold RecordAtomData.weight
      rw [hstr, hroot n hn]
      rfl
    have hcard : (Nc.card : ℝ) ≤ L := by
      have hsub : Nc ⊆ (Finset.range L).image (ρ.label S) := fun n hn => by
        obtain ⟨k, hk, hkn⟩ := hblock n hn
        exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, hkn⟩
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hhol : ∑ n ∈ Nc, ‖D.α n‖ * dens S ρ (seqOf S ρ s n) ≤
        (L : ℝ) ^ (1 / 4 : ℝ) * dens S ρ s := by
      refine sum_mul_le_of_sum_pow_four_le Nc (fun n _ => norm_nonneg _) ?_
        (fun n _ => dens_nonneg _) (by positivity) ?_
      · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hNcA.trans hA')
          fun _ _ _ => by positivity) hD.α_norm
      · calc ∑ n ∈ Nc, dens S ρ (seqOf S ρ s n) ^ 4 ≤ ∑ n ∈ Nc, dens S ρ s ^ 4 :=
              Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (dens_nonneg _)
                (dens_mono (Finset.filter_subset _ _)) 4
          _ = Nc.card * dens S ρ s ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ L * dens S ρ s ^ 4 := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((L : ℝ) ^ (1 / 4 : ℝ) * dens S ρ s) ^ 4 := by
              rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (1 / 4 : ℝ)),
                ← Real.rpow_mul (Nat.cast_nonneg _)]
              norm_num
    have hterm : ∀ n ∈ Nc, ‖D.α n‖ * coincVal S ρ θ D s n ≤
        D.weight n * tauN n / DN n * indA L * dens S ρ s +
          20 * bL L * tL L * (‖D.α n‖ * dens S ρ (seqOf S ρ s n)) := by
      intro n hn
      have h1 := hpr.coincVal_le hT ih hD (hA' (hNcA hn)) hs
      have e : 20 * bL L * D.weight n * dens S ρ (seqOf S ρ s n) =
          20 * bL L * tL L * dens S ρ (seqOf S ρ s n) := by rw [hw n hn]
      rw [e] at h1
      have hα := hD.norm_α_le_one (hA' (hNcA hn))
      have hX : 0 ≤ D.weight n / DN n * indA L * dens S ρ s :=
        mul_nonneg (mul_nonneg (div_nonneg (D.weight_nonneg n) (DN_pos n).le) hA) hR
      have hfirst : D.weight n / DN n * indA L * dens S ρ s ≤
          D.weight n * tauN n / DN n * indA L * dens S ρ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hτD n (hNcA hn)) hA) hR
      calc ‖D.α n‖ * coincVal S ρ θ D s n
          ≤ ‖D.α n‖ * (D.weight n / DN n * indA L * dens S ρ s +
              20 * bL L * tL L * dens S ρ (seqOf S ρ s n)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖D.α n‖ * (D.weight n / DN n * indA L * dens S ρ s) +
              20 * bL L * tL L * (‖D.α n‖ * dens S ρ (seqOf S ρ s n)) := by ring
        _ ≤ 1 * (D.weight n / DN n * indA L * dens S ρ s) +
              20 * bL L * tL L * (‖D.α n‖ * dens S ρ (seqOf S ρ s n)) :=
            add_le_add (mul_le_mul_of_nonneg_right hα hX) le_rfl
        _ ≤ D.weight n * tauN n / DN n * indA L * dens S ρ s +
              20 * bL L * tL L * (‖D.α n‖ * dens S ρ (seqOf S ρ s n)) := by
            rw [one_mul]; exact add_le_add hfirst le_rfl
    calc ∑ n ∈ Nc, ‖D.α n‖ * coincVal S ρ θ D s n
        ≤ ∑ n ∈ Nc, (D.weight n * tauN n / DN n * indA L * dens S ρ s +
            20 * bL L * tL L * (‖D.α n‖ * dens S ρ (seqOf S ρ s n))) := Finset.sum_le_sum hterm
      _ = (∑ n ∈ Nc, D.weight n * tauN n / DN n) * indA L * dens S ρ s +
            20 * bL L * tL L * ∑ n ∈ Nc, ‖D.α n‖ * dens S ρ (seqOf S ρ s n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ ≤ (∑ n ∈ A', D.weight n * tauN n / DN n) * indA L * dens S ρ s +
            20 * bL L * tL L * ((L : ℝ) ^ (1 / 4 : ℝ) * dens S ρ s) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hNcA fun n _ _ => hτD0 n) hA) hR)
            (mul_le_mul_of_nonneg_left hhol
              (mul_nonneg (mul_nonneg (by norm_num) hb) (tL_nonneg _)))
      _ = (∑ n ∈ A', D.weight n * tauN n / DN n) * indA L * dens S ρ s +
            20 * bL L * sL L * dens S ρ s := by rw [sL_eq]; ring

/-- `∑_n G_n^4 ≤ L (3 b_L R)^4`: grouping the long labels by their last block. -/
theorem Primal.sum_longVal_pow_four_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (hD : D.Valid S T) (A' : Finset ℕ) (hA' : A' ⊆ D.A) {s : Finset (ℕ × ℕ)}
    (hs : InRecord S ρ s) :
    ∑ n ∈ A', longVal S ρ θ D s n ^ 4 ≤ ρ.root * (3 * bL ρ.root * dens S ρ s) ^ 4 := by
  classical
  set NL := A'.filter fun n =>
    (sltOf S ρ s n).Nonempty ∧ ρ.label S (kstar S ρ s n) ≤ D.r n with hNL
  have h1 : ∑ n ∈ A', longVal S ρ θ D s n ^ 4 =
      ∑ n ∈ NL, (D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s (kstar S ρ s n))‖) ^ 4 := by
    rw [hNL, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold longVal
    split_ifs <;> simp
  have hmaps : ∀ n ∈ NL, kstar S ρ s n ∈ Finset.range ρ.root := fun n hn => by
    obtain ⟨-, hne, -⟩ := Finset.mem_filter.1 hn
    obtain ⟨p, hp, hpk⟩ := Finset.exists_mem_eq_sup _ hne Prod.fst
    rw [Finset.mem_range]
    unfold kstar
    rw [hpk]
    exact (hs p (Finset.filter_subset _ _ hp)).1
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hb := bL_nonneg ρ.root
  calc ∑ k ∈ Finset.range ρ.root, ∑ n ∈ NL.filter (fun n => kstar S ρ s n = k),
        (D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s (kstar S ρ s n))‖) ^ 4
      = ∑ k ∈ Finset.range ρ.root, ∑ n ∈ NL.filter (fun n => kstar S ρ s n = k),
          (D.weight n * ‖evalOn S ρ θ (D.Q n) (blkOf s k)‖) ^ 4 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n hn => ?_
        rw [(Finset.mem_filter.1 hn).2]
    _ ≤ ∑ k ∈ Finset.range ρ.root, (3 * bL ρ.root * dens S ρ (blkOf s k)) ^ 4 := by
        refine Finset.sum_le_sum fun k hk => hpr.sum_long_pow_four_le hT hD
          (Finset.mem_range.1 hk) (hs.mono (blkOf_subset s k)) (fun p hp => mem_blkOf hp) _
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hA')) ?_
        intro n hn
        obtain ⟨hnNL, hnk⟩ := Finset.mem_filter.1 hn
        obtain ⟨-, hne, hr⟩ := Finset.mem_filter.1 hnNL
        obtain ⟨p, hp, hpk⟩ := Finset.exists_mem_eq_sup _ hne Prod.fst
        have hk' : p.1 = k := by
          rw [← hnk]
          unfold kstar
          exact hpk.symm
        refine ⟨?_, hnk ▸ hr⟩
        have := (Finset.mem_filter.1 hp).2
        rwa [hk'] at this
    _ ≤ ∑ k ∈ Finset.range ρ.root, (3 * bL ρ.root * dens S ρ s) ^ 4 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀
          (mul_nonneg (mul_nonneg (by norm_num) hb) (dens_nonneg _))
          (mul_le_mul_of_nonneg_left (dens_mono (blkOf_subset s k))
            (mul_nonneg (by norm_num) hb)) 4
    _ = ρ.root * (3 * bL ρ.root * dens S ρ s) ^ 4 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `∑_n |α_n| G_n ≤ 3 b_L L^{1/4} R`. -/
theorem Primal.sum_longVal_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S) (hD : D.Valid S T)
    (A' : Finset ℕ) (hA' : A' ⊆ D.A) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    ∑ n ∈ A', ‖D.α n‖ * longVal S ρ θ D s n ≤
      3 * bL ρ.root * (ρ.root : ℝ) ^ (1 / 4 : ℝ) * dens S ρ s := by
  have hb := bL_nonneg ρ.root
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  refine sum_mul_le_of_sum_pow_four_le A' (fun n _ => norm_nonneg _) ?_
    (fun n _ => longVal_nonneg _ _ _ _ _) (by positivity) ?_
  · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA' fun _ _ _ => by positivity)
      hD.α_norm
  · refine (hpr.sum_longVal_pow_four_le hT hD A' hA' hs).trans (le_of_eq ?_)
    have h4 : ((ρ.root : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = ρ.root := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    calc (ρ.root : ℝ) * (3 * bL ρ.root * dens S ρ s) ^ 4
        = ((ρ.root : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (3 * bL ρ.root * dens S ρ s) ^ 4 := by rw [h4]
      _ = (3 * bL ρ.root * (ρ.root : ℝ) ^ (1 / 4 : ℝ) * dens S ρ s) ^ 4 := by ring

/-- **All test labels `n > L`**: at most `A_0 R / 2`. -/
theorem Primal.sum_hi_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) (A' : Finset ℕ) (hA' : A' ⊆ D.A)
    (hgt : ∀ n ∈ A', ρ.root < n) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    ∑ n ∈ A', ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      indA ρ.root * dens S ρ s / 2 := by
  set L := ρ.root with hLdef
  have hL := hpr.isLabel_root
  have hL1000 := hL.thousand_le
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL1000
  have hL1 : (1 : ℝ) ≤ L := le_trans (by norm_num) hL1000
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg L
  have hB := indB_nonneg L
  have hb := bL_nonneg L
  have hτD0 : ∀ n, 0 ≤ D.weight n * tauN n / DN n := fun n => by
    have := DN_pos n
    have := D.weight_nonneg n
    positivity
  set W := ∑ n ∈ A', D.weight n * tauN n / DN n with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun n _ => hτD0 n
  have hWL : W ≤ (L : ℝ) ^ (-(20 : ℝ)) := sum_weight_tauN_le hD hL A' hA' hgt
  have hC0 : 0 ≤ indA L + indB L + 2 * bL L := by positivity
  have hper : ∀ n ∈ A', ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      D.weight n * tauN n / DN n * (indA L + indB L + 2 * bL L) * dens S ρ s +
        earlierVal S ρ D s n + ‖D.α n‖ * coincVal S ρ θ D s n +
          ‖D.α n‖ * longVal S ρ θ D s n := by
    intro n hn
    have h := hpr.hi_le hT ih hD (hA' hn) (hgt n hn) hs
    have hα := hD.norm_α_le_one (hA' hn)
    have hT1 : 0 ≤ D.weight n * tauN n / DN n * (indA L + indB L + 2 * bL L) * dens S ρ s :=
      mul_nonneg (mul_nonneg (hτD0 n) hC0) hR
    have hE := earlierVal_nonneg (S := S) ρ D s n
    calc ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖)
        ≤ ‖D.α n‖ * (D.weight n * tauN n / DN n * (indA L + indB L + 2 * bL L) * dens S ρ s +
            earlierVal S ρ D s n + coincVal S ρ θ D s n + longVal S ρ θ D s n) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = ‖D.α n‖ * (D.weight n * tauN n / DN n * (indA L + indB L + 2 * bL L) * dens S ρ s +
            earlierVal S ρ D s n) + ‖D.α n‖ * coincVal S ρ θ D s n +
              ‖D.α n‖ * longVal S ρ θ D s n := by ring
      _ ≤ 1 * (D.weight n * tauN n / DN n * (indA L + indB L + 2 * bL L) * dens S ρ s +
            earlierVal S ρ D s n) + ‖D.α n‖ * coincVal S ρ θ D s n +
              ‖D.α n‖ * longVal S ρ θ D s n :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hα (add_nonneg hT1 hE)) le_rfl)
            le_rfl
      _ = _ := by ring
  have hfirst : ∑ n ∈ A', D.weight n * tauN n / DN n * (indA L + indB L + 2 * bL L) *
      dens S ρ s = W * (indA L + indB L + 2 * bL L) * dens S ρ s := by
    rw [hW, Finset.sum_mul, Finset.sum_mul]
  have hsum : ∑ n ∈ A', ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      W * (indA L + indB L + 2 * bL L) * dens S ρ s + ∑ n ∈ A', earlierVal S ρ D s n +
        ∑ n ∈ A', ‖D.α n‖ * coincVal S ρ θ D s n + ∑ n ∈ A', ‖D.α n‖ * longVal S ρ θ D s n := by
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hfirst]
  have hE := hpr.sum_earlierVal_le hD A' hA' s
  have hCo := hpr.sum_coincVal_le hT ih hD A' hA' hs
  have hG := hpr.sum_longVal_le hT hD A' hA' hs
  -- numerics
  have h20 : (L : ℝ) ^ (-(20 : ℝ)) ≤ 1 / 1000 := hL.rpow_neg_le (by norm_num)
  have h19 : (L : ℝ) * (L : ℝ) ^ (-(20 : ℝ)) ≤ 1 / 1000 := by
    rw [show (L : ℝ) * (L : ℝ) ^ (-(20 : ℝ)) = (L : ℝ) ^ (-(19 : ℝ)) by
      rw [show (-(19 : ℝ)) = 1 + (-(20 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]]
    exact hL.rpow_neg_le (by norm_num)
  have h22 : (L : ℝ) ^ (-(22 : ℝ)) ≤ 1 := (hL.rpow_neg_le (by norm_num)).trans (by norm_num)
  have hA2 := two_bL_le_indA hL
  have hBL : indB L ≤ L * indA L :=
    mul_le_mul_of_nonneg_right (DN_rpow_le_self hL) hA
  have hCle : indA L + indB L + 2 * bL L ≤ (1 + L + 1 / 50) * indA L := by nlinarith
  have hWC : W * (indA L + indB L + 2 * bL L) ≤ 3 / 1000 * indA L := by
    calc W * (indA L + indB L + 2 * bL L) ≤ (L : ℝ) ^ (-(20 : ℝ)) * ((1 + L + 1 / 50) * indA L) :=
          mul_le_mul hWL hCle hC0 (Real.rpow_nonneg hL0.le _)
      _ = ((L : ℝ) ^ (-(20 : ℝ)) + L * (L : ℝ) ^ (-(20 : ℝ)) +
            (L : ℝ) ^ (-(20 : ℝ)) / 50) * indA L := by ring
      _ ≤ (1 / 1000 + 1 / 1000 + 1 / 50000) * indA L :=
          mul_le_mul_of_nonneg_right (by linarith) hA
      _ ≤ 3 / 1000 * indA L := mul_le_mul_of_nonneg_right (by norm_num) hA
  have hWA : W * indA L ≤ 1 / 1000 * indA L := mul_le_mul_of_nonneg_right (hWL.trans h20) hA
  have hsL : (L : ℝ) ^ (1 / 4 : ℝ) ≤ sL L := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hAeq : indA L = 100 * bL L * sL L := rfl
  have hbsL : 3 * bL L * (L : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 100 * indA L := by
    rw [hAeq]
    have := mul_le_mul_of_nonneg_left hsL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hb)
    linarith
  have h2b : 2 * bL L * (L : ℝ) ^ (-(22 : ℝ)) ≤ 1 / 50 * indA L := by
    have := mul_le_mul_of_nonneg_left h22 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
    linarith
  have h20b : 20 * bL L * sL L = 1 / 5 * indA L := by rw [hAeq]; ring
  -- assemble
  have e1 := mul_le_mul_of_nonneg_right hWC hR
  have e2 := mul_le_mul_of_nonneg_right hWA hR
  have e3 := mul_le_mul_of_nonneg_right hbsL hR
  have e4 := mul_le_mul_of_nonneg_right h2b hR
  have e5 : 20 * bL L * sL L * dens S ρ s = 1 / 5 * indA L * dens S ρ s := by rw [h20b]
  refine hsum.trans ?_
  nlinarith

/-- **Test labels `n < L`, in general**: cutting at `τ_L`. -/
theorem Primal.sum_lo_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {s : Finset (ℕ × ℕ)}
    (hs : InRecord S ρ s) :
    ∑ n ∈ D.A.filter (· < ρ.root), ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      2 / 10 ^ 9 * indB ρ.root * dens S ρ s +
        2 * DN ρ.root ^ (1 / 50 : ℝ) * indA ρ.root * dens S ρ s := by
  set L := ρ.root
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg L
  have hB := indB_nonneg L
  have hsub : D.A.filter (· < L) ⊆ D.A := Finset.filter_subset _ _
  have hper : ∀ n ∈ D.A.filter (· < L), ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      D.weight n / DN n * (indB L * dens S ρ s) +
        D.weight n * √(n : ℝ) * (indA L * dens S ρ s) := by
    intro n hn
    have h := hpr.small_le hT ih hD (hsub hn) hs
    have hα := hD.norm_α_le_one (hsub hn)
    calc ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖)
        ≤ 1 * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) :=
          mul_le_mul_of_nonneg_right hα (mul_nonneg (D.weight_nonneg n) (norm_nonneg _))
      _ = D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ := one_mul _
      _ ≤ _ := h
      _ = _ := by ring
  have hw := sum_weight_div_le hD _ hsub
  have hws := sum_mul_sqrt_le hpr.isLabel_root D.A D.weight
    (fun n hn => (hD.isBlockLabel hn).isLabel) (fun n hn => hD.weight_le_sqrt hn)
  calc ∑ n ∈ D.A.filter (· < L), ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖)
      ≤ ∑ n ∈ D.A.filter (· < L), (D.weight n / DN n * (indB L * dens S ρ s) +
          D.weight n * √(n : ℝ) * (indA L * dens S ρ s)) := Finset.sum_le_sum hper
    _ = (∑ n ∈ D.A.filter (· < L), D.weight n / DN n) * (indB L * dens S ρ s) +
          (∑ n ∈ D.A.filter (· < L), D.weight n * √(n : ℝ)) * (indA L * dens S ρ s) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ 2 / 10 ^ 9 * (indB L * dens S ρ s) +
          2 * DN L ^ (1 / 50 : ℝ) * (indA L * dens S ρ s) :=
        add_le_add (mul_le_mul_of_nonneg_right hw (mul_nonneg hB hR))
          (mul_le_mul_of_nonneg_right hws (mul_nonneg hA hR))
    _ = _ := by ring

/-- **Test labels `n < L`, one primal block `k₀`**: the earlier-label bound. -/
theorem Primal.sum_lo_le_single (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {k₀ : ℕ} (hk₀ : k₀ < ρ.root)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) (hsk : ∀ p ∈ s, p.1 = k₀) :
    ∑ n ∈ D.A.filter (· < ρ.root), ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      2 / 10 ^ 9 * indA ρ.root * dens S ρ s +
        2 * bL ρ.root * (ρ.root : ℝ) ^ (-(23 : ℝ)) * dens S ρ s := by
  set L := ρ.root
  set m := ρ.label S k₀ with hm
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg L
  have hb := bL_nonneg L
  have hd0 : 0 ≤ dN m := Real.rpow_nonneg (DN_pos m).le _
  have hsub : D.A.filter (· < L) ⊆ D.A := Finset.filter_subset _ _
  have hper : ∀ n ∈ D.A.filter (· < L), ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ≤
      D.weight n / DN n * (indA L * dens S ρ s) +
        D.weight n * √(n : ℝ) * (bL L * dN m * dens S ρ s) := by
    intro n hn
    have h := hpr.earlier_le hT ih hD (hsub hn) hk₀ hs hsk
    have hα := hD.norm_α_le_one (hsub hn)
    calc ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖)
        ≤ 1 * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) :=
          mul_le_mul_of_nonneg_right hα (mul_nonneg (D.weight_nonneg n) (norm_nonneg _))
      _ = D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ := one_mul _
      _ ≤ _ := h
      _ = _ := by ring
  have hw := sum_weight_div_le hD _ hsub
  have hws : ∑ n ∈ D.A.filter (· < L), D.weight n * √(n : ℝ) ≤ 2 * DN m ^ (1 / 50 : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
      mul_nonneg (D.weight_nonneg n) (Real.sqrt_nonneg _)) (sum_mul_sqrt_le (hpr.isLabel k₀)
        D.A D.weight (fun n hn => (hD.isBlockLabel hn).isLabel)
        (fun n hn => hD.weight_le_sqrt hn))
    intro n hn
    obtain ⟨hnA, hnL⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨hnA, hnL.trans (hpr.root_lt_label k₀)⟩
  have hdm := dN_mul_DN_rpow_le hpr.isLabel_root (hpr.isLabel k₀) (hpr.root_lt_label k₀)
  calc ∑ n ∈ D.A.filter (· < L), ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖)
      ≤ ∑ n ∈ D.A.filter (· < L), (D.weight n / DN n * (indA L * dens S ρ s) +
          D.weight n * √(n : ℝ) * (bL L * dN m * dens S ρ s)) := Finset.sum_le_sum hper
    _ = (∑ n ∈ D.A.filter (· < L), D.weight n / DN n) * (indA L * dens S ρ s) +
          (∑ n ∈ D.A.filter (· < L), D.weight n * √(n : ℝ)) * (bL L * dN m * dens S ρ s) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ 2 / 10 ^ 9 * (indA L * dens S ρ s) +
          (2 * DN m ^ (1 / 50 : ℝ)) * (bL L * dN m * dens S ρ s) :=
        add_le_add (mul_le_mul_of_nonneg_right hw (mul_nonneg hA hR))
          (mul_le_mul_of_nonneg_right hws (mul_nonneg (mul_nonneg hb hd0) hR))
    _ = 2 / 10 ^ 9 * indA L * dens S ρ s +
          2 * bL L * (dN m * DN m ^ (1 / 50 : ℝ)) * dens S ρ s := by ring
    _ ≤ 2 / 10 ^ 9 * indA L * dens S ρ s + 2 * bL L * (L : ℝ) ^ (-(23 : ℝ)) * dens S ρ s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdm (mul_nonneg (by norm_num) hb)) hR)

end Sums

/-! ### The induction -/

section Induction

variable {P : ℕ → ℕ} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

/-- **(low:ind) for record atoms.** -/
theorem Primal.indBound_record (hpr : Primal S P ρ θ) {T : Set (Atom 𝕜)} (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) {a : Atom 𝕜} (ha : a ∈ recordAtoms S T) :
    IndBound S ρ θ a := by
  classical
  obtain ⟨D, hD, hf, hadm⟩ := ha
  intro s hs
  set L := ρ.root with hLdef
  have hL := hpr.isLabel_root
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg L
  have hb := bL_nonneg L
  have hA2 := two_bL_le_indA hL
  have hAR : 0 ≤ indA L * dens S ρ s := mul_nonneg hA hR
  have hsum : ‖evalOn S ρ θ a.f s‖ ≤
      ∑ n ∈ D.A, ‖D.α n‖ * (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) := by
    rw [hf, evalOn_recordF]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.weight_nonneg n), mul_assoc]
  rw [← Finset.sum_filter_add_sum_filter_not D.A (· < L)] at hsum
  have hne : ∀ n ∈ D.A, n ≠ L := fun n hn h =>
    not_isRoot_of_isBlockLabel (hD.isBlockLabel hn) (h ▸ hpr.valid.isRoot)
  have hgt : ∀ n ∈ D.A.filter (fun n => ¬ n < L), L < n := fun n hn => by
    obtain ⟨hnA, hnL⟩ := Finset.mem_filter.1 hn
    exact lt_of_le_of_ne (not_lt.1 hnL) (hne n hnA).symm
  have hhi := hpr.sum_hi_le hT ih hD _ (Finset.filter_subset _ _) hgt hs
  refine ⟨?_, fun hcase => ?_⟩
  · -- the general bound
    have hlo := hpr.sum_lo_le hT ih hD hs
    set y := DN L ^ (1 / 50 : ℝ) with hy
    have hy100 : (100 : ℝ) ≤ y := by
      have h1 : (10 : ℝ) ^ 100 ≤ DN L := hL.DN_ge
      calc (100 : ℝ) = ((10 : ℝ) ^ 100) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hB : indB L = y ^ 2 * indA L := by
      unfold indB
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (DN_pos L).le]
      norm_num
    rw [hB] at hlo ⊢
    have hpoly : 2 / 10 ^ 9 * y ^ 2 + 2 * y + 1 / 2 ≤ y ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hpoly hAR
    nlinarith
  · rcases hcase with hτ | hsingle
    · -- no test label below `L`
      have hempty : D.A.filter (· < L) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun n hn hnL => ?_
        have h1 := hadm.lo_le_tauN n hn
        have h2 := tauN_mono hnL.le
        omega
      rw [hempty, Finset.sum_empty, zero_add] at hsum
      nlinarith
    · rcases s.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
      · rw [he, evalOn_empty, norm_zero]
        exact mul_nonneg hA (dens_nonneg _)
      have hsk : ∀ p ∈ s, p.1 = p₀.1 := fun p hp => hsingle p hp p₀ hp₀
      have hlo := hpr.sum_lo_le_single hT ih hD (hs p₀ hp₀).1 hs hsk
      have h23 : (L : ℝ) ^ (-(23 : ℝ)) ≤ 1 := (hL.rpow_neg_le (by norm_num)).trans (by norm_num)
      have h2b : 2 * bL L * (L : ℝ) ^ (-(23 : ℝ)) * dens S ρ s ≤ 1 / 50 * indA L * dens S ρ s := by
        have := mul_le_mul_of_nonneg_left h23 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
        have h' : 2 * bL L * (L : ℝ) ^ (-(23 : ℝ)) ≤ 1 / 50 * indA L := by linarith
        exact mul_le_mul_of_nonneg_right h' hR
      nlinarith

/-- **The induction (low:ind)**: the bound `IndBound` holds for every atom of `V`. -/
theorem Primal.indBound (hpr : Primal S P ρ θ) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) :
    IndBound S ρ θ a :=
  V_induction (P := IndBound S ρ θ) (fun _ ha => hpr.indBound_initial ha)
    (fun _ hT ih _ ha => hpr.indBound_record hT ih ha)
    (fun _ hT ih _ ha => hpr.indBound_group hT ih ha) a ha

end Induction

end NormAttainment.Construction
