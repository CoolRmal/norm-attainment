module

public import NormAttainment.Construction.EscapeGroup

/-!
# The decomposition of a record atom

For a record atom `u = ∑_{n ∈ A} α_n w_n Q_n`, a head cut `N` and a tail cut `L` (a label):

* `record_decomp`: `u` is the sum of the head (labels `n ≤ N`), the middle (`N < n ≤ L`, norm at
  most `(∑ |α_n|^{4/3})^{3/4}` by (low:four) and Hölder's inequality,
  `norm_toDual_sub_record_le`), the early tail (entries of labels `n > L` starting before `τ_L`,
  norm at most `L^{-20}`) and an atom with assigned interval starting at `τ_L` (the other tail
  entries);
* `toDual_head_eq`: the head is `∑_t c_t a_t` over the triples `t = (n, j, κ)`, `n ≤ N`, `j < N`,
  `κ < 2` (`headTriples`), with the coefficients `rCoef` and the constituent atoms `rAtom`;
* `sum_norm_rCoef_le_of_meets`: constituents whose intervals all contain a given level have
  total coefficient at most `C₀` (at most one entry per block contains the level, and
  `∑_n s_{K(n)} / D_n ≤ C₀`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Escape

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-! ### Basic bounds -/

/-! Scalar identities in `X*` (the general lemmas do not rewrite there, because the instances
of `X*` are found along another path). -/

theorem dual_zero_smul (g : StrongDual 𝕜 (Space 𝕜 S)) : (0 : 𝕜) • g = 0 :=
  zero_smul 𝕜 g

theorem dual_add_smul (a b : 𝕜) (g : StrongDual 𝕜 (Space 𝕜 S)) : (a + b) • g = a • g + b • g :=
  add_smul (R := 𝕜) (M := StrongDual 𝕜 (Space 𝕜 S)) a b g

theorem dual_sub_smul (a b : 𝕜) (g : StrongDual 𝕜 (Space 𝕜 S)) : (a - b) • g = a • g - b • g :=
  sub_smul (R := 𝕜) (M := StrongDual 𝕜 (Space 𝕜 S)) a b g

theorem dual_sum_smul {ι : Type*} (s : Finset ι) (c : ι → 𝕜) (g : StrongDual 𝕜 (Space 𝕜 S)) :
    (∑ i ∈ s, c i) • g = ∑ i ∈ s, c i • g :=
  Finset.sum_smul (R := 𝕜) (M := StrongDual 𝕜 (Space 𝕜 S))

/-- The functional of a valid entry has norm at most one. -/
theorem norm_toDual_entry_le {e : Entry 𝕜} (he : e.Valid S (V 𝕜 S)) : ‖toDual 𝕜 S e.d‖ ≤ 1 := by
  rw [Entry.d_eq, map_add, map_smul, map_smul]
  have hk : ∀ k, ‖e.coef k • toDual 𝕜 S (e.atom k).f‖ ≤ ‖e.coef k‖ := fun k => by
    by_cases hk : e.coef k = 0
    · rw [hk, dual_zero_smul, norm_zero, norm_zero]
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_toDual_le_one (he.atom_mem k hk))
  exact (norm_add_le _ _).trans ((add_le_add (hk 0) (hk 1)).trans he.coef_norm)

variable {S}

/-- `|α_n| w_n D_n^{-1} r_n^{-p_n} ≤ s_{K(n)} / D_n`. -/
theorem rec_factor_le {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {n : ℕ} (hn : n ∈ D.A) :
    ‖D.α n‖ * D.weight n * qCoef n (D.r n) ≤ sL (D.record n).root / DN n := by
  have h1 := hD.norm_α_le_one hn
  have h2 := D.weight_le_sL n
  have h3 := qCoef_le_inv_DN (hD.r_pos n hn) (hD.isBlockLabel hn).isLabel.pN_nonneg
  calc ‖D.α n‖ * D.weight n * qCoef n (D.r n) ≤ 1 * sL (D.record n).root * (DN n)⁻¹ :=
        mul_le_mul (mul_le_mul h1 h2 (D.weight_nonneg n) zero_le_one) h3 (qCoef_nonneg _ _)
          (by rw [one_mul]; exact sL_nonneg _)
    _ = sL (D.record n).root / DN n := by ring

theorem sL_div_DN_le_one {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {n : ℕ}
    (hn : n ∈ D.A) : sL (D.record n).root / DN n ≤ 1 :=
  (sL_div_DN_le (hD.isRoot hn).isLabel (hD.isBlockLabel hn).isLabel (hD.root_lt hn)).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_DN n) (by norm_num))

theorem holderConjugate_four_thirds : (4 / 3 : ℝ).HolderConjugate 4 :=
  Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩

variable (S)

/-- **The middle of a record atom**: for labels `M ⊆ A`,
`‖∑_{n ∈ M} α_n w_n Q_n‖ ≤ (∑_{n ∈ M} |α_n|^{4/3})^{3/4}` ((low:four) and Hölder). -/
theorem norm_toDual_sub_record_le {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S))
    {M : Finset ℕ} (hM : M ⊆ D.A) :
    ‖toDual 𝕜 S (∑ n ∈ M, (D.α n * (D.weight n : 𝕜)) • D.Q n)‖ ≤
      (∑ n ∈ M, ‖D.α n‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _) _) fun y => ?_
  let B : ℕ → BlockTest 𝕜 := fun n => ⟨D.record n, D.blk n, D.r n, D.R n, D.θ n⟩
  have hB : ∀ n ∈ M, (B n).Valid S n := fun n hn =>
    ⟨hD.record_valid n (hM hn), hD.blk_lt n (hM hn), hD.label_eq n (hM hn), hD.r_pos n (hM hn),
      hD.r_le n (hM hn), hD.R_sub n (hM hn), hD.card_R n (hM hn), hD.θ_sign n (hM hn)⟩
  have h4 := sum_norm_blockTestVal_pow_four_le S D.strong M B hB
    (fun hs n hn n' hn' h => hD.strong_rule hs n (hM hn) n' (hM hn') h) y
  have heq : toDual 𝕜 S (∑ n ∈ M, (D.α n * (D.weight n : 𝕜)) • D.Q n) y =
      ∑ n ∈ M, D.α n * blockTestVal S D.strong (B n) n y := by
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [RecordAtomData.Q, map_smul, map_sum, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, blockTestVal, ruleWeight, RecordAtomData.weight,
      RecordAtomData.entry, B]
    push_cast
    ring
  have hH := Real.inner_le_Lp_mul_Lq M (fun n => ‖D.α n‖)
    (fun n => ‖blockTestVal S D.strong (B n) n y‖) holderConjugate_four_thirds
  have e1 : ∑ n ∈ M, |‖D.α n‖| ^ (4 / 3 : ℝ) = ∑ n ∈ M, ‖D.α n‖ ^ (4 / 3 : ℝ) :=
    Finset.sum_congr rfl fun n _ => by rw [abs_norm]
  have e2 : ∑ n ∈ M, |‖blockTestVal S D.strong (B n) n y‖| ^ (4 : ℝ) =
      ∑ n ∈ M, ‖blockTestVal S D.strong (B n) n y‖ ^ 4 :=
    Finset.sum_congr rfl fun n _ => by rw [abs_norm, ← Real.rpow_natCast]; norm_num
  rw [e1, e2, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hH
  have h5 : (∑ n ∈ M, ‖blockTestVal S D.strong (B n) n y‖ ^ 4) ^ (1 / 4 : ℝ) ≤ ‖y‖ := by
    calc (∑ n ∈ M, ‖blockTestVal S D.strong (B n) n y‖ ^ 4) ^ (1 / 4 : ℝ)
        ≤ (‖y‖ ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h4 (by norm_num)
      _ = ‖y‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [heq]
  calc ‖∑ n ∈ M, D.α n * blockTestVal S D.strong (B n) n y‖
      ≤ ∑ n ∈ M, ‖D.α n‖ * ‖blockTestVal S D.strong (B n) n y‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => norm_mul _ _)
    _ ≤ _ := hH
    _ ≤ (∑ n ∈ M, ‖D.α n‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) * ‖y‖ :=
        mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _) _)

/-- The labels of the middle of a record atom between the cuts `N` and `L`. -/
def rMid (D : RecordAtomData 𝕜) (N L : ℕ) : Finset ℕ :=
  (D.A.filter fun n => ¬ n ≤ N).filter fun n => n ≤ L

/-- **Decomposition of a record atom** with head cut `N` and tail cut the label `L`: head, middle,
early tail (norm at most `L^{-20}`) and an atom with assigned interval starting at `τ_L`. -/
theorem record_decomp {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {I J : LevelInterval}
    (hIJ : D.Admissible S I J) (N : ℕ) {L : ℕ} (hL : IsLabel S.t₀ L) :
    ∃ w : ↥(V 𝕜 S), w.1.I.lo = tauN L ∧ ∃ Mid Er : StrongDual 𝕜 (Space 𝕜 S),
      ‖Mid‖ ≤ (∑ n ∈ rMid D N L, ‖D.α n‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ∧
      ‖Er‖ ≤ (L : ℝ) ^ (-(20 : ℝ)) ∧
      toDual 𝕜 S D.f = toDual 𝕜 S (∑ n ∈ D.A with n ≤ N, (D.α n * (D.weight n : 𝕜)) • D.Q n) +
        Mid + Er + atomEval 𝕜 S w := by
  classical
  set At := (D.A.filter fun n => ¬ n ≤ N).filter fun n => ¬ n ≤ L with hAt
  have hAt_A : At ⊆ D.A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hAt_lt : ∀ n ∈ At, L < n := fun n hn => not_le.1 (Finset.mem_filter.1 hn).2
  have hMid_A : rMid D N L ⊆ D.A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  set late : ℕ → Finset ℕ := fun n => (D.R n).filter fun j => tauN L ≤ (D.entry n j).I.lo
    with hlate
  set early : ℕ → Finset ℕ := fun n => (D.R n).filter fun j => ¬ tauN L ≤ (D.entry n j).I.lo
    with hearly
  have hmem_late : ∀ n j, j ∈ late n ↔ j ∈ D.R n ∧ tauN L ≤ (D.entry n j).I.lo := fun n j =>
    Finset.mem_filter
  have hmem_early : ∀ n j, j ∈ early n ↔ j ∈ D.R n ∧ ¬ tauN L ≤ (D.entry n j).I.lo :=
    fun n j => Finset.mem_filter
  -- the late tail entries form a record atom
  let D' : RecordAtomData 𝕜 := { D with A := At, R := late }
  have hD' : D'.Valid S (V 𝕜 S) :=
    { record_valid := fun n hn => hD.record_valid n (hAt_A hn)
      blk_lt := fun n hn => hD.blk_lt n (hAt_A hn)
      label_eq := fun n hn => hD.label_eq n (hAt_A hn)
      strong_rule := fun hs n hn n' hn' h => hD.strong_rule hs n (hAt_A hn) n' (hAt_A hn') h
      r_pos := fun n hn => hD.r_pos n (hAt_A hn)
      r_le := fun n hn => hD.r_le n (hAt_A hn)
      R_sub := fun n hn => (Finset.filter_subset _ _).trans (hD.R_sub n (hAt_A hn))
      card_R := fun n hn => (Finset.card_filter_le _ _).trans (hD.card_R n (hAt_A hn))
      θ_sign := fun n hn j hj => hD.θ_sign n (hAt_A hn) j ((hmem_late n j).1 hj).1
      α_mem := fun n hn => hD.α_mem n (hAt_A hn)
      α_norm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hAt_A fun _ _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _) hD.α_norm }
  have ht₀ : S.t₀ ≤ tauN L := by have := hL.two_t₀_le_tauN; omega
  let I' : LevelInterval := ⟨tauN L, max (tauN L) I.hi, le_max_left _ _⟩
  have hentry_sub : ∀ n ∈ At, ∀ j ∈ late n, (D.entry n j).I ⊆ I' := fun n hn j hj => by
    obtain ⟨hjR, hjl⟩ := (hmem_late n j).1 hj
    have h1 := hIJ.entry_sub n (hAt_A hn) j hjR
    rw [LevelInterval.subset_def] at h1 ⊢
    exact ⟨hjl, le_trans h1.2 (le_max_right _ _)⟩
  have hI' : D'.Admissible S I' I' :=
    { J_sub := LevelInterval.subset_refl _
      t₀_le := ht₀
      entry_sub := hentry_sub
      footprint_sub := fun n hn j hj k hk => by
        have hv := hD.entry_valid_of_mem (hAt_A hn) ((hmem_late n j).1 hj).1
        have hb := basic_of_mem_V S _ (hv.atom_mem k hk)
        exact LevelInterval.subset_trans (LevelInterval.subset_trans hb.J_sub (hv.atom_I k hk))
          (hentry_sub n hn j hj)
      lo_le_tauN := fun n hn => tauN_mono (hAt_lt n hn).le }
  let w : ↥(V 𝕜 S) := ⟨⟨D'.f, I', I'⟩, recordAtoms_V_subset ⟨D', hD', rfl, hI'⟩⟩
  set Er : StrongDual 𝕜 (Space 𝕜 S) := toDual 𝕜 S (∑ n ∈ At, (D.α n * (D.weight n : 𝕜)) •
    (((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ early n, D.θ n j • (D.entry n j).d)) with hEr
  refine ⟨w, rfl, toDual 𝕜 S (∑ n ∈ rMid D N L, (D.α n * (D.weight n : 𝕜)) • D.Q n), Er,
    norm_toDual_sub_record_le S hD hMid_A, ?_, ?_⟩
  · -- the early tail
    have hcard : ∀ n ∈ At, ((early n).card : ℝ) ≤ tauN n := by
      intro n hn
      have h := Finset.card_le_card_of_injOn (fun j => (D.entry n j).I.lo)
        (t := Finset.Ico S.t₀ (tauN L)) (fun j hj => by
          obtain ⟨hjR, hjl⟩ := (hmem_early n j).1 (Finset.mem_coe.1 hj)
          rw [Finset.mem_coe, Finset.mem_Ico]
          exact ⟨(hD.entry_valid_of_mem (hAt_A hn) hjR).t₀_le, not_le.1 hjl⟩)
        (fun j hj j' hj' h => by
          by_contra hne
          have hjR := ((hmem_early n j).1 (Finset.mem_coe.1 hj)).1
          have hjR' := ((hmem_early n j').1 (Finset.mem_coe.1 hj')).1
          have hj1 := Finset.mem_range.1 (hD.R_sub n (hAt_A hn) hjR)
          have hj1' := Finset.mem_range.1 (hD.R_sub n (hAt_A hn) hjR')
          simp only at h
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := hD.precedes (hAt_A hn) hlt hj1'
            have := (D.entry n j).I.lo_le_hi
            unfold LevelInterval.Precedes at *; omega
          · have := hD.precedes (hAt_A hn) hlt hj1
            have := (D.entry n j').I.lo_le_hi
            unfold LevelInterval.Precedes at *; omega)
      rw [Nat.card_Ico] at h
      have : tauN L ≤ tauN n := tauN_mono (hAt_lt n hn).le
      exact_mod_cast h.trans (by omega)
    have hterm : ∀ n ∈ At, ‖(D.α n * (D.weight n : 𝕜)) •
        (((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ early n, D.θ n j • toDual 𝕜 S (D.entry n j).d)‖ ≤
        sL (D.record n).root * tauN n / DN n := by
      intro n hn
      rw [norm_smul, norm_smul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (D.weight_nonneg n), abs_of_nonneg (qCoef_nonneg _ _)]
      have hsum : ‖∑ j ∈ early n, D.θ n j • toDual 𝕜 S (D.entry n j).d‖ ≤ (early n).card := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j ∈ early n, ‖D.θ n j • toDual 𝕜 S (D.entry n j).d‖ ≤ ∑ j ∈ early n, (1 : ℝ) :=
              Finset.sum_le_sum fun j hj => by
                have hjR := ((hmem_early n j).1 hj).1
                rw [norm_smul, hD.norm_θ (hAt_A hn) hjR, one_mul]
                exact norm_toDual_entry_le S (hD.entry_valid_of_mem (hAt_A hn) hjR)
          _ = (early n).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ‖D.α n‖ * D.weight n * (qCoef n (D.r n) *
            ‖∑ j ∈ early n, D.θ n j • toDual 𝕜 S (D.entry n j).d‖)
          = ‖D.α n‖ * D.weight n * qCoef n (D.r n) *
            ‖∑ j ∈ early n, D.θ n j • toDual 𝕜 S (D.entry n j).d‖ := by ring
        _ ≤ sL (D.record n).root / DN n * tauN n :=
            mul_le_mul (rec_factor_le hD (hAt_A hn)) (hsum.trans (hcard n hn)) (norm_nonneg _)
              (div_nonneg (sL_nonneg _) (DN_pos n).le)
        _ = sL (D.record n).root * tauN n / DN n := by ring
    calc ‖Er‖ = ‖∑ n ∈ At, (D.α n * (D.weight n : 𝕜)) •
          (((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ early n, D.θ n j • toDual 𝕜 S (D.entry n j).d)‖ := by
          rw [hEr]; simp only [map_sum, map_smul]
      _ ≤ ∑ n ∈ At, sL (D.record n).root * tauN n / DN n :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ (L : ℝ) ^ (-(20 : ℝ)) :=
          sum_sL_mul_tauN_div_DN_le hL At (fun n => (D.record n).root)
            (fun n hn => ⟨(hD.isBlockLabel (hAt_A hn)).isLabel, hAt_lt n hn⟩)
            (fun n hn => ⟨(hD.isRoot (hAt_A hn)).isLabel, hD.root_lt (hAt_A hn)⟩)
  · -- the identity
    have hQ : ∀ n, D.Q n = ((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ late n, D.θ n j • (D.entry n j).d +
        ((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ early n, D.θ n j • (D.entry n j).d := by
      intro n
      rw [← smul_add, Finset.sum_filter_add_sum_filter_not]
      rfl
    have hw : atomEval 𝕜 S w = toDual 𝕜 S (∑ n ∈ At, (D.α n * (D.weight n : 𝕜)) •
        (((qCoef n (D.r n) : ℝ) : 𝕜) • ∑ j ∈ late n, D.θ n j • (D.entry n j).d)) := by
      rw [atomEval_eq_toDual]; rfl
    have hsplit : D.f = ∑ n ∈ D.A with n ≤ N, (D.α n * (D.weight n : 𝕜)) • D.Q n +
        ∑ n ∈ rMid D N L, (D.α n * (D.weight n : 𝕜)) • D.Q n +
        ∑ n ∈ At, (D.α n * (D.weight n : 𝕜)) • D.Q n := by
      rw [RecordAtomData.f, ← Finset.sum_filter_add_sum_filter_not D.A (fun n => n ≤ N),
        add_assoc, ← Finset.sum_filter_add_sum_filter_not (D.A.filter fun n => ¬ n ≤ N)
          (fun n => n ≤ L)]
      rfl
    rw [hsplit, map_add, map_add, hw, hEr]
    simp only [hQ, smul_add, Finset.sum_add_distrib, map_add]
    abel

/-! ### The head as a combination of constituent atoms -/

/-- The triples `(n, j, κ)` with `n ≤ N`, `j < N`, `κ < 2`. -/
def headTriples (N : ℕ) : Finset Triple :=
  Finset.range (N + 1) ×ˢ (Finset.range N ×ˢ Finset.univ)

/-- The coefficient of the constituent `t = (n, j, κ)` of a record atom (zero if absent). -/
def rCoef (D : RecordAtomData 𝕜) (t : Triple) : 𝕜 :=
  if t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1 then
    D.α t.1 * (D.weight t.1 : 𝕜) * (qCoef t.1 (D.r t.1) : 𝕜) * D.θ t.1 t.2.1 *
      (D.entry t.1 t.2.1).coef t.2.2
  else 0

/-- The constituent atom `t = (n, j, κ)` of a record atom (the zero atom with both intervals `J`
if absent). -/
def rAtomRaw (D : RecordAtomData 𝕜) (J : LevelInterval) (t : Triple) : Atom 𝕜 :=
  if (t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1) ∧ (D.entry t.1 t.2.1).coef t.2.2 ≠ 0 then
    (D.entry t.1 t.2.1).atom t.2.2
  else ⟨0, J, J⟩

/-- The constituent atom `t` of a record atom, as an element of `V`. -/
def rAtom (D : RecordAtomData 𝕜) (J : LevelInterval) (t : Triple) : ↥(V 𝕜 S) :=
  toV S (rAtomRaw D J t)

variable {S}

theorem rAtomRaw_mem {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {J : LevelInterval}
    (hJ : S.t₀ ≤ J.lo) (t : Triple) : rAtomRaw D J t ∈ V 𝕜 S := by
  unfold rAtomRaw
  split_ifs with h
  · exact (hD.entry_valid_of_mem h.1.1 h.1.2).atom_mem _ h.2
  · exact zero_atom_mem_V (LevelInterval.subset_refl _) hJ

theorem rAtom_val {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {J : LevelInterval}
    (hJ : S.t₀ ≤ J.lo) (t : Triple) : (rAtom S D J t).1 = rAtomRaw D J t :=
  toV_val (rAtomRaw_mem hD hJ t)

theorem rAtom_J_sub {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {I J : LevelInterval}
    (hIJ : D.Admissible S I J) (t : Triple) : (rAtom S D J t).1.J ⊆ J := by
  have hJ : S.t₀ ≤ J.lo := le_trans hIJ.t₀_le hIJ.J_sub.1
  rw [rAtom_val hD hJ]
  unfold rAtomRaw
  split_ifs with h
  · exact hIJ.footprint_sub _ h.1.1 _ h.1.2 _ h.2
  · exact LevelInterval.subset_refl _

theorem rCoef_of_active {D : RecordAtomData 𝕜} {t : Triple} (ht : t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1) :
    rCoef D t = D.α t.1 * (D.weight t.1 : 𝕜) * (qCoef t.1 (D.r t.1) : 𝕜) * D.θ t.1 t.2.1 *
      (D.entry t.1 t.2.1).coef t.2.2 :=
  ite_eq_left ht

theorem rCoef_of_not_active {D : RecordAtomData 𝕜} {t : Triple}
    (ht : ¬ (t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1)) : rCoef D t = 0 :=
  ite_eq_right ht

theorem norm_rCoef_of_active {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {t : Triple}
    (ht : t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1) :
    ‖rCoef D t‖ = ‖D.α t.1‖ * D.weight t.1 * qCoef t.1 (D.r t.1) *
      ‖(D.entry t.1 t.2.1).coef t.2.2‖ := by
  rw [rCoef_of_active ht, norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal,
    RCLike.norm_ofReal, abs_of_nonneg (D.weight_nonneg _), abs_of_nonneg (qCoef_nonneg _ _),
    hD.norm_θ ht.1 ht.2, mul_one]

/-- The constituents of one entry: total coefficient at most `s_{K(n)} / D_n`. -/
theorem sum_norm_rCoef_row_le {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) (n j : ℕ) :
    ∑ κ : Fin 2, ‖rCoef D (n, j, κ)‖ ≤ if n ∈ D.A then sL (D.record n).root / DN n else 0 := by
  by_cases h : n ∈ D.A ∧ j ∈ D.R n
  · rw [ite_eq_left h.1, Fin.sum_univ_two, norm_rCoef_of_active hD (t := (n, j, 0)) h,
      norm_rCoef_of_active hD (t := (n, j, 1)) h]
    have hc := (hD.entry_valid_of_mem h.1 h.2).coef_norm
    have h0 : 0 ≤ ‖D.α n‖ * D.weight n * qCoef n (D.r n) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (D.weight_nonneg n)) (qCoef_nonneg _ _)
    calc _ = ‖D.α n‖ * D.weight n * qCoef n (D.r n) *
          (‖(D.entry n j).coef 0‖ + ‖(D.entry n j).coef 1‖) := by simp only; ring
      _ ≤ ‖D.α n‖ * D.weight n * qCoef n (D.r n) * 1 := mul_le_mul_of_nonneg_left hc h0
      _ ≤ _ := by rw [mul_one]; exact rec_factor_le hD h.1
  · have : ∀ κ, rCoef D (n, j, κ) = 0 := fun κ => rCoef_of_not_active h
    simp only [this, norm_zero, Finset.sum_const_zero]
    split_ifs
    · exact div_nonneg (sL_nonneg _) (DN_pos n).le
    · exact le_rfl

theorem norm_rCoef_le_one {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) (t : Triple) :
    ‖rCoef D t‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun κ => ‖rCoef D (t.1, t.2.1, κ)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ t.2.2)
  refine h.trans ((sum_norm_rCoef_row_le hD t.1 t.2.1).trans ?_)
  split_ifs with hn
  · exact sL_div_DN_le_one hD hn
  · exact zero_le_one

theorem atomEval_rAtom {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {J : LevelInterval}
    (hJ : S.t₀ ≤ J.lo) (t : Triple) :
    atomEval 𝕜 S (rAtom S D J t) = toDual 𝕜 S (rAtomRaw D J t).f :=
  atomEval_toV (rAtomRaw_mem hD hJ t)

/-- The constituent `t` of the head, for an active `t`. -/
theorem rCoef_smul_atomEval_rAtom {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S))
    {J : LevelInterval} (hJ : S.t₀ ≤ J.lo) {t : Triple} (ht : t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1) :
    rCoef D t • atomEval 𝕜 S (rAtom S D J t) =
      (D.α t.1 * (D.weight t.1 : 𝕜) * (qCoef t.1 (D.r t.1) : 𝕜) * D.θ t.1 t.2.1 *
        (D.entry t.1 t.2.1).coef t.2.2) • toDual 𝕜 S ((D.entry t.1 t.2.1).atom t.2.2).f := by
  rw [rCoef_of_active ht]
  by_cases hc : (D.entry t.1 t.2.1).coef t.2.2 = 0
  · rw [hc, mul_zero, dual_zero_smul, dual_zero_smul]
  · rw [atomEval_rAtom hD hJ, rAtomRaw, ite_eq_left ⟨ht, hc⟩]

theorem rCoef_smul_atomEval_rAtom_of_not {D : RecordAtomData 𝕜} {J : LevelInterval} {t : Triple}
    (ht : ¬ (t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1)) : rCoef D t • atomEval 𝕜 S (rAtom S D J t) = 0 := by
  rw [rCoef_of_not_active ht, dual_zero_smul]

/-- **The head as a combination of constituents**: the labels `n ≤ N` of a record atom give
`∑_t c_t a_t` over `t ∈ headTriples N`. -/
theorem toDual_head_eq {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {J : LevelInterval}
    (hJ : S.t₀ ≤ J.lo) (N : ℕ) :
    toDual 𝕜 S (∑ n ∈ D.A with n ≤ N, (D.α n * (D.weight n : 𝕜)) • D.Q n) =
      ∑ t ∈ headTriples N, rCoef D t • atomEval 𝕜 S (rAtom S D J t) := by
  classical
  have hZ0 : ∀ n j κ, ¬ (n ∈ D.A ∧ j ∈ D.R n) →
      rCoef D (n, j, κ) • atomEval 𝕜 S (rAtom S D J (n, j, κ)) = 0 := fun n j κ h =>
    rCoef_smul_atomEval_rAtom_of_not (t := (n, j, κ)) h
  have hrow : ∀ n ∈ D.A, toDual 𝕜 S ((D.α n * (D.weight n : 𝕜)) • D.Q n) =
      ∑ j ∈ D.R n, ∑ κ, rCoef D (n, j, κ) • atomEval 𝕜 S (rAtom S D J (n, j, κ)) := by
    intro n hn
    rw [RecordAtomData.Q, map_smul, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, Entry.d, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [rCoef_smul_atomEval_rAtom hD hJ (t := (n, j, κ)) ⟨hn, hj⟩, map_smul, smul_smul,
      smul_smul, smul_smul]
  calc toDual 𝕜 S (∑ n ∈ D.A with n ≤ N, (D.α n * (D.weight n : 𝕜)) • D.Q n)
      = ∑ n ∈ D.A with n ≤ N, ∑ j ∈ D.R n, ∑ κ,
          rCoef D (n, j, κ) • atomEval 𝕜 S (rAtom S D J (n, j, κ)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun n hn => hrow n (Finset.mem_filter.1 hn).1
    _ = ∑ n ∈ D.A with n ≤ N, ∑ j ∈ Finset.range N, ∑ κ,
          rCoef D (n, j, κ) • atomEval 𝕜 S (rAtom S D J (n, j, κ)) := by
        refine Finset.sum_congr rfl fun n hn => Finset.sum_subset ?_ ?_
        · obtain ⟨hnA, hnN⟩ := Finset.mem_filter.1 hn
          exact (hD.R_sub n hnA).trans (Finset.range_subset_range.2 hnN)
        · intro j _ hj
          exact Finset.sum_eq_zero fun κ _ => hZ0 n j κ fun h => hj h.2
    _ = ∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range N, ∑ κ,
          rCoef D (n, j, κ) • atomEval 𝕜 S (rAtom S D J (n, j, κ)) := by
        refine Finset.sum_subset (fun n hn => Finset.mem_range.2
          (Nat.lt_succ_of_le (Finset.mem_filter.1 hn).2)) ?_
        intro n hn hn'
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun κ _ => hZ0 n j κ fun h => ?_
        exact hn' (Finset.mem_filter.2 ⟨h.1, Nat.le_of_lt_succ (Finset.mem_range.1 hn)⟩)
    _ = ∑ t ∈ headTriples N, rCoef D t • atomEval 𝕜 S (rAtom S D J t) := by
        rw [headTriples, Finset.sum_product]
        exact Finset.sum_congr rfl fun n _ => (Finset.sum_product (Finset.range N) Finset.univ
          fun p : ℕ × Fin 2 => rCoef D (n, p) • atomEval 𝕜 S (rAtom S D J (n, p))).symm

/-- **Unresolved constituents**: constituents of a record atom whose intervals all contain the
level `B` have total coefficient at most `C₀` (at most one entry per block contains `B`). -/
theorem sum_norm_rCoef_le_of_meets {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S))
    {J : LevelInterval} (P : Finset Triple) (B : ℕ)
    (hP : ∀ t ∈ P, rCoef D t ≠ 0 → (rAtomRaw D J t).I.lo ≤ B ∧ B ≤ (rAtomRaw D J t).I.hi) :
    ∑ t ∈ P, ‖rCoef D t‖ ≤ remConst := by
  classical
  set P' := P.filter fun t => rCoef D t ≠ 0 with hP'
  have hact : ∀ t ∈ P', (t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1) ∧ (D.entry t.1 t.2.1).coef t.2.2 ≠ 0 := by
    intro t ht
    have hne := (Finset.mem_filter.1 ht).2
    by_cases ha : t.1 ∈ D.A ∧ t.2.1 ∈ D.R t.1
    · refine ⟨ha, fun hc => hne ?_⟩
      rw [rCoef_of_active ha, hc, mul_zero]
    · exact absurd (rCoef_of_not_active ha) hne
  have hmeet : ∀ t ∈ P', (D.entry t.1 t.2.1).I.lo ≤ B ∧ B ≤ (D.entry t.1 t.2.1).I.hi := by
    intro t ht
    obtain ⟨ha, hc⟩ := hact t ht
    have h := hP t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
    rw [rAtomRaw, ite_eq_left ⟨ha, hc⟩] at h
    have hsub := (hD.entry_valid_of_mem ha.1 ha.2).atom_I _ hc
    rw [LevelInterval.subset_def] at hsub
    omega
  have huniq : ∀ t ∈ P', ∀ t' ∈ P', t.1 = t'.1 → t.2.1 = t'.2.1 := by
    intro t ht t' ht' h
    obtain ⟨ha, -⟩ := hact t ht
    obtain ⟨ha', -⟩ := hact t' ht'
    have m := hmeet t ht
    have m' := hmeet t' ht'
    rw [h] at m ha
    by_contra hne
    have hj := Finset.mem_range.1 (hD.R_sub _ ha'.1 ha.2)
    have hj' := Finset.mem_range.1 (hD.R_sub _ ha'.1 ha'.2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hD.precedes ha'.1 hlt hj'
      unfold LevelInterval.Precedes at this
      omega
    · have := hD.precedes ha'.1 hlt hj
      unfold LevelInterval.Precedes at this
      omega
  have h1 : ∑ t ∈ P, ‖rCoef D t‖ = ∑ t ∈ P', ‖rCoef D t‖ :=
    (Finset.sum_filter_of_ne (p := fun t => rCoef D t ≠ 0) fun t _ h h0 =>
      h (by rw [h0, norm_zero])).symm
  have hA : P'.image Prod.fst ⊆ D.A := fun n hn => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
    exact (hact t ht).1.1
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := P'.image Prod.fst)
    fun t ht => Finset.mem_image_of_mem _ ht]
  calc ∑ n ∈ P'.image Prod.fst, ∑ t ∈ P' with t.1 = n, ‖rCoef D t‖
      ≤ ∑ n ∈ P'.image Prod.fst, sL (D.record n).root / DN n := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 hn
        have hsub : P'.filter (fun t => t.1 = t₁.1) ⊆
            Finset.univ.image fun κ : Fin 2 => (t₁.1, t₁.2.1, κ) := by
          intro t ht
          obtain ⟨htP, hteq⟩ := Finset.mem_filter.1 ht
          have hj := huniq t htP t₁ ht₁ hteq
          exact Finset.mem_image.2 ⟨t.2.2, Finset.mem_univ _, by rw [← hteq, ← hj]⟩
        calc ∑ t ∈ P' with t.1 = t₁.1, ‖rCoef D t‖
            ≤ ∑ t ∈ Finset.univ.image (fun κ : Fin 2 => (t₁.1, t₁.2.1, κ)), ‖rCoef D t‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
          _ = ∑ κ : Fin 2, ‖rCoef D (t₁.1, t₁.2.1, κ)‖ :=
              Finset.sum_image fun κ _ κ' _ h => by
                simp only [Prod.mk.injEq, true_and] at h
                exact h
          _ ≤ sL (D.record t₁.1).root / DN t₁.1 := by
              have := sum_norm_rCoef_row_le hD t₁.1 t₁.2.1
              rwa [ite_eq_left (hact t₁ ht₁).1.1] at this
    _ ≤ remConst := sum_sL_div_DN_le _ _ (fun n hn => (hD.isBlockLabel (hA hn)).isLabel)
        fun n hn => ⟨(hD.isRoot (hA hn)).isLabel, hD.root_lt (hA hn)⟩

end Escape

end NormAttainment.Construction
