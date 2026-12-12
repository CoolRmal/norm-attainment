module

public import NormAttainment.Construction.EscapeStep

/-!
# One step of the escape decomposition for group atoms

For a group atom `u = c_* ∑_{l ∈ s} α_l v_l` and scales `m₀ ≤ σ` the children are split into the
head `|α_l| ≥ e^{-m₀}` (`gHead`), the middle `e^{-σ} ≤ |α_l| < e^{-m₀}` (`gMid`, small by the
bound for remainders of rank `0`) and the tail `|α_l| < e^{-σ}`, whose children with footprint
starting before `t₀ + σ` are at most `σ` and the others form an escaping group atom
(`group_decomp`). Along a subsequence with small middle masses, a constant number of head
children and convergent head coefficients this is one step of the decomposition
(`stepApprox_group_core`, `exists_stepApprox_group`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Escape

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-! ### The `k`-th element of a finite set -/

/-- The `k`-th element (counting from `0`) of a finite set of natural numbers, in increasing
order (junk `0` if `k` is too large). -/
def headIdx (H : Finset ℕ) (k : ℕ) : ℕ :=
  if hk : k < H.card then H.orderEmbOfFin rfl ⟨k, hk⟩ else 0

theorem headIdx_mem {H : Finset ℕ} {k : ℕ} (hk : k < H.card) : headIdx H k ∈ H := by
  unfold headIdx; simp only [hk, ↓reduceDIte]; exact H.orderEmbOfFin_mem rfl _

theorem headIdx_lt {H : Finset ℕ} {k k' : ℕ} (hkk' : k < k') (hk' : k' < H.card) :
    headIdx H k < headIdx H k' := by
  unfold headIdx
  simp only [hkk'.trans hk', hk', ↓reduceDIte]
  exact (H.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hkk')

theorem sum_headIdx {M : Type*} [AddCommMonoid M] (H : Finset ℕ) (F : ℕ → M) :
    ∑ l ∈ H, F l = ∑ k ∈ Finset.range H.card, F (headIdx H k) := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun k => F (headIdx H k))]
  conv_lhs => rw [← H.image_orderEmbOfFin_univ rfl]
  rw [Finset.sum_image fun x _ y _ h => (H.orderEmbOfFin rfl).injective h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold headIdx
  simp only [k.2, ↓reduceDIte]

/-! ### Head, middle and tail of a group atom -/

/-- The head of a group atom at scale `m`: the children with `|α_l| ≥ e^{-m}`. -/
def gHead (G : GroupAtomData 𝕜) (m : ℕ) : Finset ℕ :=
  G.s.filter fun l => Real.exp (-(m : ℝ)) ≤ ‖G.α l‖

/-- The middle of a group atom between the scales `m₀` and `σ`: `e^{-σ} ≤ |α_l| < e^{-m₀}`. -/
def gMid (G : GroupAtomData 𝕜) (m₀ σ : ℕ) : Finset ℕ :=
  (G.s.filter fun l => ¬ Real.exp (-(m₀ : ℝ)) ≤ ‖G.α l‖).filter
    fun l => Real.exp (-(σ : ℝ)) ≤ ‖G.α l‖

/-- The head coefficients, indexed by the position in the head. -/
def headCoef (G : GroupAtomData 𝕜) (m k : ℕ) : 𝕜 :=
  if k < (gHead G m).card then G.α (headIdx (gHead G m) k) else 0

variable {S}

theorem gHead_subset (G : GroupAtomData 𝕜) (m : ℕ) : gHead G m ⊆ G.s := Finset.filter_subset _ _

theorem gMid_subset (G : GroupAtomData 𝕜) (m₀ σ : ℕ) : gMid G m₀ σ ⊆ G.s :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem headCoef_of_lt {G : GroupAtomData 𝕜} {m k : ℕ} (hk : k < (gHead G m).card) :
    headCoef G m k = G.α (headIdx (gHead G m) k) := by
  simp [headCoef, hk]

theorem norm_headCoef_le {G : GroupAtomData 𝕜} (hG : G.Valid S (V 𝕜 S)) (m k : ℕ) :
    ‖headCoef G m k‖ ≤ 1 := by
  unfold headCoef
  split_ifs with hk
  · exact hG.norm_α_le_one (gHead_subset G m (headIdx_mem hk))
  · rw [norm_zero]; exact zero_le_one

/-- At most `e^{q' m}` children have `|α_l| ≥ e^{-m}`. -/
theorem card_gHead_le {G : GroupAtomData 𝕜} (hG : G.Valid S (V 𝕜 S)) (m : ℕ) :
    (gHead G m).card ≤ ⌈Real.exp (m * qDual)⌉₊ := by
  have hsum : ((gHead G m).card : ℝ) * Real.exp (-(m : ℝ)) ^ qDual ≤ 1 := by
    calc ((gHead G m).card : ℝ) * Real.exp (-(m : ℝ)) ^ qDual
        = ∑ l ∈ gHead G m, Real.exp (-(m : ℝ)) ^ qDual := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ gHead G m, ‖G.α l‖ ^ qDual := Finset.sum_le_sum fun l hl =>
          Real.rpow_le_rpow (Real.exp_pos _).le (Finset.mem_filter.1 hl).2 qDual_pos.le
      _ ≤ ∑ l ∈ G.s, ‖G.α l‖ ^ qDual := Finset.sum_le_sum_of_subset_of_nonneg
          (gHead_subset G m) fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ 1 := hG.α_norm
  have he : Real.exp (-(m : ℝ)) ^ qDual = (Real.exp (m * qDual))⁻¹ := by
    rw [← Real.exp_mul, ← Real.exp_neg, neg_mul]
  rw [he, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hsum
  exact_mod_cast hsum.trans (Nat.le_ceil _)

/-- The mass of the head at scale `σ ≥ m₀` is the mass of the head at scale `m₀` plus the mass
of the middle. -/
theorem sum_gHead_eq (G : GroupAtomData 𝕜) {m₀ σ : ℕ} (hσ : m₀ ≤ σ) (F : ℕ → ℝ) :
    ∑ l ∈ gHead G σ, F l = ∑ l ∈ gHead G m₀, F l + ∑ l ∈ gMid G m₀ σ, F l := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (gHead G σ)
    (fun l => Real.exp (-(m₀ : ℝ)) ≤ ‖G.α l‖)]
  congr 1
  · congr 1
    ext l
    simp only [gHead, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hl, _⟩, h⟩; exact ⟨hl, h⟩
    · rintro ⟨hl, h⟩
      refine ⟨⟨hl, le_trans (Real.exp_le_exp.2 ?_) h⟩, h⟩
      exact neg_le_neg (by exact_mod_cast hσ)
  · congr 1
    ext l
    simp only [gHead, gMid, Finset.mem_filter]
    tauto

/-- Strictly successive intervals do not meet. -/
theorem not_meets_of_precedes {I J : LevelInterval} (h : I.Precedes J) : ¬ I.Meets J := by
  intro hm
  unfold LevelInterval.Precedes at h
  have := hm.2
  omega

/-- The children of a valid group atom have pairwise disjoint footprints. -/
theorem group_not_meets {G : GroupAtomData 𝕜} (hG : G.Valid S (V 𝕜 S)) {l l' : ℕ}
    (hl : l ∈ G.s) (hl' : l' ∈ G.s) (hne : l ≠ l') : ¬ (G.ch l).J.Meets (G.ch l').J := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact not_meets_of_precedes (hG.successive l hl l' hl' h)
  · exact fun hm => not_meets_of_precedes (hG.successive l' hl' l hl h) hm.symm

theorem norm_toDual_le_one_of_mem {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) : ‖toDual 𝕜 S a.f‖ ≤ 1 :=
  norm_toDual_le_one ha

variable (S)

/-- **Decomposition of a group atom** at the scales `m₀` and `σ`: head, middle (norm at most
`‖α|_{mid}‖_{q'}`), early tail (norm at most `c_* σ e^{-σ}`) and an atom with assigned interval
starting at `t₀ + σ` (the late tail). -/
theorem group_decomp {G : GroupAtomData 𝕜} (hG : G.Valid S (V 𝕜 S)) {I J : LevelInterval}
    (hIJ : G.Admissible S I J) (m₀ σ : ℕ) :
    ∃ w : ↥(V 𝕜 S), w.1.I.lo = S.t₀ + σ ∧ ∃ M Er : StrongDual 𝕜 (Space 𝕜 S),
      ‖M‖ ≤ (∑ l ∈ gMid G m₀ σ, ‖G.α l‖ ^ qDual) ^ (1 / qDual) ∧
      ‖Er‖ ≤ cStar * σ * Real.exp (-(σ : ℝ)) ∧
      toDual 𝕜 S G.f = ((cStar : ℝ) : 𝕜) • ∑ l ∈ gHead G m₀, G.α l • toDual 𝕜 S (G.ch l).f +
        M + Er + atomEval 𝕜 S w := by
  classical
  set F : ℕ → StrongDual 𝕜 (Space 𝕜 S) := fun l => G.α l • toDual 𝕜 S (G.ch l).f with hF
  set tail := (G.s.filter fun l => ¬ Real.exp (-(m₀ : ℝ)) ≤ ‖G.α l‖).filter
    fun l => ¬ Real.exp (-(σ : ℝ)) ≤ ‖G.α l‖ with htail
  set late := tail.filter fun l => S.t₀ + σ ≤ (G.ch l).J.lo with hlate
  set early := tail.filter fun l => ¬ S.t₀ + σ ≤ (G.ch l).J.lo with hearly
  have htail_s : tail ⊆ G.s := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hlate_s : late ⊆ G.s := (Finset.filter_subset _ _).trans htail_s
  have hearly_s : early ⊆ G.s := (Finset.filter_subset _ _).trans htail_s
  -- the late tail is a group atom
  let G' : GroupAtomData 𝕜 := { G with s := late }
  have hG' : G'.Valid S (V 𝕜 S) :=
    { ch_mem := fun l hl => hG.ch_mem l (hlate_s hl)
      α_mem := fun l hl => hG.α_mem l (hlate_s hl)
      α_ne := fun l hl => hG.α_ne l (hlate_s hl)
      α_norm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hlate_s
        fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _) hG.α_norm
      successive := fun l hl l' hl' h => hG.successive l (hlate_s hl) l' (hlate_s hl') h }
  let I' : LevelInterval := ⟨S.t₀ + σ, max (S.t₀ + σ) J.hi, le_max_left _ _⟩
  have hI' : G'.Admissible S I' I' :=
    { J_sub := LevelInterval.subset_refl _
      t₀_le := Nat.le_add_right _ _
      footprint_sub := fun l hl => by
        show (G.ch l).J ⊆ I'
        have h1 := (Finset.mem_filter.1 hl).2
        have h2 := hIJ.footprint_sub l (hlate_s hl)
        rw [LevelInterval.subset_def] at h2 ⊢
        exact ⟨h1, le_trans h2.2 (le_max_right _ _)⟩
      left := fun l hl => by
        show ‖G.α l‖ ≤ Real.exp ((S.t₀ : ℝ) - ((S.t₀ + σ : ℕ) : ℝ))
        have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).2
        rw [not_le] at h1
        push_cast
        rw [show (S.t₀ : ℝ) - (S.t₀ + σ) = -(σ : ℝ) by ring]
        exact h1.le }
  let w : ↥(V 𝕜 S) := ⟨⟨G'.f, I', I'⟩, groupAtoms_V_subset ⟨G', hG', rfl, hI'⟩⟩
  refine ⟨w, rfl, ((cStar : ℝ) : 𝕜) • ∑ l ∈ gMid G m₀ σ, F l,
    ((cStar : ℝ) : 𝕜) • ∑ l ∈ early, F l, ?_, ?_, ?_⟩
  · -- the middle
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Finset.sum_nonneg
      fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _) fun y => ?_
    have hmid := sum_mul_norm_atomEval_le S (gMid G m₀ σ) (fun l => toV S (G.ch l))
      (fun l hl l' hl' hne => by
        rw [toV_val (hG.ch_mem l (gMid_subset G m₀ σ hl)),
          toV_val (hG.ch_mem l' (gMid_subset G m₀ σ hl'))]
        exact group_not_meets hG (gMid_subset G m₀ σ hl) (gMid_subset G m₀ σ hl') hne)
      (fun l => ‖G.α l‖) (fun _ _ => norm_nonneg _) y
    calc ‖(((cStar : ℝ) : 𝕜) • ∑ l ∈ gMid G m₀ σ, F l) y‖
        ≤ cStar * ∑ l ∈ gMid G m₀ σ, ‖G.α l‖ * ‖atomEval 𝕜 S (toV S (G.ch l)) y‖ := by
          rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
          refine mul_le_mul_of_nonneg_left ?_ cStar_pos.le
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [hF, smul_apply, norm_smul, atomEval_toV (hG.ch_mem l (gMid_subset G m₀ σ hl))]
      _ ≤ cStar * ((∑ l ∈ gMid G m₀ σ, ‖G.α l‖ ^ qDual) ^ (1 / qDual) * (cStar⁻¹ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left hmid cStar_pos.le
      _ = (∑ l ∈ gMid G m₀ σ, ‖G.α l‖ ^ qDual) ^ (1 / qDual) * ‖y‖ := by
          field_simp [cStar_pos.ne']
  · -- the early tail
    have hcard : early.card ≤ σ := by
      have h := Finset.card_le_card_of_injOn (fun l => (G.ch l).J.lo)
        (t := Finset.Ico S.t₀ (S.t₀ + σ)) (fun l hl => by
          have hb := basic_of_mem_V S _ (hG.ch_mem l (hearly_s hl))
          have h1 := (Finset.mem_filter.1 hl).2
          rw [Finset.mem_coe, Finset.mem_Ico]
          exact ⟨le_trans hb.t₀_le hb.J_sub.1, not_le.1 h1⟩)
        (fun l hl l' hl' h => by
          by_contra hne
          exact group_not_meets hG (hearly_s hl) (hearly_s hl') hne ⟨by
            have := (G.ch l').J.lo_le_hi; simp only at h; omega, by
            have := (G.ch l).J.lo_le_hi; simp only at h; omega⟩)
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h
    calc ‖((cStar : ℝ) : 𝕜) • ∑ l ∈ early, F l‖ ≤ cStar * ∑ l ∈ early, ‖F l‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) cStar_pos.le
      _ ≤ cStar * ∑ l ∈ early, Real.exp (-(σ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) cStar_pos.le
          rw [hF, norm_smul]
          have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).2
          rw [not_le] at h1
          exact (mul_le_mul h1.le (norm_toDual_le_one_of_mem (hG.ch_mem l (hearly_s hl)))
            (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
      _ = cStar * early.card * Real.exp (-(σ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ cStar * σ * Real.exp (-(σ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard)
            cStar_pos.le) (Real.exp_pos _).le
  · -- the identity
    have hw : atomEval 𝕜 S w = ((cStar : ℝ) : 𝕜) • ∑ l ∈ late, F l := by
      rw [atomEval_eq_toDual]
      show toDual 𝕜 S (((cStar : ℝ) : 𝕜) • ∑ l ∈ late, G.α l • (G.ch l).f) = _
      rw [map_smul, map_sum]
      simp only [map_smul, hF]
    have hsplit : ∑ l ∈ G.s, F l = ∑ l ∈ gHead G m₀, F l +
        (∑ l ∈ gMid G m₀ σ, F l + (∑ l ∈ early, F l + ∑ l ∈ late, F l)) := by
      rw [← Finset.sum_filter_add_sum_filter_not G.s
        (fun l => Real.exp (-(m₀ : ℝ)) ≤ ‖G.α l‖), gHead]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (G.s.filter fun l => ¬ Real.exp (-(m₀ : ℝ)) ≤ ‖G.α l‖)
        (fun l => Real.exp (-(σ : ℝ)) ≤ ‖G.α l‖), gMid]
      congr 1
      rw [← htail, add_comm, Finset.sum_filter_add_sum_filter_not]
    have hGf : toDual 𝕜 S G.f = ((cStar : ℝ) : 𝕜) • ∑ l ∈ G.s, F l := by
      show toDual 𝕜 S (((cStar : ℝ) : 𝕜) • ∑ l ∈ G.s, G.α l • (G.ch l).f) = _
      rw [map_smul, map_sum]
      simp only [map_smul, hF]
    rw [hGf, hsplit, hw]
    simp only [smul_add]
    abel

/-- **One step for group atoms, along a good subsequence**: middle masses at most `δ` at scales
`σ_i → ∞`, a constant number `h` of head children and convergent head coefficients. -/
theorem stepApprox_group_core (u : ℕ → ↥(V 𝕜 S)) (G : ℕ → GroupAtomData 𝕜)
    (hG : ∀ i, (G i).Valid S (V 𝕜 S)) (hf : ∀ i, (u i).1.f = (G i).f)
    (hadm : ∀ i, (G i).Admissible S (u i).1.I (u i).1.J) {m₀ : ℕ} {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) {ε δ : ℝ} (hε : 0 < ε) (hδε : δ ^ (1 / qDual) ≤ ε / 2)
    (hmass : ∀ i, ∑ l ∈ gMid (G i) m₀ (σ i), ‖(G i).α l‖ ^ qDual ≤ δ) {h : ℕ}
    (hcard : ∀ i, (gHead (G i) m₀).card = h) {αlim : ℕ → 𝕜}
    (hlim : ∀ k, Tendsto (fun i => headCoef (G i) m₀ k) atTop (𝓝 (αlim k))) :
    StepApprox S u ε := by
  classical
  choose w hw M Er hM hEr hid using fun i => group_decomp S (hG i) (hadm i) m₀ (σ i)
  set ul : ℕ → ℕ → ↥(V 𝕜 S) := fun k i => toV S ((G i).ch (headIdx (gHead (G i) m₀) k))
    with hul
  have hs : ∀ i, ∀ k < h, headIdx (gHead (G i) m₀) k ∈ (G i).s := fun i k hk =>
    gHead_subset _ _ (headIdx_mem (by rw [hcard i]; exact hk))
  have hmem : ∀ i, ∀ k < h, (G i).ch (headIdx (gHead (G i) m₀) k) ∈ V 𝕜 S := fun i k hk =>
    (hG i).ch_mem _ (hs i k hk)
  have hesc : Escaping S w := by
    refine tendsto_atTop_mono (fun i => ?_) hσ
    show σ i ≤ (w i).1.I.lo
    rw [hw i]; exact Nat.le_add_left _ _
  refine ⟨0, zero_mem _, fun i => atomEval 𝕜 S (w i), EscComb.atom hesc, Finset.range h, ∅,
    αlim, 0, ul, fun _ => u, ?_, by simp [remConst_nonneg], ?_⟩
  · -- the limit coefficients
    have hsum : Tendsto (fun i => ∑ k ∈ Finset.range h, ‖headCoef (G i) m₀ k‖ ^ qDual) atTop
        (𝓝 (∑ k ∈ Finset.range h, ‖αlim k‖ ^ qDual)) :=
      tendsto_finsetSum _ fun k _ => (hlim k).norm.rpow_const (Or.inr qDual_pos.le)
    refine le_of_tendsto' hsum fun i => ?_
    calc ∑ k ∈ Finset.range h, ‖headCoef (G i) m₀ k‖ ^ qDual
        = ∑ l ∈ gHead (G i) m₀, ‖(G i).α l‖ ^ qDual := by
          rw [sum_headIdx (gHead (G i) m₀), hcard i]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [headCoef_of_lt (by rw [hcard i]; exact Finset.mem_range.1 hk)]
      _ ≤ ∑ l ∈ (G i).s, ‖(G i).α l‖ ^ qDual := Finset.sum_le_sum_of_subset_of_nonneg
          (gHead_subset _ _) fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ 1 := (hG i).α_norm
  · -- the eventual estimates
    have hsmall : Tendsto (fun i => cStar * ∑ k ∈ Finset.range h, ‖headCoef (G i) m₀ k - αlim k‖ +
        cStar * ((σ i : ℝ) * Real.exp (-(σ i : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i => ∑ k ∈ Finset.range h, ‖headCoef (G i) m₀ k - αlim k‖) atTop
          (𝓝 0) := by
        have := tendsto_finsetSum (Finset.range h) fun k _ => ((hlim k).sub_const (αlim k)).norm
        simpa using this
      have h2 : Tendsto (fun i => (σ i : ℝ) * Real.exp (-(σ i : ℝ))) atTop (𝓝 0) := by
        have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_natCast_atTop_atTop.comp hσ)
        simp only [pow_one] at this
        exact this
      simpa using (h1.const_mul cStar).add (h2.const_mul cStar)
    filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hε))] with i hi
    refine ⟨fun k hk => ?_, fun k hk k' hk' hne => ?_, by simp, ?_⟩
    · rw [hul, toV_val (hmem i k (Finset.mem_range.1 hk))]
      exact (hadm i).footprint_sub _ (hs i k (Finset.mem_range.1 hk))
    · rw [hul, toV_val (hmem i k (Finset.mem_range.1 hk)),
        toV_val (hmem i k' (Finset.mem_range.1 hk'))]
      refine group_not_meets (hG i) (hs i k (Finset.mem_range.1 hk))
        (hs i k' (Finset.mem_range.1 hk')) fun heq => ?_
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (headIdx_lt hlt (by rw [hcard i]; exact Finset.mem_range.1 hk')).ne heq
      · exact (headIdx_lt hlt (by rw [hcard i]; exact Finset.mem_range.1 hk)).ne heq.symm
    · have hhead : ∑ l ∈ gHead (G i) m₀, (G i).α l • toDual 𝕜 S ((G i).ch l).f =
          ∑ k ∈ Finset.range h, headCoef (G i) m₀ k • atomEval 𝕜 S (ul k i) := by
        rw [sum_headIdx (gHead (G i) m₀), hcard i]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [headCoef_of_lt (by rw [hcard i]; exact hk'), hul, atomEval_toV (hmem i k hk')]
      have hsub : ∑ k ∈ Finset.range h, (headCoef (G i) m₀ k - αlim k) • atomEval 𝕜 S (ul k i) =
          ∑ k ∈ Finset.range h, headCoef (G i) m₀ k • atomEval 𝕜 S (ul k i) -
            ∑ k ∈ Finset.range h, αlim k • atomEval 𝕜 S (ul k i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by module
      have hdiff : atomEval 𝕜 S (u i) - atomEval 𝕜 S (w i) -
          ((cStar : ℝ) : 𝕜) • ∑ k ∈ Finset.range h, αlim k • atomEval 𝕜 S (ul k i) =
          ((cStar : ℝ) : 𝕜) • ∑ k ∈ Finset.range h,
            (headCoef (G i) m₀ k - αlim k) • atomEval 𝕜 S (ul k i) + M i + Er i := by
        rw [atomEval_eq_toDual, hf i, hid i, hhead, hsub, smul_sub]
        abel
      have hMi : ‖M i‖ ≤ ε / 2 :=
        (hM i).trans ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _) (hmass i) (by norm_num [qDual])).trans hδε)
      have hfirst : ‖((cStar : ℝ) : 𝕜) • ∑ k ∈ Finset.range h,
          (headCoef (G i) m₀ k - αlim k) • atomEval 𝕜 S (ul k i)‖ ≤
          cStar * ∑ k ∈ Finset.range h, ‖headCoef (G i) m₀ k - αlim k‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)) cStar_pos.le
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_atomEval_le _)
      simp only [Finset.sum_empty, add_zero, sub_zero]
      rw [hdiff]
      calc _ ≤ ‖((cStar : ℝ) : 𝕜) • ∑ k ∈ Finset.range h,
            (headCoef (G i) m₀ k - αlim k) • atomEval 𝕜 S (ul k i)‖ + ‖M i‖ + ‖Er i‖ :=
            norm_add₃_le
        _ ≤ cStar * ∑ k ∈ Finset.range h, ‖headCoef (G i) m₀ k - αlim k‖ + ε / 2 +
            cStar * ((σ i : ℝ) * Real.exp (-(σ i : ℝ))) := by
            refine add_le_add (add_le_add hfirst hMi) ((hEr i).trans_eq ?_)
            ring
        _ ≤ ε := by linarith

/-- **One step for group atoms.** -/
theorem exists_stepApprox_group (u : ℕ → ↥(V 𝕜 S)) (hu : ∀ i, (u i).1 ∈ groupAtoms S (V 𝕜 S))
    {ε : ℝ} (hε : 0 < ε) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StepApprox S (u ∘ ψ) ε := by
  classical
  choose G hG hf hadm using hu
  set δ := (ε / 2) ^ qDual with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) _
  have hδε : δ ^ (1 / qDual) ≤ ε / 2 := by
    rw [hδdef, ← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel qDual_pos.ne',
      Real.rpow_one]
  -- small middle masses
  have hμ0 : ∀ i m, 0 ≤ ∑ l ∈ gHead (G i) m, ‖(G i).α l‖ ^ qDual := fun i m =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hμ1 : ∀ i m, ∑ l ∈ gHead (G i) m, ‖(G i).α l‖ ^ qDual ≤ 1 := fun i m =>
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (gHead_subset _ _)
      fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _) (hG i).α_norm
  obtain ⟨ψ₁, hψ₁, m₀, σ, hσ, hσm, hmass⟩ := exists_subseq_mass hμ0 hμ1 hδ
  have hmid : ∀ i, ∑ l ∈ gMid (G (ψ₁ i)) m₀ (σ i), ‖(G (ψ₁ i)).α l‖ ^ qDual ≤ δ := by
    intro i
    have := hmass i
    rw [sum_gHead_eq (G (ψ₁ i)) (hσm i)] at this
    linarith
  -- a constant number of head children
  obtain ⟨ψ₂, hψ₂, h, hcard⟩ := exists_subseq_const (x := fun i => (gHead (G (ψ₁ i)) m₀).card)
    fun i => card_gHead_le (hG (ψ₁ i)) m₀
  -- convergent head coefficients
  obtain ⟨ψ₃, hψ₃, αlim, hlim⟩ := exists_subseq_tendsto_pi (ι := ℕ)
    (isCompact_closedBall (0 : 𝕜) 1) (x := fun i k => headCoef (G (ψ₁ (ψ₂ i))) m₀ k)
    fun i k => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_headCoef_le (hG _) m₀ k
  refine ⟨ψ₁ ∘ ψ₂ ∘ ψ₃, hψ₁.comp (hψ₂.comp hψ₃), ?_⟩
  exact stepApprox_group_core S (u ∘ ψ₁ ∘ ψ₂ ∘ ψ₃) (fun i => G (ψ₁ (ψ₂ (ψ₃ i))))
    (fun i => hG _) (fun i => hf _) (fun i => hadm _) (σ := fun i => σ (ψ₂ (ψ₃ i)))
    (hσ.comp (hψ₂.comp hψ₃).tendsto_atTop) hε hδε (fun i => hmid _)
    (fun i => hcard _) hlim

end Escape

end NormAttainment.Construction
