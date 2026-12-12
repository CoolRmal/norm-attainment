module

public import NormAttainment.Construction.Tests
public import NormAttainment.Construction.Escape
public import NormAttainment.Basic.ReflexiveCriterion

/-!
# Compactness and escape; reflexivity (Section 2.3 of the draft)

Statements of Lemma (low:escape):

* every escaping sequence of atoms (left endpoints of the assigned intervals tending to infinity)
  is weakly null in `X*` (`weakTendsto_atomEval_of_escaping`); only the left endpoints of the
  footprints are used, and they tend to infinity since `J ⊆ I`;
* every sequence of atoms has a subsequence which, up to `η` in limit superior, is an element of
  `Y` plus a fixed finite combination of escaping sequences (`exists_escape_decomposition`);
* hence every sequence of atoms has a subsequence converging weakly in `X*`
  (`exists_weakTendsto_subseq_atomEval`): the fixed parts are Cauchy as `η → 0`
  (`exists_weakTendsto_of_approx`);
* hence `X` is reflexive (`isReflexive_space`), by the criterion
  `isReflexive_of_norming_of_weakSeqCompact` applied to the countable norming set of atoms
  (`countable_V`, `exists_atomEval_norming`). This replaces the route of the draft through the
  Eberlein–Šmulian and Krein–Šmulian theorems and the bipolar theorem.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The footprints of an escaping sequence of atoms go to infinity, in the sense that their left
endpoints do (`J ⊆ I`). -/
theorem Escaping.tendsto_J_lo {v : ℕ → ↥(V 𝕜 S)} (hv : Escaping S v) :
    Tendsto (fun i => (v i).1.J.lo) atTop atTop :=
  tendsto_atTop_mono (fun i => (basic_of_mem_V S _ (v i).2).J_sub.1) hv

/-- A scalar of modulus at least `ε` has real part at least `ε / 2` after multiplication by one
of `1, -1, -i, i`. -/
theorem quadrant {z : 𝕜} {ε : ℝ} (hε : 0 < ε) (hz : ε ≤ ‖z‖) :
    ε / 2 ≤ RCLike.re (1 * z) ∨ ε / 2 ≤ RCLike.re (-1 * z) ∨
      ε / 2 ≤ RCLike.re (-RCLike.I * z) ∨ ε / 2 ≤ RCLike.re (RCLike.I * z) := by
  have h0 : RCLike.re (1 * z) = RCLike.re z := by rw [one_mul]
  have h1 : RCLike.re (-1 * z) = -RCLike.re z := by rw [neg_one_mul, map_neg]
  have h2 : RCLike.re (-RCLike.I * z) = RCLike.im z := by
    rw [neg_mul, map_neg, RCLike.I_mul_re, neg_neg]
  have h3 : RCLike.re (RCLike.I * z) = -RCLike.im z := RCLike.I_mul_re z
  rw [h0, h1, h2, h3]
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb, hc, hd⟩ := hcon
  have hsq : ‖z‖ ^ 2 = RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z :=
    RCLike.norm_sq_eq_def
  nlinarith

/-- The core of (low:escape): along a sequence of atoms with footprints tending to infinity, a
functional `f` on `X*` cannot have `Re (c f(v_i)) ≥ ε / 2` frequently (`c ∈ F₀`, `‖c‖ ≤ 1`):
`M^32` such atoms with successive footprints and the coefficients `c M^{-31}` form a group atom,
on which `Re (c f)` is at least `c_* M ε / 2`. -/
theorem not_frequently_re_ge {v : ℕ → ↥(V 𝕜 S)}
    (hv : Tendsto (fun i => (v i).1.J.lo) atTop atTop)
    (f : StrongDual 𝕜 (StrongDual 𝕜 (Space 𝕜 S))) {c : 𝕜} (hcF : c ∈ F₀ 𝕜 S) (hc1 : ‖c‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ᶠ i in atTop, ε / 2 ≤ RCLike.re (c * f (atomEval 𝕜 S (v i))) := by
  intro hfr
  classical
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨i, -, hi⟩ := frequently_atTop.1 hfr 0
    rw [zero_mul, map_zero] at hi
    linarith
  -- a sequence of such atoms with successive footprints
  have hnext : ∀ n, ∃ i, n < i ∧ ε / 2 ≤ RCLike.re (c * f (atomEval 𝕜 S (v i))) ∧
      (v n).1.J.hi < (v i).1.J.lo := by
    intro n
    obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_atTop.1 hv ((v n).1.J.hi + 1))
    obtain ⟨i, hi, hiP⟩ := frequently_atTop.1 hfr (max (n + 1) m)
    exact ⟨i, by omega, hiP, by have := hm i (le_of_max_le_right hi); omega⟩
  choose next _ hnext_P hnext_J using hnext
  let ψ : ℕ → ℕ := fun k => next^[k + 1] 0
  have hψ : ∀ k, ψ k = next (next^[k] 0) := fun k => Function.iterate_succ_apply' next k 0
  have hψP : ∀ k, ε / 2 ≤ RCLike.re (c * f (atomEval 𝕜 S (v (ψ k)))) := fun k => by
    rw [hψ]; exact hnext_P _
  have hψs : ∀ k, (v (ψ k)).1.J.hi < (v (ψ (k + 1))).1.J.lo := fun k => by
    rw [hψ (k + 1)]; exact hnext_J _
  have hsucc : ∀ k d, (v (ψ k)).1.J.hi < (v (ψ (k + d + 1))).1.J.lo := by
    intro k d
    induction d with
    | zero => exact hψs k
    | succ d ih =>
      have h1 := (v (ψ (k + d + 1))).1.J.lo_le_hi
      have h2 := hψs (k + d + 1)
      rw [show k + (d + 1) + 1 = k + d + 1 + 1 by ring]
      omega
  -- the number of atoms
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖f‖ / (cStar * ε))
  have hM0 : (0 : ℝ) < M :=
    lt_of_le_of_lt (div_nonneg (by positivity) (mul_pos cStar_pos hε).le) hM
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 < M := by exact_mod_cast hM0
    exact_mod_cast this
  have hnormα : ‖c * ((M : 𝕜) ^ 31)⁻¹‖ ≤ ((M : ℝ) ^ 31)⁻¹ := by
    rw [norm_mul, norm_inv, norm_pow, RCLike.norm_natCast]
    exact mul_le_of_le_one_left (inv_nonneg.2 (pow_nonneg hM0.le _)) hc1
  let G : GroupAtomData 𝕜 :=
    ⟨Finset.range (M ^ 32), fun _ => c * ((M : 𝕜) ^ 31)⁻¹, fun k => (v (ψ k)).1⟩
  have hG : G.Valid S (V 𝕜 S) :=
    { ch_mem := fun k _ => (v (ψ k)).2
      α_mem := fun k _ => mul_mem hcF (inv_mem (pow_mem (natCast_mem _ M) 31))
      α_ne := fun k _ => mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ (by
        rw [Ne, Nat.cast_eq_zero]; rintro rfl; norm_num at hM0)))
      α_norm := by
        show ∑ k ∈ Finset.range (M ^ 32), ‖c * ((M : 𝕜) ^ 31)⁻¹‖ ^ qDual ≤ 1
        have hterm : ‖c * ((M : 𝕜) ^ 31)⁻¹‖ ^ qDual ≤ ((M : ℝ) ^ 32)⁻¹ := by
          calc ‖c * ((M : 𝕜) ^ 31)⁻¹‖ ^ qDual ≤ (((M : ℝ) ^ 31)⁻¹) ^ qDual :=
                Real.rpow_le_rpow (norm_nonneg _) hnormα qDual_pos.le
            _ = ((M : ℝ) ^ 32)⁻¹ := by
                rw [Real.inv_rpow (pow_nonneg hM0.le _), ← Real.rpow_natCast,
                  ← Real.rpow_mul hM0.le,
                  show ((31 : ℕ) : ℝ) * qDual = ((32 : ℕ) : ℝ) by norm_num [qDual],
                  Real.rpow_natCast]
        calc ∑ k ∈ Finset.range (M ^ 32), ‖c * ((M : 𝕜) ^ 31)⁻¹‖ ^ qDual
            ≤ ∑ k ∈ Finset.range (M ^ 32), ((M : ℝ) ^ 32)⁻¹ :=
              Finset.sum_le_sum fun _ _ => hterm
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              exact mul_inv_cancel₀ (pow_ne_zero _ hM0.ne')
      successive := fun k _ k' _ hkk' => by
        obtain ⟨d, rfl⟩ : ∃ d, k' = k + d + 1 := ⟨k' - k - 1, by omega⟩
        exact hsucc k d }
  set hi := S.t₀ + ∑ k ∈ Finset.range (M ^ 32), (v (ψ k)).1.J.hi
  let I0 : LevelInterval := ⟨S.t₀, hi, Nat.le_add_right _ _⟩
  have hI0 : G.Admissible S I0 I0 :=
    { J_sub := LevelInterval.subset_refl _
      t₀_le := le_rfl
      footprint_sub := fun k hk => by
        have hb := basic_of_mem_V S _ (v (ψ k)).2
        refine ⟨le_trans hb.t₀_le hb.J_sub.1, ?_⟩
        have := Finset.single_le_sum (s := Finset.range (M ^ 32))
          (f := fun k => (v (ψ k)).1.J.hi) (fun _ _ => Nat.zero_le _) hk
        show (v (ψ k)).1.J.hi ≤ S.t₀ + _
        omega
      left := fun k _ => by
        show ‖c * ((M : 𝕜) ^ 31)⁻¹‖ ≤ Real.exp ((S.t₀ : ℝ) - S.t₀)
        rw [sub_self, Real.exp_zero]
        exact hnormα.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hM1)) }
  have ha : (⟨G.f, I0, I0⟩ : Atom 𝕜) ∈ V 𝕜 S := groupAtoms_V_subset ⟨G, hG, rfl, hI0⟩
  -- the value of `f` on the group atom
  have hval : toDual 𝕜 S G.f = ((cStar : ℝ) : 𝕜) • ∑ k ∈ Finset.range (M ^ 32),
      (c * ((M : 𝕜) ^ 31)⁻¹) • atomEval 𝕜 S (v (ψ k)) := by
    show toDual 𝕜 S (((cStar : ℝ) : 𝕜) • ∑ k ∈ Finset.range (M ^ 32),
      (c * ((M : 𝕜) ^ 31)⁻¹) • (v (ψ k)).1.f) = _
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, toDual_eq_atomEval (v (ψ k)).2]
  have hsum_eq : f (toDual 𝕜 S G.f) = ((cStar * ((M : ℝ) ^ 31)⁻¹ : ℝ) : 𝕜) *
      ∑ k ∈ Finset.range (M ^ 32), c * f (atomEval 𝕜 S (v (ψ k))) := by
    rw [hval, map_smul, map_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    push_cast
    ring
  have hre : cStar * ε * M / 2 ≤ RCLike.re (f (toDual 𝕜 S G.f)) := by
    rw [hsum_eq, RCLike.re_ofReal_mul, map_sum]
    have hsum_ge : ((M ^ 32 : ℕ) : ℝ) * (ε / 2) ≤
        ∑ k ∈ Finset.range (M ^ 32), RCLike.re (c * f (atomEval 𝕜 S (v (ψ k)))) := by
      calc ((M ^ 32 : ℕ) : ℝ) * (ε / 2) = ∑ k ∈ Finset.range (M ^ 32), ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hψP k
    calc cStar * ε * M / 2 = cStar * ((M : ℝ) ^ 31)⁻¹ * (((M ^ 32 : ℕ) : ℝ) * (ε / 2)) := by
          push_cast
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge
          (mul_nonneg cStar_pos.le (inv_nonneg.2 (pow_nonneg hM0.le _)))
  have hnorm : ‖f (toDual 𝕜 S G.f)‖ ≤ ‖f‖ :=
    (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (norm_toDual_le_one (a := ⟨G.f, I0, I0⟩) ha))
  have hle := (RCLike.re_le_norm (f (toDual 𝕜 S G.f))).trans hnorm
  rw [div_lt_iff₀ (mul_pos cStar_pos hε)] at hM
  have hcomm : (M : ℝ) * (cStar * ε) = cStar * ε * M := by ring
  linarith

/-- **(low:escape)**, first part: every escaping sequence of atoms is weakly null (in `Y`,
equivalently in `X*`). Even a sequence whose footprints have left endpoints tending to infinity is
weakly null: otherwise
some `f` has `Re (c f(v_i)) ≥ ε / 2` frequently for one of `c = ±1, ±i`, which contradicts
`not_frequently_re_ge`. -/
theorem weakTendsto_atomEval_of_escaping {v : ℕ → ↥(V 𝕜 S)} (hv : Escaping S v) :
    WeakTendsto 𝕜 (fun i => atomEval 𝕜 S (v i)) 0 := by
  intro f
  have hJ := hv.tendsto_J_lo
  rw [map_zero, Metric.tendsto_atTop]
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hfr⟩ := hcon
  have hfr' : ∃ᶠ i in atTop,
      ε / 2 ≤ RCLike.re (1 * f (atomEval 𝕜 S (v i))) ∨
      ε / 2 ≤ RCLike.re (-1 * f (atomEval 𝕜 S (v i))) ∨
      ε / 2 ≤ RCLike.re (-RCLike.I * f (atomEval 𝕜 S (v i))) ∨
      ε / 2 ≤ RCLike.re (RCLike.I * f (atomEval 𝕜 S (v i))) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hd⟩ := hfr N
    rw [dist_zero_right] at hd
    exact ⟨n, hn, quadrant hε hd⟩
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at hfr'
  rcases hfr' with h | h | h | h
  · exact not_frequently_re_ge S hJ f (one_mem _) (by rw [norm_one]) hε h
  · exact not_frequently_re_ge S hJ f (neg_mem (one_mem _)) (by rw [norm_neg, norm_one]) hε h
  · exact not_frequently_re_ge S hJ f (neg_mem (I_mem_F₀ S)) (by rw [norm_neg]; exact hI) hε h
  · exact not_frequently_re_ge S hJ f (I_mem_F₀ S) hI hε h

/-- **(low:escape)**, second part: every sequence of atoms has a subsequence `v_i` such that for
each `η > 0` there are `y ∈ Y`, finitely many fixed scalars `a_k` and escaping sequences `v_{ki}`
with `limsup_i ‖v_i - y - ∑_k a_k v_{ki}‖ ≤ η`.

Proof plan (draft, with the corrections of the Section 2 audit). One round splits an atom into a
middle part (small), escaping tails, a head converging in a fixed finite-dimensional span of the
`e_j^*`, and the head entries with constant left and divergent right endpoint; there is at most one
such entry per *record* (strictly successive entry intervals), of total coefficient at most `C_0`.
Their constituents, together with the children of group atoms (`c_*` times a list), are the input
of the next round. The invariant of the iteration is that the unresolved part is `(c_* + C_0)^k`
times a *convex combination* of lists (lists: successive footprints and `‖β‖_{q'} ≤ 1`; the random
selection of one constituent per entry, with probabilities independent of `i`, is what produces
the convex combination), so by (low:q) its norm is at most `c_*^{-1} (c_* + C_0)^k`. A diagonal
subsequence serves all rounds at once.

The formal proof is in `NormAttainment.Construction.Escape` (files `Escape*.lean`); there the
random selection is replaced by a deterministic bound: the unresolved remainders of rank `k`
(`Escape.Rem`) are bounded in norm directly by induction on `k` (`Escape.Rem.norm_le`), using
that the constituents of one level of the tree have pairwise disjoint footprints. -/
theorem exists_escape_decomposition (v : ℕ → ↥(V 𝕜 S)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η > 0, ∃ y ∈ atomSpan S, ∃ (K : ℕ) (a : Fin K → 𝕜)
      (w : Fin K → ℕ → ↥(V 𝕜 S)), (∀ k, Escaping S (w k)) ∧
      ∀ᶠ i in atTop, ‖atomEval 𝕜 S (v (φ i)) - y - ∑ k, a k • atomEval 𝕜 S (w k i)‖ ≤ η :=
  Escape.exists_escape_decomposition' S v

/-! ### Weak limits and reflexivity -/

section WeakLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A vector which is eventually within `δ` of a weakly null sequence has norm at most `δ`
(test with a norming functional on `E`, Hahn–Banach). -/
theorem norm_le_of_weakTendsto_zero {c : E} {w : ℕ → E} (hw : WeakTendsto 𝕜 w 0) {δ : ℝ}
    (h : ∀ᶠ i in atTop, ‖c - w i‖ ≤ δ) : ‖c‖ ≤ δ := by
  obtain ⟨g, hg1, hgc⟩ := exists_dual_vector'' 𝕜 c
  have hlim : Tendsto (fun i => δ + ‖g (w i)‖) atTop (𝓝 δ) := by
    have h0 := (hw g).norm
    rw [map_zero, norm_zero] at h0
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine ge_of_tendsto hlim (h.mono fun i hi => ?_)
  have h1 : ‖c‖ = ‖g c‖ := by rw [hgc, RCLike.norm_ofReal, abs_norm]
  have h2 : ‖g (c - w i)‖ ≤ δ := by
    have := g.le_of_opNorm_le hg1 (c - w i)
    rw [one_mul] at this
    exact this.trans hi
  calc ‖c‖ = ‖g (c - w i) + g (w i)‖ := by rw [h1, ← map_add, sub_add_cancel]
    _ ≤ ‖g (c - w i)‖ + ‖g (w i)‖ := norm_add_le _ _
    _ ≤ δ + ‖g (w i)‖ := by linarith

/-- **Weak limits from approximate decompositions.** In a Banach space, if for every `η > 0` the
sequence `u` is eventually within `η` of a fixed vector `y_η` plus a weakly null sequence, then the
`y_η` are Cauchy as `η → 0` (`norm_le_of_weakTendsto_zero`) and `u` converges weakly to their
limit. -/
theorem exists_weakTendsto_of_approx [CompleteSpace E] {u : ℕ → E}
    (h : ∀ η > 0, ∃ (y : E) (z : ℕ → E), WeakTendsto 𝕜 z 0 ∧
      ∀ᶠ i in atTop, ‖u i - y - z i‖ ≤ η) :
    ∃ f : E, WeakTendsto 𝕜 u f := by
  choose y z hz hyz using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hdist : ∀ n m, ‖y n - y m‖ ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
    intro n m
    refine norm_le_of_weakTendsto_zero (𝕜 := 𝕜) (w := fun i => z m i - z n i) (fun g => ?_) ?_
    · have := (hz m g).sub (hz n g)
      simpa only [map_sub, map_zero, sub_zero] using this
    · filter_upwards [hyz n, hyz m] with i hn hm
      have : y n - y m - (z m i - z n i) = (u i - y m - z m i) - (u i - y n - z n i) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
  have hcauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * (1 / ((N : ℝ) + 1)))
      (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
      have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hm
      linarith [hdist n m]
    · simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, fun g => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have hsmall : Tendsto (fun n : ℕ => ‖g‖ * (‖y n - f‖ + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hf).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul ‖g‖
    simpa only [add_zero, mul_zero] using this
  obtain ⟨n, hn⟩ := (hsmall.eventually (gt_mem_nhds (half_pos hε))).exists
  have hz0 : ∀ᶠ i in atTop, ‖g (z n i)‖ < ε / 2 := by
    have h0 := (hz n g).norm
    rw [map_zero, norm_zero] at h0
    exact h0.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hyz n, hz0] with i hi hgi
  rw [dist_eq_norm]
  have hdec : g (u i) - g f = g (u i - y n - z n i) + g (y n - f) + g (z n i) := by
    simp only [map_sub]; abel
  have e1 : ‖g (u i - y n - z n i)‖ ≤ ‖g‖ * (1 / ((n : ℝ) + 1)) :=
    (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have e2 : ‖g (y n - f)‖ ≤ ‖g‖ * ‖y n - f‖ := g.le_opNorm _
  rw [mul_add] at hn
  rw [hdec]
  calc ‖g (u i - y n - z n i) + g (y n - f) + g (z n i)‖
      ≤ ‖g (u i - y n - z n i)‖ + ‖g (y n - f)‖ + ‖g (z n i)‖ := norm_add₃_le
    _ < ε := by linarith

end WeakLimit

/-- **(low:escape)**, sequential form (the input of the reflexivity criterion): every sequence of
atoms has a subsequence converging weakly in `X*`, i.e. against every element of `X**`. -/
theorem exists_weakTendsto_subseq_atomEval (v : ℕ → ↥(V 𝕜 S)) :
    ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 (Space 𝕜 S)), StrictMono φ ∧
      WeakTendsto 𝕜 (fun i => atomEval 𝕜 S (v (φ i))) f := by
  obtain ⟨φ, hφ, hdec⟩ := exists_escape_decomposition S v
  obtain ⟨f, hf⟩ := exists_weakTendsto_of_approx (𝕜 := 𝕜)
    (u := fun i => atomEval 𝕜 S (v (φ i))) fun η hη => by
    obtain ⟨y, -, K, a, w, hw, hev⟩ := hdec η hη
    refine ⟨y, fun i => ∑ k, a k • atomEval 𝕜 S (w k i), fun g => ?_, hev⟩
    have hk : ∀ k, Tendsto (fun i => a k * g (atomEval 𝕜 S (w k i))) atTop (𝓝 (a k * 0)) := by
      intro k
      have := weakTendsto_atomEval_of_escaping S (hw k) g
      rw [map_zero] at this
      exact this.const_mul (a k)
    have := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ => hk k
    simp only [mul_zero, Finset.sum_const_zero] at this
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
  exact ⟨φ, f, hφ, hf⟩

/-- **(low:escape)**: `X` is reflexive, by the criterion `isReflexive_of_norming_of_weakSeqCompact`
for the countable norming set of atoms (functionals of norm at most one). -/
theorem isReflexive_space : IsReflexive 𝕜 (Space 𝕜 S) := by
  refine isReflexive_of_norming_of_weakSeqCompact (Set.range (atomEval 𝕜 S))
    (Set.countable_range _) ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact norm_atomEval_le a
  · intro x ε hε
    obtain ⟨a, ha⟩ := exists_atomEval_norming x hε
    exact ⟨_, ⟨a, rfl⟩, ha.le⟩
  · intro u hu
    choose v hv using hu
    obtain ⟨φ, f, hφ, hf⟩ := exists_weakTendsto_subseq_atomEval S v
    refine ⟨φ, f, hφ, ?_⟩
    have : u ∘ φ = fun i => atomEval 𝕜 S (v (φ i)) := funext fun i => (hv (φ i)).symm
    rw [this]
    exact hf

end NormAttainment.Construction
