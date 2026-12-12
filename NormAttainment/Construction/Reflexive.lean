module

public import NormAttainment.Construction.Tests

/-!
# Compactness and escape; reflexivity (Section 2.3 of the draft)

Statements of Lemma (low:escape):

* every escaping sequence of atoms is weakly null in the closed span `Y` of the atoms
  (`weakTendsto_atomEval_of_escaping`; stated in `X*`, which is equivalent by Hahn–Banach since
  every functional on `Y` extends to `X*`);
* every sequence of atoms has a subsequence which, up to `η` in limit superior, is an element of
  `Y` plus a fixed finite combination of escaping sequences (`exists_escape_decomposition`);
* hence `X` is reflexive (`isReflexive_space`): `V` is relatively weakly compact in `Y`
  (Eberlein–Šmulian), its closed absolutely convex hull is weakly compact, hence weak-star
  compact in `X*`, and equals `B_{X*}` by the bipolar theorem since `V` norms `X`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The footprints of an escaping sequence of atoms tend to infinity (`J ⊆ I`). -/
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
equivalently in `X*`). Even a sequence whose footprints go to infinity is weakly null: otherwise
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
with `limsup_i ‖v_i - y - ∑_k a_k v_{ki}‖ ≤ η`. -/
theorem exists_escape_decomposition (v : ℕ → ↥(V 𝕜 S)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η > 0, ∃ y ∈ atomSpan S, ∃ (K : ℕ) (a : Fin K → 𝕜)
      (w : Fin K → ℕ → ↥(V 𝕜 S)), (∀ k, Escaping S (w k)) ∧
      ∀ᶠ i in atTop, ‖atomEval 𝕜 S (v (φ i)) - y - ∑ k, a k • atomEval 𝕜 S (w k i)‖ ≤ η := by
  sorry

/-- **(low:escape)**: `X` is reflexive. -/
theorem isReflexive_space : IsReflexive 𝕜 (Space 𝕜 S) := by
  sorry

end NormAttainment.Construction
