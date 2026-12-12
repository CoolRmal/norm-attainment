module

public import NormAttainment.Construction.Tests

/-!
# Basic estimates for the norm of `X` (Sections 2.2, 2.4, 2.7 of the draft)

Statements, in terms of the definitions of this development, of

* (low:q): `‖(v_l(x))_l‖_q ≤ c_*^{-1} ‖x‖` for atoms with strictly successive footprints
  (`sum_rpow_atomEval_le`), and the same for the functionals of entries with strictly
  successive entry intervals (`sum_rpow_entry_le`);
* (low:full): the full-record atom `b_L ∑_m m^{-1/2} ∑_j θ_{mj} d_{mj}` (`exists_atom_full`);
* (low:four): the three `ℓ_4` bounds by `‖x‖` (`sum_blockSup_pow_four_le`,
  `sum_weakSup_pow_four_le`, `sum_rootSup_pow_four_le`);
* (low:upper): `‖∑_{i ≤ k} x_i‖ ≤ 20 k^{3/4}` for successive finite vectors in the unit ball
  (`norm_sum_successive_le`);
* the pruning lemma of Section 2.7: a norming atom with footprint far to the right
  (`exists_atom_footprint_after`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- `F₀` is dense in `𝕜` (it contains `ℚ` and `i`). -/
theorem dense_F₀ : Dense (F₀ 𝕜 S : Set 𝕜) := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show RCLike.re z - r / 4 < RCLike.re z + r / 4 by
    linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show RCLike.im z - r / 4 < RCLike.im z + r / 4 by
    linarith)
  refine ⟨(q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I, ?_, add_mem (ratCast_mem_F₀ S q₁)
    (mul_mem (ratCast_mem_F₀ S q₂) (I_mem_F₀ S))⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hz : z - ((q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I) =
      ((RCLike.re z - q₁ : ℝ) : 𝕜) + ((RCLike.im z - q₂ : ℝ) : 𝕜) * RCLike.I := by
    conv_lhs => rw [← RCLike.re_add_im z]
    push_cast; ring
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  rw [hz]
  calc ‖((RCLike.re z - q₁ : ℝ) : 𝕜) + ((RCLike.im z - q₂ : ℝ) : 𝕜) * RCLike.I‖
      ≤ |RCLike.re z - q₁| + |RCLike.im z - q₂| * 1 := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq (RCLike.norm_ofReal _)) ?_)
        rw [norm_mul, RCLike.norm_ofReal]
        exact mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    _ < r := by
        rw [mul_one]
        have e1 : |RCLike.re z - q₁| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        have e2 : |RCLike.im z - q₂| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith

/-- **Duality for `ℓ_q`, `q = 32`, with coefficients in `F₀`**: if `|∑_l β_l a_l| ≤ B` for all
`β` over `F₀` with `‖β‖_{q'} ≤ 1`, then `‖a‖_q ≤ B`. -/
theorem rpow_sum_le_of_dual {s : Finset ℕ} {a : ℕ → 𝕜} {B : ℝ}
    (hB : ∀ β : ℕ → 𝕜, (∀ l, β l ∈ F₀ 𝕜 S) → ∑ l ∈ s, ‖β l‖ ^ qDual ≤ 1 →
      ‖∑ l ∈ s, β l * a l‖ ≤ B) :
    (∑ l ∈ s, ‖a l‖ ^ qExp) ^ (1 / qExp) ≤ B := by
  have hq : qExp = 32 := rfl
  have hq' : qDual = 32 / 31 := rfl
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (fun _ => zero_mem _) (by
    simp [Real.zero_rpow qDual_pos.ne']))
  set N := (∑ l ∈ s, ‖a l‖ ^ qExp) ^ (1 / qExp) with hNdef
  by_contra hNB
  push Not at hNB
  have hN : 0 < N := lt_of_le_of_lt hB0 hNB
  have hsum0 : 0 ≤ ∑ l ∈ s, ‖a l‖ ^ qExp :=
    Finset.sum_nonneg fun l _ => Real.rpow_nonneg (norm_nonneg _) _
  have hNq : N ^ qExp = ∑ l ∈ s, ‖a l‖ ^ qExp := by
    rw [hNdef, one_div, Real.rpow_inv_rpow hsum0 qExp_pos.ne']
  -- the dual vector
  let r : ℕ → ℝ := fun l => (‖a l‖ / N) ^ (qExp - 1)
  let γ : ℕ → 𝕜 := fun l => if a l = 0 then 0 else ((r l / ‖a l‖ : ℝ) : 𝕜) * (starRingEnd 𝕜) (a l)
  have hγa : ∀ l, γ l * a l = ((‖a l‖ ^ qExp / N ^ (qExp - 1) : ℝ) : 𝕜) := by
    intro l
    by_cases hl : a l = 0
    · simp [γ, hl, Real.zero_rpow qExp_pos.ne']
    · have hpos : 0 < ‖a l‖ := norm_pos_iff.2 hl
      simp only [γ, hl, ite_false]
      rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      congr 1
      simp only [r]
      rw [Real.div_rpow (norm_nonneg _) hN.le, show qExp = (qExp - 1) + 1 by ring,
        Real.rpow_add hpos, Real.rpow_one, add_sub_cancel_right]
      field_simp
  have hγn : ∀ l, ‖γ l‖ ^ qDual = ‖a l‖ ^ qExp / N ^ qExp := by
    intro l
    by_cases hl : a l = 0
    · simp [γ, hl, Real.zero_rpow qExp_pos.ne', Real.zero_rpow qDual_pos.ne']
    · have hpos : 0 < ‖a l‖ := norm_pos_iff.2 hl
      simp only [γ, hl, ite_false, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj]
      have hr0 : 0 ≤ r l := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hN.le) _
      rw [abs_of_nonneg (div_nonneg hr0 hpos.le), div_mul_cancel₀ _ hpos.ne']
      simp only [r]
      rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) hN.le), hq, hq',
        show ((32 : ℝ) - 1) * (32 / 31) = 32 by norm_num, Real.div_rpow (norm_nonneg _) hN.le]
  have hsumγa : ∑ l ∈ s, γ l * a l = (N : 𝕜) := by
    simp only [hγa]
    rw [← RCLike.ofReal_sum, ← Finset.sum_div, ← hNq]
    congr 1
    rw [Real.rpow_sub hN, Real.rpow_one]
    field_simp
  have hsumγn : ∑ l ∈ s, ‖γ l‖ ^ qDual = 1 := by
    simp only [hγn]
    rw [← Finset.sum_div, ← hNq, div_self (Real.rpow_pos_of_pos hN _).ne']
  -- a scaled dual vector strictly inside the ball, beating `B`
  set c : ℝ := (B / N + 1) / 2 with hc
  have hBN : B / N < 1 := (div_lt_one hN).2 hNB
  have hc0 : 0 ≤ c := by have := div_nonneg hB0 hN.le; rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have hcN : B < c * N := by
    rw [hc]
    have : B / N * N = B := div_mul_cancel₀ _ hN.ne'
    nlinarith
  have hcont1 : Continuous fun β : ℕ → 𝕜 => ∑ l ∈ s, ‖β l‖ ^ qDual :=
    continuous_finsetSum _ fun l _ =>
      (continuous_apply l : Continuous fun β : ℕ → 𝕜 => β l).norm.rpow_const
        fun _ => Or.inr qDual_pos.le
  have hcont2 : Continuous fun β : ℕ → 𝕜 => ‖∑ l ∈ s, β l * a l‖ :=
    (continuous_finsetSum _ fun l _ =>
      (continuous_apply l : Continuous fun β : ℕ → 𝕜 => β l).mul continuous_const).norm
  have hU : IsOpen {β : ℕ → 𝕜 | ∑ l ∈ s, ‖β l‖ ^ qDual < 1 ∧ B < ‖∑ l ∈ s, β l * a l‖} :=
    (isOpen_lt hcont1 continuous_const).inter (isOpen_lt continuous_const hcont2)
  have hmem : (fun l => (c : 𝕜) * γ l) ∈
      {β : ℕ → 𝕜 | ∑ l ∈ s, ‖β l‖ ^ qDual < 1 ∧ B < ‖∑ l ∈ s, β l * a l‖} := by
    constructor
    · simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hc0]
      simp_rw [Real.mul_rpow hc0 (norm_nonneg _)]
      rw [← Finset.mul_sum, hsumγn, mul_one]
      exact Real.rpow_lt_one hc0 hc1 qDual_pos
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hsumγa, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg hc0 hN.le)]
      exact hcN
  have hdense : Dense {β : ℕ → 𝕜 | ∀ l, β l ∈ F₀ 𝕜 S} := by
    have := dense_pi (α := fun _ : ℕ => 𝕜) Set.univ fun l _ => dense_F₀ (𝕜 := 𝕜) S
    simpa [Set.pi] using this
  obtain ⟨β, hβF, hβU⟩ := hdense.exists_mem_open hU ⟨_, hmem⟩
  exact absurd (hB β hβF hβU.1.le) (not_le.2 hβU.2)

/-- Successive atoms with coefficients over `F₀` in the unit ball of `ℓ_{q'}` form (up to the
factor `c_*`) a group atom with assigned interval starting at `t₀`. -/
theorem norm_sum_mul_atomEval_le {s : Finset ℕ} (v : ℕ → ↥(V 𝕜 S))
    (hv : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (v l).1.J.Precedes (v l').1.J) (β : ℕ → 𝕜)
    (hβF : ∀ l, β l ∈ F₀ 𝕜 S) (hβ : ∑ l ∈ s, ‖β l‖ ^ qDual ≤ 1) (y : Space 𝕜 S) :
    ‖∑ l ∈ s, β l * atomEval 𝕜 S (v l) y‖ ≤ cStar⁻¹ * ‖y‖ := by
  classical
  set s' := s.filter fun l => β l ≠ 0
  let G : GroupAtomData 𝕜 := ⟨s', β, fun l => (v l).1⟩
  have hs' : s' ⊆ s := Finset.filter_subset _ _
  have hG : G.Valid S (V 𝕜 S) :=
    { ch_mem := fun l _ => (v l).2
      α_mem := fun l _ => hβF l
      α_ne := fun l hl => (Finset.mem_filter.1 hl).2
      α_norm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _) hβ
      successive := fun l hl l' hl' h => hv l (hs' hl) l' (hs' hl') h }
  set hi := S.t₀ + ∑ l ∈ s, (v l).1.J.hi
  let I : LevelInterval := ⟨S.t₀, hi, Nat.le_add_right _ _⟩
  have hI : G.Admissible S I I :=
    { J_sub := LevelInterval.subset_refl _
      t₀_le := le_rfl
      footprint_sub := fun l hl => by
        have hb := basic_of_mem_V S _ (v l).2
        refine ⟨le_trans hb.t₀_le hb.J_sub.1, ?_⟩
        have := Finset.single_le_sum (f := fun l => (v l).1.J.hi) (fun _ _ => Nat.zero_le _)
          (hs' hl)
        show (v l).1.J.hi ≤ S.t₀ + _
        omega
      left := fun l hl => by
        show ‖β l‖ ≤ Real.exp ((S.t₀ : ℝ) - S.t₀)
        rw [sub_self, Real.exp_zero]
        exact norm_le_one_of_sum_rpow_le_one qDual_pos hβ (hs' hl) }
  have ha : (⟨G.f, I, I⟩ : Atom 𝕜) ∈ V 𝕜 S := groupAtoms_V_subset ⟨G, hG, rfl, hI⟩
  have h1 : ‖toDual 𝕜 S G.f y‖ ≤ ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_toDual_le_one (a := ⟨G.f, I, I⟩) ha))
  have h2 : toDual 𝕜 S G.f y = ((cStar : ℝ) : 𝕜) * ∑ l ∈ s, β l * atomEval 𝕜 S (v l) y := by
    show toDual 𝕜 S (((cStar : ℝ) : 𝕜) • ∑ l ∈ s', β l • (v l).1.f) y = _
    simp only [map_smul, map_sum, smul_apply, sum_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [toDual_eq_atomEval (v l).2]
    · push Not at h; rw [h, zero_mul]
  rw [h2, norm_mul, RCLike.norm_ofReal, abs_of_pos cStar_pos] at h1
  rw [← div_eq_inv_mul, le_div_iff₀ cStar_pos, mul_comm]
  exact h1

/-- **(low:q)**: for atoms `v_l` with strictly successive footprints and `x ∈ X`,
`(∑_l |v_l(x)|^q)^{1/q} ≤ c_*^{-1} ‖x‖` (finite-dimensional duality, density of the allowed
coefficients in `F₀`, and the group operation with assigned interval starting at `t₀`). -/
theorem sum_rpow_atomEval_le {s : Finset ℕ} (v : ℕ → ↥(V 𝕜 S))
    (hv : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (v l).1.J.Precedes (v l').1.J) (y : Space 𝕜 S) :
    (∑ l ∈ s, ‖atomEval 𝕜 S (v l) y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ :=
  rpow_sum_le_of_dual S fun β hβF hβ => norm_sum_mul_atomEval_le S v hv β hβF hβ y

/-- **(low:q) for entries**: the same bound for the functionals `d_l` of valid entries with
strictly successive entry intervals. For each entry select the constituent atom (with nonzero
coefficient) of largest modulus on `x`; since the sum of the absolute coefficients is at most
one, `|d_l(x)|` is at most the modulus of the selected atom, and the selected atoms have
successive footprints. -/
theorem sum_rpow_entry_le {s : Finset ℕ} (e : ℕ → Entry 𝕜)
    (he : ∀ l ∈ s, (e l).Valid S (V 𝕜 S))
    (hs : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (e l).I.Precedes (e l').I) (y : Space 𝕜 S) :
    (∑ l ∈ s, ‖toDual 𝕜 S (e l).d y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ := by
  classical
  set s' := s.filter fun l => (e l).coef 0 ≠ 0 ∨ (e l).coef 1 ≠ 0
  -- the value of an atom of an entry on `y`
  let x : ℕ → Fin 2 → ℝ := fun l k => ‖toDual 𝕜 S ((e l).atom k).f y‖
  let sel : ℕ → Fin 2 := fun l =>
    if (e l).coef 1 ≠ 0 ∧ ((e l).coef 0 = 0 ∨ x l 0 ≤ x l 1) then 1 else 0
  have hd : ∀ l, ‖toDual 𝕜 S (e l).d y‖ ≤ ‖(e l).coef 0‖ * x l 0 + ‖(e l).coef 1‖ * x l 1 := by
    intro l
    rw [Entry.d_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
  have hsel : ∀ l ∈ s', (e l).coef (sel l) ≠ 0 ∧ ‖toDual 𝕜 S (e l).d y‖ ≤ x l (sel l) := by
    intro l hl
    obtain ⟨hls, hne⟩ := Finset.mem_filter.1 hl
    have hc := (he l hls).coef_norm
    have hx0 : 0 ≤ x l 0 := norm_nonneg _
    have hx1 : 0 ≤ x l 1 := norm_nonneg _
    have hw0 := norm_nonneg ((e l).coef 0)
    have hw1 := norm_nonneg ((e l).coef 1)
    have hdl := hd l
    simp only [sel]
    split_ifs with h
    · refine ⟨h.1, ?_⟩
      rcases h.2 with h0 | h0
      · rw [h0, norm_zero, zero_mul, zero_add] at hdl
        nlinarith
      · nlinarith
    · by_cases h1 : (e l).coef 1 = 0
      · have h0 : (e l).coef 0 ≠ 0 := by tauto
        rw [h1, norm_zero, zero_mul, add_zero] at hdl
        exact ⟨h0, by nlinarith⟩
      · push Not at h
        have h' := h h1
        exact ⟨h'.1, by nlinarith⟩
  -- the selected atoms
  let v : ℕ → ↥(V 𝕜 S) := fun l =>
    if hl : l ∈ s' then ⟨(e l).atom (sel l), (he l (Finset.mem_filter.1 hl).1).atom_mem _
      (hsel l hl).1⟩ else ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩
  have hv : ∀ l ∈ s', (v l).1 = (e l).atom (sel l) := fun l hl => by simp [v, hl]
  have hJ : ∀ l ∈ s', (v l).1.J ⊆ (e l).I := fun l hl => by
    rw [hv l hl]
    have hb := basic_of_mem_V S _ ((he l (Finset.mem_filter.1 hl).1).atom_mem _ (hsel l hl).1)
    exact LevelInterval.subset_trans hb.J_sub
      ((he l (Finset.mem_filter.1 hl).1).atom_I _ (hsel l hl).1)
  have hsucc : ∀ l ∈ s', ∀ l' ∈ s', l < l' → (v l).1.J.Precedes (v l').1.J := by
    intro l hl l' hl' hll'
    have h := hs l (Finset.mem_filter.1 hl).1 l' (Finset.mem_filter.1 hl').1 hll'
    have h1 := (LevelInterval.subset_def.1 (hJ l hl)).2
    have h2 := (LevelInterval.subset_def.1 (hJ l' hl')).1
    simp only [LevelInterval.Precedes] at h ⊢
    omega
  have hmain := sum_rpow_atomEval_le S v hsucc y
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num [qExp])) hmain
  rw [← Finset.sum_filter_add_sum_filter_not s
    (fun l => (e l).coef 0 ≠ 0 ∨ (e l).coef 1 ≠ 0)]
  have hzero : ∑ l ∈ s.filter (fun l => ¬((e l).coef 0 ≠ 0 ∨ (e l).coef 1 ≠ 0)),
      ‖toDual 𝕜 S (e l).d y‖ ^ qExp = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have h := (Finset.mem_filter.1 hl).2
    push Not at h
    rw [Entry.d_eq, h.1, h.2, zero_smul, zero_smul, add_zero, map_zero, zero_apply, norm_zero,
      Real.zero_rpow qExp_pos.ne']
  rw [hzero, add_zero]
  refine Finset.sum_le_sum fun l hl => ?_
  have hval : atomEval 𝕜 S (v l) y = toDual 𝕜 S ((e l).atom (sel l)).f y := by
    rw [← hv l hl, toDual_eq_atomEval (v l).2]
  rw [hval]
  exact Real.rpow_le_rpow (norm_nonneg _) (hsel l hl).2 qExp_pos.le

/-- `L (b_L / s_L)^{4/3} ≤ 1` for labels `L`, since `D_L ≤ L`: the coefficients of (low:full)
are admissible. -/
theorem natCast_mul_rpow_bL_div_sL_le {L : ℕ} (hL : IsLabel S.t₀ L) :
    (L : ℝ) * (bL L / sL L) ^ (4 / 3 : ℝ) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  have hD : DN L ≤ L := by
    calc DN L = (L : ℝ) ^ epsN L := rfl
      _ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hL.epsN_lt])
      _ = L := Real.rpow_one _
  have hx0 : 0 ≤ bL L / sL L := div_nonneg (bL_nonneg L) (sL_nonneg L)
  have hx : bL L / sL L ≤ (L : ℝ) ^ (-(3 / 4 : ℝ)) := by
    calc bL L / sL L = (L : ℝ) ^ (-(1 / 2 : ℝ)) * DN L ^ (1 / 8 : ℝ) / (L : ℝ) ^ (3 / 8 : ℝ) := rfl
      _ ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 / 8 : ℝ) / (L : ℝ) ^ (3 / 8 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (DN_pos L).le hD (by norm_num)) (Real.rpow_nonneg hL0.le _))
            (Real.rpow_nonneg hL0.le _)
      _ = (L : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_sub hL0]; norm_num
  calc (L : ℝ) * (bL L / sL L) ^ (4 / 3 : ℝ)
      ≤ (L : ℝ) * ((L : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx (by norm_num)) hL0.le
    _ = 1 := by
        rw [← Real.rpow_mul hL0.le, show -(3 / 4 : ℝ) * (4 / 3) = -1 by norm_num,
          Real.rpow_neg_one, mul_inv_cancel₀ hL0.ne']

/-- **(low:full)**: for a full record `ρ` of root `L` valid over `V` and any signs, the
functional `b_L ∑_m m^{-1/2} ∑_{j < m} θ_{mj} d_{mj}` (over the blocks, `m` the label of the
block) is an atom: the strong rule with `r = m` and coefficients `α_m = b_L / s_L`, since
`L^{3/4} b_L / s_L = L^{-1/8} D_L^{1/8} < 1`. -/
theorem exists_atom_full {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S)) (θ : ℕ → ℕ → 𝕜)
    (hθ : ∀ k j, θ k j = 1 ∨ θ k j = -1) :
    ∃ a ∈ V 𝕜 S, a.f = ((bL ρ.root : ℝ) : 𝕜) • ∑ k ∈ Finset.range ρ.root,
      (((ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) •
        ∑ j ∈ Finset.range (ρ.label S k), θ k j • (ρ.entry k j).d := by
  classical
  set L := ρ.root with hLdef
  have hinj : Set.InjOn (ρ.label S) (Finset.range L : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    exact hρ.label_strictMonoOn.injOn hk hk' h
  let blk : ℕ → ℕ := Function.invFunOn (ρ.label S) (Finset.range L : Set ℕ)
  have hblk_label : ∀ k < L, blk (ρ.label S k) = k := fun k hk =>
    hinj.leftInvOn_invFunOn (by simpa using hk)
  set A := (Finset.range L).image (ρ.label S) with hA
  have hA_mem : ∀ n ∈ A, blk n < L ∧ ρ.label S (blk n) = n := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hblk_label k (Finset.mem_range.1 hk)]
    exact ⟨Finset.mem_range.1 hk, rfl⟩
  have hlab : ∀ n ∈ A, IsLabel S.t₀ n := fun n hn => by
    rw [← (hA_mem n hn).2]; exact (hρ.isBlockLabel_label _).isLabel
  have hroot : IsLabel S.t₀ L := hρ.isRoot.isLabel
  have hsL : 0 < sL L := Real.rpow_pos_of_pos (by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hroot.two_le : 0 < L)) _
  let D : RecordAtomData 𝕜 :=
    { strong := true, A := A, record := fun _ => ρ, blk := blk, r := fun n => n,
      R := fun n => Finset.range n, θ := fun n j => θ (blk n) j,
      α := fun _ => ((bL L / sL L : ℝ) : 𝕜) }
  have hD : D.Valid S (V 𝕜 S) :=
    { record_valid := fun _ _ => hρ
      blk_lt := fun n hn => (hA_mem n hn).1
      label_eq := fun n hn => (hA_mem n hn).2
      strong_rule := fun _ _ _ _ _ _ => rfl
      r_pos := fun n hn => le_trans (by norm_num) (hlab n hn).two_le
      r_le := fun _ _ => le_rfl
      R_sub := fun _ _ => subset_rfl
      card_R := fun n _ => (Finset.card_range n).le
      θ_sign := fun n _ j _ => hθ _ _
      α_mem := fun _ _ => by
        show ((bL L / sL L : ℝ) : 𝕜) ∈ F₀ 𝕜 S
        rw [RCLike.ofReal_div]; exact div_mem (bL_mem_F₀ S L) (sL_mem_F₀ S L)
      α_norm := by
        show ∑ n ∈ A, ‖((bL L / sL L : ℝ) : 𝕜)‖ ^ (4 / 3 : ℝ) ≤ 1
        simp only [Finset.sum_const, nsmul_eq_mul, RCLike.norm_ofReal,
          abs_of_nonneg (div_nonneg (bL_nonneg L) (sL_nonneg L))]
        rw [hA, Finset.card_image_of_injOn hinj, Finset.card_range]
        exact natCast_mul_rpow_bL_div_sL_le S hroot }
  -- the entries used, and the assigned interval
  have hentry_mem : ∀ n ∈ A, ∀ j < n, ρ.entry (blk n) j ∈ ρ.entries := fun n hn j hj =>
    Record.entry_mem_entries (by rw [hρ.length_blocks]; exact (hA_mem n hn).1)
      (by rw [hρ.length_block _ (hA_mem n hn).1, (hA_mem n hn).2]; exact hj)
  set hi := S.t₀ + (ρ.entries.map fun e => e.I.hi).sum
  let I : LevelInterval := ⟨S.t₀, hi, Nat.le_add_right _ _⟩
  have hsub : ∀ e ∈ ρ.entries, e.I ⊆ I := fun e he => by
    refine ⟨(hρ.entry_valid e he).t₀_le, ?_⟩
    have := List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩ : e.I.hi ∈ ρ.entries.map fun e => e.I.hi)
    show e.I.hi ≤ S.t₀ + _
    omega
  have hI : D.Admissible S I I :=
    { J_sub := LevelInterval.subset_refl _
      t₀_le := le_rfl
      entry_sub := fun n hn j hj => hsub _ (hentry_mem n hn j (Finset.mem_range.1 hj))
      footprint_sub := fun n hn j hj k hk => by
        have he := hentry_mem n hn j (Finset.mem_range.1 hj)
        have hv := hρ.entry_valid _ he
        have hb := basic_of_mem_V S _ (hv.atom_mem k hk)
        exact LevelInterval.subset_trans (LevelInterval.subset_trans hb.J_sub (hv.atom_I k hk))
          (hsub _ he)
      lo_le_tauN := fun n hn => by
        have := (hlab n hn).two_t₀_le_tauN
        show S.t₀ ≤ tauN n
        omega }
  refine ⟨⟨D.f, I, I⟩, recordAtoms_V_subset ⟨D, hD, rfl, hI⟩, ?_⟩
  -- compute the functional
  show ∑ n ∈ (Finset.range L).image (ρ.label S), (D.α n * (D.weight n : 𝕜)) • D.Q n = _
  rw [Finset.sum_image hinj, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < L := Finset.mem_range.1 hk
  have h2 : 2 ≤ ρ.label S k := (hρ.isBlockLabel_label k).isLabel.two_le
  show (((bL L / sL L : ℝ) : 𝕜) * ((sL L : ℝ) : 𝕜)) •
      (((qCoef (ρ.label S k) (ρ.label S k) : ℝ) : 𝕜) •
        ∑ j ∈ Finset.range (ρ.label S k),
          θ (blk (ρ.label S k)) j • (ρ.entry (blk (ρ.label S k)) j).d) = _
  rw [hblk_label k hk', qCoef_self h2, smul_smul, ← RCLike.ofReal_mul,
    div_mul_cancel₀ _ hsL.ne', smul_smul]

/-- **(low:four)**, first bound: `‖(P_n^A(x))_{n ∈ A}‖_4 ≤ ‖x‖` for every test family
(coefficient duality). -/
theorem sum_blockSup_pow_four_le {F : TestFamily 𝕜} (hF : F.Valid S) (y : Space 𝕜 S) :
    ∑ n ∈ F.A, F.blockSup S n y ^ 4 ≤ ‖y‖ ^ 4 := by
  sorry

/-- **(low:four)**, second bound: `‖(P_n^0(x))_n‖_4 ≤ ‖x‖` (data chosen independently at
finitely many labels, weak rule). -/
theorem sum_weakSup_pow_four_le (N : Finset ℕ) (y : Space 𝕜 S) :
    ∑ n ∈ N, weakSup S n y ^ 4 ≤ ‖y‖ ^ 4 := by
  sorry

/-- **(low:four)**, third bound: `‖(R_K(x))_K‖_4 ≤ ‖x‖` (independence of finitely many roots
and injectivity of the code). -/
theorem sum_rootSup_pow_four_le (N : Finset ℕ) (y : Space 𝕜 S) :
    ∑ K ∈ N, rootSup S K y ^ 4 ≤ ‖y‖ ^ 4 := by
  sorry

/-- **(low:upper)**: for finite vectors `x_1, …, x_k` in the unit ball with successive support
intervals, `‖∑_i x_i‖ ≤ 20 k^{3/4}`. -/
theorem norm_sum_successive_le {k : ℕ} (x : Fin k → ℕ →₀ 𝕜) (hx : ∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hs : SuccessiveSupports S x) :
    ‖ι 𝕜 S (∑ i, x i)‖ ≤ 20 * (k : ℝ) ^ (3 / 4 : ℝ) := by
  sorry

/-- **Pruning (Section 2.7)**: if the finite vector `y` is supported after level `l + 2`, some
atom with footprint after `l` evaluates on `y` with modulus at least `‖y‖ / 2` (delete the
retained entries, respectively children, starting at or before `l`; the loss is at most
`C_0 ‖y‖`, respectively `c_* ‖y‖`). -/
theorem exists_atom_footprint_after {y : ℕ →₀ 𝕜} {l : ℕ}
    (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) :
    ∃ a ∈ V 𝕜 S, l < a.J.lo ∧ ‖ι 𝕜 S y‖ / 2 ≤ ‖pair a.f y‖ := by
  sorry

end NormAttainment.Construction
