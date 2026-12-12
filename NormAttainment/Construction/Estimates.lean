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

open Filter Topology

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

/-- **Duality for `ℓ_p` with coefficients in `F₀`** (`1 < p`, `p'` the conjugate exponent): if
`|∑_l β_l a_l| ≤ B` for all `β` over `F₀` with `‖β‖_{p'} ≤ 1`, then `‖a‖_p ≤ B`. -/
theorem rpow_sum_le_of_dual_gen {p p' : ℝ} (hp : 1 < p) (hp' : 0 < p') (hpp : (p - 1) * p' = p)
    {s : Finset ℕ} {a : ℕ → 𝕜} {B : ℝ}
    (hB : ∀ β : ℕ → 𝕜, (∀ l, β l ∈ F₀ 𝕜 S) → ∑ l ∈ s, ‖β l‖ ^ p' ≤ 1 →
      ‖∑ l ∈ s, β l * a l‖ ≤ B) :
    (∑ l ∈ s, ‖a l‖ ^ p) ^ (1 / p) ≤ B := by
  have hp0 : 0 < p := by linarith
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (fun _ => zero_mem _) (by
    simp [Real.zero_rpow hp'.ne']))
  set N := (∑ l ∈ s, ‖a l‖ ^ p) ^ (1 / p) with hNdef
  by_contra hNB
  push Not at hNB
  have hN : 0 < N := lt_of_le_of_lt hB0 hNB
  have hsum0 : 0 ≤ ∑ l ∈ s, ‖a l‖ ^ p :=
    Finset.sum_nonneg fun l _ => Real.rpow_nonneg (norm_nonneg _) _
  have hNq : N ^ p = ∑ l ∈ s, ‖a l‖ ^ p := by
    rw [hNdef, one_div, Real.rpow_inv_rpow hsum0 hp0.ne']
  -- the dual vector
  let r : ℕ → ℝ := fun l => (‖a l‖ / N) ^ (p - 1)
  let γ : ℕ → 𝕜 := fun l => if a l = 0 then 0 else ((r l / ‖a l‖ : ℝ) : 𝕜) * (starRingEnd 𝕜) (a l)
  have hγa : ∀ l, γ l * a l = ((‖a l‖ ^ p / N ^ (p - 1) : ℝ) : 𝕜) := by
    intro l
    by_cases hl : a l = 0
    · simp [γ, hl, Real.zero_rpow hp0.ne']
    · have hpos : 0 < ‖a l‖ := norm_pos_iff.2 hl
      simp only [γ, hl, ite_false]
      rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      congr 1
      simp only [r]
      rw [Real.div_rpow (norm_nonneg _) hN.le, show p = (p - 1) + 1 by ring,
        Real.rpow_add hpos, Real.rpow_one, add_sub_cancel_right]
      field_simp
  have hγn : ∀ l, ‖γ l‖ ^ p' = ‖a l‖ ^ p / N ^ p := by
    intro l
    by_cases hl : a l = 0
    · simp [γ, hl, Real.zero_rpow hp0.ne', Real.zero_rpow hp'.ne']
    · have hpos : 0 < ‖a l‖ := norm_pos_iff.2 hl
      simp only [γ, hl, ite_false, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj]
      have hr0 : 0 ≤ r l := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hN.le) _
      rw [abs_of_nonneg (div_nonneg hr0 hpos.le), div_mul_cancel₀ _ hpos.ne']
      simp only [r]
      rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) hN.le), hpp,
        Real.div_rpow (norm_nonneg _) hN.le]
  have hsumγa : ∑ l ∈ s, γ l * a l = (N : 𝕜) := by
    simp only [hγa]
    rw [← RCLike.ofReal_sum, ← Finset.sum_div, ← hNq]
    congr 1
    rw [Real.rpow_sub hN, Real.rpow_one]
    field_simp
  have hsumγn : ∑ l ∈ s, ‖γ l‖ ^ p' = 1 := by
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
  have hcont1 : Continuous fun β : ℕ → 𝕜 => ∑ l ∈ s, ‖β l‖ ^ p' :=
    continuous_finsetSum _ fun l _ =>
      (continuous_apply l : Continuous fun β : ℕ → 𝕜 => β l).norm.rpow_const
        fun _ => Or.inr hp'.le
  have hcont2 : Continuous fun β : ℕ → 𝕜 => ‖∑ l ∈ s, β l * a l‖ :=
    (continuous_finsetSum _ fun l _ =>
      (continuous_apply l : Continuous fun β : ℕ → 𝕜 => β l).mul continuous_const).norm
  have hU : IsOpen {β : ℕ → 𝕜 | ∑ l ∈ s, ‖β l‖ ^ p' < 1 ∧ B < ‖∑ l ∈ s, β l * a l‖} :=
    (isOpen_lt hcont1 continuous_const).inter (isOpen_lt continuous_const hcont2)
  have hmem : (fun l => (c : 𝕜) * γ l) ∈
      {β : ℕ → 𝕜 | ∑ l ∈ s, ‖β l‖ ^ p' < 1 ∧ B < ‖∑ l ∈ s, β l * a l‖} := by
    constructor
    · simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hc0]
      simp_rw [Real.mul_rpow hc0 (norm_nonneg _)]
      rw [← Finset.mul_sum, hsumγn, mul_one]
      exact Real.rpow_lt_one hc0 hc1 hp'
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hsumγa, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg hc0 hN.le)]
      exact hcN
  have hdense : Dense {β : ℕ → 𝕜 | ∀ l, β l ∈ F₀ 𝕜 S} := by
    have := dense_pi (α := fun _ : ℕ => 𝕜) Set.univ fun l _ => dense_F₀ (𝕜 := 𝕜) S
    simpa [Set.pi] using this
  obtain ⟨β, hβF, hβU⟩ := hdense.exists_mem_open hU ⟨_, hmem⟩
  exact absurd (hB β hβF hβU.1.le) (not_le.2 hβU.2)

/-- **Duality for `ℓ_q`, `q = 32`, with coefficients in `F₀`**. -/
theorem rpow_sum_le_of_dual {s : Finset ℕ} {a : ℕ → 𝕜} {B : ℝ}
    (hB : ∀ β : ℕ → 𝕜, (∀ l, β l ∈ F₀ 𝕜 S) → ∑ l ∈ s, ‖β l‖ ^ qDual ≤ 1 →
      ‖∑ l ∈ s, β l * a l‖ ≤ B) :
    (∑ l ∈ s, ‖a l‖ ^ qExp) ^ (1 / qExp) ≤ B :=
  rpow_sum_le_of_dual_gen S (by norm_num [qExp]) qDual_pos (by norm_num [qExp, qDual]) hB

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

/-! ### The `ℓ_4` bounds (low:four) -/

/-- The weight `s_K` (strong rule) or `t_K` (weak rule). -/
def ruleWeight (strong : Bool) (K : ℕ) : ℝ := if strong then sL K else tL K

theorem ruleWeight_nonneg (strong : Bool) (K : ℕ) : 0 ≤ ruleWeight strong K := by
  unfold ruleWeight; split_ifs; exacts [sL_nonneg K, tL_nonneg K]

/-- The value `w_n Q_n(y)` of the block functional of a block test at label `n`, with the
weight of the rule `strong`. -/
def blockTestVal (strong : Bool) (B : BlockTest 𝕜) (n : ℕ) (y : Space 𝕜 S) : 𝕜 :=
  ((ruleWeight strong B.record.root * qCoef n B.r : ℝ) : 𝕜) *
    ∑ j ∈ B.R, B.θ j * toDual 𝕜 S (B.record.entry B.blk j).d y

theorem norm_blockTestVal (strong : Bool) (B : BlockTest 𝕜) (n : ℕ) (y : Space 𝕜 S) :
    ‖blockTestVal S strong B n y‖ = ruleWeight strong B.record.root * B.eval S n y := by
  rw [blockTestVal, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (mul_nonneg (ruleWeight_nonneg _ _) (qCoef_nonneg _ _)), BlockTest.eval,
    mul_assoc]

/-- **Record atoms with free data**: for block tests `B n` at the labels `n ∈ A` (all blocks of
one root from the same record under the strong rule) and coefficients `β` over `F₀` in the unit
ball of `ℓ_{4/3}`, `|∑_n β_n w_n Q_n(y)| ≤ ‖y‖`, since `∑_n β_n w_n Q_n` is a record atom (with
assigned interval and footprint starting at `t₀`). -/
theorem norm_sum_blockTestVal_le (strong : Bool) (A : Finset ℕ) (B : ℕ → BlockTest 𝕜)
    (hB : ∀ n ∈ A, (B n).Valid S n)
    (hstrong : strong = true → ∀ n ∈ A, ∀ n' ∈ A,
      (B n).record.root = (B n').record.root → (B n).record = (B n').record)
    (β : ℕ → 𝕜) (hβF : ∀ n, β n ∈ F₀ 𝕜 S) (hβ : ∑ n ∈ A, ‖β n‖ ^ (4 / 3 : ℝ) ≤ 1)
    (y : Space 𝕜 S) :
    ‖∑ n ∈ A, β n * blockTestVal S strong (B n) n y‖ ≤ ‖y‖ := by
  classical
  let D : RecordAtomData 𝕜 :=
    { strong := strong, A := A, record := fun n => (B n).record, blk := fun n => (B n).blk,
      r := fun n => (B n).r, R := fun n => (B n).R, θ := fun n => (B n).θ, α := β }
  have hD : D.Valid S (V 𝕜 S) :=
    { record_valid := fun n hn => (hB n hn).record_valid
      blk_lt := fun n hn => (hB n hn).blk_lt
      label_eq := fun n hn => (hB n hn).label_eq
      strong_rule := hstrong
      r_pos := fun n hn => (hB n hn).r_pos
      r_le := fun n hn => (hB n hn).r_le
      R_sub := fun n hn => (hB n hn).R_sub
      card_R := fun n hn => (hB n hn).card_R
      θ_sign := fun n hn => (hB n hn).θ_sign
      α_mem := fun n _ => hβF n
      α_norm := hβ }
  have hentry_mem : ∀ n ∈ A, ∀ j ∈ (B n).R,
      (B n).record.entry (B n).blk j ∈ (B n).record.entries := fun n hn j hj =>
    Record.entry_mem_entries
      (by rw [(hB n hn).record_valid.length_blocks]; exact (hB n hn).blk_lt)
      (by
        rw [(hB n hn).record_valid.length_block _ (hB n hn).blk_lt, (hB n hn).label_eq]
        exact Finset.mem_range.1 ((hB n hn).R_sub hj))
  set hi := S.t₀ + ∑ n ∈ A, ((B n).record.entries.map fun e => e.I.hi).sum
  let I : LevelInterval := ⟨S.t₀, hi, Nat.le_add_right _ _⟩
  have hsub : ∀ n ∈ A, ∀ e ∈ (B n).record.entries, e.I ⊆ I := fun n hn e he => by
    refine ⟨((hB n hn).record_valid.entry_valid e he).t₀_le, ?_⟩
    have h1 := List.le_sum_of_mem
      (List.mem_map.2 ⟨e, he, rfl⟩ : e.I.hi ∈ (B n).record.entries.map fun e => e.I.hi)
    have h2 := Finset.single_le_sum
      (f := fun n => ((B n).record.entries.map fun e => e.I.hi).sum)
      (fun _ _ => Nat.zero_le _) hn
    show e.I.hi ≤ S.t₀ + _
    omega
  have hI : D.Admissible S I I :=
    { J_sub := LevelInterval.subset_refl _
      t₀_le := le_rfl
      entry_sub := fun n hn j hj => hsub n hn _ (hentry_mem n hn j hj)
      footprint_sub := fun n hn j hj k hk => by
        have he := hentry_mem n hn j hj
        have hv := (hB n hn).record_valid.entry_valid _ he
        have hb := basic_of_mem_V S _ (hv.atom_mem k hk)
        exact LevelInterval.subset_trans (LevelInterval.subset_trans hb.J_sub (hv.atom_I k hk))
          (hsub n hn _ he)
      lo_le_tauN := fun n hn => by
        have hl : IsLabel S.t₀ n := by
          rw [← (hB n hn).label_eq]
          exact ((hB n hn).record_valid.isBlockLabel_label _).isLabel
        have := hl.two_t₀_le_tauN
        show S.t₀ ≤ tauN n
        omega }
  have ha : (⟨D.f, I, I⟩ : Atom 𝕜) ∈ V 𝕜 S := recordAtoms_V_subset ⟨D, hD, rfl, hI⟩
  have h1 : ‖toDual 𝕜 S D.f y‖ ≤ ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_toDual_le_one (a := ⟨D.f, I, I⟩) ha))
  have h2 : toDual 𝕜 S D.f y = ∑ n ∈ A, β n * blockTestVal S strong (B n) n y := by
    show toDual 𝕜 S (∑ n ∈ A, (β n * ((ruleWeight strong (B n).record.root : ℝ) : 𝕜)) •
      (((qCoef n (B n).r : ℝ) : 𝕜) •
        ∑ j ∈ (B n).R, (B n).θ j • ((B n).record.entry (B n).blk j).d)) y = _
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, blockTestVal]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  rw [← h2]
  exact h1

/-- The `ℓ_4` bound for fixed block tests (coefficient duality with the record atoms). -/
theorem sum_norm_blockTestVal_pow_four_le (strong : Bool) (A : Finset ℕ)
    (B : ℕ → BlockTest 𝕜) (hB : ∀ n ∈ A, (B n).Valid S n)
    (hstrong : strong = true → ∀ n ∈ A, ∀ n' ∈ A,
      (B n).record.root = (B n').record.root → (B n).record = (B n').record)
    (y : Space 𝕜 S) :
    ∑ n ∈ A, ‖blockTestVal S strong (B n) n y‖ ^ 4 ≤ ‖y‖ ^ 4 := by
  have h := rpow_sum_le_of_dual_gen S (p := 4) (p' := 4 / 3) (by norm_num) (by norm_num)
    (by norm_num) fun β hβF hβ => norm_sum_blockTestVal_le S strong A B hB hstrong β hβF hβ y
  have hs0 : 0 ≤ ∑ n ∈ A, ‖blockTestVal S strong (B n) n y‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hs0 _) h 4
  rw [← Real.rpow_natCast ((∑ n ∈ A, _) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hs0,
    show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have e4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x => by
    rw [← Real.rpow_natCast]; norm_num
  simp only [e4] at hpow
  exact hpow

/-- The same bound for block tests indexed by a finite set with injective labels. -/
theorem sum_norm_blockTestVal_pow_four_le' {ι : Type*} (strong : Bool) (A : Finset ι)
    (lab : ι → ℕ) (hlab : Set.InjOn lab A) (B : ι → BlockTest 𝕜)
    (hB : ∀ i ∈ A, (B i).Valid S (lab i))
    (hstrong : strong = true → ∀ i ∈ A, ∀ i' ∈ A,
      (B i).record.root = (B i').record.root → (B i).record = (B i').record)
    (y : Space 𝕜 S) :
    ∑ i ∈ A, ‖blockTestVal S strong (B i) (lab i) y‖ ^ 4 ≤ ‖y‖ ^ 4 := by
  classical
  by_cases hι : Nonempty ι
  · let inv : ℕ → ι := Function.invFunOn lab A
    have hinv : ∀ i ∈ A, inv (lab i) = i := fun i hi => hlab.leftInvOn_invFunOn hi
    have hinvmem : ∀ n ∈ A.image lab, inv n ∈ A ∧ lab (inv n) = n := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
      rw [hinv i hi]
      exact ⟨hi, rfl⟩
    have h := sum_norm_blockTestVal_pow_four_le S strong (A.image lab) (fun n => B (inv n))
      (fun n hn => by have := hB _ (hinvmem n hn).1; rwa [(hinvmem n hn).2] at this)
      (fun hs n hn n' hn' hr => hstrong hs _ (hinvmem n hn).1 _ (hinvmem n' hn').1 hr) y
    have e : ∑ i ∈ A, ‖blockTestVal S strong (B (inv (lab i))) (lab i) y‖ ^ 4 =
        ∑ i ∈ A, ‖blockTestVal S strong (B i) (lab i) y‖ ^ 4 :=
      Finset.sum_congr rfl fun i hi => by rw [hinv i hi]
    rw [Finset.sum_image hlab, e] at h
    exact h
  · have : A = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => hι ⟨i⟩
    rw [this, Finset.sum_empty]
    positivity

/-- Suprema and `ℓ_4` sums: if all finite choices `t_i` (with `Pr i t_i`) satisfy
`∑_i g_i(t_i)^4 ≤ M`, then `∑_i (sup_t g_i(t))^4 ≤ M` (empty suprema are `0`). -/
theorem sum_iSup_pow_four_le {ι T : Type*} (A : Finset ι) (Pr : ι → T → Prop)
    (g : ι → T → ℝ) (hg : ∀ i t, 0 ≤ g i t) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ A' ⊆ A, ∀ t : ι → T, (∀ i ∈ A', Pr i (t i)) → ∑ i ∈ A', g i (t i) ^ 4 ≤ M) :
    ∑ i ∈ A, (⨆ t : {t : T // Pr i t}, g i t.1) ^ 4 ≤ M := by
  classical
  set P : ι → ℝ := fun i => ⨆ t : {t : T // Pr i t}, g i t.1 with hP
  have hP0 : ∀ i, 0 ≤ P i := fun i => Real.iSup_nonneg fun t => hg i t.1
  have key : ∀ c : ℝ, 0 ≤ c → c < 1 → c ^ 4 * ∑ i ∈ A, P i ^ 4 ≤ M := by
    intro c hc0 hc1
    set A' := A.filter fun i => 0 < P i with hA'
    have hex : ∀ i ∈ A', ∃ t : T, Pr i t ∧ c * P i < g i t := by
      intro i hi
      have hPi : 0 < P i := (Finset.mem_filter.1 hi).2
      by_cases hne : Nonempty {t : T // Pr i t}
      · have hlt : c * P i < ⨆ t : {t : T // Pr i t}, g i t.1 := by
          have : c * P i < P i := by nlinarith
          exact this
        obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hlt
        exact ⟨t.1, t.2, ht⟩
      · rw [not_nonempty_iff] at hne
        have h0 : P i = 0 := Real.iSup_of_isEmpty _
        exact absurd h0 hPi.ne'
    have hsum : c ^ 4 * ∑ i ∈ A, P i ^ 4 = ∑ i ∈ A', (c * P i) ^ 4 := by
      rw [Finset.mul_sum, hA', Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · ring
      · rw [le_antisymm (not_lt.1 h) (hP0 i)]; ring
    rw [hsum]
    by_cases hT : Nonempty T
    · choose! t ht using hex
      calc ∑ i ∈ A', (c * P i) ^ 4 ≤ ∑ i ∈ A', g i (t i) ^ 4 :=
            Finset.sum_le_sum fun i hi =>
              pow_le_pow_left₀ (mul_nonneg hc0 (hP0 i)) (ht i hi).2.le 4
        _ ≤ M := hM A' (Finset.filter_subset _ _) t fun i hi => (ht i hi).1
    · have hA'e : A' = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        hT (let ⟨t, _⟩ := hex i hi; ⟨t⟩)
      rw [hA'e, Finset.sum_empty]
      exact hM0
  have hc : Continuous fun c : ℝ => c ^ 4 * ∑ i ∈ A, P i ^ 4 :=
    (continuous_pow 4).mul continuous_const
  have ht := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [one_pow, one_mul] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with c hc
  exact key c hc.1.le hc.2

/-- **(low:four)**, first bound: `‖(P_n^A(x))_{n ∈ A}‖_4 ≤ ‖x‖` for every test family
(coefficient duality). -/
theorem sum_blockSup_pow_four_le {F : TestFamily 𝕜} (hF : F.Valid S) (y : Space 𝕜 S) :
    ∑ n ∈ F.A, F.blockSup S n y ^ 4 ≤ ‖y‖ ^ 4 := by
  have hw : ∀ n, 0 ≤ F.weight n := fun n => by
    unfold TestFamily.weight; split_ifs; exacts [sL_nonneg _, tL_nonneg _]
  have hM : ∀ A' ⊆ F.A, ∀ B : ℕ → BlockTest 𝕜,
      (∀ n ∈ A', (B n).Valid S n ∧ (B n).record = F.record n ∧ (B n).blk = F.blk n) →
      ∑ n ∈ A', (F.weight n * (B n).eval S n y) ^ 4 ≤ ‖y‖ ^ 4 := by
    intro A' hA' B hB
    have h := sum_norm_blockTestVal_pow_four_le S F.strong A' B (fun n hn => (hB n hn).1)
      (fun hs n hn n' hn' hroot => by
        rw [(hB n hn).2.1, (hB n' hn').2.1] at hroot ⊢
        exact hF.strong_rule hs n (hA' hn) n' (hA' hn') hroot) y
    refine (Finset.sum_congr rfl fun n hn => ?_).trans_le h
    rw [norm_blockTestVal, (hB n hn).2.1]
    rfl
  exact sum_iSup_pow_four_le (T := BlockTest 𝕜) F.A
    (fun n (B : BlockTest 𝕜) => B.Valid S n ∧ B.record = F.record n ∧ B.blk = F.blk n)
    (fun n (B : BlockTest 𝕜) => F.weight n * B.eval S n y)
    (fun n B => mul_nonneg (hw n) (mul_nonneg (qCoef_nonneg _ _) (norm_nonneg _)))
    (by positivity) hM

/-- **(low:four)**, second bound: `‖(P_n^0(x))_n‖_4 ≤ ‖x‖` (data chosen independently at
finitely many labels, weak rule). -/
theorem sum_weakSup_pow_four_le (N : Finset ℕ) (y : Space 𝕜 S) :
    ∑ n ∈ N, weakSup S n y ^ 4 ≤ ‖y‖ ^ 4 := by
  have hM : ∀ A' ⊆ N, ∀ B : ℕ → BlockTest 𝕜, (∀ n ∈ A', (B n).Valid S n) →
      ∑ n ∈ A', (tL (B n).record.root * (B n).eval S n y) ^ 4 ≤ ‖y‖ ^ 4 := by
    intro A' _ B hB
    refine (Finset.sum_congr rfl fun n _ => ?_).trans_le
      (sum_norm_blockTestVal_pow_four_le S false A' B hB
        (fun h => absurd h Bool.false_ne_true) y)
    rw [norm_blockTestVal]
    rfl
  exact sum_iSup_pow_four_le (T := BlockTest 𝕜) N (fun n (B : BlockTest 𝕜) => B.Valid S n)
    (fun n (B : BlockTest 𝕜) => tL B.record.root * B.eval S n y)
    (fun n B => mul_nonneg (tL_nonneg _) (mul_nonneg (qCoef_nonneg _ _) (norm_nonneg _)))
    (by positivity) hM

/-- **(low:four)**, third bound: `‖(R_K(x))_K‖_4 ≤ ‖x‖` (independence of finitely many roots
and injectivity of the code). -/
theorem sum_rootSup_pow_four_le (N : Finset ℕ) (y : Space 𝕜 S) :
    ∑ K ∈ N, rootSup S K y ^ 4 ≤ ‖y‖ ^ 4 := by
  classical
  have hT : ∀ a ∈ V 𝕜 S, ∀ j, a.f j ∈ F₀ 𝕜 S := fun a ha j => (basic_of_mem_V S a ha).mem j
  have hM : ∀ N' ⊆ N, ∀ ρ : ℕ → Record 𝕜,
      (∀ K ∈ N', (ρ K).Valid S (V 𝕜 S) ∧ (ρ K).root = K) →
      ∑ K ∈ N', ((∑ k ∈ Finset.range K, recordBlockSup S (ρ K) k y ^ 4) ^ (1 / 4 : ℝ)) ^ 4 ≤
        ‖y‖ ^ 4 := by
    intro N' _ ρ hρ
    have hg4 : ∀ K,
        ((∑ k ∈ Finset.range K, recordBlockSup S (ρ K) k y ^ 4) ^ (1 / 4 : ℝ)) ^ 4 =
          ∑ k ∈ Finset.range K, recordBlockSup S (ρ K) k y ^ 4 := fun K => by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun k _ => by positivity) (by norm_num)
    simp only [hg4]
    have hsig : ∑ K ∈ N', ∑ k ∈ Finset.range K, recordBlockSup S (ρ K) k y ^ 4 =
        ∑ x ∈ N'.sigma (fun K => Finset.range K), recordBlockSup S (ρ x.1) x.2 y ^ 4 :=
      (Finset.sum_sigma N' (fun K => Finset.range K)
        (fun x => recordBlockSup S (ρ x.1) x.2 y ^ 4)).symm
    rw [hsig]
    have hM' : ∀ A'' ⊆ N'.sigma (fun K => Finset.range K), ∀ B : (Σ _ : ℕ, ℕ) → BlockTest 𝕜,
        (∀ x ∈ A'', (B x).Valid S ((ρ x.1).label S x.2) ∧ (B x).record = ρ x.1 ∧
          (B x).blk = x.2) →
        ∑ x ∈ A'', (sL (ρ x.1).root * (B x).eval S ((ρ x.1).label S x.2) y) ^ 4 ≤
          ‖y‖ ^ 4 := by
      intro A'' hA'' B hB
      have hmem : ∀ x ∈ A'', x.1 ∈ N' ∧ x.2 < x.1 := fun x hx => by
        have := hA'' hx
        rw [Finset.mem_sigma, Finset.mem_range] at this
        exact this
      have hroot : ∀ x ∈ A'', (ρ x.1).root = x.1 := fun x hx => (hρ x.1 (hmem x hx).1).2
      have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => (ρ x.1).label S x.2) A'' := by
        intro x hx x' hx' h
        simp only at h
        have h1 : x.1 = x'.1 := by
          have e1 := (hρ x.1 (hmem x hx).1).1.rootOf_label hT x.2
          have e2 := (hρ x'.1 (hmem x' hx').1).1.rootOf_label hT x'.2
          rw [h, e2, hroot x' hx', hroot x hx] at e1
          exact e1.symm
        have h2 : x.2 = x'.2 := by
          have hv := (hρ x.1 (hmem x hx).1).1
          have hx2 : x.2 ∈ Set.Iio (ρ x.1).root := by
            rw [hroot x hx]; exact (hmem x hx).2
          have hx2' : x'.2 ∈ Set.Iio (ρ x.1).root := by
            rw [hroot x hx, h1]; exact (hmem x' hx').2
          rw [← h1] at h
          exact hv.label_strictMonoOn.injOn hx2 hx2' h
        exact Sigma.ext h1 (heq_of_eq h2)
      have hstrong : true = true → ∀ x ∈ A'', ∀ x' ∈ A'',
          (B x).record.root = (B x').record.root → (B x).record = (B x').record := by
        intro _ x hx x' hx' hr
        rw [(hB x hx).2.1, (hB x' hx').2.1] at hr ⊢
        rw [hroot x hx, hroot x' hx'] at hr
        rw [hr]
      have h := sum_norm_blockTestVal_pow_four_le' S true A''
        (fun x => (ρ x.1).label S x.2) hinj B (fun x hx => (hB x hx).1) hstrong y
      refine (Finset.sum_congr rfl fun x hx => ?_).trans_le h
      rw [norm_blockTestVal, (hB x hx).2.1]
      rfl
    exact sum_iSup_pow_four_le (T := BlockTest 𝕜) (N'.sigma fun K => Finset.range K)
      (fun x (B : BlockTest 𝕜) => B.Valid S ((ρ x.1).label S x.2) ∧ B.record = ρ x.1 ∧
        B.blk = x.2)
      (fun x (B : BlockTest 𝕜) => sL (ρ x.1).root * B.eval S ((ρ x.1).label S x.2) y)
      (fun x B => mul_nonneg (sL_nonneg _) (mul_nonneg (qCoef_nonneg _ _) (norm_nonneg _)))
      (by positivity) hM'
  exact sum_iSup_pow_four_le (T := Record 𝕜) N
    (fun K (ρ : Record 𝕜) => ρ.Valid S (V 𝕜 S) ∧ ρ.root = K)
    (fun K (ρ : Record 𝕜) => (∑ k ∈ Finset.range K, recordBlockSup S ρ k y ^ 4) ^ (1 / 4 : ℝ))
    (fun K ρ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ => by positivity) _)
    (by positivity) hM

/-- **(low:upper)**: for finite vectors `x_1, …, x_k` in the unit ball with successive support
intervals, `‖∑_i x_i‖ ≤ 20 k^{3/4}`. -/
theorem norm_sum_successive_le {k : ℕ} (x : Fin k → ℕ →₀ 𝕜) (hx : ∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hs : SuccessiveSupports S x) :
    ‖ι 𝕜 S (∑ i, x i)‖ ≤ 20 * (k : ℝ) ^ (3 / 4 : ℝ) := by
  sorry

/-! ### Pruning (Section 2.7) -/

/-- The functional of an entry over `V` has modulus at most `‖x‖` on `x`. -/
theorem Entry.Valid.norm_pair_d_le_norm_ι {e : Entry 𝕜} (he : e.Valid S (V 𝕜 S))
    (x : ℕ →₀ 𝕜) : ‖pair e.d x‖ ≤ ‖ι 𝕜 S x‖ := by
  rw [Entry.pair_d, Fin.sum_univ_two]
  have hk : ∀ k, ‖e.coef k * pair (e.atom k).f x‖ ≤ ‖e.coef k‖ * ‖ι 𝕜 S x‖ := fun k => by
    by_cases hk : e.coef k = 0
    · simp [hk]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_pair_le_norm_ι (he.atom_mem k hk) x) (norm_nonneg _)
  calc _ ≤ ‖e.coef 0 * pair (e.atom 0).f x‖ + ‖e.coef 1 * pair (e.atom 1).f x‖ :=
        norm_add_le _ _
    _ ≤ ‖e.coef 0‖ * ‖ι 𝕜 S x‖ + ‖e.coef 1‖ * ‖ι 𝕜 S x‖ := add_le_add (hk 0) (hk 1)
    _ = (‖e.coef 0‖ + ‖e.coef 1‖) * ‖ι 𝕜 S x‖ := by ring
    _ ≤ 1 * ‖ι 𝕜 S x‖ := mul_le_mul_of_nonneg_right he.coef_norm (norm_nonneg _)
    _ = ‖ι 𝕜 S x‖ := one_mul _

/-- A functional supported in the coordinates of levels at most `l + 2` vanishes on vectors
supported after level `l + 2`. -/
theorem pair_eq_zero_of_lev_le {f y : ℕ →₀ 𝕜} {l : ℕ}
    (hf : ∀ j ∈ f.support, lev S.t₀ j ≤ l + 2) (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) :
    pair f y = 0 :=
  pair_eq_zero_of_disjoint f y (Finset.disjoint_left.2 fun j hjf hjy => by
    have := hf j hjf; have := hy j hjy; omega)

/-- An atom supported in the coordinates of an interval ending by `l + 2` vanishes on vectors
supported after level `l + 2`. -/
theorem pair_eq_zero_of_hi_le {f y : ℕ →₀ 𝕜} {l : ℕ} {J : LevelInterval}
    (hf : f.support ⊆ J.coords S.t₀) (hJ : J.hi ≤ l + 2)
    (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) : pair f y = 0 :=
  pair_eq_zero_of_lev_le S (fun j hj => by
    have := (LevelInterval.mem_def.1 (LevelInterval.mem_coords.1 (hf hj))).2; omega) hy

/-- **Pruning a record atom**: deleting the retained entries whose interval starts at or before
`l` costs at most `2 · 10^{-9} ‖y‖` on `y` supported after level `l + 2` (entries ending by `l`
vanish on `y`, at most one crossing entry per label (in fact per record, since the entry intervals
of a record are strictly successive), and `∑_n s_{K(n)} / D_n ≤ 2 · 10^{-9}`). -/
theorem exists_prune_record {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S))
    {I J : LevelInterval} (hIJ : D.Admissible S I J) {y : ℕ →₀ 𝕜} {l : ℕ}
    (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) (hl : l < I.hi) :
    ∃ a ∈ V 𝕜 S, l < a.J.lo ∧ ‖pair D.f y‖ - 2 / 10 ^ 9 * ‖ι 𝕜 S y‖ ≤ ‖pair a.f y‖ := by
  classical
  let D' : RecordAtomData 𝕜 :=
    { D with R := fun n => (D.R n).filter fun j => l < (D.entry n j).I.lo }
  have hD' : D'.Valid S (V 𝕜 S) :=
    { record_valid := hD.record_valid
      blk_lt := hD.blk_lt
      label_eq := hD.label_eq
      strong_rule := hD.strong_rule
      r_pos := hD.r_pos
      r_le := hD.r_le
      R_sub := fun n hn => (Finset.filter_subset _ _).trans (hD.R_sub n hn)
      card_R := fun n hn => (Finset.card_filter_le _ _).trans (hD.card_R n hn)
      θ_sign := fun n hn j hj => hD.θ_sign n hn j (Finset.mem_filter.1 hj).1
      α_mem := hD.α_mem
      α_norm := hD.α_norm }
  let J' : LevelInterval := ⟨max (l + 1) I.lo, I.hi, max_le (by omega) I.lo_le_hi⟩
  have hJ' : D'.Admissible S I J' :=
    { J_sub := ⟨le_max_right _ _, le_rfl⟩
      t₀_le := hIJ.t₀_le
      entry_sub := fun n hn j hj => hIJ.entry_sub n hn j (Finset.mem_filter.1 hj).1
      footprint_sub := fun n hn j hj k hk => by
        show ((D.entry n j).atom k).J ⊆ J'
        obtain ⟨hjR, hjl⟩ := Finset.mem_filter.1 hj
        have hv := hD.entry_valid_of_mem hn hjR
        have hb := basic_of_mem_V S _ (hv.atom_mem k hk)
        have h1 := hIJ.footprint_sub n hn j hjR k hk
        have h2 := hb.J_sub
        have h3 := hv.atom_I k hk
        have h4 := hIJ.J_sub
        rw [LevelInterval.subset_def] at h1 h2 h3 h4 ⊢
        refine ⟨max_le ?_ ?_, ?_⟩
        · show l + 1 ≤ _
          have : l < (D.entry n j).I.lo := hjl
          omega
        · omega
        · show _ ≤ I.hi
          omega
      lo_le_tauN := hIJ.lo_le_tauN }
  refine ⟨⟨D'.f, I, J'⟩, recordAtoms_V_subset ⟨D', hD', rfl, hJ'⟩,
    lt_of_lt_of_le (Nat.lt_succ_self l) (le_max_left _ _), ?_⟩
  -- the deleted entries
  have hdiff : pair D.f y - pair D'.f y = ∑ n ∈ D.A, D.α n * (D.weight n : 𝕜) *
      (((qCoef n (D.r n) : ℝ) : 𝕜) * ∑ j ∈ (D.R n).filter (fun j => ¬ l < (D.entry n j).I.lo),
        D.θ n j * pair (D.entry n j).d y) := by
    rw [D.pair_f, D'.pair_f, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [D.pair_Q, D'.pair_Q]
    show _ - D.α n * (D.weight n : 𝕜) * (((qCoef n (D.r n) : ℝ) : 𝕜) *
      ∑ j ∈ (D.R n).filter (fun j => l < (D.entry n j).I.lo),
        D.θ n j * pair (D.entry n j).d y) = _
    rw [← Finset.sum_filter_add_sum_filter_not (D.R n) (fun j => l < (D.entry n j).I.lo)]
    ring
  -- at most one deleted entry per label is nonzero on `y`
  have hblock : ∀ n ∈ D.A, ‖∑ j ∈ (D.R n).filter (fun j => ¬ l < (D.entry n j).I.lo),
      D.θ n j * pair (D.entry n j).d y‖ ≤ ‖ι 𝕜 S y‖ := by
    intro n hn
    set s' := (D.R n).filter (fun j => ¬ l < (D.entry n j).I.lo)
    have hterm : ∀ j ∈ s', ‖D.θ n j * pair (D.entry n j).d y‖ ≤
        if (D.entry n j).I.Meets (LevelInterval.single (l + 1)) then ‖ι 𝕜 S y‖ else 0 := by
      intro j hj
      obtain ⟨hjR, _⟩ := Finset.mem_filter.1 hj
      have hv := hD.entry_valid_of_mem hn hjR
      split_ifs with hm
      · rw [norm_mul, hD.norm_θ hn hjR, one_mul]; exact hv.norm_pair_d_le_norm_ι S y
      · have hhi : (D.entry n j).I.hi ≤ l := by
          simp only [LevelInterval.Meets, LevelInterval.single] at hm
          omega
        have hsupp : (D.entry n j).d.support ⊆ (D.entry n j).I.coords S.t₀ := by
          intro i hi
          by_contra hcon
          exact Finsupp.mem_support_iff.1 hi
            (hv.d_apply_eq_zero (fun b hb _ hj => (basic_of_mem_V S b hb).support_I hj) hcon)
        rw [pair_eq_zero_of_hi_le S hsupp (by omega) hy, mul_zero, norm_zero]
    have hcard := LevelInterval.card_filter_meets_le (s := s') (I := fun j => (D.entry n j).I)
      (fun j _ j' hj' hjj' => hD.precedes hn hjj'
        (Finset.mem_range.1 (hD.R_sub n hn (Finset.mem_filter.1 hj').1)))
      (LevelInterval.single (l + 1))
    have hcard1 : (s'.filter fun j => (D.entry n j).I.Meets (LevelInterval.single (l + 1))).card
        ≤ 1 := by
      simpa [LevelInterval.single] using hcard
    calc _ ≤ ∑ j ∈ s', ‖D.θ n j * pair (D.entry n j).d y‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ s', if (D.entry n j).I.Meets (LevelInterval.single (l + 1)) then
            ‖ι 𝕜 S y‖ else 0 := Finset.sum_le_sum hterm
      _ = (s'.filter fun j => (D.entry n j).I.Meets (LevelInterval.single (l + 1))).card *
            ‖ι 𝕜 S y‖ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ‖ι 𝕜 S y‖ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (norm_nonneg _)
      _ = ‖ι 𝕜 S y‖ := one_mul _
  have hlabels : ∀ n ∈ D.A, IsLabel S.t₀ n := fun n hn => (hD.isBlockLabel hn).isLabel
  have hroots : ∀ n ∈ D.A, IsLabel S.t₀ (D.record n).root ∧ (D.record n).root < n :=
    fun n hn => ⟨(hD.isRoot hn).isLabel, hD.root_lt hn⟩
  have hloss : ‖pair D.f y - pair D'.f y‖ ≤ 2 / 10 ^ 9 * ‖ι 𝕜 S y‖ := by
    rw [hdiff]
    calc _ ≤ ∑ n ∈ D.A, ‖D.α n * (D.weight n : 𝕜) * (((qCoef n (D.r n) : ℝ) : 𝕜) *
          ∑ j ∈ (D.R n).filter (fun j => ¬ l < (D.entry n j).I.lo),
            D.θ n j * pair (D.entry n j).d y)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ D.A, sL (D.record n).root / DN n * ‖ι 𝕜 S y‖ := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (D.weight_nonneg n), abs_of_nonneg (qCoef_nonneg _ _)]
          have h1 := hD.norm_α_le_one hn
          have h2 := D.weight_le_sL n
          have h3 := qCoef_le_inv_DN (hD.r_pos n hn) (hlabels n hn).pN_nonneg
          have h4 := hblock n hn
          calc _ ≤ 1 * sL (D.record n).root * ((DN n)⁻¹ * ‖ι 𝕜 S y‖) :=
                mul_le_mul (mul_le_mul h1 h2 (D.weight_nonneg n) zero_le_one)
                  (mul_le_mul h3 h4 (norm_nonneg _) (inv_nonneg.2 (DN_pos n).le))
                  (mul_nonneg (qCoef_nonneg _ _) (norm_nonneg _))
                  (by rw [one_mul]; exact sL_nonneg _)
            _ = sL (D.record n).root / DN n * ‖ι 𝕜 S y‖ := by ring
      _ = (∑ n ∈ D.A, sL (D.record n).root / DN n) * ‖ι 𝕜 S y‖ := by rw [Finset.sum_mul]
      _ ≤ 2 / 10 ^ 9 * ‖ι 𝕜 S y‖ :=
          mul_le_mul_of_nonneg_right
            (sum_sL_div_DN_le D.A (fun n => (D.record n).root) hlabels hroots) (norm_nonneg _)
  have := norm_sub_norm_le (pair D.f y) (pair D'.f y)
  show _ ≤ ‖pair D'.f y‖
  linarith

/-- **Pruning a group atom**: deleting the children whose footprint starts at or before `l`
costs at most `c_* ‖y‖` on `y` supported after level `l + 2` (children with footprint ending by
`l` vanish on `y`, and at most one footprint crosses). -/
theorem exists_prune_group {G : GroupAtomData 𝕜} (hG : G.Valid S (V 𝕜 S))
    {I J : LevelInterval} (hIJ : G.Admissible S I J) {y : ℕ →₀ 𝕜} {l : ℕ}
    (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) (hl : l < I.hi) :
    ∃ a ∈ V 𝕜 S, l < a.J.lo ∧ ‖pair G.f y‖ - cStar * ‖ι 𝕜 S y‖ ≤ ‖pair a.f y‖ := by
  classical
  let G' : GroupAtomData 𝕜 := { G with s := G.s.filter fun i => l < (G.ch i).J.lo }
  have hG' : G'.Valid S (V 𝕜 S) :=
    { ch_mem := fun i hi => hG.ch_mem i (Finset.mem_filter.1 hi).1
      α_mem := fun i hi => hG.α_mem i (Finset.mem_filter.1 hi).1
      α_ne := fun i hi => hG.α_ne i (Finset.mem_filter.1 hi).1
      α_norm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _) hG.α_norm
      successive := fun i hi i' hi' h =>
        hG.successive i (Finset.mem_filter.1 hi).1 i' (Finset.mem_filter.1 hi').1 h }
  let J' : LevelInterval := ⟨max (l + 1) I.lo, I.hi, max_le (by omega) I.lo_le_hi⟩
  have hJ' : G'.Admissible S I J' :=
    { J_sub := ⟨le_max_right _ _, le_rfl⟩
      t₀_le := hIJ.t₀_le
      footprint_sub := fun i hi => by
        show (G.ch i).J ⊆ J'
        obtain ⟨his, hil⟩ := Finset.mem_filter.1 hi
        have h1 := hIJ.footprint_sub i his
        have h4 := hIJ.J_sub
        rw [LevelInterval.subset_def] at h1 h4 ⊢
        refine ⟨max_le ?_ ?_, ?_⟩
        · show l + 1 ≤ _
          have : l < (G.ch i).J.lo := hil
          omega
        · omega
        · show _ ≤ I.hi
          omega
      left := fun i hi => hIJ.left i (Finset.mem_filter.1 hi).1 }
  refine ⟨⟨G'.f, I, J'⟩, groupAtoms_V_subset ⟨G', hG', rfl, hJ'⟩,
    lt_of_lt_of_le (Nat.lt_succ_self l) (le_max_left _ _), ?_⟩
  set s' := G.s.filter (fun i => ¬ l < (G.ch i).J.lo)
  have hdiff : pair G.f y - pair G'.f y =
      ((cStar : ℝ) : 𝕜) * ∑ i ∈ s', G.α i * pair (G.ch i).f y := by
    rw [G.pair_f, G'.pair_f]
    show _ - ((cStar : ℝ) : 𝕜) * ∑ i ∈ G.s.filter (fun i => l < (G.ch i).J.lo),
      G.α i * pair (G.ch i).f y = _
    rw [← Finset.sum_filter_add_sum_filter_not G.s (fun i => l < (G.ch i).J.lo)]
    ring
  have hterm : ∀ i ∈ s', ‖G.α i * pair (G.ch i).f y‖ ≤
      if (G.ch i).J.Meets (LevelInterval.single (l + 1)) then ‖ι 𝕜 S y‖ else 0 := by
    intro i hi
    obtain ⟨his, _⟩ := Finset.mem_filter.1 hi
    have hb := basic_of_mem_V S _ (hG.ch_mem i his)
    split_ifs with hm
    · rw [norm_mul]
      exact (mul_le_mul (hG.norm_α_le_one his) (norm_pair_le_norm_ι (hG.ch_mem i his) y)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hhi : (G.ch i).J.hi ≤ l := by
        simp only [LevelInterval.Meets, LevelInterval.single] at hm
        omega
      rw [pair_eq_zero_of_hi_le S hb.support_subset (by omega) hy, mul_zero, norm_zero]
  have hcard := LevelInterval.card_filter_meets_le (s := s') (I := fun i => (G.ch i).J)
    (fun i hi i' hi' hii' =>
      hG.successive i (Finset.mem_filter.1 hi).1 i' (Finset.mem_filter.1 hi').1 hii')
    (LevelInterval.single (l + 1))
  have hcard1 : (s'.filter fun i => (G.ch i).J.Meets (LevelInterval.single (l + 1))).card ≤ 1 := by
    simpa [LevelInterval.single] using hcard
  have hsum : ‖∑ i ∈ s', G.α i * pair (G.ch i).f y‖ ≤ ‖ι 𝕜 S y‖ :=
    calc _ ≤ ∑ i ∈ s', ‖G.α i * pair (G.ch i).f y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s', if (G.ch i).J.Meets (LevelInterval.single (l + 1)) then
            ‖ι 𝕜 S y‖ else 0 := Finset.sum_le_sum hterm
      _ = (s'.filter fun i => (G.ch i).J.Meets (LevelInterval.single (l + 1))).card *
            ‖ι 𝕜 S y‖ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ‖ι 𝕜 S y‖ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (norm_nonneg _)
      _ = ‖ι 𝕜 S y‖ := one_mul _
  have hloss : ‖pair G.f y - pair G'.f y‖ ≤ cStar * ‖ι 𝕜 S y‖ := by
    rw [hdiff, norm_mul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
    exact mul_le_mul_of_nonneg_left hsum cStar_pos.le
  have := norm_sub_norm_le (pair G.f y) (pair G'.f y)
  show _ ≤ ‖pair G'.f y‖
  linarith

/-- **Pruning (Section 2.7)**: if the finite vector `y` is supported after level `l + 2`, some
atom with footprint after `l` evaluates on `y` with modulus at least `‖y‖ / 2` (take an atom
with `|v(y)| > 0.9 ‖y‖` and delete the retained entries, respectively children, starting at or
before `l`; the loss is at most `C_0 ‖y‖`, respectively `c_* ‖y‖`). -/
theorem exists_atom_footprint_after {y : ℕ →₀ 𝕜} {l : ℕ}
    (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) :
    ∃ a ∈ V 𝕜 S, l < a.J.lo ∧ ‖ι 𝕜 S y‖ / 2 ≤ ‖pair a.f y‖ := by
  classical
  rcases (norm_nonneg (ι 𝕜 S y)).eq_or_lt with h0 | hpos
  · refine ⟨⟨0, LevelInterval.single (max (l + 1) S.t₀), LevelInterval.single (max (l + 1) S.t₀)⟩,
      zero_atom_mem_V (LevelInterval.subset_refl _) (le_max_right _ _),
      lt_of_lt_of_le (Nat.lt_succ_self l) (le_max_left _ _), ?_⟩
    rw [← h0, zero_div]
    exact norm_nonneg _
  -- an atom on which `y` nearly attains its norm
  have : Nonempty ↥(V 𝕜 S) := ⟨⟨_, coordAtom_mem_V 0⟩⟩
  have hlt : 9 / 10 * ‖ι 𝕜 S y‖ < ⨆ v : ↥(V 𝕜 S), ‖pair v.1.f y‖ := by
    rw [← norm_ι]; linarith
  obtain ⟨⟨a, ha⟩, hav⟩ := exists_lt_of_lt_ciSup hlt
  -- atoms nonzero on `y` have an assigned interval ending after `l`
  have hI : ∀ b ∈ V 𝕜 S, 9 / 10 * ‖ι 𝕜 S y‖ < ‖pair b.f y‖ → l < b.I.hi := by
    intro b hb hbv
    by_contra hcon
    push Not at hcon
    rw [pair_eq_zero_of_hi_le S (basic_of_mem_V S b hb).support_subset_I (by omega) hy,
      norm_zero] at hbv
    linarith
  have key : ∀ b ∈ V 𝕜 S, 9 / 10 * ‖ι 𝕜 S y‖ < ‖pair b.f y‖ →
      ∃ a' ∈ V 𝕜 S, l < a'.J.lo ∧ ‖ι 𝕜 S y‖ / 2 ≤ ‖pair a'.f y‖ := by
    refine V_induction ?_ ?_ ?_
    · intro b hb hbv
      have hne : pair b.f y ≠ 0 := fun h => by rw [h, norm_zero] at hbv; linarith
      obtain ⟨j, hjf, hjy⟩ : ∃ j, j ∈ b.f.support ∧ j ∈ y.support := by
        by_contra hcon
        push Not at hcon
        exact hne (pair_eq_zero_of_disjoint _ _ (Finset.disjoint_left.2 hcon))
      have hlev := LevelInterval.mem_def.1
        (LevelInterval.mem_coords.1 ((basic_of_initial S hb).support_subset hjf))
      have hjy' := hy j hjy
      have hJ : b.J.hi ≤ b.J.lo + 1 := by
        rcases hb with ((⟨j0, rfl⟩ | ⟨t, i, _, rfl⟩) | ⟨hf0, _, _⟩)
        · exact Nat.le_succ _
        · exact le_rfl
        · rw [hf0] at hjf; simp at hjf
      exact ⟨b, initialAtoms_subset_V hb, by omega, by linarith⟩
    · rintro T hT _ b ⟨D, hD, hf, hIJ⟩ hbv
      have hDV : D.Valid S (V 𝕜 S) := hD.mono S hT
      have hb : b ∈ V 𝕜 S := recordAtoms_V_subset ⟨D, hDV, hf, hIJ⟩
      obtain ⟨a', ha', hlo, hval⟩ := exists_prune_record S hDV hIJ hy (hI b hb hbv)
      rw [← hf] at hval
      exact ⟨a', ha', hlo, by nlinarith⟩
    · rintro T hT _ b ⟨G, hG, hf, hIJ⟩ hbv
      have hGV : G.Valid S (V 𝕜 S) := hG.mono S hT
      have hb : b ∈ V 𝕜 S := groupAtoms_V_subset ⟨G, hGV, hf, hIJ⟩
      obtain ⟨a', ha', hlo, hval⟩ := exists_prune_group S hGV hIJ hy (hI b hb hbv)
      rw [← hf] at hval
      have hc : cStar = 1 / 10 := rfl
      rw [hc] at hval
      exact ⟨a', ha', hlo, by nlinarith⟩
  exact key a ha hav

end NormAttainment.Construction
