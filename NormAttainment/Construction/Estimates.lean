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

/-- **(low:q)**: for atoms `v_l` with strictly successive footprints and `x ∈ X`,
`(∑_l |v_l(x)|^q)^{1/q} ≤ c_*^{-1} ‖x‖` (finite-dimensional duality, density of the allowed
coefficients in `F₀`, and the group operation with assigned interval starting at `t₀`). -/
theorem sum_rpow_atomEval_le {s : Finset ℕ} (v : ℕ → ↥(V 𝕜 S))
    (hv : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (v l).1.J.Precedes (v l').1.J) (y : Space 𝕜 S) :
    (∑ l ∈ s, ‖atomEval 𝕜 S (v l) y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ := by
  sorry

/-- **(low:q) for entries**: the same bound for the functionals `d_l` of valid entries with
strictly successive entry intervals ("by convexity, selecting one constituent from each entry
with an optional phase and allowing zero"). -/
theorem sum_rpow_entry_le {s : Finset ℕ} (e : ℕ → Entry 𝕜)
    (he : ∀ l ∈ s, (e l).Valid S (V 𝕜 S))
    (hs : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (e l).I.Precedes (e l').I) (y : Space 𝕜 S) :
    (∑ l ∈ s, ‖toDual 𝕜 S (e l).d y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ := by
  sorry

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
