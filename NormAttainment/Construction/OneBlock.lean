module

public import NormAttainment.Construction.Select

/-!
# Lemma (low:one): the estimate (low:block) on one block

**Informal proof, adapted to the definitions.** Let `x_i` (`i ∈ H`, `h = |H| ≥ 1`) be vectors in
the unit ball of `X`, supported in the coordinates of strictly successive level intervals `K_i`
(`SuccFamily`), satisfying (low:select) with the cut `P = P(m) > τ_m + t₀ + m^{10}`. For an atom
`v` with `min I_v > P` and signs `θ_i` we bound the *raw sum* `|∑_{i ∈ H} θ_i v(x_i)|` by
`Φ_m(h) = m^{-9} + 3 √h D_m^{-1/2} + 2 h^{1/4}` (`blockBound`), by cases on the last operation
producing `v` (`V_induction`; the induction hypothesis is not needed).

* *Initial atoms*: the assigned interval has at most two levels, so at most two `K_i` meet it
  (pairwise disjoint intervals) and the other `x_i` vanish on `v`; each term is at most `1`
  (`SuccFamily.norm_sum_le_two`).
* *Group atoms* `v = c_* ∑_l α_l v_l`: by (low:left), `|α_l| ≤ exp (t₀ - min I_v) ≤
  exp (t₀ - τ_m) ≤ m^{-10}`. A child is *crossing* if its footprint meets two of the `K_i`;
  such a footprint contains an endpoint of each `K_i` it meets but one, so each `K_i` meets at
  most two crossing footprints, and the crossing children cost at most `2 h m^{-10}`
  (double counting). The other children meeting `K_i` form disjoint sets `C_i`; by (low:q),
  `|∑_{l ∈ C_i} α_l v_l(x_i)| ≤ c_*^{-1} ‖α|_{C_i}‖_{q'}`, and Hölder over `i` gives
  `c_* ∑_i c_*^{-1} ‖α|_{C_i}‖_{q'} ≤ h^{1/q}` (`norm_sum_pair_group_le`).
* *Record atoms* `v = ∑_n α_n w_n Q_n`: every label has `τ_n ≥ min I_v > P > τ_m`, so `n > m`.
  If `r_n < m`, each retained entry meeting `K_i` contributes at most `1`, and there are at most
  `r_n + h ≤ 2m` incidences (two successive families), so the label costs at most
  `2m s_{K(n)}/D_n`, in total at most `2m ∑_{n > m} s_{K(n)} τ_n / D_n ≤ 2m m^{-20}`
  (`sum_sL_mul_tauN_div_DN_le`). If `r_n ≥ m`, let `q_{in}` count the retained entries meeting
  `K_i`; keeping only these entries is a block test with parameter `q_{in}`, so
  `|w_n Q_n(x_i)| ≤ (q_{in}/r_n)^{p_n} P_n^A(x_i)` (`weight_mul_norm_pair_Q_le`), and the power
  mean with `∑_i q_{in} ≤ r_n + h ≤ 2 r_n` and `h^{ε_n} ≤ m^{ε_n} ≤ 2` gives
  `∑_i (q_{in}/r_n)^{2p_n} ≤ 8` (`sum_sq_rpow_card_div_le`). Writing
  `P_n^A(x_i) = β_{in} + e_{in}` by (low:select), the squared-row estimate bounds the `ℓ_4(n)`
  norm of `∑_i c_{ni} β_{in}` by `3 √h D_m^{-1/2}`, and disjointness bounds that of
  `∑_i c_{ni} e_{in}` by `h^{1/4}`; pairing with `α` (`‖α‖_{4/3} ≤ 1`) gives the bound.

Finally `m^{-1/2} Φ_m(h) ≤ min (d_m (h/m)^{p_m}, 6 √(h/m))` for `1 ≤ h ≤ m`, since
`(h/m)^{p_m} = h^{p_m} D_m m^{-1/2}`, `√h ≤ h^{p_m} D_m`, `h^{1/4} ≤ h^{p_m}` and
`3 + 3 D_m^{1/2} ≤ D_m^{3/4}` (`D_m ≥ 10^{100}`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- Vectors `x_i`, `i ∈ H`, in the unit ball of `X`, supported in the coordinates of strictly
successive level intervals `K_i`. -/
structure SuccFamily {κ : Type*} [LinearOrder κ] (H : Finset κ) (x : κ → ℕ →₀ 𝕜)
    (K : κ → LevelInterval) : Prop where
  norm_le : ∀ i ∈ H, ‖ι 𝕜 S (x i)‖ ≤ 1
  support : ∀ i ∈ H, (x i).support ⊆ (K i).coords S.t₀
  successive : ∀ i ∈ H, ∀ i' ∈ H, i < i' → (K i).Precedes (K i')

variable {S}

/-- The functional of a valid entry is supported in the entry interval. -/
theorem Entry.Valid.support_d_subset {e : Entry 𝕜} (he : e.Valid S (V 𝕜 S)) :
    e.d.support ⊆ e.I.coords S.t₀ := by
  intro j hj
  by_contra h
  exact Finsupp.mem_support_iff.1 hj
    (he.d_apply_eq_zero (fun b hb _ hj' => (basic_of_mem_V S b hb).support_I hj') h)

namespace SuccFamily

variable {κ : Type*} [LinearOrder κ] {H : Finset κ} {x : κ → ℕ →₀ 𝕜} {K : κ → LevelInterval}

theorem mono (hF : SuccFamily S H x K) {H' : Finset κ} (h : H' ⊆ H) : SuccFamily S H' x K :=
  ⟨fun i hi => hF.norm_le i (h hi), fun i hi => hF.support i (h hi),
    fun i hi i' hi' hii' => hF.successive i (h hi) i' (h hi') hii'⟩

theorem not_meets (hF : SuccFamily S H x K) {i i' : κ} (hi : i ∈ H) (hi' : i' ∈ H)
    (hne : i ≠ i') : ¬ (K i).Meets (K i') := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hF.successive i hi i' hi' h).not_meets
  · exact (hF.successive i' hi' i hi h).not_meets'

theorem pair_eq_zero (hF : SuccFamily S H x K) {f : ℕ →₀ 𝕜} {J : LevelInterval}
    (hf : f.support ⊆ J.coords S.t₀) {i : κ} (hi : i ∈ H) (hJ : ¬ (K i).Meets J) :
    pair f (x i) = 0 := by
  apply pair_eq_zero_of_disjoint
  exact Finset.disjoint_of_subset_left hf (Finset.disjoint_of_subset_right (hF.support i hi)
    (LevelInterval.disjoint_coords fun h => hJ h.symm))

theorem norm_pair_le_one (hF : SuccFamily S H x K) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) {i : κ}
    (hi : i ∈ H) : ‖pair a.f (x i)‖ ≤ 1 :=
  (norm_pair_le_norm_ι ha _).trans (hF.norm_le i hi)

theorem norm_pair_d_le_one (hF : SuccFamily S H x K) {e : Entry 𝕜} (he : e.Valid S (V 𝕜 S))
    {i : κ} (hi : i ∈ H) : ‖pair e.d (x i)‖ ≤ 1 :=
  (he.norm_pair_d_le_norm_ι S _).trans (hF.norm_le i hi)

/-- **Counting**: a functional supported in `J` and of modulus at most `1` on each `x_i` has
modulus at most the number of the `K_i` meeting `J` on `∑ θ_i x_i`. -/
theorem norm_sum_le_card (hF : SuccFamily S H x K) {θ : κ → 𝕜} (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1)
    {f : ℕ →₀ 𝕜} {J : LevelInterval} (hf : f.support ⊆ J.coords S.t₀)
    (h1 : ∀ i ∈ H, ‖pair f (x i)‖ ≤ 1) :
    ‖∑ i ∈ H, θ i * pair f (x i)‖ ≤ ((H.filter fun i => (K i).Meets J).card : ℝ) := by
  classical
  calc ‖∑ i ∈ H, θ i * pair f (x i)‖ ≤ ∑ i ∈ H, ‖θ i * pair f (x i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ H, if (K i).Meets J then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs with hm
        · rw [norm_mul]
          calc ‖θ i‖ * ‖pair f (x i)‖ ≤ 1 * 1 :=
                mul_le_mul (hθ i hi) (h1 i hi) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · rw [hF.pair_eq_zero hf hi hm, mul_zero, norm_zero]
    _ = _ := by rw [Finset.natCast_card_filter]

/-- **Initial atoms**: an atom whose assigned interval has at most two levels costs at most
`2`. -/
theorem norm_sum_le_two (hF : SuccFamily S H x K) {θ : κ → 𝕜} (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1)
    {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (hI : a.I.hi ≤ a.I.lo + 1) :
    ‖∑ i ∈ H, θ i * pair a.f (x i)‖ ≤ 2 := by
  classical
  refine (hF.norm_sum_le_card hθ (basic_of_mem_V S a ha).support_subset_I
    fun i hi => hF.norm_pair_le_one ha hi).trans ?_
  have := LevelInterval.card_filter_meets_le_of_pairwise (s := H) (I := K)
    (fun i hi i' hi' hne => hF.not_meets hi hi' hne) a.I
  have h2 : (H.filter fun i => (K i).Meets a.I).card ≤ 2 := by omega
  exact_mod_cast h2

end SuccFamily

/-! ### Group atoms -/

section Group

variable {κ : Type*} [LinearOrder κ] {H : Finset κ} {x : κ → ℕ →₀ 𝕜} {K : κ → LevelInterval}

/-- **Group atoms** with all coefficients of modulus at most `ε`: the crossing children cost at
most `2 h ε`, the others at most `c_*^{-1} h^{1/q}` by (low:q) and Hölder's inequality. -/
theorem norm_sum_pair_group_le (hF : SuccFamily S H x K) {θ : κ → 𝕜}
    (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1) {G : GroupAtomData 𝕜} (hG : G.Valid S (V 𝕜 S)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ l ∈ G.s, ‖G.α l‖ ≤ ε) :
    ‖∑ i ∈ H, θ i * pair G.f (x i)‖ ≤
      cStar * (2 * H.card * ε) + (H.card : ℝ) ^ (1 / qExp) := by
  classical
  have hch : ∀ l ∈ G.s, G.ch l ∈ V 𝕜 S := hG.ch_mem
  have hsupp : ∀ l ∈ G.s, (G.ch l).f.support ⊆ (G.ch l).J.coords S.t₀ :=
    fun l hl => (basic_of_mem_V S _ (hch l hl)).support_subset
  -- the incidences of a child
  set M : ℕ → Finset κ := fun l => H.filter fun i => (K i).Meets (G.ch l).J with hM
  have hy : ∀ l ∈ G.s, ‖∑ i ∈ H, θ i * pair (G.ch l).f (x i)‖ ≤ (M l).card :=
    fun l hl => hF.norm_sum_le_card hθ (hsupp l hl) fun i hi => hF.norm_pair_le_one (hch l hl) hi
  have e1 : ∑ i ∈ H, θ i * pair G.f (x i) =
      ((cStar : ℝ) : 𝕜) * ∑ l ∈ G.s, G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i) := by
    simp only [GroupAtomData.pair_f, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1, norm_mul, RCLike.norm_ofReal, abs_of_pos cStar_pos,
    ← Finset.sum_filter_add_sum_filter_not G.s (fun l => 2 ≤ (M l).card)]
  set Cr := G.s.filter fun l => 2 ≤ (M l).card with hCr
  set NC := G.s.filter fun l => ¬ 2 ≤ (M l).card with hNC
  -- crossing children
  have hcross : ‖∑ l ∈ Cr, G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i)‖ ≤ 2 * H.card * ε := by
    have hcount : ∑ l ∈ Cr, (M l).card ≤ 2 * H.card := by
      rw [show ∑ l ∈ Cr, (M l).card = ∑ i ∈ H, (Cr.filter fun l => (K i).Meets (G.ch l).J).card
        from sum_card_filter_comm Cr H (fun l i => (K i).Meets (G.ch l).J)]
      have h2 : ∀ i ∈ H, (Cr.filter fun l => (K i).Meets (G.ch l).J).card ≤ 2 := by
        intro i hi
        refine le_trans (Finset.card_le_card ?_) (LevelInterval.card_crossing_le_two
          (s := G.s) (t := H) (I := fun l => (G.ch l).J) (K := K) ?_ hF.successive hi)
        · intro l hl
          obtain ⟨hlCr, hli⟩ := Finset.mem_filter.1 hl
          obtain ⟨hlG, hl2⟩ := Finset.mem_filter.1 hlCr
          obtain ⟨i', hi', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (M l).card) i
          obtain ⟨hi'H, hi'm⟩ := Finset.mem_filter.1 hi'
          exact Finset.mem_filter.2 ⟨hlG, hli.symm, i', hi'H, hne, hi'm.symm⟩
        · intro l hl l' hl' hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact (hG.successive l hl l' hl' h).not_meets
          · exact (hG.successive l' hl' l hl h).not_meets'
      calc ∑ i ∈ H, (Cr.filter fun l => (K i).Meets (G.ch l).J).card ≤ ∑ i ∈ H, 2 :=
            Finset.sum_le_sum h2
        _ = 2 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc ‖∑ l ∈ Cr, G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i)‖
        ≤ ∑ l ∈ Cr, ‖G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Cr, ε * (M l).card := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlG := (Finset.mem_filter.1 hl).1
          rw [norm_mul]
          exact mul_le_mul (hε l hlG) (hy l hlG) (norm_nonneg _) hε0
      _ = ε * (∑ l ∈ Cr, (M l).card : ℕ) := by push_cast; rw [Finset.mul_sum]
      _ ≤ ε * (2 * H.card : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hε0
      _ = 2 * H.card * ε := by push_cast; ring
  -- the other children, partitioned among the `x_i`
  set C : κ → Finset ℕ := fun i => NC.filter fun l => (K i).Meets (G.ch l).J with hC
  have h' : ∀ i ∈ H, ∑ l ∈ C i, G.α l * pair (G.ch l).f (x i) =
      ∑ l ∈ NC, G.α l * pair (G.ch l).f (x i) := by
    intro i hi
    apply Finset.sum_filter_of_ne
    intro l hl hne
    by_contra hm
    exact hne (by rw [hF.pair_eq_zero (hsupp l (Finset.mem_filter.1 hl).1) hi hm, mul_zero])
  have e2 : ∑ l ∈ NC, G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i) =
      ∑ i ∈ H, θ i * ∑ l ∈ C i, G.α l * pair (G.ch l).f (x i) := by
    calc ∑ l ∈ NC, G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i)
        = ∑ i ∈ H, θ i * ∑ l ∈ NC, G.α l * pair (G.ch l).f (x i) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ i ∈ H, θ i * ∑ l ∈ C i, G.α l * pair (G.ch l).f (x i) :=
          Finset.sum_congr rfl fun i hi => by rw [h' i hi]
  -- (low:q) on each `x_i`
  let v : ℕ → ↥(V 𝕜 S) := fun l =>
    if hl : l ∈ G.s then ⟨G.ch l, hch l hl⟩ else ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩
  have hv : ∀ l ∈ G.s, (v l).1 = G.ch l := fun l hl => by simp [v, hl]
  have hCG : ∀ i, C i ⊆ G.s := fun i l hl =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).1
  have hlowq : ∀ i ∈ H,
      (∑ l ∈ C i, ‖pair (G.ch l).f (x i)‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ := by
    intro i hi
    have h := sum_rpow_atomEval_le S (s := C i) v (fun l hl l' hl' h => by
      rw [hv l (hCG i hl), hv l' (hCG i hl')]
      exact hG.successive l (hCG i hl) l' (hCG i hl') h) (ι 𝕜 S (x i))
    have e : ∀ l ∈ C i, ‖atomEval 𝕜 S (v l) (ι 𝕜 S (x i))‖ = ‖pair (G.ch l).f (x i)‖ :=
      fun l hl => by rw [atomEval_ι, hv l (hCG i hl)]
    rw [Finset.sum_congr rfl fun l hl => by rw [e l hl]] at h
    calc _ ≤ cStar⁻¹ * ‖ι 𝕜 S (x i)‖ := h
      _ ≤ cStar⁻¹ * 1 := mul_le_mul_of_nonneg_left (hF.norm_le i hi)
          (inv_nonneg.2 cStar_pos.le)
      _ = cStar⁻¹ := mul_one _
  set a : κ → ℝ := fun i => (∑ l ∈ C i, ‖G.α l‖ ^ qDual) ^ (1 / qDual) with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hnc : ‖∑ i ∈ H, θ i * ∑ l ∈ C i, G.α l * pair (G.ch l).f (x i)‖ ≤
      cStar⁻¹ * ∑ i ∈ H, a i := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    have h1 := norm_sum_mul_le_rpow_mul_rpow (C i) G.α (fun l => pair (G.ch l).f (x i))
      holderConjugate_qExp
    calc ‖θ i‖ * ‖∑ l ∈ C i, G.α l * pair (G.ch l).f (x i)‖
        ≤ 1 * ((∑ l ∈ C i, ‖pair (G.ch l).f (x i)‖ ^ qExp) ^ (1 / qExp) * a i) :=
          mul_le_mul (hθ i hi) h1 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (cStar⁻¹ * a i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlowq i hi) (ha0 i))
            zero_le_one
      _ = cStar⁻¹ * a i := one_mul _
  -- Hölder over `i`
  have hsuma : ∑ i ∈ H, a i ^ qDual ≤ 1 := by
    have e3 : ∀ i, a i ^ qDual = ∑ l ∈ C i, ‖G.α l‖ ^ qDual := fun i => by
      rw [ha, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel qDual_pos.ne', Real.rpow_one]
    simp only [e3]
    calc ∑ i ∈ H, ∑ l ∈ C i, ‖G.α l‖ ^ qDual
        = ∑ i ∈ H, ∑ l ∈ NC, if (K i).Meets (G.ch l).J then ‖G.α l‖ ^ qDual else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hC, Finset.sum_filter]
      _ = ∑ l ∈ NC, ∑ i ∈ H, if (K i).Meets (G.ch l).J then ‖G.α l‖ ^ qDual else 0 :=
          Finset.sum_comm
      _ = ∑ l ∈ NC, ((M l).card : ℝ) * ‖G.α l‖ ^ qDual := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ NC, ‖G.α l‖ ^ qDual := by
          refine Finset.sum_le_sum fun l hl => ?_
          have h1 : (M l).card ≤ 1 := by have := (Finset.mem_filter.1 hl).2; omega
          exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
            (by exact_mod_cast h1)
      _ ≤ ∑ l ∈ G.s, ‖G.α l‖ ^ qDual :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ 1 := hG.α_norm
  have hholder : ∑ i ∈ H, a i ≤ (H.card : ℝ) ^ (1 / qExp) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg H (f := fun _ => (1 : ℝ)) (g := a)
      holderConjugate_qExp (fun _ _ => zero_le_one) (fun i _ => ha0 i)
    simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have h2 : (∑ i ∈ H, a i ^ qDual) ^ (1 / qDual) ≤ 1 :=
      Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha0 i) _) hsuma
        (by norm_num [qDual])
    calc ∑ i ∈ H, a i ≤ (H.card : ℝ) ^ (1 / qExp) * (∑ i ∈ H, a i ^ qDual) ^ (1 / qDual) := h
      _ ≤ (H.card : ℝ) ^ (1 / qExp) * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := mul_one _
  rw [e2]
  calc cStar * ‖∑ l ∈ Cr, G.α l * ∑ i ∈ H, θ i * pair (G.ch l).f (x i) +
        ∑ i ∈ H, θ i * ∑ l ∈ C i, G.α l * pair (G.ch l).f (x i)‖
      ≤ cStar * (2 * H.card * ε + cStar⁻¹ * ∑ i ∈ H, a i) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hcross hnc))
          cStar_pos.le
    _ ≤ cStar * (2 * H.card * ε + cStar⁻¹ * (H.card : ℝ) ^ (1 / qExp)) := by
        gcongr
        · exact cStar_pos.le
        · exact inv_nonneg.2 cStar_pos.le
    _ = cStar * (2 * H.card * ε) + (H.card : ℝ) ^ (1 / qExp) := by
        rw [mul_add, ← mul_assoc cStar cStar⁻¹, mul_inv_cancel₀ cStar_pos.ne', one_mul]

end Group

/-! ### Record atoms -/

section Record

/-- The test family of a record atom: its rule, labels, records and blocks. -/
def RecordAtomData.testFamily (D : RecordAtomData 𝕜) : TestFamily 𝕜 :=
  ⟨D.strong, D.A, D.record, D.blk⟩

theorem RecordAtomData.Valid.testFamily_valid {D : RecordAtomData 𝕜}
    (hD : D.Valid S (V 𝕜 S)) : D.testFamily.Valid S :=
  { record_valid := hD.record_valid
    blk_lt := hD.blk_lt
    label_eq := hD.label_eq
    strong_rule := hD.strong_rule }

theorem RecordAtomData.testFamily_weight (D : RecordAtomData 𝕜) (n : ℕ) :
    D.testFamily.weight n = D.weight n := rfl

theorem LevelInterval.filter_meets_comm {α : Type*} (s : Finset α) (I : α → LevelInterval)
    (J : LevelInterval) :
    s.filter (fun i => (I i).Meets J) = s.filter (fun i => J.Meets (I i)) :=
  Finset.filter_congr fun _ _ => ⟨LevelInterval.Meets.symm, LevelInterval.Meets.symm⟩

variable {κ : Type*} [LinearOrder κ] {H : Finset κ} {x : κ → ℕ →₀ 𝕜} {K : κ → LevelInterval}

/-- The retained entries of label `n` meeting the interval `K_i`: at most `r_n + h` incidences
in total (two successive families). -/
theorem sum_card_filter_entry_meets_le (hF : SuccFamily S H x K) {D : RecordAtomData 𝕜}
    (hD : D.Valid S (V 𝕜 S)) {n : ℕ} (hn : n ∈ D.A) :
    ∑ i ∈ H, ((D.R n).filter fun j => (D.entry n j).I.Meets (K i)).card ≤ D.r n + H.card := by
  have h := LevelInterval.sum_card_filter_meets_le' (s := D.R n) (t := H)
    (I := fun j => (D.entry n j).I) (K := K)
    (fun j _ j' hj' hjj' => hD.precedes hn hjj' (Finset.mem_range.1 (hD.R_sub n hn hj')))
    hF.successive
  have := hD.card_R n hn
  omega

/-- **Interval counting for one label**: `|∑_{i ∈ H} θ_i Q_n(x_i)| ≤ D_n^{-1} r_n^{-p_n} (r_n + h)`
(each retained entry meeting `K_i` contributes at most `1`). -/
theorem norm_sum_pair_Q_le (hF : SuccFamily S H x K) {θ : κ → 𝕜} (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1)
    {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {n : ℕ} (hn : n ∈ D.A) :
    ‖∑ i ∈ H, θ i * pair (D.Q n) (x i)‖ ≤ qCoef n (D.r n) * (D.r n + H.card) := by
  classical
  have e : ∑ i ∈ H, θ i * pair (D.Q n) (x i) = ((qCoef n (D.r n) : ℝ) : 𝕜) *
      ∑ j ∈ D.R n, D.θ n j * ∑ i ∈ H, θ i * pair (D.entry n j).d (x i) := by
    simp only [D.pair_Q, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (qCoef_nonneg _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (qCoef_nonneg _ _)
  have hterm : ∀ j ∈ D.R n, ‖D.θ n j * ∑ i ∈ H, θ i * pair (D.entry n j).d (x i)‖ ≤
      ((H.filter fun i => (D.entry n j).I.Meets (K i)).card : ℝ) := by
    intro j hj
    have hv := hD.entry_valid_of_mem hn hj
    rw [norm_mul, hD.norm_θ hn hj, one_mul, ← LevelInterval.filter_meets_comm]
    exact hF.norm_sum_le_card hθ hv.support_d_subset fun i hi => hF.norm_pair_d_le_one hv hi
  have hcount : ∑ j ∈ D.R n, (H.filter fun i => (D.entry n j).I.Meets (K i)).card ≤
      D.r n + H.card := by
    have h := LevelInterval.sum_card_filter_meets_le (s := D.R n) (t := H)
      (I := fun j => (D.entry n j).I) (K := K)
      (fun j _ j' hj' hjj' => hD.precedes hn hjj' (Finset.mem_range.1 (hD.R_sub n hn hj')))
      hF.successive
    have := hD.card_R n hn
    omega
  calc ‖∑ j ∈ D.R n, D.θ n j * ∑ i ∈ H, θ i * pair (D.entry n j).d (x i)‖
      ≤ ∑ j ∈ D.R n, ‖D.θ n j * ∑ i ∈ H, θ i * pair (D.entry n j).d (x i)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ D.R n, ((H.filter fun i => (D.entry n j).I.Meets (K i)).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ D.r n + H.card := by exact_mod_cast hcount

/-- **Long labels** (`low:count`): keeping only the `q_{in}` retained entries meeting `K_i` is a
block test with parameter `q_{in}`, so `w_n |Q_n(x_i)| ≤ (q_{in} / r_n)^{p_n} P_n^A(x_i)`. -/
theorem weight_mul_norm_pair_Q_le (hF : SuccFamily S H x K) {D : RecordAtomData 𝕜}
    (hD : D.Valid S (V 𝕜 S)) {n : ℕ} (hn : n ∈ D.A) {i : κ} (hi : i ∈ H) :
    D.weight n * ‖pair (D.Q n) (x i)‖ ≤
      ((((D.R n).filter fun j => (D.entry n j).I.Meets (K i)).card : ℝ) / D.r n) ^ pN n *
        D.testFamily.blockSup S n (ι 𝕜 S (x i)) := by
  classical
  set R' := (D.R n).filter fun j => (D.entry n j).I.Meets (K i) with hR'
  have hsum : pair (D.Q n) (x i) = ((qCoef n (D.r n) : ℝ) : 𝕜) *
      ∑ j ∈ R', D.θ n j * pair (D.entry n j).d (x i) := by
    rw [D.pair_Q]
    congr 1
    symm
    apply Finset.sum_filter_of_ne
    intro j hj hne
    by_contra hm
    have hv := hD.entry_valid_of_mem hn hj
    exact hne (by rw [hv.pair_d_eq_zero (fun b hb => basic_of_mem_V S b hb) (hF.support i hi) hm,
      mul_zero])
  have hP0 : 0 ≤ D.testFamily.blockSup S n (ι 𝕜 S (x i)) := D.testFamily.blockSup_nonneg S n _
  rcases Nat.eq_zero_or_pos R'.card with h0 | hpos
  · have : R' = ∅ := Finset.card_eq_zero.1 h0
    rw [hsum, this, Finset.sum_empty, mul_zero, norm_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hP0
  · set q := R'.card with hqdef
    let B : BlockTest 𝕜 := ⟨D.record n, D.blk n, q, R', D.θ n⟩
    have hr : 1 ≤ D.r n := hD.r_pos n hn
    have hqR : q ≤ (D.R n).card := Finset.card_filter_le _ _
    have hB : B.Valid S n :=
      { record_valid := hD.record_valid n hn
        blk_lt := hD.blk_lt n hn
        label_eq := hD.label_eq n hn
        r_pos := hpos
        r_le := le_trans hqR (le_trans (hD.card_R n hn) (hD.r_le n hn))
        R_sub := (Finset.filter_subset _ _).trans (hD.R_sub n hn)
        card_R := le_rfl
        θ_sign := fun j hj => hD.θ_sign n hn j (Finset.mem_filter.1 hj).1 }
    have hle := D.testFamily.le_blockSup S hB rfl rfl (ι 𝕜 S (x i))
    have heval : B.eval S n (ι 𝕜 S (x i)) =
        qCoef n q * ‖∑ j ∈ R', D.θ n j * pair (D.entry n j).d (x i)‖ := by
      simp only [BlockTest.eval, toDual_ι]
      rfl
    rw [heval, D.testFamily_weight] at hle
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos
    have hr0 : (0 : ℝ) < D.r n := by exact_mod_cast hr
    have hqp : (0 : ℝ) < (q : ℝ) ^ pN n := Real.rpow_pos_of_pos hq0 _
    have hrp : (0 : ℝ) < (D.r n : ℝ) ^ pN n := Real.rpow_pos_of_pos hr0 _
    have hq : qCoef n (D.r n) = ((q : ℝ) / D.r n) ^ pN n * qCoef n q := by
      unfold qCoef
      rw [Real.div_rpow hq0.le hr0.le, Real.rpow_neg hr0.le, Real.rpow_neg hq0.le]
      field_simp
    rw [hsum, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (qCoef_nonneg _ _), hq]
    have hc0 : 0 ≤ ((q : ℝ) / D.r n) ^ pN n := Real.rpow_nonneg (by positivity) _
    calc D.weight n * (((q : ℝ) / D.r n) ^ pN n * qCoef n q *
          ‖∑ j ∈ R', D.θ n j * pair (D.entry n j).d (x i)‖)
        = ((q : ℝ) / D.r n) ^ pN n * (D.weight n * (qCoef n q *
          ‖∑ j ∈ R', D.θ n j * pair (D.entry n j).d (x i)‖)) := by ring
      _ ≤ ((q : ℝ) / D.r n) ^ pN n * D.testFamily.blockSup S n (ι 𝕜 S (x i)) :=
          mul_le_mul_of_nonneg_left hle hc0

/-- The coefficients `(q_{in}/r_n)^{p_n}` are at most `1`. -/
theorem rpow_card_div_le_one {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) {n : ℕ}
    (hn : n ∈ D.A) (J : LevelInterval) :
    ((((D.R n).filter fun j => (D.entry n j).I.Meets J).card : ℝ) / D.r n) ^ pN n ≤ 1 := by
  have hr0 : (0 : ℝ) < D.r n := by exact_mod_cast hD.r_pos n hn
  have hq : (((D.R n).filter fun j => (D.entry n j).I.Meets J).card : ℝ) ≤ D.r n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (hD.card_R n hn)
  exact Real.rpow_le_one (by positivity) ((div_le_one hr0).2 hq)
    (hD.isBlockLabel hn).isLabel.pN_nonneg

/-- **(low:count)**: `∑_{i ∈ H} (q_{in}/r_n)^{2p_n} ≤ 9` for labels `n > m ≥ h` with
`r_n ≥ m` (power mean, `∑_i q_{in} ≤ r_n + h ≤ 2 r_n` and `h^{ε_n} ≤ m^{ε_n} ≤ 2`). -/
theorem sum_sq_rpow_card_div_le (hF : SuccFamily S H x K) {D : RecordAtomData 𝕜}
    (hD : D.Valid S (V 𝕜 S)) {n : ℕ} (hn : n ∈ D.A) {m : ℕ} (hm : IsLabel S.t₀ m)
    (hmn : m < n) (hHm : H.card ≤ m) (hmr : m ≤ D.r n) :
    ∑ i ∈ H, (((((D.R n).filter fun j => (D.entry n j).I.Meets (K i)).card : ℝ) /
      D.r n) ^ pN n) ^ 2 ≤ 9 := by
  classical
  have hnl : IsLabel S.t₀ n := (hD.isBlockLabel hn).isLabel
  have hε := hnl.epsN_lt
  have hε0 := epsN_nonneg n
  have hp0 : 0 < 2 * pN n := by rw [pN]; linarith
  have hp1 : 2 * pN n ≤ 1 := by rw [pN]; linarith
  have hr0 : (0 : ℝ) < D.r n := by exact_mod_cast hD.r_pos n hn
  set z : κ → ℝ := fun i =>
    (((D.R n).filter fun j => (D.entry n j).I.Meets (K i)).card : ℝ) / D.r n with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => by positivity
  have e1 : ∀ i, (z i ^ pN n) ^ 2 = z i ^ (2 * pN n) := fun i => by
    rw [← Real.rpow_two, ← Real.rpow_mul (hz0 i), mul_comm]
  rw [Finset.sum_congr rfl fun i _ => e1 i]
  have hpm := sum_rpow_le_card_rpow_mul_rpow_sum H (fun i _ => hz0 i) hp0 hp1
  have hsumz : ∑ i ∈ H, z i ≤ 2 := by
    rw [hz, ← Finset.sum_div, div_le_iff₀ hr0]
    have h1 : (∑ i ∈ H, (((D.R n).filter fun j => (D.entry n j).I.Meets (K i)).card : ℝ)) ≤
        D.r n + H.card := by exact_mod_cast sum_card_filter_entry_meets_le hF hD hn
    have h2 : (H.card : ℝ) ≤ D.r n := by exact_mod_cast hHm.trans hmr
    linarith
  have hh : (H.card : ℝ) ^ (1 - 2 * pN n) ≤ 4 := by
    have e : 1 - 2 * pN n = epsN n * 2 := by rw [pN]; ring
    rw [e, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two]
    have h1 : (H.card : ℝ) ^ epsN n ≤ 2 :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hHm) hε0).trans
        (rpow_epsN_le_two_of_lt hm hnl hmn)
    calc ((H.card : ℝ) ^ epsN n) ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 2
      _ = 4 := by norm_num
  have hs2 : (∑ i ∈ H, z i) ^ (2 * pN n) ≤ 2 := by
    calc (∑ i ∈ H, z i) ^ (2 * pN n) ≤ (2 : ℝ) ^ (2 * pN n) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hz0 i) hsumz hp0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  calc ∑ i ∈ H, z i ^ (2 * pN n) ≤ (H.card : ℝ) ^ (1 - 2 * pN n) * (∑ i ∈ H, z i) ^ (2 * pN n) :=
        hpm
    _ ≤ 4 * 2 := mul_le_mul hh hs2 (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hz0 i) _)
        (by norm_num)
    _ ≤ 9 := by norm_num

end Record

/-! ### Record atoms on a selected block -/

section RecordSelect

/-- **Record atoms on one selected block**: for a record atom all of whose labels have
`τ_n > P`, the raw sum is at most `2m · m^{-20} + 3 √h D_m^{-1/2} + h^{1/4}`. -/
theorem norm_sum_pair_record_le {m P : ℕ} (hm : IsBlockLabel S.t₀ m) (hP : tauN m < P)
    {x : Fin m → ℕ →₀ 𝕜} {K : Fin m → LevelInterval} {H : Finset (Fin m)}
    (hF : SuccFamily S H x K) (hsel : SelectCondition S m P fun i => ι 𝕜 S (x i))
    {θ : Fin m → 𝕜} (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1)
    {D : RecordAtomData 𝕜} (hD : D.Valid S (V 𝕜 S)) (hA : ∀ n ∈ D.A, P < tauN n) :
    ‖∑ i ∈ H, θ i * pair D.f (x i)‖ ≤
      2 * m * (m : ℝ) ^ (-(20 : ℝ)) + 3 * √(H.card : ℝ) * DN m ^ (-(1 / 2 : ℝ)) +
        (H.card : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  have hml : IsLabel S.t₀ m := hm.isLabel
  have hHm : H.card ≤ m := by
    have := Finset.card_le_univ H
    rwa [Fintype.card_fin] at this
  have hnm : ∀ n ∈ D.A, m < n := fun n hn => by
    by_contra h
    push Not at h
    have := tauN_mono h
    have := hA n hn
    omega
  set Z : ℕ → 𝕜 := fun n => ∑ i ∈ H, θ i * pair (D.Q n) (x i) with hZ
  have e1 : ∑ i ∈ H, θ i * pair D.f (x i) = ∑ n ∈ D.A, (D.α n * (D.weight n : 𝕜)) * Z n := by
    simp only [hZ, D.pair_f, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1, ← Finset.sum_filter_add_sum_filter_not D.A (fun n => D.r n < m)]
  -- short labels
  have hshort : ‖∑ n ∈ D.A.filter (fun n => D.r n < m), (D.α n * (D.weight n : 𝕜)) * Z n‖ ≤
      2 * m * (m : ℝ) ^ (-(20 : ℝ)) := by
    have hterm : ∀ n ∈ D.A.filter (fun n => D.r n < m), ‖(D.α n * (D.weight n : 𝕜)) * Z n‖ ≤
        2 * m * (sL (D.record n).root * tauN n / DN n) := by
      intro n hn
      obtain ⟨hnA, hnr⟩ := Finset.mem_filter.1 hn
      have hnl : IsLabel S.t₀ n := (hD.isBlockLabel hnA).isLabel
      have hZn := norm_sum_pair_Q_le hF hθ hD hnA
      have hq := qCoef_le_inv_DN (hD.r_pos n hnA) hnl.pN_nonneg
      have hτ : (1 : ℝ) ≤ tauN n := by
        have := hnl.two_t₀_le_tauN
        have := S.four_le_t₀
        exact_mod_cast (by omega : 1 ≤ tauN n)
      have hrh : (D.r n : ℝ) + H.card ≤ 2 * m := by
        have : (D.r n : ℝ) ≤ m := by exact_mod_cast hnr.le
        have : (H.card : ℝ) ≤ m := by exact_mod_cast hHm
        linarith
      have hD0 := DN_pos n
      have hs0 := sL_nonneg (D.record n).root
      rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.weight_nonneg n)]
      calc ‖D.α n‖ * D.weight n * ‖Z n‖ ≤ 1 * sL (D.record n).root * ((DN n)⁻¹ * (2 * m)) := by
            apply mul_le_mul (mul_le_mul (hD.norm_α_le_one hnA) (D.weight_le_sL n)
              (D.weight_nonneg n) zero_le_one) _ (norm_nonneg _) (by positivity)
            exact hZn.trans (mul_le_mul hq hrh (by positivity) (inv_nonneg.2 hD0.le))
        _ = 2 * m * (sL (D.record n).root * 1 / DN n) := by field_simp
        _ ≤ 2 * m * (sL (D.record n).root * tauN n / DN n) := by gcongr
    calc ‖∑ n ∈ D.A.filter (fun n => D.r n < m), (D.α n * (D.weight n : 𝕜)) * Z n‖
        ≤ ∑ n ∈ D.A.filter (fun n => D.r n < m), ‖(D.α n * (D.weight n : 𝕜)) * Z n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ D.A.filter (fun n => D.r n < m),
            2 * m * (sL (D.record n).root * tauN n / DN n) := Finset.sum_le_sum hterm
      _ = 2 * m * ∑ n ∈ D.A.filter (fun n => D.r n < m),
            sL (D.record n).root * tauN n / DN n := by rw [Finset.mul_sum]
      _ ≤ 2 * m * (m : ℝ) ^ (-(20 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_sL_mul_tauN_div_DN_le hml _
            (fun n => (D.record n).root) (fun n hn => ?_) (fun n hn => ?_)) (by positivity)
          · have hnA := (Finset.mem_filter.1 hn).1
            exact ⟨(hD.isBlockLabel hnA).isLabel, hnm n hnA⟩
          · have hnA := (Finset.mem_filter.1 hn).1
            exact ⟨(hD.isRoot hnA).isLabel, hD.root_lt hnA⟩
  -- long labels
  obtain ⟨β, e, hβe0, hsplit, hβ, he, hdisj⟩ := hsel D.testFamily hD.testFamily_valid
  set Al := D.A.filter (fun n => ¬ D.r n < m) with hAl
  have hAlA : ∀ n ∈ Al, n ∈ D.A := fun n hn => (Finset.mem_filter.1 hn).1
  have hAlsub : Al ⊆ D.testFamily.A.filter (fun n => P < tauN n) := fun n hn =>
    Finset.mem_filter.2 ⟨hAlA n hn, hA n (hAlA n hn)⟩
  set c : ℕ → Fin m → ℝ := fun n i =>
    ((((D.R n).filter fun j => (D.entry n j).I.Meets (K i)).card : ℝ) / D.r n) ^ pN n with hc
  have hc0 : ∀ n i, 0 ≤ c n i := fun n i => Real.rpow_nonneg (by positivity) _
  have hterm : ∀ n ∈ Al, D.weight n * ‖Z n‖ ≤
      ∑ i ∈ H, c n i * β i n + ∑ i ∈ H, c n i * e i n := by
    intro n hn
    have hnA := hAlA n hn
    rw [← Finset.sum_add_distrib]
    calc D.weight n * ‖Z n‖ ≤ D.weight n * ∑ i ∈ H, ‖θ i * pair (D.Q n) (x i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (D.weight_nonneg n)
      _ = ∑ i ∈ H, ‖θ i‖ * (D.weight n * ‖pair (D.Q n) (x i)‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [norm_mul]; ring
      _ ≤ ∑ i ∈ H, 1 * (c n i * (β i n + e i n)) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul (hθ i hi) ?_
            (mul_nonneg (D.weight_nonneg n) (norm_nonneg _)) zero_le_one
          rw [← hsplit i n hnA (hA n hnA)]
          exact weight_mul_norm_pair_Q_le hF hD hnA hi
      _ = ∑ i ∈ H, (c n i * β i n + c n i * e i n) := by simp only [one_mul, mul_add]
  have hα : ∑ n ∈ Al, ‖D.α n‖ ^ (4 / 3 : ℝ) ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _) hD.α_norm
  have hδ0 : 0 ≤ DN m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (DN_pos m).le _
  have hU : ∑ n ∈ Al, ‖D.α n‖ * ∑ i ∈ H, c n i * β i n ≤
      3 * √(H.card : ℝ) * DN m ^ (-(1 / 2 : ℝ)) := by
    refine sum_mul_le_of_sum_pow_four_le Al (fun _ _ => norm_nonneg _) hα
      (fun n _ => Finset.sum_nonneg fun i _ => mul_nonneg (hc0 n i) (hβe0 i n).1)
      (by positivity) ?_
    have h := sum_pow_four_sum_mul_le H Al c (fun n i => β i n) (C := 3)
      (fun n hn => by
        have hnA := hAlA n hn
        have hr : m ≤ D.r n := by have := (Finset.mem_filter.1 hn).2; omega
        have := sum_sq_rpow_card_div_le hF hD hnA hml (hnm n hnA) hHm hr
        norm_num
        exact this)
      (fun _ => DN m ^ (-(1 / 2 : ℝ))) (fun i _ =>
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hAlsub fun _ _ _ => by positivity)
          (hβ i))
    refine h.trans (le_of_eq ?_)
    have hs : (√(H.card : ℝ)) ^ 4 = ((H.card : ℝ)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_const, nsmul_eq_mul,
      show (3 * √(H.card : ℝ) * DN m ^ (-(1 / 2 : ℝ))) ^ 4 =
        3 ^ 4 * (√(H.card : ℝ)) ^ 4 * (DN m ^ (-(1 / 2 : ℝ))) ^ 4 by ring, hs]
    ring
  have hE : ∑ n ∈ Al, ‖D.α n‖ * ∑ i ∈ H, c n i * e i n ≤ (H.card : ℝ) ^ (1 / 4 : ℝ) := by
    refine sum_mul_le_of_sum_pow_four_le Al (fun _ _ => norm_nonneg _) hα
      (fun n _ => Finset.sum_nonneg fun i _ => mul_nonneg (hc0 n i) (hβe0 i n).2)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    have h := sum_pow_four_sum_mul_le_of_disjoint H Al c (fun n i => e i n)
      (fun n _ i _ => hc0 n i) (fun n hn i _ => rpow_card_div_le_one hD (hAlA n hn) (K i))
      (fun n _ i _ => (hβe0 i n).2) (fun n _ i _ i' _ hne => hdisj i i' hne n)
    refine h.trans ?_
    calc ∑ i ∈ H, ∑ n ∈ Al, e i n ^ 4 ≤ ∑ i ∈ H, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hAlsub fun _ _ _ => by positivity)
            (he i)
      _ = ((H.card : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Real.rpow_natCast,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have hlong : ‖∑ n ∈ Al, (D.α n * (D.weight n : 𝕜)) * Z n‖ ≤
      3 * √(H.card : ℝ) * DN m ^ (-(1 / 2 : ℝ)) + (H.card : ℝ) ^ (1 / 4 : ℝ) := by
    calc ‖∑ n ∈ Al, (D.α n * (D.weight n : 𝕜)) * Z n‖
        ≤ ∑ n ∈ Al, ‖D.α n‖ * (D.weight n * ‖Z n‖) := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.weight_nonneg n)]
          ring
      _ ≤ ∑ n ∈ Al, ‖D.α n‖ * (∑ i ∈ H, c n i * β i n + ∑ i ∈ H, c n i * e i n) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hterm n hn) (norm_nonneg _)
      _ = ∑ n ∈ Al, ‖D.α n‖ * ∑ i ∈ H, c n i * β i n +
            ∑ n ∈ Al, ‖D.α n‖ * ∑ i ∈ H, c n i * e i n := by
          rw [← Finset.sum_add_distrib]
          simp only [mul_add]
      _ ≤ _ := add_le_add hU hE
  calc ‖∑ n ∈ D.A.filter (fun n => D.r n < m), (D.α n * (D.weight n : 𝕜)) * Z n +
        ∑ n ∈ Al, (D.α n * (D.weight n : 𝕜)) * Z n‖
      ≤ 2 * m * (m : ℝ) ^ (-(20 : ℝ)) +
          (3 * √(H.card : ℝ) * DN m ^ (-(1 / 2 : ℝ)) + (H.card : ℝ) ^ (1 / 4 : ℝ)) :=
        (norm_add_le _ _).trans (add_le_add hshort hlong)
    _ = _ := by ring

end RecordSelect

/-! ### Lemma (low:one) -/

section Main

/-- The raw bound `Φ_m(h) = m^{-9} + 3 √h D_m^{-1/2} + 2 h^{1/4}` of Lemma (low:one). -/
def blockBound (m h : ℕ) : ℝ :=
  (m : ℝ) ^ (-(9 : ℝ)) + 3 * √(h : ℝ) * DN m ^ (-(1 / 2 : ℝ)) + 2 * (h : ℝ) ^ (1 / 4 : ℝ)

theorem blockBound_nonneg (m h : ℕ) : 0 ≤ blockBound m h := by
  unfold blockBound
  have h1 : 0 ≤ (m : ℝ) ^ (-(9 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : 0 ≤ DN m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (DN_pos m).le _
  have h3 : 0 ≤ (h : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

/-- `3 + 3 D^{1/2} ≤ D^{3/4}` for `D ≥ 10^{100}`. -/
theorem three_add_three_mul_rpow_le {D : ℝ} (hD : (10 : ℝ) ^ 100 ≤ D) :
    3 + 3 * D ^ (1 / 2 : ℝ) ≤ D ^ (3 / 4 : ℝ) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  set u := D ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hD0.le _
  have hu4 : u ^ 4 = D := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h2 : D ^ (1 / 2 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h3 : D ^ (3 / 4 : ℝ) = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hu4' : 4 ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [hu4] at this
    linarith [show (4 : ℝ) ^ 4 ≤ 10 ^ 100 by norm_num]
  rw [h2, h3]
  nlinarith [mul_le_mul_of_nonneg_right hu4' (sq_nonneg u)]

/-- **The numerics of Lemma (low:one)**: `m^{-1/2} Φ_m(h) ≤ min (d_m (h/m)^{p_m}, 6 √(h/m))` for
`1 ≤ h ≤ m`. -/
theorem rpow_neg_half_mul_blockBound_le {m h : ℕ} (hm : IsLabel S.t₀ m) (h1 : 1 ≤ h)
    (hhm : h ≤ m) :
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * blockBound m h ≤
      min (dN m * ((h : ℝ) / m) ^ pN m) (6 * √((h : ℝ) / m)) := by
  have hM0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hm.two_le : 0 < m)
  have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans (by norm_num) hm.two_le : 1 ≤ m)
  have hX1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hX0 : (0 : ℝ) < h := by linarith
  have hXM : (h : ℝ) ≤ m := by exact_mod_cast hhm
  have hε := hm.epsN_lt
  have hε0 := epsN_nonneg m
  have hD := hm.DN_ge
  have hD0 := DN_pos m
  have hDM : DN m = (m : ℝ) ^ epsN m := rfl
  have hp : pN m = 1 / 2 - epsN m := rfl
  have hw0 : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hM0.le _
  have hm9 : (m : ℝ) ^ (-(9 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hδ1 : DN m ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_DN m) (by norm_num)
  have hδ0 : 0 ≤ DN m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hD0.le _
  have hsq1 : 1 ≤ √(h : ℝ) := Real.one_le_sqrt.2 hX1
  have hq : (h : ℝ) ^ (1 / 4 : ℝ) ≤ √(h : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  refine le_min ?_ ?_
  · -- the bound `d_m (h/m)^{p_m}`
    have hXp1 : 1 ≤ (h : ℝ) ^ pN m := Real.one_le_rpow hX1 (by rw [hp]; linarith)
    have hsqrt : √(h : ℝ) ≤ (h : ℝ) ^ pN m * DN m := by
      rw [Real.sqrt_eq_rpow, show (1 / (2 : ℝ)) = pN m + epsN m by rw [hp]; ring,
        Real.rpow_add hX0, hDM]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0.le hXM hε0)
        (Real.rpow_nonneg hX0.le _)
    have h14 : (h : ℝ) ^ (1 / 4 : ℝ) ≤ (h : ℝ) ^ pN m :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hp]; linarith)
    have hDD : DN m * DN m ^ (-(1 / 2 : ℝ)) = DN m ^ (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = 1 + (-(1 / 2 : ℝ)) by norm_num, Real.rpow_add hD0, Real.rpow_one]
      norm_num
    have hΦ : blockBound m h ≤ (h : ℝ) ^ pN m * DN m ^ (3 / 4 : ℝ) := by
      unfold blockBound
      have h3 := three_add_three_mul_rpow_le hD
      have t2 : 3 * √(h : ℝ) * DN m ^ (-(1 / 2 : ℝ)) ≤
          3 * ((h : ℝ) ^ pN m * DN m ^ (1 / 2 : ℝ)) := by
        rw [← hDD]
        have := mul_le_mul_of_nonneg_right hsqrt hδ0
        nlinarith
      have hXp0 : 0 ≤ (h : ℝ) ^ pN m := by linarith
      calc (m : ℝ) ^ (-(9 : ℝ)) + 3 * √(h : ℝ) * DN m ^ (-(1 / 2 : ℝ)) +
            2 * (h : ℝ) ^ (1 / 4 : ℝ)
          ≤ (h : ℝ) ^ pN m + 3 * ((h : ℝ) ^ pN m * DN m ^ (1 / 2 : ℝ)) +
            2 * (h : ℝ) ^ pN m := by linarith
        _ = (h : ℝ) ^ pN m * (3 + 3 * DN m ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (h : ℝ) ^ pN m * DN m ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h3 hXp0
    have e : dN m * ((h : ℝ) / m) ^ pN m =
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * ((h : ℝ) ^ pN m * DN m ^ (3 / 4 : ℝ)) := by
      have hmp : (m : ℝ) ^ pN m = (m : ℝ) ^ (1 / 2 : ℝ) * (DN m)⁻¹ := by
        rw [hp, sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_neg hM0.le, ← hDM]
      have hmh : (m : ℝ) ^ (-(1 / 2 : ℝ)) = ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hM0.le _
      have hD34 : DN m ^ (3 / 4 : ℝ) = dN m * DN m := by
        rw [dN, show (3 / 4 : ℝ) = -(1 / 4) + 1 by norm_num, Real.rpow_add hD0, Real.rpow_one]
      have hmpos : (0 : ℝ) < (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM0 _
      rw [Real.div_rpow hX0.le hM0.le, hmp, hmh, hD34]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hΦ hw0
  · -- the bound `6 √(h/m)`
    have e : √((h : ℝ) / m) = √(h : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div' _ hM0.le, Real.sqrt_eq_rpow (m : ℝ), Real.rpow_neg hM0.le,
        div_eq_mul_inv]
    rw [e]
    unfold blockBound
    have hb : (m : ℝ) ^ (-(9 : ℝ)) + 3 * √(h : ℝ) * DN m ^ (-(1 / 2 : ℝ)) +
        2 * (h : ℝ) ^ (1 / 4 : ℝ) ≤ 6 * √(h : ℝ) := by
      have := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 3 * √(h : ℝ))
      linarith
    calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) ^ (-(9 : ℝ)) +
          3 * √(h : ℝ) * DN m ^ (-(1 / 2 : ℝ)) + 2 * (h : ℝ) ^ (1 / 4 : ℝ))
        ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (6 * √(h : ℝ)) := mul_le_mul_of_nonneg_left hb hw0
      _ = 6 * (√(h : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

/-- **The raw bound of Lemma (low:one)**: `|∑_{i ∈ H} θ_i v(x_i)| ≤ Φ_m(h)` for atoms `v` with
`min I_v > P(m)`. -/
theorem norm_sum_pair_block_le_raw {m P : ℕ} (hm : IsBlockLabel S.t₀ m)
    (hP : tauN m + S.t₀ + m ^ 10 < P) {x : Fin m → ℕ →₀ 𝕜} {K : Fin m → LevelInterval}
    {H : Finset (Fin m)} (hH : H.Nonempty) (hF : SuccFamily S H x K)
    (hsel : SelectCondition S m P fun i => ι 𝕜 S (x i)) {θ : Fin m → 𝕜}
    (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1) :
    ∀ a ∈ V 𝕜 S, P < a.I.lo → ‖∑ i ∈ H, θ i * pair a.f (x i)‖ ≤ blockBound m H.card := by
  have hml : IsLabel S.t₀ m := hm.isLabel
  have hM0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hml.two_le : 0 < m)
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hml.two_le
  have hh1 : (1 : ℝ) ≤ H.card := by exact_mod_cast hH.card_pos
  have hHm : H.card ≤ m := by
    have := Finset.card_le_univ H
    rwa [Fintype.card_fin] at this
  have hhm : (H.card : ℝ) ≤ m := by exact_mod_cast hHm
  have hδ0 : 0 ≤ DN m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (DN_pos m).le _
  have hmid : 0 ≤ 3 * √(H.card : ℝ) * DN m ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by positivity) hδ0
  have hm9 : 0 ≤ (m : ℝ) ^ (-(9 : ℝ)) := Real.rpow_nonneg hM0.le _
  have h14 : 1 ≤ (H.card : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
  have hq4 : (H.card : ℝ) ^ (1 / qExp) ≤ (H.card : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num [qExp])
  -- `m · m^{-10} = m^{-9}` and `m^{11} m^{-20} = m^{-9}`
  have e9 : (m : ℝ) ^ (-(9 : ℝ)) = (m : ℝ) * (m : ℝ) ^ (-(10 : ℝ)) := by
    rw [show (-(9 : ℝ)) = 1 + (-(10 : ℝ)) by norm_num, Real.rpow_add hM0, Real.rpow_one]
  have e9' : (m : ℝ) ^ (-(9 : ℝ)) = (m : ℝ) ^ 11 * (m : ℝ) ^ (-(20 : ℝ)) := by
    rw [show (-(9 : ℝ)) = ((11 : ℕ) : ℝ) + (-(20 : ℝ)) by norm_num, Real.rpow_add hM0,
      Real.rpow_natCast]
  have hm10 : 0 ≤ (m : ℝ) ^ (-(10 : ℝ)) := Real.rpow_nonneg hM0.le _
  have hm20 : 0 ≤ (m : ℝ) ^ (-(20 : ℝ)) := Real.rpow_nonneg hM0.le _
  apply V_induction
  · -- initial atoms
    intro a ha _ 
    have h2 : ‖∑ i ∈ H, θ i * pair a.f (x i)‖ ≤ 2 := by
      rcases ha with ((⟨j, rfl⟩ | ⟨t, i, ht, rfl⟩) | ⟨hf0, -, -⟩)
      · exact hF.norm_sum_le_two hθ (coordAtom_mem_V j)
          (by simp [coordAtom, LevelInterval.single])
      · exact hF.norm_sum_le_two hθ (walshAtom_mem_V ht i)
          (by simp [walshAtom, LevelInterval.pairOf])
      · rw [hf0]
        simp
    unfold blockBound
    linarith
  · -- record atoms
    rintro T hT - a ⟨D, hD, hf, hadm⟩ haI
    have hDV := hD.mono S hT
    rw [hf]
    have hA : ∀ n ∈ D.A, P < tauN n := fun n hn => lt_of_lt_of_le haI (hadm.lo_le_tauN n hn)
    refine (norm_sum_pair_record_le hm (by omega) hF hsel hθ hDV hA).trans ?_
    have h2m : 2 * (m : ℝ) ≤ (m : ℝ) ^ 11 := by
      have : (2 : ℝ) ≤ (m : ℝ) ^ 10 :=
        hM2.trans (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have : 2 * (m : ℝ) * (m : ℝ) ^ (-(20 : ℝ)) ≤ (m : ℝ) ^ (-(9 : ℝ)) := by
      rw [e9']; exact mul_le_mul_of_nonneg_right h2m hm20
    unfold blockBound
    linarith
  · -- group atoms
    rintro T hT - a ⟨G, hG, hf, hadm⟩ haI
    have hGV := hG.mono S hT
    rw [hf]
    have hε : ∀ l ∈ G.s, ‖G.α l‖ ≤ (m : ℝ) ^ (-(10 : ℝ)) := fun l hl => by
      refine (hadm.left l hl).trans ((Real.exp_le_exp.2 ?_).trans hml.exp_le)
      have : (tauN m : ℝ) ≤ a.I.lo := by exact_mod_cast (by omega : tauN m ≤ a.I.lo)
      linarith
    refine (norm_sum_pair_group_le hF hθ hGV hm10 hε).trans ?_
    have : cStar * (2 * H.card * (m : ℝ) ^ (-(10 : ℝ))) ≤ (m : ℝ) ^ (-(9 : ℝ)) := by
      rw [e9, cStar]
      have := mul_le_mul_of_nonneg_right hhm hm10
      nlinarith
    unfold blockBound
    linarith

/-- **Lemma (low:one)** for successive vectors indexed by `Fin m`. -/
theorem norm_pair_block_le_of_succFamily {m P : ℕ} (hm : IsBlockLabel S.t₀ m)
    (hP : tauN m + S.t₀ + m ^ 10 < P) {x : Fin m → ℕ →₀ 𝕜} {K : Fin m → LevelInterval}
    {H : Finset (Fin m)} (hF : SuccFamily S H x K)
    (hsel : SelectCondition S m P fun i => ι 𝕜 S (x i)) {θ : Fin m → 𝕜}
    (hθ : ∀ i ∈ H, ‖θ i‖ ≤ 1) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (haI : P < a.I.lo) :
    ‖pair a.f ((((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) • ∑ i ∈ H, θ i • x i)‖ ≤
      min (dN m * ((H.card : ℝ) / m) ^ pN m) (6 * Real.sqrt ((H.card : ℝ) / m)) := by
  have e : pair a.f ((((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) • ∑ i ∈ H, θ i • x i) =
      (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) * ∑ i ∈ H, θ i * pair a.f (x i) := by
    rw [pair_smul_right, pair_sum_right]
    simp only [pair_smul_right]
  rw [e, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rcases H.eq_empty_or_nonempty with rfl | hH
  · have hp : 0 < pN m := by
      have := hm.isLabel.epsN_lt
      rw [pN]; linarith
    simp only [Finset.sum_empty, norm_zero, mul_zero, Finset.card_empty, Nat.cast_zero, zero_div,
      Real.zero_rpow hp.ne', Real.sqrt_zero, min_self, le_refl]
  · have hHm : H.card ≤ m := by
      have := Finset.card_le_univ H
      rwa [Fintype.card_fin] at this
    exact le_trans (mul_le_mul_of_nonneg_left
      (norm_sum_pair_block_le_raw hm hP hH hF hsel hθ a ha haI)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (rpow_neg_half_mul_blockBound_le hm.isLabel hH.card_pos hHm)

end Main

end NormAttainment.Construction
