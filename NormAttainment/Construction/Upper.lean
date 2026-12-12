module

public import NormAttainment.Construction.Estimates

/-!
# The upper estimate (low:upper) (Section 2.7 of the draft)

For finite vectors `x_1, …, x_k` in the unit ball with successive support intervals,
`‖∑_i x_i‖ ≤ 20 k^{3/4}` (`norm_sum_successive_le`; the general form for a finite set of indices
of any linear order is `norm_ι_sum_le_of_successive`).

## Proof

Induction on the height of the testing atom `v`, for all successive lists at once
(`Upper.UpperBound`): `|v(∑_{i ∈ s} x_i)| ≤ 20 |s|^{3/4}`. Write `k = |s|`.

* **Initial atoms** are supported in at most two consecutive levels, which meet at most two of the
  support intervals: the cost is at most `2 ≤ 20 k^{3/4}`.
* **Group atoms** `v = c_* ∑_l α_l v_l`, `‖α‖_{q'} ≤ 1`. A vector is *crossing* if its interval
  meets two child footprints. A crossing interval meeting the footprint `J_l` contains an endpoint
  of `J_l`, so each child meets at most two crossing intervals. Hence, by (low:q) on each crossing
  vector, `∑_l |v_l(∑_{crossing} x_i)|^q ≤ 2^{q-1} ∑_{crossing i} ∑_l |v_l(x_i)|^q
  ≤ 2^{q-1} c_*^{-q} k`. The other vectors are partitioned among the children (sets `N_l`), and by
  induction `∑_l |v_l(∑_{N_l} x_i)|^q ≤ 20^q ∑_l |N_l|^{3q/4} ≤ 20^q k^{3q/4}` (`3q/4 = 24 ≥ 1`).
  Hölder with `‖α‖_{q'} ≤ 1` gives `|v(∑ x_i)| ≤ c_* (2 c_*^{-1} + 20) k^{3/4} = 4 k^{3/4}`.
* **Record atoms** `v = ∑_n α_n w_n Q_n`, `‖α‖_{4/3} ≤ 1`, `Q_n = D_n^{-1} r_n^{-p_n} ∑_{j ∈ R_n}
  θ_j d_j`. Two families of strictly successive intervals of sizes `a, b` have at most `a + b`
  meeting pairs (`Upper.sum_card_filter_meets_le`).
  - Labels with `r_n < k`: if the entry `d_j` meets `h_j` of the support intervals, then
    `∑_j h_j ≤ r_n + k ≤ 2k`, and by induction on the constituents of the entries and Hölder,
    `|Q_n(∑ x_i)| ≤ D_n^{-1} r_n^{-p_n} 20 r_n^{1/4} (2k)^{3/4} ≤ 20 D_n^{-1} (2k)^{3/4}`. In total
    these labels cost at most `20 (2k)^{3/4} ∑_n s_{K(n)}/D_n ≤ 10^{-7} k^{3/4}` by (low:C).
  - Labels with `r_n ≥ k`: let `R_{ni}` be the entries of `R_n` meeting the interval of `x_i` and
    `q_{ni} = |R_{ni}|`. Then `w_n Q_n(x_i) = (q_{ni}/r_n)^{p_n} c_{ni}`, where `c_{ni}` is the
    value on `x_i` of the block test with parameters `q_{ni}, R_{ni}` (`weight_mul_pair_Q_eq`),
    and `∑_n |c_{ni}|^4 ≤ ‖x_i‖^4 ≤ 1` by (low:four) for fixed block tests. Hölder over the pairs
    `(n, i)` with the exponents `4/3` and `4`, together with
    `∑_i (q_{ni}/r_n)^{4p_n/3} ≤ ∑_i (q_{ni}/r_n)^{1/2} ≤ √k (∑_i q_{ni}/r_n)^{1/2} ≤ √(2k)`
    (`p_n ≥ 3/8` and `∑_i q_{ni} ≤ r_n + k ≤ 2 r_n`), bounds these labels by
    `√(2k) k^{1/4} ≤ 2 k^{3/4}`.

  This replaces the "squared-row inequality" of the draft for `r_n ≥ k` by Hölder over pairs.
-/

@[expose] public section

noncomputable section

open Filter

namespace NormAttainment.Construction

namespace Upper

/-! ### Counting meeting pairs of two successive families of intervals -/

/-- In a family of strictly successive intervals, at most one member meets `J` without ending
before the end of `J`. -/
theorem card_filter_meets_not_hi_lt_le {ι : Type*} [LinearOrder ι] {s : Finset ι}
    {K : ι → LevelInterval} (hK : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i'))
    (J : LevelInterval) :
    (s.filter fun i => (K i).Meets J ∧ ¬ (K i).hi < J.hi).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi i' hi'
  rw [Finset.mem_filter] at hi hi'
  obtain ⟨his, ⟨h1, h2⟩, h3⟩ := hi
  obtain ⟨his', ⟨h1', h2'⟩, h3'⟩ := hi'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hK i his i' his' h
    unfold LevelInterval.Precedes at this
    omega
  · have := hK i' his' i his h
    unfold LevelInterval.Precedes at this
    omega

/-- In a family of strictly successive intervals, at most one member meets `K` and ends after the
end of `K`. -/
theorem card_filter_meets_hi_lt_le {κ : Type*} [LinearOrder κ] {R : Finset κ}
    {I : κ → LevelInterval} (hI : ∀ j ∈ R, ∀ j' ∈ R, j < j' → (I j).Precedes (I j'))
    (K : LevelInterval) :
    (R.filter fun j => K.Meets (I j) ∧ K.hi < (I j).hi).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro j hj j' hj'
  rw [Finset.mem_filter] at hj hj'
  obtain ⟨hjs, ⟨h1, h2⟩, h3⟩ := hj
  obtain ⟨hjs', ⟨h1', h2'⟩, h3'⟩ := hj'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hI j hjs j' hjs' h
    unfold LevelInterval.Precedes at this
    omega
  · have := hI j' hjs' j hjs h
    unfold LevelInterval.Precedes at this
    omega

/-- **Counting meeting pairs.** For two families of strictly successive intervals, indexed by
`s` and `R`, the number of meeting pairs is at most `|R| + |s|`: for each `I_j` at most one
meeting `K_i` does not end before the end of `I_j`, and for each `K_i` at most one meeting `I_j`
ends after the end of `K_i`. -/
theorem sum_card_filter_meets_le {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {s : Finset ι} {R : Finset κ} {K : ι → LevelInterval} {I : κ → LevelInterval}
    (hK : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i'))
    (hI : ∀ j ∈ R, ∀ j' ∈ R, j < j' → (I j).Precedes (I j')) :
    ∑ j ∈ R, (s.filter fun i => (K i).Meets (I j)).card ≤ R.card + s.card := by
  classical
  have h1 : ∀ j ∈ R, (s.filter fun i => (K i).Meets (I j)).card ≤
      1 + (s.filter fun i => (K i).Meets (I j) ∧ (K i).hi < (I j).hi).card := by
    intro j _
    rw [← Finset.card_filter_add_card_filter_not (s := s.filter fun i => (K i).Meets (I j))
      (fun i => (K i).hi < (I j).hi), Finset.filter_filter, Finset.filter_filter, add_comm]
    exact Nat.add_le_add_right (card_filter_meets_not_hi_lt_le hK (I j)) _
  have h2 : ∑ j ∈ R, (s.filter fun i => (K i).Meets (I j) ∧ (K i).hi < (I j).hi).card =
      ∑ i ∈ s, (R.filter fun j => (K i).Meets (I j) ∧ (K i).hi < (I j).hi).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ j ∈ R, (s.filter fun i => (K i).Meets (I j)).card
      ≤ ∑ j ∈ R, (1 + (s.filter fun i => (K i).Meets (I j) ∧ (K i).hi < (I j).hi).card) :=
        Finset.sum_le_sum h1
    _ = R.card + ∑ i ∈ s, (R.filter fun j => (K i).Meets (I j) ∧ (K i).hi < (I j).hi).card := by
        rw [Finset.sum_add_distrib, h2, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ R.card + ∑ _i ∈ s, 1 := by
        gcongr with i hi
        exact card_filter_meets_hi_lt_le hI (K i)
    _ = R.card + s.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

/-- An interval meeting two disjoint intervals `J` and `J'` contains an endpoint of `J`. -/
theorem meets_single_of_meets {K J J' : LevelInterval} (hJ : J.Precedes J' ∨ J'.Precedes J)
    (h : K.Meets J) (h' : K.Meets J') :
    K.Meets (LevelInterval.single J.lo) ∨ K.Meets (LevelInterval.single J.hi) := by
  simp only [LevelInterval.Meets, LevelInterval.single, LevelInterval.Precedes] at *
  omega

/-! ### Hölder's inequality for scalar sums -/

/-- **Hölder's inequality** for a sum of products of scalars. -/
theorem norm_sum_mul_le {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι) (α a : ι → 𝕜)
    {p p' : ℝ} (hpp : p.HolderConjugate p') :
    ‖∑ i ∈ s, α i * a i‖ ≤
      (∑ i ∈ s, ‖α i‖ ^ p') ^ (1 / p') * (∑ i ∈ s, ‖a i‖ ^ p) ^ (1 / p) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) hpp.symm (fun i _ => norm_nonneg _)
    (fun i _ => norm_nonneg _)

/-- **Hölder's inequality** with coefficients in the unit ball of `ℓ_{p'}`. -/
theorem norm_sum_mul_le_of_sum_rpow_le_one {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι)
    (α a : ι → 𝕜) {p p' : ℝ} (hpp : p.HolderConjugate p') (hα : ∑ i ∈ s, ‖α i‖ ^ p' ≤ 1) :
    ‖∑ i ∈ s, α i * a i‖ ≤ (∑ i ∈ s, ‖a i‖ ^ p) ^ (1 / p) := by
  refine (norm_sum_mul_le s α a hpp).trans ?_
  have h0 : 0 ≤ (∑ i ∈ s, ‖a i‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have h1 : (∑ i ∈ s, ‖α i‖ ^ p') ^ (1 / p') ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hα
      (by have := hpp.symm.pos; positivity)
  calc _ ≤ 1 * (∑ i ∈ s, ‖a i‖ ^ p) ^ (1 / p) := mul_le_mul_of_nonneg_right h1 h0
    _ = _ := one_mul _

theorem holderConjugate_qExp_qDual : qExp.HolderConjugate qDual :=
  ⟨by norm_num [qExp, qDual], by norm_num [qExp], by norm_num [qDual]⟩

theorem holderConjugate_four : (4 : ℝ).HolderConjugate (4 / 3) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### The induction hypothesis -/

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- A functional supported in the coordinates of `I` vanishes on vectors supported in the
coordinates of an interval not meeting `I`. -/
theorem pair_eq_zero_of_not_meets {f x : ℕ →₀ 𝕜} {I J : LevelInterval}
    (hf : f.support ⊆ I.coords S.t₀) (hx : x.support ⊆ J.coords S.t₀) (h : ¬ I.Meets J) :
    pair f x = 0 :=
  pair_eq_zero_of_disjoint f x (Finset.disjoint_of_subset_left hf
    (Finset.disjoint_of_subset_right hx (LevelInterval.disjoint_coords h)))

/-- **The bound (low:upper) for one atom**: `|v(∑_{i ∈ s} x_i)| ≤ 20 |s|^{3/4}` for all
finite vectors `x_i` in the unit ball with strictly successive support intervals `K_i`. -/
def UpperBound (κ : Type*) [LinearOrder κ] (a : Atom 𝕜) : Prop :=
  ∀ (s : Finset κ) (x : κ → ℕ →₀ 𝕜) (K : κ → LevelInterval), (∀ i ∈ s, ‖ι 𝕜 S (x i)‖ ≤ 1) →
    (∀ i ∈ s, (x i).support ⊆ (K i).coords S.t₀) →
    (∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i')) →
    ‖pair a.f (∑ i ∈ s, x i)‖ ≤ 20 * (s.card : ℝ) ^ (3 / 4 : ℝ)

variable {κ : Type*} [LinearOrder κ]

omit [LinearOrder κ] in
/-- An atom has modulus at most the number of support intervals meeting its footprint on a
sum of vectors in the unit ball. -/
theorem norm_pair_sum_le_card {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) (s : Finset κ)
    (x : κ → ℕ →₀ 𝕜) (K : κ → LevelInterval) (hx : ∀ i ∈ s, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hK : ∀ i ∈ s, (x i).support ⊆ (K i).coords S.t₀) :
    ‖pair a.f (∑ i ∈ s, x i)‖ ≤ (s.filter fun i => (K i).Meets a.J).card := by
  classical
  rw [pair_sum_right, Finset.natCast_card_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  split_ifs with hm
  · exact (norm_pair_le_norm_ι ha (x i)).trans (hx i hi)
  · rw [pair_eq_zero_of_not_meets S (basic_of_mem_V S a ha).support_subset (hK i hi)
      fun h => hm h.symm, norm_zero]

/-- A natural number at most `2` and at most `|s|` is at most `20 |s|^{3/4}`. -/
theorem natCast_le_twenty_mul_rpow {m n : ℕ} (hm : m ≤ 2) (hmn : m ≤ n) :
    (m : ℝ) ≤ 20 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : m = 0 := by omega
    subst this; simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    linarith

/-- **(low:upper), initial atoms**: they are supported in at most two consecutive levels. -/
theorem upperBound_initial {a : Atom 𝕜} (ha : a ∈ initialAtoms 𝕜 S) : UpperBound S κ a := by
  intro s x K hx hK hs
  have haV := initialAtoms_subset_V ha
  have hJ : a.f = 0 ∨ a.J.hi ≤ a.J.lo + 1 := by
    rcases ha with ((⟨j, rfl⟩ | ⟨t, i, _, rfl⟩) | ⟨hf, _, _⟩)
    · exact Or.inr (Nat.le_succ _)
    · exact Or.inr le_rfl
    · exact Or.inl hf
  rcases hJ with hf | hJ
  · rw [hf, pair_zero_left, norm_zero]; positivity
  refine (norm_pair_sum_le_card S haV s x K hx hK).trans (natCast_le_twenty_mul_rpow ?_
    (Finset.card_filter_le _ _))
  have := LevelInterval.card_filter_meets_le hs a.J
  omega

/-! ### Real inequalities -/

/-- If `X^{1/q} ≤ M` then `X ≤ M^q`. -/
theorem le_rpow_of_rpow_one_div_le {X M q : ℝ} (hX : 0 ≤ X) (hq : 0 < q)
    (h : X ^ (1 / q) ≤ M) : X ≤ M ^ q := by
  have := Real.rpow_le_rpow (Real.rpow_nonneg hX _) h hq.le
  rwa [← Real.rpow_mul hX, one_div_mul_cancel hq.ne', Real.rpow_one] at this

/-- If `B_l ≤ 20 a_l^{3/4}` and `∑ a_l ≤ k`, then `(∑ B_l^q)^{1/q} ≤ 20 k^{3/4}` (`3q/4 ≥ 1`). -/
theorem sum_rpow_qExp_le {ι : Type*} (s : Finset ι) (B a : ι → ℝ) {k : ℝ}
    (hB0 : ∀ l ∈ s, 0 ≤ B l) (ha0 : ∀ l ∈ s, 0 ≤ a l)
    (hB : ∀ l ∈ s, B l ≤ 20 * a l ^ (3 / 4 : ℝ)) (hk : ∑ l ∈ s, a l ≤ k) :
    (∑ l ∈ s, B l ^ qExp) ^ (1 / qExp) ≤ 20 * k ^ (3 / 4 : ℝ) := by
  have hsum0 : 0 ≤ ∑ l ∈ s, a l := Finset.sum_nonneg ha0
  have hk0 : 0 ≤ k := hsum0.trans hk
  have h1 : ∑ l ∈ s, B l ^ qExp ≤ (20 * k ^ (3 / 4 : ℝ)) ^ qExp := by
    calc ∑ l ∈ s, B l ^ qExp ≤ ∑ l ∈ s, (20 : ℝ) ^ qExp * a l ^ (24 : ℝ) := by
          refine Finset.sum_le_sum fun l hl => ?_
          calc B l ^ qExp ≤ (20 * a l ^ (3 / 4 : ℝ)) ^ qExp :=
                Real.rpow_le_rpow (hB0 l hl) (hB l hl) qExp_pos.le
            _ = (20 : ℝ) ^ qExp * a l ^ (24 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (ha0 l hl) _),
                  ← Real.rpow_mul (ha0 l hl), show (3 / 4 : ℝ) * qExp = 24 by norm_num [qExp]]
      _ = (20 : ℝ) ^ qExp * ∑ l ∈ s, a l ^ (24 : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (20 : ℝ) ^ qExp * (∑ l ∈ s, a l) ^ (24 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sum_rpow_le_rpow_sum s ha0 (by norm_num)) (by positivity)
      _ ≤ (20 : ℝ) ^ qExp * k ^ (24 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum0 hk (by norm_num)) (by positivity)
      _ = (20 * k ^ (3 / 4 : ℝ)) ^ qExp := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hk0 _), ← Real.rpow_mul hk0,
            show (3 / 4 : ℝ) * qExp = 24 by norm_num [qExp]]
  calc (∑ l ∈ s, B l ^ qExp) ^ (1 / qExp) ≤ ((20 * k ^ (3 / 4 : ℝ)) ^ qExp) ^ (1 / qExp) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun l hl => Real.rpow_nonneg (hB0 l hl) _) h1
          (by norm_num [qExp])
    _ = 20 * k ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel qExp_pos.ne', Real.rpow_one]

/-! ### Group atoms -/

variable {S} in
/-- A valid entry over atoms of modulus at most `M` on `x` has modulus at most `M` on `x`. -/
theorem norm_pair_d_le_of_forall {T : Set (Atom 𝕜)} {e : Entry 𝕜} (he : e.Valid S T)
    {x : ℕ →₀ 𝕜} {M : ℝ} (hM : 0 ≤ M) (hT : ∀ b ∈ T, ‖pair b.f x‖ ≤ M) :
    ‖pair e.d x‖ ≤ M := by
  rw [Entry.pair_d, Fin.sum_univ_two]
  have hk : ∀ k, ‖e.coef k * pair (e.atom k).f x‖ ≤ ‖e.coef k‖ * M := fun k => by
    by_cases hk : e.coef k = 0
    · simp [hk]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hT _ (he.atom_mem k hk)) (norm_nonneg _)
  calc _ ≤ ‖e.coef 0 * pair (e.atom 0).f x‖ + ‖e.coef 1 * pair (e.atom 1).f x‖ :=
        norm_add_le _ _
    _ ≤ ‖e.coef 0‖ * M + ‖e.coef 1‖ * M := add_le_add (hk 0) (hk 1)
    _ = (‖e.coef 0‖ + ‖e.coef 1‖) * M := by ring
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right he.coef_norm hM
    _ = M := one_mul M

/-- The upper bound applies to sub-families. -/
theorem UpperBound.sub {a : Atom 𝕜} (h : UpperBound S κ a)
    {s s' : Finset κ} (hs' : s' ⊆ s) {x : κ → ℕ →₀ 𝕜} {K : κ → LevelInterval}
    (hx : ∀ i ∈ s, ‖ι 𝕜 S (x i)‖ ≤ 1) (hK : ∀ i ∈ s, (x i).support ⊆ (K i).coords S.t₀)
    (hs : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i')) :
    ‖pair a.f (∑ i ∈ s', x i)‖ ≤ 20 * (s'.card : ℝ) ^ (3 / 4 : ℝ) :=
  h s' x K (fun i hi => hx i (hs' hi)) (fun i hi => hK i (hs' hi))
    (fun i hi i' hi' h => hs i (hs' hi) i' (hs' hi') h)

/-- In the group case, at most two crossing vectors meet a child: they contain an endpoint of
its footprint. -/
theorem card_filter_crossing_le {G : GroupAtomData 𝕜} {T : Set (Atom 𝕜)} (hG : G.Valid S T)
    {s : Finset κ} {K : κ → LevelInterval}
    (hs : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i')) {l : ℕ} (hl : l ∈ G.s) :
    ((s.filter fun i => 2 ≤ (G.s.filter fun l' => (G.ch l').J.Meets (K i)).card).filter
      fun i => (G.ch l).J.Meets (K i)).card ≤ 2 := by
  classical
  have hsub : ((s.filter fun i => 2 ≤ (G.s.filter fun l' => (G.ch l').J.Meets (K i)).card).filter
      fun i => (G.ch l).J.Meets (K i)) ⊆
      (s.filter fun i => (K i).Meets (LevelInterval.single (G.ch l).J.lo)) ∪
      (s.filter fun i => (K i).Meets (LevelInterval.single (G.ch l).J.hi)) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_filter] at hi
    obtain ⟨⟨his, h2⟩, hJ⟩ := hi
    obtain ⟨l', hl', hne⟩ : ∃ l' ∈ G.s.filter (fun l' => (G.ch l').J.Meets (K i)), l' ≠ l := by
      by_contra h
      push Not at h
      have hsub : (G.s.filter fun l' => (G.ch l').J.Meets (K i)) ⊆ {l} := fun l' hl' =>
        Finset.mem_singleton.2 (h l' hl')
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    rw [Finset.mem_filter] at hl'
    have hJJ' : (G.ch l).J.Precedes (G.ch l').J ∨ (G.ch l').J.Precedes (G.ch l).J := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr (hG.successive l' hl'.1 l hl h)
      · exact Or.inl (hG.successive l hl l' hl'.1 h)
    rcases meets_single_of_meets hJJ' hJ.symm hl'.2.symm with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨his, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨his, h⟩)
  have h1 : (s.filter fun i => (K i).Meets (LevelInterval.single (G.ch l).J.lo)).card ≤ 1 :=
    (LevelInterval.card_filter_meets_le hs _).trans (by simp [LevelInterval.single])
  have h2 : (s.filter fun i => (K i).Meets (LevelInterval.single (G.ch l).J.hi)).card ≤ 1 :=
    (LevelInterval.card_filter_meets_le hs _).trans (by simp [LevelInterval.single])
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega

omit [LinearOrder κ] in
/-- **The crossing part of a group atom**: if each child meets at most two of the support
intervals of the vectors `x_i`, `i ∈ C`, then `∑_l |v_l(∑_{i ∈ C} x_i)|^q ≤ 20^q |C|`, by the
power mean inequality and (low:q) for each `x_i`. -/
theorem sum_rpow_pair_crossing_le {G : GroupAtomData 𝕜} {T : Set (Atom 𝕜)} (hTV : T ⊆ V 𝕜 S)
    (hG : G.Valid S T) {C : Finset κ} (x : κ → ℕ →₀ 𝕜) (K : κ → LevelInterval)
    (hx : ∀ i ∈ C, ‖ι 𝕜 S (x i)‖ ≤ 1) (hK : ∀ i ∈ C, (x i).support ⊆ (K i).coords S.t₀)
    (hC : ∀ l ∈ G.s, (C.filter fun i => (G.ch l).J.Meets (K i)).card ≤ 2) :
    ∑ l ∈ G.s, ‖pair (G.ch l).f (∑ i ∈ C, x i)‖ ^ qExp ≤ (20 : ℝ) ^ qExp * C.card := by
  classical
  have hchV : ∀ l ∈ G.s, G.ch l ∈ V 𝕜 S := fun l hl => hTV (hG.ch_mem l hl)
  -- each child: at most two crossing vectors contribute
  have hl : ∀ l ∈ G.s, ‖pair (G.ch l).f (∑ i ∈ C, x i)‖ ^ qExp ≤
      (2 : ℝ) ^ qExp * ∑ i ∈ C, ‖pair (G.ch l).f (x i)‖ ^ qExp := by
    intro l hl
    set Cl := C.filter fun i => (G.ch l).J.Meets (K i)
    have hvan : ∀ i ∈ C, i ∉ Cl → pair (G.ch l).f (x i) = 0 := fun i hi hi' =>
      pair_eq_zero_of_not_meets S (basic_of_mem_V S _ (hchV l hl)).support_subset (hK i hi)
        fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
    have he : pair (G.ch l).f (∑ i ∈ C, x i) = ∑ i ∈ Cl, pair (G.ch l).f (x i) := by
      rw [pair_sum_right]
      exact (Finset.sum_subset (Finset.filter_subset _ _) hvan).symm
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Cl)
      (f := fun i => ‖pair (G.ch l).f (x i)‖) (p := qExp) (by norm_num [qExp])
      (fun i _ => norm_nonneg _)
    have hcard : ((Cl.card : ℝ)) ^ (qExp - 1) ≤ (2 : ℝ) ^ qExp := by
      calc ((Cl.card : ℝ)) ^ (qExp - 1) ≤ (2 : ℝ) ^ (qExp - 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hC l hl)
              (by norm_num [qExp])
        _ ≤ (2 : ℝ) ^ qExp := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ‖pair (G.ch l).f (∑ i ∈ C, x i)‖ ^ qExp
        ≤ (∑ i ∈ Cl, ‖pair (G.ch l).f (x i)‖) ^ qExp := by
          rw [he]
          exact Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) qExp_pos.le
      _ ≤ (Cl.card : ℝ) ^ (qExp - 1) * ∑ i ∈ Cl, ‖pair (G.ch l).f (x i)‖ ^ qExp := hpm
      _ ≤ (2 : ℝ) ^ qExp * ∑ i ∈ C, ‖pair (G.ch l).f (x i)‖ ^ qExp :=
          mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  -- (low:q) for each crossing vector
  let v : ℕ → ↥(V 𝕜 S) := fun l =>
    if hl : l ∈ G.s then ⟨G.ch l, hchV l hl⟩ else ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩
  have hv : ∀ l ∈ G.s, (v l).1 = G.ch l := fun l hl => by simp [v, hl]
  have hvs : ∀ l ∈ G.s, ∀ l' ∈ G.s, l < l' → (v l).1.J.Precedes (v l').1.J :=
    fun l hl l' hl' h => by rw [hv l hl, hv l' hl']; exact hG.successive l hl l' hl' h
  have hq : ∀ i ∈ C, ∑ l ∈ G.s, ‖pair (G.ch l).f (x i)‖ ^ qExp ≤ (10 : ℝ) ^ qExp := by
    intro i hi
    have h := sum_rpow_atomEval_le S v hvs (ι 𝕜 S (x i))
    have he : ∑ l ∈ G.s, ‖atomEval 𝕜 S (v l) (ι 𝕜 S (x i))‖ ^ qExp =
        ∑ l ∈ G.s, ‖pair (G.ch l).f (x i)‖ ^ qExp :=
      Finset.sum_congr rfl fun l hl => by rw [atomEval_ι, hv l hl]
    rw [he] at h
    refine le_rpow_of_rpow_one_div_le (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _) qExp_pos (h.trans ?_)
    rw [cStar, inv_div, div_one]
    nlinarith [hx i hi]
  calc ∑ l ∈ G.s, ‖pair (G.ch l).f (∑ i ∈ C, x i)‖ ^ qExp
      ≤ ∑ l ∈ G.s, (2 : ℝ) ^ qExp * ∑ i ∈ C, ‖pair (G.ch l).f (x i)‖ ^ qExp :=
        Finset.sum_le_sum hl
    _ = (2 : ℝ) ^ qExp * ∑ i ∈ C, ∑ l ∈ G.s, ‖pair (G.ch l).f (x i)‖ ^ qExp := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 : ℝ) ^ qExp * ∑ _i ∈ C, (10 : ℝ) ^ qExp :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq) (by positivity)
    _ = (20 : ℝ) ^ qExp * C.card := by
        rw [Finset.sum_const, nsmul_eq_mul, show (20 : ℝ) ^ qExp = 2 ^ qExp * 10 ^ qExp by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
        ring

/-- **(low:upper), group atoms.** The crossing vectors (meeting at least two children) give
`∑_l |v_l(∑_{crossing} x_i)|^q ≤ 20^q k`; the other vectors are distributed among the children,
and the induction hypothesis gives `∑_l |v_l(∑_{N_l} x_i)|^q ≤ 20^q k^{3q/4}`. With Hölder and
the factor `c_* = 1/10`, `|v(∑ x_i)| ≤ 2 k^{1/q} + 2 k^{3/4} ≤ 20 k^{3/4}`. -/
theorem upperBound_group {T : Set (Atom 𝕜)} (hTV : T ⊆ V 𝕜 S) (ih : ∀ b ∈ T, UpperBound S κ b)
    {a : Atom 𝕜} (ha : a ∈ groupAtoms S T) : UpperBound S κ a := by
  classical
  obtain ⟨G, hG, hf, -⟩ := ha
  intro s x K hx hK hs
  rw [hf, G.pair_f]
  rcases Nat.eq_zero_or_pos s.card with hk0 | hk0
  · rw [Finset.card_eq_zero.1 hk0]; simp
  have hk1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hk0
  have hchV : ∀ l ∈ G.s, G.ch l ∈ V 𝕜 S := fun l hl => hTV (hG.ch_mem l hl)
  set cnt : κ → ℕ := fun i => (G.s.filter fun l => (G.ch l).J.Meets (K i)).card with hcnt
  set C := s.filter fun i => 2 ≤ cnt i with hC
  set N := s.filter fun i => ¬ 2 ≤ cnt i with hN
  have hCs : C ⊆ s := Finset.filter_subset _ _
  have hNs : N ⊆ s := Finset.filter_subset _ _
  -- splitting off the crossing vectors
  have hsplit : ∀ l ∈ G.s, pair (G.ch l).f (∑ i ∈ s, x i) =
      pair (G.ch l).f (∑ i ∈ C, x i) +
        pair (G.ch l).f (∑ i ∈ N.filter fun i => (G.ch l).J.Meets (K i), x i) := by
    intro l hl
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 2 ≤ cnt i), pair_add_right]
    congr 1
    rw [pair_sum_right, pair_sum_right]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_).symm
    exact pair_eq_zero_of_not_meets S (basic_of_mem_V S _ (hchV l hl)).support_subset
      (hK i (hNs hi)) fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
  rw [Finset.sum_congr rfl fun l hl => by rw [hsplit l hl, mul_add], Finset.sum_add_distrib,
    norm_mul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
  -- the crossing part
  have hA : ‖∑ l ∈ G.s, G.α l * pair (G.ch l).f (∑ i ∈ C, x i)‖ ≤
      20 * (s.card : ℝ) ^ (1 / qExp) := by
    refine (norm_sum_mul_le_of_sum_rpow_le_one G.s G.α _ holderConjugate_qExp_qDual
      hG.α_norm).trans ?_
    have h := sum_rpow_pair_crossing_le S hTV hG x K (fun i hi => hx i (hCs hi))
      (fun i hi => hK i (hCs hi)) fun l hl => card_filter_crossing_le S hG hs hl
    have hCk : ((C.card : ℝ)) ≤ s.card := by exact_mod_cast Finset.card_le_card hCs
    calc (∑ l ∈ G.s, ‖pair (G.ch l).f (∑ i ∈ C, x i)‖ ^ qExp) ^ (1 / qExp)
        ≤ ((20 : ℝ) ^ qExp * s.card) ^ (1 / qExp) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            (h.trans (mul_le_mul_of_nonneg_left hCk (by positivity))) (by norm_num [qExp])
      _ = 20 * (s.card : ℝ) ^ (1 / qExp) := by
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel qExp_pos.ne', Real.rpow_one]
  -- the other vectors
  have hB : ‖∑ l ∈ G.s, G.α l *
      pair (G.ch l).f (∑ i ∈ N.filter fun i => (G.ch l).J.Meets (K i), x i)‖ ≤
      20 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by
    refine (norm_sum_mul_le_of_sum_rpow_le_one G.s G.α _ holderConjugate_qExp_qDual
      hG.α_norm).trans ?_
    refine sum_rpow_qExp_le G.s _ (fun l => ((N.filter fun i => (G.ch l).J.Meets (K i)).card : ℝ))
      (fun _ _ => norm_nonneg _) (fun _ _ => Nat.cast_nonneg _) (fun l hl => ?_) ?_
    · exact (ih _ (hG.ch_mem l hl)).sub S ((Finset.filter_subset _ _).trans hNs) hx hK hs
    · -- each non-crossing vector meets at most one child
      have hcount : ∑ l ∈ G.s, (N.filter fun i => (G.ch l).J.Meets (K i)).card =
          ∑ i ∈ N, cnt i := by
        simp only [hcnt, Finset.card_filter]
        exact Finset.sum_comm
      have hle : ∑ i ∈ N, cnt i ≤ s.card :=
        calc ∑ i ∈ N, cnt i ≤ ∑ _i ∈ N, 1 := Finset.sum_le_sum fun i hi => by
              have := (Finset.mem_filter.1 hi).2; omega
          _ = N.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ s.card := Finset.card_le_card hNs
      rw [← Nat.cast_sum, hcount]
      exact_mod_cast hle
  have hpow : (s.card : ℝ) ^ (1 / qExp) ≤ (s.card : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num [qExp])
  have hk34 : 0 ≤ (s.card : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc cStar * ‖∑ l ∈ G.s, G.α l * pair (G.ch l).f (∑ i ∈ C, x i) +
        ∑ l ∈ G.s, G.α l *
          pair (G.ch l).f (∑ i ∈ N.filter fun i => (G.ch l).J.Meets (K i), x i)‖
      ≤ cStar * (20 * (s.card : ℝ) ^ (1 / qExp) + 20 * (s.card : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) cStar_pos.le
    _ ≤ 20 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by
        rw [cStar]; nlinarith

/-! ### Record atoms -/

/-- `∑_i a_i^{3/4} ≤ |s|^{1/4} (∑_i a_i)^{3/4}` (Hölder). -/
theorem sum_rpow_three_quarters_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ (3 / 4 : ℝ) ≤ (s.card : ℝ) ^ (1 / 4 : ℝ) * (∑ i ∈ s, a i) ^ (3 / 4 : ℝ) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := fun _ => (1 : ℝ))
    (g := fun i => a i ^ (3 / 4 : ℝ)) holderConjugate_four (fun _ _ => zero_le_one)
    (fun i hi => Real.rpow_nonneg (ha i hi) _)
  simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ∀ i ∈ s, (a i ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) = a i := fun i hi => by
    rw [← Real.rpow_mul (ha i hi)]; norm_num
  rwa [Finset.sum_congr rfl h2, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] at h

/-- `D_n^{-1} r^{-p_n} r^{1/4} ≤ D_n^{-1}` for `r ≥ 1` and labels `n` (`p_n ≥ 1/4`). -/
theorem qCoef_mul_rpow_le {t₀ n r : ℕ} (hn : IsLabel t₀ n) (hr : 1 ≤ r) :
    qCoef n r * (r : ℝ) ^ (1 / 4 : ℝ) ≤ (DN n)⁻¹ := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 1 / 4 ≤ pN n := by have := hn.epsN_lt; unfold pN; linarith
  unfold qCoef
  rw [mul_assoc, ← Real.rpow_add (by linarith)]
  have h1 : (r : ℝ) ^ (-pN n + 1 / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
  calc (DN n)⁻¹ * (r : ℝ) ^ (-pN n + 1 / 4) ≤ (DN n)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (DN_pos n).le)
    _ = (DN n)⁻¹ := mul_one _

/-- `D_n^{-1} r^{-p_n} = (q/r)^{p_n} D_n^{-1} q^{-p_n}` for `q, r ≥ 1`. -/
theorem qCoef_eq_rpow_mul {n q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    qCoef n r = ((q : ℝ) / r) ^ pN n * qCoef n q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold qCoef
  rw [Real.div_rpow hq0.le hr0.le, Real.rpow_neg hq0.le, Real.rpow_neg hr0.le]
  have h1 : (0 : ℝ) < (q : ℝ) ^ pN n := Real.rpow_pos_of_pos hq0 _
  have h2 : (0 : ℝ) < (r : ℝ) ^ pN n := Real.rpow_pos_of_pos hr0 _
  field_simp

/-- The retained entries of the block of label `n` whose intervals meet `K`. -/
def meetEntries (D : RecordAtomData 𝕜) (n : ℕ) (K : LevelInterval) : Finset ℕ :=
  (D.R n).filter fun j => (D.entry n j).I.Meets K

/-- The block test of label `n` retaining only the entries meeting `K`. -/
def meetTest (D : RecordAtomData 𝕜) (n : ℕ) (K : LevelInterval) : BlockTest 𝕜 :=
  ⟨D.record n, D.blk n, max (meetEntries D n K).card 1, meetEntries D n K, D.θ n⟩

theorem card_meetEntries_le {D : RecordAtomData 𝕜} {T : Set (Atom 𝕜)} (hD : D.Valid S T)
    {n : ℕ} (hn : n ∈ D.A) (K : LevelInterval) : (meetEntries D n K).card ≤ D.r n :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (hD.card_R n hn)

theorem meetTest_valid {D : RecordAtomData 𝕜} {T : Set (Atom 𝕜)} (hTV : T ⊆ V 𝕜 S)
    (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) (K : LevelInterval) :
    (meetTest D n K).Valid S n where
  record_valid := (hD.record_valid n hn).mono hTV
  blk_lt := hD.blk_lt n hn
  label_eq := hD.label_eq n hn
  r_pos := le_max_right _ _
  r_le := max_le ((card_meetEntries_le S hD hn K).trans (hD.r_le n hn))
    ((hD.r_pos n hn).trans (hD.r_le n hn))
  R_sub := (Finset.filter_subset _ _).trans (hD.R_sub n hn)
  card_R := le_max_left _ _
  θ_sign := fun j hj => hD.θ_sign n hn j (Finset.filter_subset _ _ hj)

/-- **The block of label `n` on a vector supported in `K`**: `w_n Q_n(y) = (q/r_n)^{p_n} c`, where
`q` is the number of retained entries meeting `K` and `c` is the value of the block test
retaining only these entries. -/
theorem weight_mul_pair_Q_eq {D : RecordAtomData 𝕜} {T : Set (Atom 𝕜)}
    (hTB : ∀ b ∈ T, b.Basic S) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {y : ℕ →₀ 𝕜}
    {K : LevelInterval} (hy : y.support ⊆ K.coords S.t₀) :
    (D.weight n : 𝕜) * pair (D.Q n) y =
      (((((meetEntries D n K).card : ℝ) / D.r n) ^ pN n : ℝ) : 𝕜) *
        blockTestVal S D.strong (meetTest D n K) n (ι 𝕜 S y) := by
  have hsum : ∑ j ∈ D.R n, D.θ n j * pair (D.entry n j).d y =
      ∑ j ∈ meetEntries D n K, D.θ n j * pair (D.entry n j).d y := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' => ?_).symm
    rw [(hD.entry_valid_of_mem hn hj).pair_d_eq_zero hTB hy
      fun h => hj' (Finset.mem_filter.2 ⟨hj, h⟩), mul_zero]
  have hbt : blockTestVal S D.strong (meetTest D n K) n (ι 𝕜 S y) =
      ((D.weight n * qCoef n (max (meetEntries D n K).card 1) : ℝ) : 𝕜) *
        ∑ j ∈ meetEntries D n K, D.θ n j * pair (D.entry n j).d y := by
    simp only [blockTestVal, meetTest, toDual_ι]
    rfl
  rw [D.pair_Q, hsum, hbt]
  rcases Nat.eq_zero_or_pos (meetEntries D n K).card with h0 | h0
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]; simp
  · rw [max_eq_left h0, qCoef_eq_rpow_mul h0 (hD.r_pos n hn)]
    push_cast
    ring

/-- **A block of a record atom with `r_n < k`**: by the induction hypothesis on the constituents
of the entries, Hölder and the counting of meeting pairs, `|Q_n(∑ x_i)| ≤ 40 k^{3/4} / D_n`. -/
theorem norm_pair_Q_small_le {D : RecordAtomData 𝕜} {T : Set (Atom 𝕜)} (hTV : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, UpperBound S κ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {s : Finset κ} {x : κ → ℕ →₀ 𝕜} {K : κ → LevelInterval}
    (hx : ∀ i ∈ s, ‖ι 𝕜 S (x i)‖ ≤ 1) (hK : ∀ i ∈ s, (x i).support ⊆ (K i).coords S.t₀)
    (hs : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i')) (hr : D.r n < s.card) :
    ‖pair (D.Q n) (∑ i ∈ s, x i)‖ ≤ 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (DN n)⁻¹ := by
  classical
  have hTB : ∀ b ∈ T, b.Basic S := fun b hb => basic_of_mem_V S b (hTV hb)
  set Sj : ℕ → Finset κ := fun j => s.filter fun i => (K i).Meets (D.entry n j).I with hSj
  -- each entry only sees the vectors meeting its interval
  have hentry : ∀ j ∈ D.R n, ‖pair (D.entry n j).d (∑ i ∈ s, x i)‖ ≤
      20 * ((Sj j).card : ℝ) ^ (3 / 4 : ℝ) := by
    intro j hj
    have he := hD.entry_valid_of_mem hn hj
    have heq : pair (D.entry n j).d (∑ i ∈ s, x i) =
        pair (D.entry n j).d (∑ i ∈ Sj j, x i) := by
      rw [pair_sum_right, pair_sum_right]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_).symm
      exact he.pair_d_eq_zero hTB (hK i hi) fun h => hi' (Finset.mem_filter.2 ⟨hi, h.symm⟩)
    rw [heq]
    exact norm_pair_d_le_of_forall he (by positivity) fun b hb =>
      (ih b hb).sub S (Finset.filter_subset _ _) hx hK hs
  -- counting meeting pairs
  have hcount : ∑ j ∈ D.R n, (Sj j).card ≤ (D.R n).card + s.card :=
    sum_card_filter_meets_le hs fun j _ j' hj' h =>
      hD.precedes hn h (Finset.mem_range.1 (hD.R_sub n hn hj'))
  have hRr : (D.R n).card ≤ D.r n := hD.card_R n hn
  have hcount' : ((∑ j ∈ D.R n, (Sj j).card : ℕ) : ℝ) ≤ 2 * s.card := by
    have : ∑ j ∈ D.R n, (Sj j).card ≤ 2 * s.card := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hsum : ∑ j ∈ D.R n, ((Sj j).card : ℝ) ^ (3 / 4 : ℝ) ≤
      (D.r n : ℝ) ^ (1 / 4 : ℝ) * (2 * (s.card : ℝ) ^ (3 / 4 : ℝ)) := by
    refine (sum_rpow_three_quarters_le _ _ fun _ _ => Nat.cast_nonneg _).trans ?_
    refine mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hRr)
      (by norm_num)) ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc (∑ j ∈ D.R n, ((Sj j).card : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 * (s.card : ℝ)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
            (by push_cast at hcount'; exact hcount') (by norm_num)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (s.card : ℝ) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hk0
      _ ≤ 2 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk0 _)
          calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hq := qCoef_mul_rpow_le (hD.isBlockLabel hn).isLabel (hD.r_pos n hn)
  rw [D.pair_Q, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (qCoef_nonneg _ _)]
  calc qCoef n (D.r n) * ‖∑ j ∈ D.R n, D.θ n j * pair (D.entry n j).d (∑ i ∈ s, x i)‖
      ≤ qCoef n (D.r n) * ∑ j ∈ D.R n, 20 * ((Sj j).card : ℝ) ^ (3 / 4 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j hj => ?_)) (qCoef_nonneg _ _)
        rw [norm_mul, hD.norm_θ hn hj, one_mul]
        exact hentry j hj
    _ = 20 * (qCoef n (D.r n) * ∑ j ∈ D.R n, ((Sj j).card : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 20 * (qCoef n (D.r n) * ((D.r n : ℝ) ^ (1 / 4 : ℝ) *
          (2 * (s.card : ℝ) ^ (3 / 4 : ℝ)))) := by
        gcongr
        exact qCoef_nonneg _ _
    _ = 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (qCoef n (D.r n) * (D.r n : ℝ) ^ (1 / 4 : ℝ)) := by
        ring
    _ ≤ 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (DN n)⁻¹ :=
        mul_le_mul_of_nonneg_left hq (by positivity)

/-- `Y^{3/4} Z^{1/4} ≤ 2 k^{3/4}` for `Y ≤ 2 √k`, `Z ≤ k`, `k ≥ 1`. -/
theorem rpow_mul_rpow_le_aux {Y Z k : ℝ} (hk : 1 ≤ k) (hY0 : 0 ≤ Y) (hY : Y ≤ 2 * √k)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ k) : Y ^ (3 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) ≤ 2 * k ^ (3 / 4 : ℝ) := by
  have hk0 : 0 ≤ k := by linarith
  have h1 : Y ^ (3 / 4 : ℝ) ≤ (2 * √k) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hY0 hY (by norm_num)
  have h2 : Z ^ (1 / 4 : ℝ) ≤ k ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hZ0 hZ (by norm_num)
  have h3 : (2 * √k) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * k ^ (3 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hk0]
    norm_num
  have h4 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 :=
    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h5 : k ^ (3 / 8 : ℝ) * k ^ (1 / 4 : ℝ) ≤ k ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  calc Y ^ (3 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) ≤ (2 * √k) ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hZ0 _) (Real.rpow_nonneg (by positivity) _)
    _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (k ^ (3 / 8 : ℝ) * k ^ (1 / 4 : ℝ)) := by rw [h3, mul_assoc]
    _ ≤ 2 * k ^ (3 / 4 : ℝ) := mul_le_mul h4 h5 (by positivity) (by norm_num)

/-- `∑_i (q_i/r)^{1/2} ≤ 2 √k` for `k` terms with `∑_i q_i ≤ 2 r`. -/
theorem sum_sqrt_div_le {ι : Type*} (s : Finset ι) (q : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hsum : ∑ i ∈ s, q i ≤ 2 * r) :
    ∑ i ∈ s, (q i / r) ^ (1 / 2 : ℝ) ≤ 2 * √(s.card : ℝ) := by
  classical
  have h := Real.sum_sqrt_mul_sqrt_le s (f := fun _ => (1 : ℝ))
    (g := fun i => if i ∈ s then q i / r else 0) (fun _ => zero_le_one)
    (fun i => by split_ifs with hi; exacts [div_nonneg (hq i hi) hr.le, le_rfl])
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.sum_ite_mem, Finset.inter_self] at h
  have hdiv : ∑ i ∈ s, q i / r ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hr]; exact hsum
  calc ∑ i ∈ s, (q i / r) ^ (1 / 2 : ℝ) = ∑ i ∈ s, √(if i ∈ s then q i / r else 0) :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi, Real.sqrt_eq_rpow]
    _ ≤ √(s.card : ℝ) * √(∑ i ∈ s, q i / r) := h
    _ ≤ √(s.card : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
    _ = 2 * √(s.card : ℝ) := mul_comm _ _

/-- **The blocks of a record atom with `r_n ≥ k`**: by `weight_mul_pair_Q_eq`, Hölder over the
pairs `(n, i)` with the exponents `4/3` and `4`, (low:four) for each `x_i` and the counting of
meeting pairs, `|∑_n α_n w_n Q_n(∑ x_i)| ≤ 2 k^{3/4}`. -/
theorem norm_sum_big_le {D : RecordAtomData 𝕜} {T : Set (Atom 𝕜)} (hTV : T ⊆ V 𝕜 S)
    (hD : D.Valid S T) {A : Finset ℕ} (hA : A ⊆ D.A) {s : Finset κ} {x : κ → ℕ →₀ 𝕜}
    {K : κ → LevelInterval} (hx : ∀ i ∈ s, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hK : ∀ i ∈ s, (x i).support ⊆ (K i).coords S.t₀)
    (hs : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i'))
    (hr : ∀ n ∈ A, s.card ≤ D.r n) (hk : 1 ≤ s.card) :
    ‖∑ n ∈ A, D.α n * (D.weight n : 𝕜) * pair (D.Q n) (∑ i ∈ s, x i)‖ ≤
      2 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  have hTB : ∀ b ∈ T, b.Basic S := fun b hb => basic_of_mem_V S b (hTV hb)
  set β : ℕ → κ → ℝ := fun n i => (((meetEntries D n (K i)).card : ℝ) / D.r n) ^ pN n with hβ
  set c : ℕ → κ → 𝕜 := fun n i =>
    blockTestVal S D.strong (meetTest D n (K i)) n (ι 𝕜 S (x i)) with hc
  have hk1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hk
  have hrpos : ∀ n ∈ A, (0 : ℝ) < D.r n := fun n hn => by exact_mod_cast hD.r_pos n (hA hn)
  have hβ0 : ∀ n i, 0 ≤ β n i := fun n i =>
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  -- rewriting as a sum over pairs
  have heq : ∑ n ∈ A, D.α n * (D.weight n : 𝕜) * pair (D.Q n) (∑ i ∈ s, x i) =
      ∑ p ∈ A ×ˢ s, D.α p.1 * (β p.1 p.2 : 𝕜) * c p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [pair_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    show D.α n * (D.weight n : 𝕜) * pair (D.Q n) (x i) = D.α n * (β n i : 𝕜) * c n i
    rw [mul_assoc, weight_mul_pair_Q_eq S hTB hD (hA hn) (hK i hi), ← mul_assoc]
  rw [heq]
  refine (norm_sum_mul_le (A ×ˢ s) (fun p => D.α p.1 * (β p.1 p.2 : 𝕜)) (fun p => c p.1 p.2)
    holderConjugate_four).trans ?_
  -- the `ℓ_4` factor
  have hc4 : ∑ p ∈ A ×ˢ s, ‖c p.1 p.2‖ ^ (4 : ℝ) ≤ s.card := by
    have e4 : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ (4 : ℕ) := fun t => by
      rw [← Real.rpow_natCast]; norm_num
    simp only [e4]
    rw [Finset.sum_product, Finset.sum_comm]
    calc ∑ i ∈ s, ∑ n ∈ A, ‖c n i‖ ^ 4 ≤ ∑ _i ∈ s, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (sum_norm_blockTestVal_pow_four_le S D.strong A (fun n => meetTest D n (K i))
            (fun n hn => meetTest_valid S hTV hD (hA hn) (K i))
            (fun h n hn n' hn' hroot => hD.strong_rule h n (hA hn) n' (hA hn') hroot)
            (ι 𝕜 S (x i))).trans ?_
          exact pow_le_one₀ (norm_nonneg _) (hx i hi)
      _ = s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the `ℓ_{4/3}` factor
  have hβ4 : ∀ n ∈ A, ∑ i ∈ s, β n i ^ (4 / 3 : ℝ) ≤ 2 * √(s.card : ℝ) := by
    intro n hn
    have hp : 3 / 8 ≤ pN n := by
      have := (hD.isBlockLabel (hA hn)).isLabel.epsN_lt; unfold pN; linarith
    have hle : ∀ i ∈ s, β n i ^ (4 / 3 : ℝ) ≤
        (((meetEntries D n (K i)).card : ℝ) / D.r n) ^ (1 / 2 : ℝ) := by
      intro i _
      have h0 : 0 ≤ ((meetEntries D n (K i)).card : ℝ) / D.r n :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : ((meetEntries D n (K i)).card : ℝ) / D.r n ≤ 1 := by
        rw [div_le_one (hrpos n hn)]
        exact_mod_cast card_meetEntries_le S hD (hA hn) (K i)
      show ((((meetEntries D n (K i)).card : ℝ) / D.r n) ^ pN n) ^ (4 / 3 : ℝ) ≤ _
      rw [← Real.rpow_mul h0]
      exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by linarith)
    refine (Finset.sum_le_sum hle).trans (sum_sqrt_div_le s _ (hrpos n hn)
      (fun _ _ => Nat.cast_nonneg _) ?_)
    -- counting meeting pairs
    have hcount : ∑ i ∈ s, (meetEntries D n (K i)).card ≤ s.card + (D.R n).card :=
      sum_card_filter_meets_le (s := D.R n) (R := s) (K := fun j => (D.entry n j).I) (I := K)
        (fun j _ j' hj' h => hD.precedes (hA hn) h (Finset.mem_range.1 (hD.R_sub n (hA hn) hj')))
        hs
    have hRr := hD.card_R n (hA hn)
    have hkr := hr n hn
    have : ∑ i ∈ s, (meetEntries D n (K i)).card ≤ 2 * D.r n := by omega
    exact_mod_cast this
  have hα4 : ∑ p ∈ A ×ˢ s, ‖D.α p.1 * (β p.1 p.2 : 𝕜)‖ ^ (4 / 3 : ℝ) ≤ 2 * √(s.card : ℝ) := by
    rw [Finset.sum_product]
    calc ∑ n ∈ A, ∑ i ∈ s, ‖D.α n * (β n i : 𝕜)‖ ^ (4 / 3 : ℝ)
        = ∑ n ∈ A, ‖D.α n‖ ^ (4 / 3 : ℝ) * ∑ i ∈ s, β n i ^ (4 / 3 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hβ0 n i),
            Real.mul_rpow (norm_nonneg _) (hβ0 n i)]
      _ ≤ ∑ n ∈ A, ‖D.α n‖ ^ (4 / 3 : ℝ) * (2 * √(s.card : ℝ)) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hβ4 n hn)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (∑ n ∈ A, ‖D.α n‖ ^ (4 / 3 : ℝ)) * (2 * √(s.card : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ 1 * (2 * √(s.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _).trans hD.α_norm
      _ = 2 * √(s.card : ℝ) := one_mul _
  rw [show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num]
  exact rpow_mul_rpow_le_aux hk1 (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    hα4 (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hc4

/-- **(low:upper), record atoms.** The labels with `r_n < k` cost at most
`40 k^{3/4} ∑_n s_{K(n)} / D_n ≤ 18 k^{3/4}` (by (low:C)), the others at most `2 k^{3/4}`. -/
theorem upperBound_record {T : Set (Atom 𝕜)} (hTV : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, UpperBound S κ b) {a : Atom 𝕜} (ha : a ∈ recordAtoms S T) :
    UpperBound S κ a := by
  classical
  obtain ⟨D, hD, hf, -⟩ := ha
  intro s x K hx hK hs
  rw [hf, D.pair_f]
  rcases Nat.eq_zero_or_pos s.card with hk0 | hk0
  · rw [Finset.card_eq_zero.1 hk0]; simp
  have hk34 : 0 ≤ (s.card : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← Finset.sum_filter_add_sum_filter_not D.A (fun n => D.r n < s.card)]
  have hsmall : ‖∑ n ∈ D.A.filter (fun n => D.r n < s.card),
      D.α n * (D.weight n : 𝕜) * pair (D.Q n) (∑ i ∈ s, x i)‖ ≤
      18 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by
    have hlabels : ∀ n ∈ D.A, IsLabel S.t₀ n := fun n hn => (hD.isBlockLabel hn).isLabel
    have hroots : ∀ n ∈ D.A, IsLabel S.t₀ (D.record n).root ∧ (D.record n).root < n :=
      fun n hn => ⟨(hD.isRoot hn).isLabel, hD.root_lt hn⟩
    have hC := sum_sL_div_DN_le D.A (fun n => (D.record n).root) hlabels hroots
    calc _ ≤ ∑ n ∈ D.A.filter (fun n => D.r n < s.card),
          ‖D.α n * (D.weight n : 𝕜) * pair (D.Q n) (∑ i ∈ s, x i)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ D.A.filter (fun n => D.r n < s.card),
          40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (sL (D.record n).root / DN n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnA, hr⟩ := Finset.mem_filter.1 hn
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (D.weight_nonneg n)]
          have hQ := norm_pair_Q_small_le S hTV ih hD hnA hx hK hs hr
          calc ‖D.α n‖ * D.weight n * ‖pair (D.Q n) (∑ i ∈ s, x i)‖
              ≤ 1 * sL (D.record n).root * (40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (DN n)⁻¹) :=
                mul_le_mul (mul_le_mul (hD.norm_α_le_one hnA) (D.weight_le_sL n)
                  (D.weight_nonneg n) zero_le_one) hQ (norm_nonneg _)
                  (by rw [one_mul]; exact sL_nonneg _)
            _ = 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (sL (D.record n).root / DN n) := by ring
      _ ≤ ∑ n ∈ D.A, 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (sL (D.record n).root / DN n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
            mul_nonneg (by positivity) (div_nonneg (sL_nonneg _) (DN_pos n).le)
      _ = 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * ∑ n ∈ D.A, sL (D.record n).root / DN n := by
          rw [Finset.mul_sum]
      _ ≤ 40 * (s.card : ℝ) ^ (3 / 4 : ℝ) * (2 / 10 ^ 9) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ ≤ 18 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
  have hbig := norm_sum_big_le S hTV hD (Finset.filter_subset _ D.A) hx hK hs
    (fun n hn => not_lt.1 (Finset.mem_filter.1 hn).2) hk0
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 18 * (s.card : ℝ) ^ (3 / 4 : ℝ) + 2 * (s.card : ℝ) ^ (3 / 4 : ℝ) := add_le_add hsmall hbig
    _ = 20 * (s.card : ℝ) ^ (3 / 4 : ℝ) := by ring

/-- **(low:upper)** for all atoms of `V`, by induction on the height. -/
theorem upperBound_of_mem_V : ∀ a ∈ V 𝕜 S, UpperBound S κ a :=
  V_induction (fun _ ha => upperBound_initial S ha)
    (fun _ hTV ih _ ha => upperBound_record S hTV ih ha)
    (fun _ hTV ih _ ha => upperBound_group S hTV ih ha)

end Upper

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **(low:upper)** for finite families indexed by a linear order: for finite vectors `x_i`,
`i ∈ s`, in the unit ball with strictly successive support intervals,
`‖∑_{i ∈ s} x_i‖ ≤ 20 |s|^{3/4}`. -/
theorem norm_ι_sum_le_of_successive {κ : Type*} [LinearOrder κ] (s : Finset κ)
    (x : κ → ℕ →₀ 𝕜) (K : κ → LevelInterval) (hx : ∀ i ∈ s, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hK : ∀ i ∈ s, (x i).support ⊆ (K i).coords S.t₀)
    (hs : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (K i).Precedes (K i')) :
    ‖ι 𝕜 S (∑ i ∈ s, x i)‖ ≤ 20 * (s.card : ℝ) ^ (3 / 4 : ℝ) :=
  norm_ι_le (by positivity) fun a ha => Upper.upperBound_of_mem_V S a ha s x K hx hK hs

/-- **(low:upper)**: for finite vectors `x_1, …, x_k` in the unit ball with successive support
intervals, `‖∑_i x_i‖ ≤ 20 k^{3/4}`. -/
theorem norm_sum_successive_le {k : ℕ} (x : Fin k → ℕ →₀ 𝕜) (hx : ∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hs : SuccessiveSupports S x) :
    ‖ι 𝕜 S (∑ i, x i)‖ ≤ 20 * (k : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨K, hK, hKs⟩ := hs
  have := norm_ι_sum_le_of_successive S Finset.univ x K (fun i _ => hx i) (fun i _ => hK i)
    fun i _ i' _ h => hKs i i' h
  rwa [Finset.card_univ, Fintype.card_fin] at this

end NormAttainment.Construction
