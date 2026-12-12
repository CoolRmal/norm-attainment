module

public import NormAttainment.Construction.Estimates
public import NormAttainment.Construction.Tail

/-!
# The first uniformly Kadec–Klee norm (Section 2.8 of the draft)

The norm `|y|_1 = sup_L (∑_{l ∈ L} |v_l(y)|^q)^{1/q}` (`UKKPrimal.primalNorm`), the supremum
over finite lists `L` of atoms with strictly successive footprints (`UKKPrimal.AtomList`), is
equivalent to the norm of `X`, `‖y‖ ≤ |y|_1 ≤ c_*^{-1} ‖y‖ = 10 ‖y‖` (one-atom lists and
(low:q)), and it is uniformly Kadec–Klee for weak convergence (`UKKPrimal.hasEquivUKKNorm`).

## Proof of the uniform Kadec–Klee property

Let `u_n ⇀ u₀` weakly, `|u_n|_1 ≤ 1` and `|u_n - u₀|_1 ≥ r`, so `‖u_n - u₀‖ ≥ ε = r / 10`. Fix
a list `L` and let `m` be the last level of its footprints.

* Choose a finite vector `z₀` with `‖u₀ - z₀‖ ≤ δ = ε / 10` and a level `l ≥ m` after the
  levels of `z₀`.
* Since `u_n - u₀` is weakly null, eventually it is `δ`-close to a finite vector `y_n` supported
  after level `l + 2` (`Tail.eventually_exists_tail_approx`), and the pruning lemma
  `exists_atom_footprint_after` gives an atom `w_n` with footprint after level `l` and
  `|w_n(y_n)| ≥ ‖y_n‖ / 2 ≥ (ε - δ) / 2`. As `w_n(z₀) = 0`,
  `|w_n(u_n)| ≥ (ε - δ) / 2 - 2δ = ε / 4`.
* The list `L` followed by `w_n` has successive footprints (`AtomList.extend`), so
  `∑_{l ∈ L} |v_l(u_n)|^q + (ε/4)^q ≤ |u_n|_1^q ≤ 1`. Letting `n → ∞` (weak convergence),
  `∑_{l ∈ L} |v_l(u₀)|^q + (ε/4)^q ≤ 1`.

Hence `|u₀|_1 ≤ (1 - c^q)^{1/q} = 1 - ρ` with `c = min (r / 40) 1`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace UKKPrimal

variable (𝕜 : Type*) [RCLike 𝕜] (S : Setup)

/-- A finite list of atoms with strictly successive footprints, indexed by `s ⊆ ℕ`. -/
structure AtomList where
  /-- The indices. -/
  s : Finset ℕ
  /-- The atoms. -/
  v : ℕ → ↥(V 𝕜 S)
  /-- The footprints are strictly successive. -/
  succ : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (v l).1.J.Precedes (v l').1.J

instance : Nonempty (AtomList 𝕜 S) :=
  ⟨⟨∅, fun _ => ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩, by simp⟩⟩

variable {𝕜 S}

namespace AtomList

/-- `∑_{l ∈ L} |v_l(y)|^q`. -/
def sum (L : AtomList 𝕜 S) (y : Space 𝕜 S) : ℝ := ∑ l ∈ L.s, ‖atomEval 𝕜 S (L.v l) y‖ ^ qExp

/-- `(∑_{l ∈ L} |v_l(y)|^q)^{1/q}`. -/
def val (L : AtomList 𝕜 S) (y : Space 𝕜 S) : ℝ := L.sum y ^ (1 / qExp)

theorem sum_nonneg (L : AtomList 𝕜 S) (y : Space 𝕜 S) : 0 ≤ L.sum y :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem val_nonneg (L : AtomList 𝕜 S) (y : Space 𝕜 S) : 0 ≤ L.val y :=
  Real.rpow_nonneg (L.sum_nonneg y) _

theorem val_rpow (L : AtomList 𝕜 S) (y : Space 𝕜 S) : L.val y ^ qExp = L.sum y := by
  rw [val, ← Real.rpow_mul (L.sum_nonneg y), one_div_mul_cancel qExp_pos.ne', Real.rpow_one]

/-- (low:q): `(∑_l |v_l(y)|^q)^{1/q} ≤ 10 ‖y‖`. -/
theorem val_le (L : AtomList 𝕜 S) (y : Space 𝕜 S) : L.val y ≤ 10 * ‖y‖ := by
  have h := sum_rpow_atomEval_le S L.v L.succ y
  rwa [cStar, inv_div, div_one] at h

/-- Minkowski's inequality. -/
theorem val_add_le (L : AtomList 𝕜 S) (y z : Space 𝕜 S) : L.val (y + z) ≤ L.val y + L.val z := by
  have hq : 1 ≤ qExp := by norm_num [qExp]
  calc L.val (y + z) ≤ (∑ l ∈ L.s, (‖atomEval 𝕜 S (L.v l) y‖ +
        ‖atomEval 𝕜 S (L.v l) z‖) ^ qExp) ^ (1 / qExp) := by
        refine Real.rpow_le_rpow (L.sum_nonneg _) (Finset.sum_le_sum fun l _ => ?_)
          (by norm_num [qExp])
        rw [map_add]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) qExp_pos.le
    _ ≤ L.val y + L.val z :=
        Real.Lp_add_le_of_nonneg L.s hq (fun _ _ => norm_nonneg _) fun _ _ => norm_nonneg _

theorem val_smul (L : AtomList 𝕜 S) (c : 𝕜) (y : Space 𝕜 S) : L.val (c • y) = ‖c‖ * L.val y := by
  have hsum : L.sum (c • y) = ‖c‖ ^ qExp * L.sum y := by
    rw [sum, sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [val, hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (L.sum_nonneg y),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel qExp_pos.ne', Real.rpow_one]
  rfl

/-- A one-atom list. -/
def single (a : ↥(V 𝕜 S)) : AtomList 𝕜 S :=
  ⟨{0}, fun _ => a, by simp⟩

theorem val_single (a : ↥(V 𝕜 S)) (y : Space 𝕜 S) :
    (single a).val y = ‖atomEval 𝕜 S a y‖ := by
  rw [val, sum, single, Finset.sum_singleton, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel qExp_pos.ne', Real.rpow_one]

/-- The list `L` followed by an atom with footprint after the footprints of `L`. -/
def extend (L : AtomList 𝕜 S) (w : ↥(V 𝕜 S)) (hw : ∀ l ∈ L.s, (L.v l).1.J.hi < w.1.J.lo) :
    AtomList 𝕜 S where
  s := insert (L.s.sup id + 1) L.s
  v l := if l = L.s.sup id + 1 then w else L.v l
  succ l hl l' hl' hll' := by
    have hlt : ∀ i ∈ L.s, i < L.s.sup id + 1 := fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [Finset.mem_insert] at hl hl'
    rcases hl' with rfl | hl'
    · rcases hl with rfl | hl
      · exact absurd hll' (lt_irrefl _)
      · rw [ite_eq_right (hlt l hl).ne, ite_eq_left rfl]
        exact hw l hl
    · have hl'ne : l' ≠ L.s.sup id + 1 := (hlt l' hl').ne
      rcases hl with rfl | hl
      · exact absurd (hll'.trans (hlt l' hl')) (lt_irrefl _)
      · rw [ite_eq_right (hlt l hl).ne, ite_eq_right hl'ne]
        exact L.succ l hl l' hl' hll'

theorem sum_extend (L : AtomList 𝕜 S) (w : ↥(V 𝕜 S))
    (hw : ∀ l ∈ L.s, (L.v l).1.J.hi < w.1.J.lo) (y : Space 𝕜 S) :
    (L.extend w hw).sum y = L.sum y + ‖atomEval 𝕜 S w y‖ ^ qExp := by
  have hnot : L.s.sup id + 1 ∉ L.s := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  simp only [sum, extend]
  rw [Finset.sum_insert hnot, ite_eq_left rfl, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [ite_eq_right (show l ≠ L.s.sup id + 1 from fun h => hnot (h ▸ hl))]

end AtomList

/-! ### The norm -/

theorem bddAbove_val (y : Space 𝕜 S) : BddAbove (Set.range fun L : AtomList 𝕜 S => L.val y) :=
  ⟨10 * ‖y‖, by rintro _ ⟨L, rfl⟩; exact L.val_le y⟩

/-- The norm `|y|_1 = sup_L (∑_{l ∈ L} |v_l(y)|^q)^{1/q}`. -/
def primalNorm (y : Space 𝕜 S) : ℝ := ⨆ L : AtomList 𝕜 S, L.val y

theorem le_primalNorm (L : AtomList 𝕜 S) (y : Space 𝕜 S) : L.val y ≤ primalNorm y :=
  le_ciSup (bddAbove_val y) L

theorem primalNorm_le (y : Space 𝕜 S) : primalNorm y ≤ 10 * ‖y‖ :=
  ciSup_le fun L => L.val_le y

theorem norm_le_primalNorm (y : Space 𝕜 S) : ‖y‖ ≤ primalNorm y := by
  have : Nonempty ↥(V 𝕜 S) := ⟨⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩⟩
  rw [norm_eq_iSup]
  exact ciSup_le fun a => by
    rw [← AtomList.val_single a y]
    exact le_primalNorm _ y

theorem primalNorm_add_le (y z : Space 𝕜 S) : primalNorm (y + z) ≤ primalNorm y + primalNorm z :=
  ciSup_le fun L => (L.val_add_le y z).trans (add_le_add (le_primalNorm L y) (le_primalNorm L z))

theorem primalNorm_smul (c : 𝕜) (y : Space 𝕜 S) : primalNorm (c • y) = ‖c‖ * primalNorm y := by
  simp only [primalNorm, AtomList.val_smul]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

variable (𝕜 S) in
/-- The norm `|·|_1` as a seminorm. -/
def primalSeminorm : Seminorm 𝕜 (Space 𝕜 S) :=
  Seminorm.of primalNorm primalNorm_add_le primalNorm_smul

theorem primalSeminorm_apply (y : Space 𝕜 S) : primalSeminorm 𝕜 S y = primalNorm y := rfl

/-! ### The uniform Kadec–Klee property -/

/-- **An atom far to the right with large value**: if `u_n ⇀ u₀` and `‖u_n - u₀‖ ≥ ε`, then
for every level `m`, eventually some atom `w` with footprint after level `m` has
`|w(u_n)| ≥ ε / 4`. -/
theorem eventually_exists_atom_far {u : ℕ → Space 𝕜 S} {u₀ : Space 𝕜 S}
    (hu : WeakTendsto 𝕜 u u₀) {ε : ℝ} (hε : 0 < ε) (hsep : ∀ n, ε ≤ ‖u n - u₀‖) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ w : ↥(V 𝕜 S), m < w.1.J.lo ∧ ε / 4 ≤ ‖atomEval 𝕜 S w (u n)‖ := by
  classical
  set δ := ε / 10 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨z₀, hz₀⟩ := (denseRange_ι (𝕜 := 𝕜) (S := S)).exists_dist_lt u₀ hδ0
  rw [dist_eq_norm] at hz₀
  set l := max m (z₀.support.sup (lev S.t₀))
  have hw0 : WeakTendsto 𝕜 (fun n => u n - u₀) 0 := weakTendsto_sub_iff.1 hu
  filter_upwards [Tail.eventually_exists_tail_approx S hw0 (l + 2) hδ0] with n hn
  obtain ⟨y, hy, hyn⟩ := hn
  obtain ⟨a, ha, hal, hay⟩ := exists_atom_footprint_after S hy
  refine ⟨⟨a, ha⟩, lt_of_le_of_lt (le_max_left _ _) hal, ?_⟩
  -- the atom vanishes on `z₀`
  have hz₀a : atomEval 𝕜 S ⟨a, ha⟩ (ι 𝕜 S z₀) = 0 := by
    rw [atomEval_ι]
    refine pair_eq_zero_of_disjoint _ _ (Finset.disjoint_left.2 fun j hja hjz => ?_)
    have h1 := LevelInterval.mem_coords.1 ((basic_of_mem_V S a ha).support_subset hja)
    have h2 : lev S.t₀ j ≤ l := le_trans (Finset.le_sup (f := lev S.t₀) hjz) (le_max_right _ _)
    have h3 := h1.1
    omega
  have hval : atomEval 𝕜 S ⟨a, ha⟩ (ι 𝕜 S y) = pair a.f y := atomEval_ι _ _
  -- norms
  have hyn' : ε - δ ≤ ‖ι 𝕜 S y‖ := by
    have := norm_sub_norm_le (u n - u₀) (ι 𝕜 S y)
    linarith [hsep n]
  have hsplit : atomEval 𝕜 S ⟨a, ha⟩ (u n) = atomEval 𝕜 S ⟨a, ha⟩ (ι 𝕜 S y) +
      atomEval 𝕜 S ⟨a, ha⟩ ((u n - u₀) - ι 𝕜 S y) + atomEval 𝕜 S ⟨a, ha⟩ (u₀ - ι 𝕜 S z₀) +
      atomEval 𝕜 S ⟨a, ha⟩ (ι 𝕜 S z₀) := by
    simp only [map_sub]; abel
  have e1 := norm_atomEval_apply_le (S := S) ⟨a, ha⟩ ((u n - u₀) - ι 𝕜 S y)
  have e2 := norm_atomEval_apply_le (S := S) ⟨a, ha⟩ (u₀ - ι 𝕜 S z₀)
  rw [hsplit, hz₀a, add_zero]
  rw [hval] at hsplit ⊢
  have key := norm_sub_norm_le (pair a.f y) (-(atomEval 𝕜 S ⟨a, ha⟩ ((u n - u₀) - ι 𝕜 S y) +
    atomEval 𝕜 S ⟨a, ha⟩ (u₀ - ι 𝕜 S z₀)))
  rw [sub_neg_eq_add, ← add_assoc, norm_neg] at key
  have e3 := norm_add_le (atomEval 𝕜 S ⟨a, ha⟩ ((u n - u₀) - ι 𝕜 S y))
    (atomEval 𝕜 S ⟨a, ha⟩ (u₀ - ι 𝕜 S z₀))
  linarith

/-- **The key inequality**: under the hypotheses of the uniform Kadec–Klee property, every
list satisfies `∑_{l ∈ L} |v_l(u₀)|^q + (ε/4)^q ≤ 1`. -/
theorem sum_add_le_one {u : ℕ → Space 𝕜 S} {u₀ : Space 𝕜 S} (hu : WeakTendsto 𝕜 u u₀)
    (hle : ∀ n, primalNorm (u n) ≤ 1) {ε : ℝ} (hε : 0 < ε) (hsep : ∀ n, ε ≤ ‖u n - u₀‖)
    (L : AtomList 𝕜 S) : L.sum u₀ + (ε / 4) ^ qExp ≤ 1 := by
  set m := L.s.sup fun l => (L.v l).1.J.hi
  have hlim : Tendsto (fun n => L.sum (u n) + (ε / 4) ^ qExp) atTop
      (𝓝 (L.sum u₀ + (ε / 4) ^ qExp)) := by
    refine Tendsto.add_const _ (tendsto_finsetSum _ fun l _ => ?_)
    exact ((hu (atomEval 𝕜 S (L.v l))).norm).rpow_const (Or.inr qExp_pos.le)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_exists_atom_far hu hε hsep m] with n hn
  obtain ⟨w, hwm, hwn⟩ := hn
  have hw : ∀ l ∈ L.s, (L.v l).1.J.hi < w.1.J.lo := fun l hl =>
    lt_of_le_of_lt (Finset.le_sup (f := fun l => (L.v l).1.J.hi) hl) hwm
  have h1 : (L.extend w hw).sum (u n) ≤ 1 := by
    rw [← (L.extend w hw).val_rpow]
    calc (L.extend w hw).val (u n) ^ qExp ≤ 1 ^ qExp :=
          Real.rpow_le_rpow ((L.extend w hw).val_nonneg _)
            ((le_primalNorm _ _).trans (hle n)) qExp_pos.le
      _ = 1 := Real.one_rpow _
  rw [L.sum_extend w hw] at h1
  have h2 : (ε / 4) ^ qExp ≤ ‖atomEval 𝕜 S w (u n)‖ ^ qExp :=
    Real.rpow_le_rpow (by positivity) hwn qExp_pos.le
  linarith

/-- **The first uniformly Kadec–Klee norm** (Section 2.8): `|·|_1` is equivalent to the norm of
`X` and uniformly Kadec–Klee for weak convergence. -/
theorem hasEquivUKKNorm : HasEquivUKKNorm 𝕜 (Space 𝕜 S) (WeakTendsto 𝕜) := by
  refine ⟨primalSeminorm 𝕜 S, ⟨10, fun y => ⟨norm_le_primalNorm y, primalNorm_le y⟩⟩, ?_⟩
  intro r hr
  set c := min (r / 40) 1 with hc_def
  have hc : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcq : 0 < c ^ qExp := Real.rpow_pos_of_pos hc _
  have hcq1 : c ^ qExp ≤ 1 := Real.rpow_le_one hc.le hc1 qExp_pos.le
  refine ⟨1 - (1 - c ^ qExp) ^ (1 / qExp), ?_, ?_⟩
  · have : (1 - c ^ qExp) ^ (1 / qExp) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (by norm_num [qExp])
    linarith
  · intro u u₀ hu hle hsep
    rw [sub_sub_cancel]
    have hε : ∀ n, r / 10 ≤ ‖u n - u₀‖ := fun n => by
      have := (hsep n).trans (primalNorm_le (u n - u₀))
      linarith
    refine ciSup_le fun L => ?_
    have key := sum_add_le_one hu hle (by positivity) hε L
    have hc' : c ^ qExp ≤ (r / 10 / 4) ^ qExp :=
      Real.rpow_le_rpow hc.le (by rw [hc_def]; exact (min_le_left _ _).trans_eq (by ring))
        qExp_pos.le
    exact Real.rpow_le_rpow (L.sum_nonneg _) (by linarith) (by norm_num [qExp])

end UKKPrimal

end NormAttainment.Construction
