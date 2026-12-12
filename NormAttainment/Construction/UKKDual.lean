module

public import NormAttainment.Construction.Upper
public import NormAttainment.Construction.Tail
public import NormAttainment.Construction.Reflexive

/-!
# The second uniformly Kadec–Klee norm (Section 2.8 of the draft)

The norm `|f|_2 = sup_L (∑_{l ∈ L} |f(y_l)|^8)^{1/8}` on `X*` (`UKKDual.dualNorm`), the
supremum over finite lists `L` of finite vectors `y_l` in the unit ball of `X` with strictly
successive support intervals (`UKKDual.VecList`), is equivalent to the dual norm,
`‖f‖ ≤ |f|_2 ≤ 22 ‖f‖`, and uniformly Kadec–Klee for weak-star convergence
(`UKKDual.hasEquivUKKNorm`).

## Proofs

* `‖f‖ ≤ |f|_2`: one-vector lists, and the finite vectors are dense in `X`.
* `|f|_2 ≤ 22 ‖f‖`: with phases `ω_l` (`|ω_l| ≤ 1`, `ω_l f(y_l) = |f(y_l)|`), (low:upper) gives
  `∑_{l ∈ A} |f(y_l)| = f(∑_{l ∈ A} ω_l y_l) ≤ 20 ‖f‖ |A|^{3/4}` for every `A ⊆ L`. Removing a
  smallest term repeatedly, `∑_l |f(y_l)|^8 ≤ (20 ‖f‖)^8 ∑_j j^{-2} ≤ 2 (20 ‖f‖)^8`
  (`sum_pow_eight_le`), and `2^{1/8} 20 ≤ 22`.
* Uniform Kadec–Klee property: let `f_n → f₀` weak-star, `|f_n|_2 ≤ 1`, `|f_n - f₀|_2 ≥ r`, so
  `‖f_n - f₀‖ > η = r / 44`. Choose `z_n` in the unit ball with `|(f_n - f₀)(z_n)| > η`. As `X`
  is reflexive and separable, a subsequence `z_{φ m}` converges weakly to some `z`, and
  `w_m = (z_{φ m} - z) / 2` is weakly null in the unit ball. Eventually `|f_{φ m}(w_m)| ≥ η / 8`
  (since `(f_n - f₀)(z) → 0` and `f₀(w_m) → 0`), and `w_m` is close to a finite vector supported
  after any given level (`Tail.eventually_exists_tail_approx`); normalizing it gives a vector `x`
  in the unit ball after the list `L` with `|f_{φ m}(x)| ≥ η / 32`
  (`frequently_exists_vec_far`). The list `L` followed by `x` gives
  `∑_{l ∈ L} |f_n(y_l)|^8 + (η/32)^8 ≤ 1` for infinitely many `n`, and in the limit
  `∑_{l ∈ L} |f₀(y_l)|^8 + (η/32)^8 ≤ 1`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace UKKDual

/-! ### Real inequalities -/

/-- If `a ≥ 0` and every subset `A ⊆ s` has `∑_A a ≤ M |A|^{3/4}`, then
`∑_s a^8 ≤ M^8 ∑_{j=1}^{|s|} j^{-2}`: a smallest term `a_{i₀}` satisfies
`|s| a_{i₀} ≤ M |s|^{3/4}`, hence `a_{i₀}^8 ≤ M^8 |s|^{-2}`; remove it and induct. -/
theorem sum_pow_eight_le {ι : Type*} (a : ι → ℝ) {M : ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∀ (k : ℕ) (s : Finset ι), s.card = k →
      (∀ A ⊆ s, ∑ i ∈ A, a i ≤ M * (A.card : ℝ) ^ (3 / 4 : ℝ)) →
      ∑ i ∈ s, a i ^ 8 ≤ M ^ 8 * ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) ^ 2)⁻¹ := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero.1 hs]
    simp
  | succ k ih =>
    intro s hs hA
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s a hne
    set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
    have hK0 : 0 < K := by positivity
    -- the smallest term
    have h1 : K * a i₀ ≤ M * K ^ (3 / 4 : ℝ) := by
      have := hA s le_rfl
      rw [hs] at this
      calc K * a i₀ = ∑ _i ∈ s, a i₀ := by rw [Finset.sum_const, hs, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum fun i hi => hmin i hi
        _ ≤ M * K ^ (3 / 4 : ℝ) := this
    have h2 : a i₀ ^ 8 ≤ M ^ 8 * (K ^ 2)⁻¹ := by
      have hK34 : (K ^ (3 / 4 : ℝ)) ^ 4 = K ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; norm_num
      have h4 : (K * a i₀) ^ 4 ≤ (M * K ^ (3 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hK0.le (ha i₀)) h1 4
      rw [mul_pow, mul_pow, hK34] at h4
      have hK3 : 0 < K ^ 3 := by positivity
      have h5 : K * a i₀ ^ 4 ≤ M ^ 4 := by
        refine le_of_mul_le_mul_left ?_ hK3
        calc K ^ 3 * (K * a i₀ ^ 4) = K ^ 4 * a i₀ ^ 4 := by ring
          _ ≤ M ^ 4 * K ^ 3 := h4
          _ = K ^ 3 * M ^ 4 := by ring
      have h6 : a i₀ ^ 4 ≤ M ^ 4 / K := by rw [le_div_iff₀ hK0]; linarith
      calc a i₀ ^ 8 = (a i₀ ^ 4) ^ 2 := by ring
        _ ≤ (M ^ 4 / K) ^ 2 := pow_le_pow_left₀ (pow_nonneg (ha i₀) 4) h6 2
        _ = M ^ 8 * (K ^ 2)⁻¹ := by field_simp
    have hs' : (s.erase i₀).card = k := by rw [Finset.card_erase_of_mem hi₀, hs]; rfl
    have ih' := ih (s.erase i₀) hs' fun A hA' => hA A (hA'.trans (Finset.erase_subset _ _))
    rw [← Finset.add_sum_erase s _ hi₀, Finset.sum_Icc_succ_top (by omega), mul_add]
    linarith

theorem sum_Icc_inv_sq_le_two (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (k + 1)
  have he : Finset.Icc 1 k = Finset.Ioo 0 (k + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [he]
  simpa using h

/-! ### Lists of successive vectors -/

variable (𝕜 : Type*) [RCLike 𝕜] (S : Setup)

/-- A finite list of finite vectors in the unit ball of `X` with strictly successive support
intervals, indexed by `s ⊆ ℕ`. -/
structure VecList where
  /-- The indices. -/
  s : Finset ℕ
  /-- The vectors. -/
  y : ℕ → ℕ →₀ 𝕜
  /-- The support intervals. -/
  K : ℕ → LevelInterval
  norm_le : ∀ l ∈ s, ‖ι 𝕜 S (y l)‖ ≤ 1
  supp : ∀ l ∈ s, (y l).support ⊆ (K l).coords S.t₀
  succ : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (K l).Precedes (K l')

instance : Nonempty (VecList 𝕜 S) :=
  ⟨⟨∅, fun _ => 0, fun _ => default, by simp, by simp, by simp⟩⟩

variable {𝕜 S}

namespace VecList

/-- `∑_{l ∈ L} |f(y_l)|^8`. -/
def sum (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : ℝ :=
  ∑ l ∈ L.s, ‖f (ι 𝕜 S (L.y l))‖ ^ 8

/-- `(∑_{l ∈ L} |f(y_l)|^8)^{1/8}`. -/
def val (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : ℝ := L.sum f ^ (1 / 8 : ℝ)

theorem sum_nonneg (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : 0 ≤ L.sum f :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

theorem val_nonneg (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : 0 ≤ L.val f :=
  Real.rpow_nonneg (L.sum_nonneg f) _

theorem val_pow (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : L.val f ^ 8 = L.sum f := by
  rw [val, ← Real.rpow_natCast, ← Real.rpow_mul (L.sum_nonneg f)]
  norm_num

theorem rpow_eight (x : ℝ) : x ^ (8 : ℝ) = x ^ 8 := by
  rw [← Real.rpow_natCast]; norm_num

/-- Minkowski's inequality. -/
theorem val_add_le (L : VecList 𝕜 S) (f g : StrongDual 𝕜 (Space 𝕜 S)) :
    L.val (f + g) ≤ L.val f + L.val g := by
  have h := Real.Lp_add_le_of_nonneg L.s (p := 8) (by norm_num)
    (f := fun l => ‖f (ι 𝕜 S (L.y l))‖) (g := fun l => ‖g (ι 𝕜 S (L.y l))‖)
    (fun _ _ => norm_nonneg _) fun _ _ => norm_nonneg _
  simp only [rpow_eight] at h
  calc L.val (f + g) ≤ (∑ l ∈ L.s, (‖f (ι 𝕜 S (L.y l))‖ +
        ‖g (ι 𝕜 S (L.y l))‖) ^ 8) ^ (1 / 8 : ℝ) := by
        refine Real.rpow_le_rpow (L.sum_nonneg _) (Finset.sum_le_sum fun l _ => ?_)
          (by norm_num)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 8
    _ ≤ L.val f + L.val g := h

theorem val_smul (L : VecList 𝕜 S) (c : 𝕜) (f : StrongDual 𝕜 (Space 𝕜 S)) :
    L.val (c • f) = ‖c‖ * L.val f := by
  have hsum : L.sum (c • f) = ‖c‖ ^ 8 * L.sum f := by
    rw [sum, sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (c • f) (ι 𝕜 S (L.y l)) = c * f (ι 𝕜 S (L.y l)) from rfl, norm_mul, mul_pow]
  rw [val, hsum, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (L.sum_nonneg f),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
  rfl

/-- (low:upper) with phases: `∑_{l ∈ A} |f(y_l)| ≤ 20 ‖f‖ |A|^{3/4}`. -/
theorem sum_norm_le (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) {A : Finset ℕ}
    (hA : A ⊆ L.s) :
    ∑ l ∈ A, ‖f (ι 𝕜 S (L.y l))‖ ≤ 20 * ‖f‖ * (A.card : ℝ) ^ (3 / 4 : ℝ) := by
  set a : ℕ → 𝕜 := fun l => f (ι 𝕜 S (L.y l)) with ha
  set ω : ℕ → 𝕜 := fun l => (starRingEnd 𝕜) (a l) / ((‖a l‖ : ℝ) : 𝕜) with hω_def
  have hω : ∀ l, ω l * a l = ((‖a l‖ : ℝ) : 𝕜) := fun l => by
    by_cases h : a l = 0
    · simp [hω_def, h]
    · have hn : ((‖a l‖ : ℝ) : 𝕜) ≠ 0 := by
        rw [Ne, RCLike.ofReal_eq_zero, norm_eq_zero]; exact h
      rw [hω_def, div_mul_eq_mul_div, RCLike.conj_mul, div_eq_iff hn]
      ring
  have hωn : ∀ l, ‖ω l‖ ≤ 1 := fun l => by
    rw [hω_def, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm]
    exact div_self_le_one _
  have hx : ∀ l ∈ A, ‖ι 𝕜 S (ω l • L.y l)‖ ≤ 1 := fun l hl => by
    rw [map_smul, norm_smul]
    calc ‖ω l‖ * ‖ι 𝕜 S (L.y l)‖ ≤ 1 * 1 :=
          mul_le_mul (hωn l) (L.norm_le l (hA hl)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsupp : ∀ l ∈ A, (ω l • L.y l).support ⊆ (L.K l).coords S.t₀ := fun l hl =>
    Finsupp.support_smul.trans (L.supp l (hA hl))
  have hup := norm_ι_sum_le_of_successive S A (fun l => ω l • L.y l) L.K hx hsupp
    fun l hl l' hl' h => L.succ l (hA hl) l' (hA hl') h
  have heq : ((∑ l ∈ A, ‖a l‖ : ℝ) : 𝕜) = f (ι 𝕜 S (∑ l ∈ A, ω l • L.y l)) := by
    rw [map_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact (hω l).symm
  calc ∑ l ∈ A, ‖f (ι 𝕜 S (L.y l))‖ = ‖((∑ l ∈ A, ‖a l‖ : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    _ = ‖f (ι 𝕜 S (∑ l ∈ A, ω l • L.y l))‖ := by rw [heq]
    _ ≤ ‖f‖ * ‖ι 𝕜 S (∑ l ∈ A, ω l • L.y l)‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (20 * (A.card : ℝ) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hup (norm_nonneg _)
    _ = 20 * ‖f‖ * (A.card : ℝ) ^ (3 / 4 : ℝ) := by ring

theorem sum_le (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) :
    L.sum f ≤ 2 * (20 * ‖f‖) ^ 8 := by
  have h := sum_pow_eight_le (fun l => ‖f (ι 𝕜 S (L.y l))‖) (M := 20 * ‖f‖)
    (fun _ => norm_nonneg _) L.s.card L.s rfl fun A hA => L.sum_norm_le f hA
  calc L.sum f ≤ (20 * ‖f‖) ^ 8 * ∑ j ∈ Finset.Icc 1 L.s.card, ((j : ℝ) ^ 2)⁻¹ := h
    _ ≤ (20 * ‖f‖) ^ 8 * 2 :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two _) (by positivity)
    _ = 2 * (20 * ‖f‖) ^ 8 := mul_comm _ _

theorem val_le (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : L.val f ≤ 22 * ‖f‖ := by
  have hf := norm_nonneg f
  have h1 : L.sum f ≤ (22 * ‖f‖) ^ 8 := by
    refine (L.sum_le f).trans ?_
    rw [mul_pow, mul_pow, ← mul_assoc]
    have : (2 : ℝ) * 20 ^ 8 ≤ 22 ^ 8 := by norm_num
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hf 8)
  calc L.val f ≤ ((22 * ‖f‖) ^ 8) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (L.sum_nonneg f) h1 (by norm_num)
    _ = 22 * ‖f‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num

/-- A one-vector list. -/
def single (y : ℕ →₀ 𝕜) (hy : ‖ι 𝕜 S y‖ ≤ 1) : VecList 𝕜 S where
  s := {0}
  y _ := y
  K _ := ⟨0, y.support.sup (lev S.t₀), Nat.zero_le _⟩
  norm_le _ _ := hy
  supp _ _ j hj := LevelInterval.mem_coords.2 ⟨Nat.zero_le _, Finset.le_sup (f := lev S.t₀) hj⟩
  succ l hl l' hl' h := by
    rw [Finset.mem_singleton] at hl hl'
    omega

theorem val_single (y : ℕ →₀ 𝕜) (hy : ‖ι 𝕜 S y‖ ≤ 1) (f : StrongDual 𝕜 (Space 𝕜 S)) :
    (single y hy).val f = ‖f (ι 𝕜 S y)‖ := by
  rw [val, sum, single, Finset.sum_singleton, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- The list `L` followed by a vector `x` supported in an interval after the intervals of `L`. -/
def extend (L : VecList 𝕜 S) (x : ℕ →₀ 𝕜) (K' : LevelInterval) (hx : ‖ι 𝕜 S x‖ ≤ 1)
    (hxK : x.support ⊆ K'.coords S.t₀) (hK : ∀ l ∈ L.s, (L.K l).hi < K'.lo) : VecList 𝕜 S where
  s := insert (L.s.sup id + 1) L.s
  y l := if l = L.s.sup id + 1 then x else L.y l
  K l := if l = L.s.sup id + 1 then K' else L.K l
  norm_le l hl := by
    rw [Finset.mem_insert] at hl
    by_cases h : l = L.s.sup id + 1
    · rw [ite_eq_left h]; exact hx
    · rw [ite_eq_right h]; exact L.norm_le l (hl.resolve_left h)
  supp l hl := by
    rw [Finset.mem_insert] at hl
    by_cases h : l = L.s.sup id + 1
    · rw [ite_eq_left h, ite_eq_left h]; exact hxK
    · rw [ite_eq_right h, ite_eq_right h]; exact L.supp l (hl.resolve_left h)
  succ l hl l' hl' hll' := by
    have hlt : ∀ i ∈ L.s, i < L.s.sup id + 1 := fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [Finset.mem_insert] at hl hl'
    rcases hl' with rfl | hl'
    · rcases hl with rfl | hl
      · exact absurd hll' (lt_irrefl _)
      · rw [ite_eq_right (hlt l hl).ne, ite_eq_left rfl]
        exact hK l hl
    · have hl'ne : l' ≠ L.s.sup id + 1 := (hlt l' hl').ne
      rcases hl with rfl | hl
      · exact absurd (hll'.trans (hlt l' hl')) (lt_irrefl _)
      · rw [ite_eq_right (hlt l hl).ne, ite_eq_right hl'ne]
        exact L.succ l hl l' hl' hll'

theorem sum_extend (L : VecList 𝕜 S) (x : ℕ →₀ 𝕜) (K' : LevelInterval) (hx : ‖ι 𝕜 S x‖ ≤ 1)
    (hxK : x.support ⊆ K'.coords S.t₀) (hK : ∀ l ∈ L.s, (L.K l).hi < K'.lo)
    (f : StrongDual 𝕜 (Space 𝕜 S)) :
    (L.extend x K' hx hxK hK).sum f = L.sum f + ‖f (ι 𝕜 S x)‖ ^ 8 := by
  have hnot : L.s.sup id + 1 ∉ L.s := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  simp only [sum, extend]
  rw [Finset.sum_insert hnot, ite_eq_left rfl, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [ite_eq_right (show l ≠ L.s.sup id + 1 from fun h => hnot (h ▸ hl))]

end VecList

/-! ### The norm -/

theorem bddAbove_val (f : StrongDual 𝕜 (Space 𝕜 S)) :
    BddAbove (Set.range fun L : VecList 𝕜 S => L.val f) :=
  ⟨22 * ‖f‖, by rintro _ ⟨L, rfl⟩; exact L.val_le f⟩

/-- The norm `|f|_2 = sup_L (∑_{l ∈ L} |f(y_l)|^8)^{1/8}`. -/
def dualNorm (f : StrongDual 𝕜 (Space 𝕜 S)) : ℝ := ⨆ L : VecList 𝕜 S, L.val f

theorem le_dualNorm (L : VecList 𝕜 S) (f : StrongDual 𝕜 (Space 𝕜 S)) : L.val f ≤ dualNorm f :=
  le_ciSup (bddAbove_val f) L

theorem dualNorm_nonneg (f : StrongDual 𝕜 (Space 𝕜 S)) : 0 ≤ dualNorm f :=
  Real.iSup_nonneg fun L => L.val_nonneg f

theorem dualNorm_le (f : StrongDual 𝕜 (Space 𝕜 S)) : dualNorm f ≤ 22 * ‖f‖ :=
  ciSup_le fun L => L.val_le f

theorem norm_le_dualNorm (f : StrongDual 𝕜 (Space 𝕜 S)) : ‖f‖ ≤ dualNorm f := by
  refine ContinuousLinearMap.opNorm_le_bound f (dualNorm_nonneg f) fun z => ?_
  refine (denseRange_ι (𝕜 := 𝕜) (S := S)).induction_on z
    (isClosed_le (continuous_norm.comp f.continuous) (continuous_const.mul continuous_norm))
    fun y => ?_
  rcases eq_or_lt_of_le (norm_nonneg (ι 𝕜 S y)) with h0 | hpos
  · rw [← h0, mul_zero, norm_eq_zero.1 h0.symm, map_zero, norm_zero]
  · set c := ‖ι 𝕜 S y‖
    have hy : ‖ι 𝕜 S (((c⁻¹ : ℝ) : 𝕜) • y)‖ ≤ 1 := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos),
        inv_mul_cancel₀ hpos.ne']
    have h := le_dualNorm (VecList.single _ hy) f
    rw [VecList.val_single, map_smul, map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos] at h
    linarith

theorem dualNorm_add_le (f g : StrongDual 𝕜 (Space 𝕜 S)) :
    dualNorm (f + g) ≤ dualNorm f + dualNorm g :=
  ciSup_le fun L => (L.val_add_le f g).trans (add_le_add (le_dualNorm L f) (le_dualNorm L g))

theorem dualNorm_smul (c : 𝕜) (f : StrongDual 𝕜 (Space 𝕜 S)) :
    dualNorm (c • f) = ‖c‖ * dualNorm f := by
  simp only [dualNorm, VecList.val_smul]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

variable (𝕜 S) in
/-- The norm `|·|_2` as a seminorm. -/
def dualSeminorm : Seminorm 𝕜 (StrongDual 𝕜 (Space 𝕜 S)) :=
  Seminorm.of dualNorm dualNorm_add_le dualNorm_smul

theorem dualSeminorm_apply (f : StrongDual 𝕜 (Space 𝕜 S)) : dualSeminorm 𝕜 S f = dualNorm f :=
  rfl

/-! ### The uniform Kadec–Klee property -/

variable (S) in
/-- **A vector far to the right with large value**: if `f_n → f₀` weak-star, `‖f_n‖ ≤ 1` and
`‖f_n - f₀‖ > η`, then for every level `m`, for infinitely many `n` some finite vector `x` in the
unit ball supported after level `m` has `|f_n(x)| ≥ η / 32`. -/
theorem frequently_exists_vec_far {f : ℕ → StrongDual 𝕜 (Space 𝕜 S)}
    {f₀ : StrongDual 𝕜 (Space 𝕜 S)} (hf : WeakStarTendsto f f₀) (hle : ∀ n, ‖f n‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hsep : ∀ n, η < ‖f n - f₀‖) (m : ℕ) :
    ∃ᶠ n in atTop, ∃ x : ℕ →₀ 𝕜, (∀ j ∈ x.support, m < lev S.t₀ j) ∧ ‖ι 𝕜 S x‖ ≤ 1 ∧
      η / 32 ≤ ‖f n (ι 𝕜 S x)‖ := by
  -- unit vectors where `f_n - f₀` is large, and a weakly convergent subsequence
  have hz : ∀ n, ∃ z : Space 𝕜 S, ‖z‖ < 1 ∧ η < ‖(f n - f₀) z‖ := fun n =>
    (f n - f₀).exists_lt_apply_of_lt_opNorm (hsep n)
  choose z hz1 hz2 using hz
  obtain ⟨φ, z₀, hφ, hzφ, hz₀⟩ :=
    exists_weakTendsto_subseq (isReflexive_space S) (C := 1) fun n => (hz1 n).le
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ → Space 𝕜 S,
      w = fun k => ((1 / 2 : ℝ) : 𝕜) • (z (φ k) - z₀) := ⟨_, rfl⟩
  have hw0 : WeakTendsto 𝕜 w 0 := by
    have h := (hzφ.sub (WeakTendsto.const z₀)).const_smul ((1 / 2 : ℝ) : 𝕜)
    rw [sub_self, smul_zero] at h
    rw [hw_def]
    exact h
  have hwn : ∀ k, ‖w k‖ ≤ 1 := fun k => by
    rw [hw_def, norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_sub_le (z (φ k)) z₀
    have := (hz1 (φ k)).le
    linarith
  -- `(f_n - f₀)(z₀) → 0` and `f₀(w_k) → 0`
  have ev1 : ∀ᶠ k in atTop, ‖(f (φ k) - f₀) z₀‖ < η / 2 := by
    have h := ((hf z₀).comp hφ.tendsto_atTop).sub_const (f₀ z₀)
    rw [sub_self] at h
    have h' := h.norm
    rw [norm_zero] at h'
    filter_upwards [h'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))] with k hk
    simpa using hk
  have ev2 : ∀ᶠ k in atTop, ‖f₀ (w k)‖ < η / 8 := by
    have h := (hw0 f₀).norm
    rw [map_zero, norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  set δ := min (η / 16) 1 with hδ_def
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδη : δ ≤ η / 16 := min_le_left _ _
  have hev : ∀ᶠ k in atTop, ∃ x : ℕ →₀ 𝕜, (∀ j ∈ x.support, m < lev S.t₀ j) ∧
      ‖ι 𝕜 S x‖ ≤ 1 ∧ η / 32 ≤ ‖f (φ k) (ι 𝕜 S x)‖ := by
    filter_upwards [ev1, ev2, Tail.eventually_exists_tail_approx S hw0 m hδ0] with k h1 h2 h3
    obtain ⟨y, hy, hyw⟩ := h3
    -- `|(f_{φ k} - f₀)(w_k)| ≥ η / 4`
    have hgw : η / 4 ≤ ‖(f (φ k) - f₀) (w k)‖ := by
      have e : (f (φ k) - f₀) (w k) =
          ((1 / 2 : ℝ) : 𝕜) * ((f (φ k) - f₀) (z (φ k)) - (f (φ k) - f₀) z₀) := by
        rw [hw_def, map_smul, map_sub, smul_eq_mul]
      rw [e, norm_mul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := norm_sub_norm_le ((f (φ k) - f₀) (z (φ k))) ((f (φ k) - f₀) z₀)
      have := hz2 (φ k)
      linarith
    -- `|f_{φ k}(w_k)| ≥ η / 8`
    have hfw : η / 8 ≤ ‖f (φ k) (w k)‖ := by
      have e : (f (φ k) - f₀) (w k) = f (φ k) (w k) - f₀ (w k) := rfl
      have := norm_sub_le (f (φ k) (w k)) (f₀ (w k))
      rw [← e] at this
      linarith
    -- the finite vector `y` close to `w_k`
    have hyn : ‖ι 𝕜 S y‖ ≤ 1 + δ := by
      have := norm_sub_le (w k) (w k - ι 𝕜 S y)
      rw [sub_sub_cancel] at this
      linarith [hwn k]
    have hfy : η / 16 ≤ ‖f (φ k) (ι 𝕜 S y)‖ := by
      have e1 : ‖f (φ k) (w k - ι 𝕜 S y)‖ ≤ δ :=
        calc ‖f (φ k) (w k - ι 𝕜 S y)‖ ≤ ‖f (φ k)‖ * ‖w k - ι 𝕜 S y‖ := (f (φ k)).le_opNorm _
          _ ≤ 1 * δ := mul_le_mul (hle _) hyw (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      have e2 : ‖f (φ k) (w k)‖ ≤ ‖f (φ k) (ι 𝕜 S y)‖ + ‖f (φ k) (w k - ι 𝕜 S y)‖ := by
        calc ‖f (φ k) (w k)‖ = ‖f (φ k) (ι 𝕜 S y) + f (φ k) (w k - ι 𝕜 S y)‖ := by
              rw [← map_add]; congr 2; abel
          _ ≤ _ := norm_add_le _ _
      linarith
    -- normalize `y`
    set t : ℝ := (1 + δ)⁻¹ with ht_def
    have ht0 : 0 < t := inv_pos.2 (by linarith)
    have ht : t * (1 + δ) = 1 := inv_mul_cancel₀ (by linarith)
    have ht2 : 1 / 2 ≤ t := by nlinarith
    refine ⟨((t : ℝ) : 𝕜) • y, fun j hj => hy j (Finsupp.support_smul hj), ?_, ?_⟩
    · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht0]
      calc t * ‖ι 𝕜 S y‖ ≤ t * (1 + δ) := mul_le_mul_of_nonneg_left hyn ht0.le
        _ = 1 := ht
    · rw [map_smul, map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht0]
      calc η / 32 = 1 / 2 * (η / 16) := by ring
        _ ≤ t * ‖f (φ k) (ι 𝕜 S y)‖ := mul_le_mul ht2 hfy (by positivity) ht0.le
  -- from the subsequence to infinitely many `n`
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hev
  exact ⟨φ (max N K₀), le_trans (le_max_left _ _) (hφ.id_le _), hK₀ _ (le_max_right _ _)⟩

/-- **The key inequality**: under the hypotheses of the uniform Kadec–Klee property, every
list satisfies `∑_{l ∈ L} |f₀(y_l)|^8 + (η/32)^8 ≤ 1`. -/
theorem sum_add_le_one {f : ℕ → StrongDual 𝕜 (Space 𝕜 S)} {f₀ : StrongDual 𝕜 (Space 𝕜 S)}
    (hf : WeakStarTendsto f f₀) (hle : ∀ n, dualNorm (f n) ≤ 1) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ n, η < ‖f n - f₀‖) (L : VecList 𝕜 S) : L.sum f₀ + (η / 32) ^ 8 ≤ 1 := by
  set m := L.s.sup fun l => (L.K l).hi
  have hlim : Tendsto (fun n => L.sum (f n) + (η / 32) ^ 8) atTop
      (𝓝 (L.sum f₀ + (η / 32) ^ 8)) := by
    refine Tendsto.add_const _ (tendsto_finsetSum _ fun l _ => ?_)
    exact ((hf (ι 𝕜 S (L.y l))).norm).pow 8
  refine le_of_tendsto_of_frequently hlim ?_
  refine (frequently_exists_vec_far S hf (fun n => (norm_le_dualNorm (f n)).trans (hle n)) hη
    hsep m).mono ?_
  rintro n ⟨x, hx, hxn, hfx⟩
  let K' : LevelInterval := ⟨m + 1, max (m + 1) (x.support.sup (lev S.t₀)), le_max_left _ _⟩
  have hxK : x.support ⊆ K'.coords S.t₀ := fun j hj =>
    LevelInterval.mem_coords.2
      ⟨hx j hj, le_trans (Finset.le_sup (f := lev S.t₀) hj) (le_max_right _ _)⟩
  have hK : ∀ l ∈ L.s, (L.K l).hi < K'.lo := fun l hl =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (L.K l).hi) hl)
  have h1 : (L.extend x K' hxn hxK hK).sum (f n) ≤ 1 := by
    rw [← (L.extend x K' hxn hxK hK).val_pow]
    calc (L.extend x K' hxn hxK hK).val (f n) ^ 8 ≤ 1 ^ 8 :=
          pow_le_pow_left₀ ((L.extend x K' hxn hxK hK).val_nonneg _)
            ((le_dualNorm _ _).trans (hle n)) 8
      _ = 1 := one_pow 8
  rw [L.sum_extend] at h1
  have h2 : (η / 32) ^ 8 ≤ ‖f n (ι 𝕜 S x)‖ ^ 8 := pow_le_pow_left₀ (by positivity) hfx 8
  linarith

variable (S) in
/-- **The second uniformly Kadec–Klee norm** (Section 2.8): `|·|_2` is equivalent to the norm of
`X*` and uniformly Kadec–Klee for weak-star convergence. -/
theorem hasEquivUKKNorm : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 (Space 𝕜 S)) WeakStarTendsto := by
  refine ⟨dualSeminorm 𝕜 S, ⟨22, fun f => ⟨norm_le_dualNorm f, dualNorm_le f⟩⟩, ?_⟩
  intro r hr
  set c := min (r / 44 / 32) 1 with hc_def
  have hc : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hc8 : 0 < c ^ 8 := by positivity
  have hc81 : c ^ 8 ≤ 1 := pow_le_one₀ hc.le hc1
  refine ⟨1 - (1 - c ^ 8) ^ (1 / 8 : ℝ), ?_, ?_⟩
  · have : (1 - c ^ 8) ^ (1 / 8 : ℝ) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (by norm_num)
    linarith
  · intro f f₀ hf hle hsep
    rw [sub_sub_cancel]
    have hsep' : ∀ n, r / 44 < ‖f n - f₀‖ := fun n => by
      have := (hsep n).trans (dualNorm_le (f n - f₀))
      linarith
    refine ciSup_le fun L => ?_
    have key := sum_add_le_one hf hle (by positivity) hsep' L
    have hc' : c ^ 8 ≤ (r / 44 / 32) ^ 8 := pow_le_pow_left₀ hc.le (min_le_left _ _) 8
    exact Real.rpow_le_rpow (L.sum_nonneg _) (by linarith) (by norm_num)

end UKKDual

end NormAttainment.Construction
