module

public import NormAttainment.Construction.Params

/-!
# The labels and the growth conditions (low:grow)

The draft chooses disjoint infinite sets of *root labels* `𝓛` and *block labels* `𝓜` growing so
fast that (low:grow)

* `∑_{n ∈ 𝓛 ∪ 𝓜} D_n^{-1/8} < 10^{-8}`,
* `k^{100} ≤ D_n` and `k^{ε_n} ≤ 2` for labels `k < n`,

and moreover `ε_n < 1/100`, `D_n ≥ 10^{100}`, `τ_n ≥ 2 t₀` and `exp (t₀ - τ_n) ≤ n^{-10}`.

Here all labels are the values of one strictly increasing sequence `label t₀ : ℕ → ℕ`; each term
is chosen (by `Classical.choose`) among the eventually admissible ones (`GoodLabel`) after the
previous term. Root labels are the terms of even index and block labels the terms of odd index
(`rootLabel`, `blockLabel`). The sequence also satisfies `k < label t₀ k` and
`k ≤ τ_{label t₀ k}`, which the code on formal prefixes (`Construction/Records.lean`) uses.

Named consequences, used downstream:

* `IsLabel.two_le`, `IsLabel.epsN_lt`, `IsLabel.DN_ge`, `IsLabel.two_t₀_le_tauN`,
  `IsLabel.exp_le`: the individual requirements;
* `pow_le_DN_of_lt`, `rpow_epsN_le_two_of_lt`: the comparison of two labels in (low:grow);
* `sum_DN_rpow_le`: the summability in (low:grow), for finite sets of labels;
* `sL_le_DN_rpow`, `sum_sL_div_DN_le`, `sum_sL_mul_tauN_div_DN_le`: the three estimates of
  (low:C), stated for an arbitrary assignment of earlier labels (in the construction: the root
  `K(n)` of the block label `n`).
-/

@[expose] public section

noncomputable section

open Real Filter Topology

namespace NormAttainment.Construction

/-- The requirements on a label `n` that follows the label `prev` at position `k` of the label
sequence. They contain (low:grow) and the requirements listed after it in the draft, the
summability being forced by `DN_rpow_le`, and the bound `k ≤ τ_n` used by the prefix code. -/
structure GoodLabel (t₀ prev k n : ℕ) : Prop where
  two_le : 2 ≤ n
  prev_lt : prev < n
  le_tauN : k ≤ tauN n
  pow_le_DN : (prev : ℝ) ^ 100 ≤ DN n
  rpow_epsN_le : (prev : ℝ) ^ epsN n ≤ 2
  DN_rpow_le : DN n ^ (-(1 / 8 : ℝ)) ≤ 1 / 10 ^ 9 * (1 / 2) ^ k
  epsN_lt : epsN n < 1 / 100
  DN_ge : (10 : ℝ) ^ 100 ≤ DN n
  two_t₀_le : 2 * t₀ ≤ tauN n
  exp_le : Real.exp ((t₀ : ℝ) - tauN n) ≤ (n : ℝ) ^ (-10 : ℝ)

theorem tendsto_sqrt_log_atTop :
    Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_DN_atTop : Tendsto DN atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.exp (√(Real.log n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_sqrt_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (DN_eq_exp_sqrt hn).symm

theorem tendsto_tauN_atTop : Tendsto tauN atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_DN_atTop)

theorem tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (√(Real.log n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_log_atTop
  refine h.congr' ?_
  filter_upwards with n
  exact (epsN_eq n).symm

/-- `exp (y/100)` dominates `10 y² + c`. -/
theorem eventually_le_exp_div (c : ℝ) :
    ∀ᶠ y : ℝ in atTop, 10 * y ^ 2 + c ≤ Real.exp (y / 100) := by
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * 10 ^ 5 ≤ Real.exp x / x ^ 2 :=
    (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in atTop, max 1 c ≤ x := eventually_ge_atTop _
  have h : ∀ᶠ x : ℝ in atTop, 10 ^ 5 * x ^ 2 + c ≤ Real.exp x := by
    filter_upwards [h1, h2] with x hx1 hx2
    have hx : 1 ≤ x := le_trans (le_max_left _ _) hx2
    have hxc : c ≤ x := le_trans (le_max_right _ _) hx2
    have hx2pos : 0 < x ^ 2 := by positivity
    have hexp : 2 * 10 ^ 5 * x ^ 2 ≤ Real.exp x := by
      rwa [le_div_iff₀ hx2pos] at hx1
    nlinarith
  have hdiv : Tendsto (fun y : ℝ => y / 100) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hdiv.eventually h] with y hy
  have : 10 ^ 5 * (y / 100) ^ 2 = 10 * y ^ 2 := by ring
  linarith

theorem eventually_goodLabel (t₀ prev k : ℕ) : ∀ᶠ n in atTop, GoodLabel t₀ prev k n := by
  have hD := tendsto_DN_atTop
  have hτ := tendsto_tauN_atTop
  have hε := tendsto_epsN
  -- `(prev + 1)^{ε_n} → 1`
  have hpow : Tendsto (fun n : ℕ => ((prev : ℝ) + 1) ^ epsN n) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => ((prev : ℝ) + 1) ^ x) 0 :=
      Real.continuousAt_const_rpow (by positivity)
    have h0 : Tendsto (fun x : ℝ => ((prev : ℝ) + 1) ^ x) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto
    exact h0.comp hε
  have hDneg : Tendsto (fun n : ℕ => DN n ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hD
  have hexp : ∀ᶠ n : ℕ in atTop,
      10 * √(Real.log n) ^ 2 + ((t₀ : ℝ) + 1) ≤ Real.exp (√(Real.log n) / 100) :=
    tendsto_sqrt_log_atTop.eventually (eventually_le_exp_div _)
  filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop prev, hτ.eventually_ge_atTop k,
    hD.eventually_ge_atTop ((prev : ℝ) ^ 100), hpow.eventually_lt_const (by norm_num : (1:ℝ) < 2),
    hDneg.eventually_lt_const (by positivity : (0:ℝ) < 1 / 10 ^ 9 * (1 / 2) ^ k),
    hε.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 100),
    hD.eventually_ge_atTop ((10 : ℝ) ^ 100), hτ.eventually_ge_atTop (2 * t₀), hexp]
    with n h2 hprev hk hD100 hpow2 hDle hεlt hD10 hτt₀ hexpn
  refine ⟨h2, hprev, hk, hD100, ?_, hDle.le, hεlt, hD10, hτt₀, ?_⟩
  · calc (prev : ℝ) ^ epsN n ≤ ((prev : ℝ) + 1) ^ epsN n :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (epsN_nonneg n)
      _ ≤ 2 := hpow2.le
  · have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl := log_natCast_pos h2
    have hsq : √(Real.log n) ^ 2 = Real.log n := Real.sq_sqrt hl.le
    have hτn : Real.exp (√(Real.log n) / 100) < (tauN n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (DN n ^ (1 / 100 : ℝ))
      rw [DN_eq_exp_sqrt h2, ← Real.exp_mul] at this
      unfold tauN
      rw [DN_eq_exp_sqrt h2, ← Real.exp_mul]
      convert this using 2
      ring
    rw [Real.rpow_def_of_pos hpos]
    apply Real.exp_le_exp.2
    rw [hsq] at hexpn
    linarith

theorem exists_goodLabel (t₀ prev k : ℕ) : ∃ n, GoodLabel t₀ prev k n :=
  (eventually_goodLabel t₀ prev k).exists

/-- The label sequence `λ_0 < λ_1 < ⋯`: each term is an admissible label (`GoodLabel`) after the
previous one. Root labels are the terms of even index, block labels those of odd index. -/
def label (t₀ : ℕ) : ℕ → ℕ
  | 0 => (exists_goodLabel t₀ 0 0).choose
  | k + 1 => (exists_goodLabel t₀ (label t₀ k) (k + 1)).choose

/-- The label preceding the term of index `k` (and `0` before the first one). -/
def prevLabel (t₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => label t₀ k

theorem goodLabel_label (t₀ k : ℕ) : GoodLabel t₀ (prevLabel t₀ k) k (label t₀ k) := by
  cases k with
  | zero => exact (exists_goodLabel t₀ 0 0).choose_spec
  | succ k => exact (exists_goodLabel t₀ (label t₀ k) (k + 1)).choose_spec

theorem label_lt_label_succ (t₀ k : ℕ) : label t₀ k < label t₀ (k + 1) :=
  (goodLabel_label t₀ (k + 1)).prev_lt

theorem label_strictMono (t₀ : ℕ) : StrictMono (label t₀) :=
  strictMono_nat_of_lt_succ (label_lt_label_succ t₀)

theorem label_injective (t₀ : ℕ) : Function.Injective (label t₀) :=
  (label_strictMono t₀).injective

theorem add_two_le_label (t₀ k : ℕ) : k + 2 ≤ label t₀ k := by
  induction k with
  | zero => simpa using (goodLabel_label t₀ 0).two_le
  | succ k ih => have := label_lt_label_succ t₀ k; omega

theorem lt_label (t₀ k : ℕ) : k < label t₀ k := by
  have := add_two_le_label t₀ k; omega

theorem le_tauN_label (t₀ k : ℕ) : k ≤ tauN (label t₀ k) := (goodLabel_label t₀ k).le_tauN

theorem prevLabel_le (t₀ : ℕ) {i j : ℕ} (hij : i < j) : label t₀ i ≤ prevLabel t₀ j := by
  cases j with
  | zero => omega
  | succ j => exact (label_strictMono t₀).monotone (by omega)

/-- `n` is a label (root or block label). -/
def IsLabel (t₀ n : ℕ) : Prop := n ∈ Set.range (label t₀)

/-- The `k`-th root label. -/
def rootLabel (t₀ k : ℕ) : ℕ := label t₀ (2 * k)

/-- The `k`-th block label. -/
def blockLabel (t₀ k : ℕ) : ℕ := label t₀ (2 * k + 1)

/-- `n` is a root label (an element of `𝓛`). -/
def IsRoot (t₀ n : ℕ) : Prop := n ∈ Set.range (rootLabel t₀)

/-- `n` is a block label (an element of `𝓜`). -/
def IsBlockLabel (t₀ n : ℕ) : Prop := n ∈ Set.range (blockLabel t₀)

theorem IsRoot.isLabel {t₀ n : ℕ} (h : IsRoot t₀ n) : IsLabel t₀ n := by
  obtain ⟨k, rfl⟩ := h; exact ⟨_, rfl⟩

theorem IsBlockLabel.isLabel {t₀ n : ℕ} (h : IsBlockLabel t₀ n) : IsLabel t₀ n := by
  obtain ⟨k, rfl⟩ := h; exact ⟨_, rfl⟩

/-- Root and block labels are disjoint. -/
theorem not_isRoot_of_isBlockLabel {t₀ n : ℕ} (h : IsBlockLabel t₀ n) : ¬ IsRoot t₀ n := by
  rintro ⟨k, rfl⟩
  obtain ⟨k', hk'⟩ := h
  have := label_injective t₀ hk'
  omega

theorem lt_blockLabel (t₀ k : ℕ) : k < blockLabel t₀ k := by
  have := lt_label t₀ (2 * k + 1); unfold blockLabel; omega

theorem le_tauN_blockLabel (t₀ k : ℕ) : k ≤ tauN (blockLabel t₀ k) :=
  le_trans (by omega) (le_tauN_label t₀ (2 * k + 1))

section IsLabel

variable {t₀ n : ℕ}

theorem IsLabel.goodLabel (h : IsLabel t₀ n) : ∃ k, GoodLabel t₀ (prevLabel t₀ k) k n := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k, goodLabel_label t₀ k⟩

theorem IsLabel.two_le (h : IsLabel t₀ n) : 2 ≤ n := by
  obtain ⟨k, hk⟩ := h.goodLabel; exact hk.two_le

theorem IsLabel.epsN_lt (h : IsLabel t₀ n) : epsN n < 1 / 100 := by
  obtain ⟨k, hk⟩ := h.goodLabel; exact hk.epsN_lt

theorem IsLabel.DN_ge (h : IsLabel t₀ n) : (10 : ℝ) ^ 100 ≤ DN n := by
  obtain ⟨k, hk⟩ := h.goodLabel; exact hk.DN_ge

theorem IsLabel.two_t₀_le_tauN (h : IsLabel t₀ n) : 2 * t₀ ≤ tauN n := by
  obtain ⟨k, hk⟩ := h.goodLabel; exact hk.two_t₀_le

theorem IsLabel.exp_le (h : IsLabel t₀ n) :
    Real.exp ((t₀ : ℝ) - tauN n) ≤ (n : ℝ) ^ (-10 : ℝ) := by
  obtain ⟨k, hk⟩ := h.goodLabel; exact hk.exp_le

theorem IsLabel.pN_nonneg (h : IsLabel t₀ n) : 0 ≤ pN n :=
  Construction.pN_nonneg (by linarith [h.epsN_lt])

/-- `D_n ≤ n^{1/100}` for labels, since `ε_n < 1/100`. -/
theorem IsLabel.DN_le_rpow (h : IsLabel t₀ n) : DN n ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := h.two_le; omega : 1 ≤ n))
    h.epsN_lt.le

end IsLabel

theorem isLabel_label (t₀ k : ℕ) : IsLabel t₀ (label t₀ k) := ⟨k, rfl⟩

/-- `k^{100} ≤ D_n` for labels `k < n` (low:grow). -/
theorem pow_le_DN_of_lt {t₀ k n : ℕ} (hk : IsLabel t₀ k) (hn : IsLabel t₀ n) (hkn : k < n) :
    (k : ℝ) ^ 100 ≤ DN n := by
  obtain ⟨i, rfl⟩ := hk
  obtain ⟨j, rfl⟩ := hn
  have hij : i < j := (label_strictMono t₀).lt_iff_lt.1 hkn
  calc (label t₀ i : ℝ) ^ 100 ≤ (prevLabel t₀ j : ℝ) ^ 100 := by
        gcongr; exact_mod_cast prevLabel_le t₀ hij
    _ ≤ DN (label t₀ j) := (goodLabel_label t₀ j).pow_le_DN

/-- `k^{ε_n} ≤ 2` for labels `k < n` (low:grow). -/
theorem rpow_epsN_le_two_of_lt {t₀ k n : ℕ} (hk : IsLabel t₀ k) (hn : IsLabel t₀ n)
    (hkn : k < n) : (k : ℝ) ^ epsN n ≤ 2 := by
  obtain ⟨i, rfl⟩ := hk
  obtain ⟨j, rfl⟩ := hn
  have hij : i < j := (label_strictMono t₀).lt_iff_lt.1 hkn
  calc (label t₀ i : ℝ) ^ epsN (label t₀ j) ≤ (prevLabel t₀ j : ℝ) ^ epsN (label t₀ j) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast prevLabel_le t₀ hij)
          (epsN_nonneg _)
    _ ≤ 2 := (goodLabel_label t₀ j).rpow_epsN_le

/-- The summability part of (low:grow), for finite sets of labels:
`∑_{n ∈ A} D_n^{-1/8} ≤ 2 ⬝ 10^{-9} < 10^{-8}`. -/
theorem sum_DN_rpow_le {t₀ : ℕ} (A : Finset ℕ) (hA : ∀ n ∈ A, IsLabel t₀ n) :
    ∑ n ∈ A, DN n ^ (-(1 / 8 : ℝ)) ≤ 2 / 10 ^ 9 := by
  classical
  have hinj : Set.InjOn (label t₀) (label t₀ ⁻¹' ↑A) := (label_injective t₀).injOn
  set B := A.preimage (label t₀) hinj
  have hAB : B.image (label t₀) = A := by
    rw [Finset.image_preimage]
    ext n; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun h => hA n h
  rw [← hAB, Finset.sum_image ((label_injective t₀).injOn)]
  obtain ⟨N, hN⟩ : ∃ N, B ⊆ Finset.range N := ⟨B.sup id + 1, fun i hi => by
    simp only [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  calc ∑ i ∈ B, DN (label t₀ i) ^ (-(1 / 8 : ℝ)) ≤ ∑ i ∈ B, 1 / 10 ^ 9 * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => (goodLabel_label t₀ i).DN_rpow_le
    _ ≤ ∑ i ∈ Finset.range N, 1 / 10 ^ 9 * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
    _ = 1 / 10 ^ 9 * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ 1 / 10 ^ 9 * 2 := by gcongr; exact sum_geometric_two_le N
    _ = 2 / 10 ^ 9 := by ring

/-- The first estimate of (low:C): `s_K ≤ D_n^{3/800}` for labels `K < n`. -/
theorem sL_le_DN_rpow {t₀ K n : ℕ} (hK : IsLabel t₀ K) (hn : IsLabel t₀ n) (hKn : K < n) :
    sL K ≤ DN n ^ (3 / 800 : ℝ) := by
  have h := pow_le_DN_of_lt hK hn hKn
  calc sL K = ((K : ℝ) ^ (100 : ℝ)) ^ (3 / 800 : ℝ) := by
        rw [sL, ← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num
    _ ≤ DN n ^ (3 / 800 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        have : (K : ℝ) ^ (100 : ℝ) = (K : ℝ) ^ (100 : ℕ) := by
          exact_mod_cast Real.rpow_natCast (K : ℝ) 100
        rw [this]; exact h

/-- `s_K / D_n ≤ D_n^{-1/8}` for labels `K < n`. -/
theorem sL_div_DN_le {t₀ K n : ℕ} (hK : IsLabel t₀ K) (hn : IsLabel t₀ n) (hKn : K < n) :
    sL K / DN n ≤ DN n ^ (-(1 / 8 : ℝ)) := by
  have hD := one_le_DN n
  have hDpos := DN_pos n
  calc sL K / DN n ≤ DN n ^ (3 / 800 : ℝ) / DN n := by
        gcongr; exact sL_le_DN_rpow hK hn hKn
    _ = DN n ^ ((3 / 800 : ℝ) - 1) := by
        rw [Real.rpow_sub hDpos, Real.rpow_one]
    _ ≤ DN n ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)

/-- The second estimate of (low:C), for finite sets of block labels `n` with an assignment
`K n < n` of earlier labels (in the construction `K n` is the root of the block label `n`):
`∑ s_{K(n)}/D_n ≤ 2 ⬝ 10^{-9} < 10^{-8}`. -/
theorem sum_sL_div_DN_le {t₀ : ℕ} (A : Finset ℕ) (K : ℕ → ℕ) (hA : ∀ n ∈ A, IsLabel t₀ n)
    (hK : ∀ n ∈ A, IsLabel t₀ (K n) ∧ K n < n) :
    ∑ n ∈ A, sL (K n) / DN n ≤ 2 / 10 ^ 9 :=
  le_trans (Finset.sum_le_sum fun n hn => sL_div_DN_le (hK n hn).1 (hA n hn) (hK n hn).2)
    (sum_DN_rpow_le A hA)

/-- The third estimate of (low:C): `∑_{n > L} s_{K(n)} τ_n / D_n ≤ L^{-20}` for a label `L`,
over finite sets of labels `n > L` with earlier labels `K n < n`. -/
theorem sum_sL_mul_tauN_div_DN_le {t₀ L : ℕ} (hL : IsLabel t₀ L) (A : Finset ℕ) (K : ℕ → ℕ)
    (hA : ∀ n ∈ A, IsLabel t₀ n ∧ L < n) (hK : ∀ n ∈ A, IsLabel t₀ (K n) ∧ K n < n) :
    ∑ n ∈ A, sL (K n) * tauN n / DN n ≤ (L : ℝ) ^ (-(20 : ℝ)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by have := hL.two_le; omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < L := by linarith
  -- each term is at most `D_n^{-1/8} L^{-86}`
  have hterm : ∀ n ∈ A, sL (K n) * tauN n / DN n ≤
      DN n ^ (-(1 / 8 : ℝ)) * (L : ℝ) ^ (-(86 : ℝ)) := by
    intro n hn
    have hD := one_le_DN n
    have hDpos := DN_pos n
    have hLD : (L : ℝ) ^ 100 ≤ DN n := pow_le_DN_of_lt hL (hA n hn).1 (hA n hn).2
    have h1 : sL (K n) * tauN n / DN n ≤ DN n ^ (3 / 800 : ℝ) * DN n ^ (1 / 100 : ℝ) / DN n := by
      gcongr
      · exact sL_le_DN_rpow (hK n hn).1 (hA n hn).1 (hK n hn).2
      · exact tauN_le n
    have h2 : DN n ^ (3 / 800 : ℝ) * DN n ^ (1 / 100 : ℝ) / DN n =
        DN n ^ (-(1 / 8 : ℝ)) * (DN n ^ (-(1 : ℝ))) ^ (689 / 800 : ℝ) := by
      rw [← Real.rpow_add hDpos, Real.rpow_neg_one, Real.inv_rpow hDpos.le,
        ← Real.rpow_neg hDpos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hDpos,
        ← Real.rpow_add hDpos]
      norm_num
    have h3 : (DN n ^ (-(1 : ℝ))) ^ (689 / 800 : ℝ) ≤ (L : ℝ) ^ (-(86 : ℝ)) := by
      have : DN n ^ (-(1 : ℝ)) ≤ ((L : ℝ) ^ (100 : ℝ)) ^ (-(1 : ℝ)) := by
        have e : (L : ℝ) ^ (100 : ℝ) = (L : ℝ) ^ (100 : ℕ) := by
          exact_mod_cast Real.rpow_natCast (L : ℝ) 100
        rw [e]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hLD (by norm_num)
      calc (DN n ^ (-(1 : ℝ))) ^ (689 / 800 : ℝ)
          ≤ (((L : ℝ) ^ (100 : ℝ)) ^ (-(1 : ℝ))) ^ (689 / 800 : ℝ) :=
            Real.rpow_le_rpow (by positivity) this (by norm_num)
        _ = (L : ℝ) ^ (-(689 / 8 : ℝ)) := by
            rw [← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le]; norm_num
        _ ≤ (L : ℝ) ^ (-(86 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc sL (K n) * tauN n / DN n ≤ _ := h1
      _ = _ := h2
      _ ≤ DN n ^ (-(1 / 8 : ℝ)) * (L : ℝ) ^ (-(86 : ℝ)) := by gcongr
  calc ∑ n ∈ A, sL (K n) * tauN n / DN n
      ≤ ∑ n ∈ A, DN n ^ (-(1 / 8 : ℝ)) * (L : ℝ) ^ (-(86 : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ n ∈ A, DN n ^ (-(1 / 8 : ℝ))) * (L : ℝ) ^ (-(86 : ℝ)) := by rw [Finset.sum_mul]
    _ ≤ (2 / 10 ^ 9) * (L : ℝ) ^ (-(86 : ℝ)) := by
        gcongr; exact sum_DN_rpow_le A fun n hn => (hA n hn).1
    _ ≤ 1 * (L : ℝ) ^ (-(20 : ℝ)) := by
        apply mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
          (by positivity) (by norm_num)
    _ = (L : ℝ) ^ (-(20 : ℝ)) := one_mul _

end NormAttainment.Construction
