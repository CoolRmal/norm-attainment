module

public import Mathlib

/-!
# The numerical parameters of Section 2.2 of the draft

For an integer label `n` the draft sets
`ε_n = (log n)^{-1/2}`, `p_n = 1/2 - ε_n`, `D_n = n^{ε_n}`, `τ_n = ⌊D_n^{1/100}⌋`,
`d_n = D_n^{-1/4}`, and for a root label `L`
`b_L = L^{-1/2} D_L^{1/8}`, `s_L = L^{3/8}`, `t_L = L^{1/8}`.
It fixes `q = 32`, `q' = q/(q-1) = 32/31` and `c_* = 1/10`. The coefficient
`D_n^{-1} r^{-p_n}` of the block functional `Q_n` is `qCoef n r`.

For `n ≥ 2` we have `D_n = exp (√(log n))` (`DN_eq_exp_sqrt`), so `D_n` is monotone and tends to
infinity, but more slowly than every positive power of `n`.

All names carry a suffix (`epsN`, `DN`, `tauN`, `bL`, …) to avoid clashes with bound variables in
the later proofs.
-/

@[expose] public section

noncomputable section

open Real

namespace NormAttainment.Construction

/-- The exponent `q = 32` of the additional operation (dual exponent of `q'`). -/
def qExp : ℝ := 32

/-- The coefficient exponent `q' = q / (q - 1) = 32/31` of the additional operation
(low:group). -/
def qDual : ℝ := 32 / 31

/-- The factor `c_* = 1/10` of the additional operation (low:group). -/
def cStar : ℝ := 1 / 10

/-- `ε_n = (log n)^{-1/2}`. -/
def epsN (n : ℕ) : ℝ := Real.log n ^ (-(1 / 2 : ℝ))

/-- `p_n = 1/2 - ε_n`. -/
def pN (n : ℕ) : ℝ := 1 / 2 - epsN n

/-- `D_n = n^{ε_n}`. -/
def DN (n : ℕ) : ℝ := (n : ℝ) ^ epsN n

/-- `τ_n = ⌊D_n^{1/100}⌋`. -/
def tauN (n : ℕ) : ℕ := ⌊DN n ^ (1 / 100 : ℝ)⌋₊

/-- `d_n = D_n^{-1/4}`. -/
def dN (n : ℕ) : ℝ := DN n ^ (-(1 / 4 : ℝ))

/-- `b_L = L^{-1/2} D_L^{1/8}` (for a root label `L`). -/
def bL (L : ℕ) : ℝ := (L : ℝ) ^ (-(1 / 2 : ℝ)) * DN L ^ (1 / 8 : ℝ)

/-- The strong weight `s_L = L^{3/8}`. -/
def sL (L : ℕ) : ℝ := (L : ℝ) ^ (3 / 8 : ℝ)

/-- The weak weight `t_L = L^{1/8}`. -/
def tL (L : ℕ) : ℝ := (L : ℝ) ^ (1 / 8 : ℝ)

/-- The coefficient `D_n^{-1} r^{-p_n}` of the block functional
`Q_n = D_n^{-1} r^{-p_n} ∑_{j ∈ R} θ_j d_j` in (low:record). -/
def qCoef (n r : ℕ) : ℝ := (DN n)⁻¹ * (r : ℝ) ^ (-pN n)

theorem qExp_pos : 0 < qExp := by norm_num [qExp]

theorem qDual_pos : 0 < qDual := by norm_num [qDual]

theorem one_lt_qDual : 1 < qDual := by norm_num [qDual]

/-- `1/q + 1/q' = 1`. -/
theorem inv_qExp_add_inv_qDual : 1 / qExp + 1 / qDual = 1 := by norm_num [qExp, qDual]

theorem cStar_pos : 0 < cStar := by norm_num [cStar]

theorem cStar_lt_one : cStar < 1 := by norm_num [cStar]

theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast hn)

theorem epsN_nonneg (n : ℕ) : 0 ≤ epsN n :=
  Real.rpow_nonneg (Real.log_natCast_nonneg n) _

theorem epsN_eq (n : ℕ) : epsN n = (√(Real.log n))⁻¹ := by
  rw [epsN, Real.sqrt_eq_rpow, Real.rpow_neg (Real.log_natCast_nonneg n)]

theorem epsN_pos {n : ℕ} (hn : 2 ≤ n) : 0 < epsN n := by
  rw [epsN_eq n]
  exact inv_pos.2 (Real.sqrt_pos.2 (log_natCast_pos hn))

/-- `D_n = exp (√(log n))` for `n ≥ 2`. -/
theorem DN_eq_exp_sqrt {n : ℕ} (hn : 2 ≤ n) : DN n = Real.exp (√(Real.log n)) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := log_natCast_pos hn
  rw [DN, Real.rpow_def_of_pos hpos, epsN_eq n]
  congr 1
  have hs : 0 < √(Real.log n) := Real.sqrt_pos.2 hl
  field_simp
  rw [Real.sq_sqrt hl.le]

theorem DN_of_le_one {n : ℕ} (hn : n ≤ 1) : DN n = 1 := by
  interval_cases n
  · simp [DN, epsN]
  · simp [DN]

theorem one_le_DN (n : ℕ) : 1 ≤ DN n := by
  rcases le_or_gt n 1 with hn | hn
  · rw [DN_of_le_one hn]
  · rw [DN_eq_exp_sqrt hn]
    exact Real.one_le_exp (Real.sqrt_nonneg _)

theorem DN_pos (n : ℕ) : 0 < DN n := lt_of_lt_of_le one_pos (one_le_DN n)

theorem DN_mono : Monotone DN := by
  intro m n hmn
  rcases le_or_gt m 1 with hm | hm
  · rw [DN_of_le_one hm]
    exact one_le_DN n
  · rw [DN_eq_exp_sqrt hm, DN_eq_exp_sqrt (le_trans hm hmn)]
    gcongr

/-- `log D_n = √(log n)` for `n ≥ 2`. -/
theorem log_DN {n : ℕ} (hn : 2 ≤ n) : Real.log (DN n) = √(Real.log n) := by
  rw [DN_eq_exp_sqrt hn, Real.log_exp]

theorem tauN_le (n : ℕ) : (tauN n : ℝ) ≤ DN n ^ (1 / 100 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (DN_pos n).le _)

theorem tauN_mono : Monotone tauN := by
  intro m n hmn
  unfold tauN
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (DN_pos m).le (DN_mono hmn) (by norm_num)

theorem pN_nonneg {n : ℕ} (h : epsN n ≤ 1 / 2) : 0 ≤ pN n := by
  unfold pN; linarith

theorem pN_le_half (n : ℕ) : pN n ≤ 1 / 2 := by
  unfold pN; linarith [epsN_nonneg n]

theorem qCoef_nonneg (n r : ℕ) : 0 ≤ qCoef n r :=
  mul_nonneg (inv_nonneg.2 (DN_pos n).le) (Real.rpow_nonneg (Nat.cast_nonneg r) _)

/-- `D_n^{-1} r^{-p_n} ≤ D_n^{-1}` for `r ≥ 1` and `p_n ≥ 0`. -/
theorem qCoef_le_inv_DN {n r : ℕ} (hr : 1 ≤ r) (hp : 0 ≤ pN n) : qCoef n r ≤ (DN n)⁻¹ := by
  unfold qCoef
  have h1 : (r : ℝ) ^ (-pN n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr) (by linarith)
  calc (DN n)⁻¹ * (r : ℝ) ^ (-pN n) ≤ (DN n)⁻¹ * 1 := by
        gcongr; exact inv_nonneg.2 (DN_pos n).le
    _ = (DN n)⁻¹ := mul_one _

/-- With `r = n` all of the block is retained with coefficient `n^{-1/2}`, as used for the full
record atom (low:full). -/
theorem qCoef_self {n : ℕ} (hn : 2 ≤ n) : qCoef n n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [qCoef, DN, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, pN]
  congr 1
  ring

theorem sL_nonneg (L : ℕ) : 0 ≤ sL L := Real.rpow_nonneg (Nat.cast_nonneg L) _

theorem tL_nonneg (L : ℕ) : 0 ≤ tL L := Real.rpow_nonneg (Nat.cast_nonneg L) _

theorem bL_nonneg (L : ℕ) : 0 ≤ bL L :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) (Real.rpow_nonneg (DN_pos L).le _)

/-- The weak weight is at most the strong weight: `t_L ≤ s_L`. -/
theorem tL_le_sL (L : ℕ) : tL L ≤ sL L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [tL, sL]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (by norm_num)

/-- `s_L = L^{1/4} t_L`. -/
theorem sL_eq (L : ℕ) : sL L = (L : ℝ) ^ (1 / 4 : ℝ) * tL L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [tL, sL]
  · rw [sL, tL, ← Real.rpow_add (by exact_mod_cast hL)]
    norm_num

end NormAttainment.Construction
