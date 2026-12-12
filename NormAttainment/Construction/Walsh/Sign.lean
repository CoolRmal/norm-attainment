module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Signs and the characters of `(ZMod 2)ⁿ`

`sgn a = (-1)^a` for `a : ZMod 2`, and `chi b x = (-1)^{b · x}` for `b x : Fin n → ZMod 2`: the
entries of Sylvester's Hadamard matrix of order `2ⁿ`. We prove multiplicativity and the
orthogonality relations `∑ x, chi b x = 2ⁿ [b = 0]` and `∑ b, chi b x * chi b x' = 2ⁿ [x = x']`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

namespace Walsh

/-- The sign `(-1)^a` of `a : ZMod 2`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [sgn, h11]

lemma sgn_eq_one_or (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases sgn_eq_one_or a with h | h <;> rw [h] <;> norm_num

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases sgn_eq_one_or a with h | h <;> rw [h] <;> norm_num

lemma univ_zmod_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma sum_sgn_mul (b : ZMod 2) : ∑ a : ZMod 2, sgn (b * a) = if b = 0 then 2 else 0 := by
  rw [univ_zmod_two, Finset.sum_pair (by decide)]
  rcases zmod_two_cases b with rfl | rfl <;> simp [one_add_one_eq_two]

/-- The character `x ↦ (-1)^{b · x}` of `(ZMod 2)ⁿ`; the entry `(b, x)` of Sylvester's Hadamard
matrix of order `2ⁿ`. -/
def chi {n : ℕ} (b x : Fin n → ZMod 2) : ℝ := ∏ k, sgn (b k * x k)

variable {n : ℕ}

lemma chi_comm (b x : Fin n → ZMod 2) : chi b x = chi x b := by
  simp [chi, mul_comm]

lemma chi_add_left (b b' x : Fin n → ZMod 2) : chi (b + b') x = chi b x * chi b' x := by
  simp only [chi, ← Finset.prod_mul_distrib, Pi.add_apply, add_mul, sgn_add]

lemma chi_add_right (b x x' : Fin n → ZMod 2) : chi b (x + x') = chi b x * chi b x' := by
  rw [chi_comm, chi_add_left, chi_comm x, chi_comm x']

@[simp] lemma chi_zero_left (x : Fin n → ZMod 2) : chi 0 x = 1 := by
  simp [chi]

@[simp] lemma chi_zero_right (b : Fin n → ZMod 2) : chi b 0 = 1 := by
  simp [chi]

lemma chi_mul_self (b x : Fin n → ZMod 2) : chi b x * chi b x = 1 := by
  simp only [chi, ← Finset.prod_mul_distrib, sgn_mul_self, Finset.prod_const_one]

lemma chi_eq_one_or (b x : Fin n → ZMod 2) : chi b x = 1 ∨ chi b x = -1 :=
  mul_self_eq_one_iff.mp (chi_mul_self b x)

lemma abs_chi (b x : Fin n → ZMod 2) : |chi b x| = 1 := by
  rcases chi_eq_one_or b x with h | h <;> rw [h] <;> norm_num

/-- Orthogonality of the characters: the rows of the Hadamard matrix sum to `2ⁿ [b = 0]`. -/
lemma sum_chi (b : Fin n → ZMod 2) : ∑ x, chi b x = if b = 0 then 2 ^ n else 0 := by
  have h : ∑ x, chi b x = ∏ k, ∑ a : ZMod 2, sgn (b k * a) := by
    rw [Fintype.prod_sum]; rfl
  rw [h]
  simp only [sum_sgn_mul]
  split_ifs with hb
  · subst hb; simp
  · obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
      by_contra! h'
      exact hb (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma add_eq_zero_iff_eq (x x' : Fin n → ZMod 2) : x + x' = 0 ↔ x = x' := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, key]

/-- Orthogonality of the columns of the Hadamard matrix. -/
lemma sum_chi_mul_chi (x x' : Fin n → ZMod 2) :
    ∑ b, chi b x * chi b x' = if x = x' then 2 ^ n else 0 := by
  simp only [← chi_add_right]
  simp only [chi_comm _ (x + x'), sum_chi, add_eq_zero_iff_eq]

/-- Rows of the Hadamard matrix multiply like the characters. -/
lemma chi_mul_chi (b b' x : Fin n → ZMod 2) : chi b x * chi b' x = chi (b + b') x :=
  (chi_add_left b b' x).symm

end Walsh

end NormAttainment
