module

public import NormAttainment.Nuclear.Defs

/-!
# Walsh calculus on the sign cube

Finite computations on the uniform sign cube `{±1}ⁿ = Fin n → Bool` used in Lemmas `repdual`
and `mixed` (blueprint `blueprint/Nuclear.md`, §2.4 and §4.1).

* `walsh D ε = ∏_{i ∈ D} εᵢ`, the Walsh characters, and their orthogonality
  `∑_ε χ_D(ε) χ_{D'}(ε) = 2ⁿ [D = D']` (`sum_walsh_mul_walsh`): write the product over `D` as a
  product over all coordinates and exchange the sum over the cube with the product
  (`Fintype.prod_sum`); each coordinate contributes `∑_b 1 = 2`, `∑_b sgn b² = 2` or
  `∑_b sgn b = 0`.
* The coupling kernel `kern t ε δ = ∏ᵢ (1 + t εᵢ δᵢ)`, which is `4ⁿ` times the density of the
  law `Pr(εᵢ = a, δᵢ = b) = (1 + t a b)/4`: it is nonnegative for `|t| ≤ 1`, its rows sum to
  `2ⁿ`, and it expands as `∑_D t^{|D|} χ_D(ε) χ_D(δ)` (`Finset.prod_one_add`).
* The antisymmetric weights `(t^k - (-t)^k)/(2t) = [k = 1] + tailWeight t k ^ 2`, where the
  tail weight is `t^{(k-1)/2}` for odd `k ≥ 3` and `0` otherwise.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear

/-! ### Signs -/

@[simp] lemma sgn_true : sgn true = 1 := rfl

@[simp] lemma sgn_false : sgn false = -1 := rfl

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num

lemma rad_mul_self {n : ℕ} (i : Fin n) (ε : Fin n → Bool) : rad i ε * rad i ε = 1 :=
  sgn_mul_self _

lemma abs_rad {n : ℕ} (i : Fin n) (ε : Fin n → Bool) : |rad i ε| = 1 := abs_sgn _

lemma card_cube (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-! ### Averages -/

lemma avg_cube {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (Fin n → Bool) → E) :
    avg f = ((2 : ℝ) ^ n)⁻¹ • ∑ ε, f ε := by
  simp [avg]

lemma map_avg {Ω E F G : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [FunLike G E F] [LinearMapClass G ℝ E F] (g : G) (f : Ω → E) :
    g (avg f) = avg (fun ω => g (f ω)) := by
  simp only [avg, map_smul, map_sum]

lemma avg_apply {Ω E F : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Ω → E →L[ℝ] F) (x : E) :
    avg f x = avg (fun ω => f ω x) := by
  simp [avg]

lemma norm_avg_le {Ω E : Type*} [Fintype Ω] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ω → E) : ‖avg f‖ ≤ avg (fun ω => ‖f ω‖) := by
  simp only [avg, smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-! ### Walsh characters -/

/-- The Walsh character `χ_D(ε) = ∏_{i ∈ D} εᵢ`. -/
def walsh {n : ℕ} (D : Finset (Fin n)) (ε : Fin n → Bool) : ℝ := ∏ i ∈ D, rad i ε

lemma walsh_singleton {n : ℕ} (i : Fin n) (ε : Fin n → Bool) : walsh {i} ε = rad i ε :=
  prod_singleton _ _

lemma walsh_eq_prod_univ {n : ℕ} (D : Finset (Fin n)) (ε : Fin n → Bool) :
    walsh D ε = ∏ i, if i ∈ D then sgn (ε i) else 1 := by
  rw [Fintype.prod_ite_mem]
  rfl

lemma abs_walsh {n : ℕ} (D : Finset (Fin n)) (ε : Fin n → Bool) : |walsh D ε| = 1 := by
  rw [walsh, abs_prod]
  exact prod_eq_one fun i _ => abs_rad i ε

/-- Orthogonality of the Walsh characters. -/
theorem sum_walsh_mul_walsh {n : ℕ} (D D' : Finset (Fin n)) :
    ∑ ε : Fin n → Bool, walsh D ε * walsh D' ε = if D = D' then 2 ^ n else 0 := by
  have key : ∀ ε : Fin n → Bool, walsh D ε * walsh D' ε =
      ∏ i, ((if i ∈ D then sgn (ε i) else 1) * (if i ∈ D' then sgn (ε i) else 1)) := by
    intro ε
    rw [walsh_eq_prod_univ, walsh_eq_prod_univ, ← prod_mul_distrib]
  simp_rw [key]
  rw [← Fintype.prod_sum
    (fun i (b : Bool) => (if i ∈ D then sgn b else 1) * (if i ∈ D' then sgn b else 1))]
  have hb : ∀ i, ∑ b : Bool, (if i ∈ D then sgn b else 1) * (if i ∈ D' then sgn b else 1) =
      if (i ∈ D ↔ i ∈ D') then 2 else 0 := by
    intro i
    by_cases h1 : i ∈ D <;> by_cases h2 : i ∈ D' <;> simp [h1, h2]; norm_num
  simp_rw [hb]
  rw [Fintype.prod_ite_zero]
  simp only [prod_const, card_univ, Fintype.card_fin]
  congr 1
  exact propext ⟨fun h => Finset.ext h, fun h i => by rw [h]⟩

lemma sum_rad_mul_rad {n : ℕ} (i j : Fin n) :
    ∑ ε : Fin n → Bool, rad i ε * rad j ε = if i = j then 2 ^ n else 0 := by
  have := sum_walsh_mul_walsh ({i} : Finset (Fin n)) {j}
  simp only [walsh_singleton, singleton_inj] at this
  exact this

/-- Parseval for a Walsh polynomial whose frequencies are listed without repetition. -/
theorem sum_sq_walsh_sum {n N : ℕ} (e : Fin N ≃ Finset (Fin n)) (b : Fin N → ℝ) :
    ∑ ε : Fin n → Bool, (∑ j, b j * walsh (e j) ε) ^ 2 = 2 ^ n * ∑ j, b j ^ 2 := by
  have h1 : ∀ ε : Fin n → Bool, (∑ j, b j * walsh (e j) ε) ^ 2 =
      ∑ j, ∑ k, b j * b k * (walsh (e j) ε * walsh (e k) ε) := by
    intro ε
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin n → Bool))), ← mul_sum, sum_walsh_mul_walsh,
    e.injective.eq_iff, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
  refine sum_congr rfl fun j _ => by ring

/-! ### The coupling kernel -/

/-- `4ⁿ` times the density of the coupled law `Pr(εᵢ = a, δᵢ = b) = (1 + t a b)/4`. -/
def kern {n : ℕ} (t : ℝ) (ε δ : Fin n → Bool) : ℝ := ∏ i, (1 + t * rad i ε * rad i δ)

lemma kern_nonneg {n : ℕ} {t : ℝ} (ht : |t| ≤ 1) (ε δ : Fin n → Bool) : 0 ≤ kern t ε δ := by
  obtain ⟨ha, hb⟩ := abs_le.mp ht
  refine prod_nonneg fun i _ => ?_
  simp only [rad]
  cases ε i <;> cases δ i <;> norm_num <;> linarith

lemma sum_kern {n : ℕ} (t : ℝ) (ε : Fin n → Bool) :
    ∑ δ : Fin n → Bool, kern t ε δ = 2 ^ n := by
  simp only [kern, rad]
  rw [← Fintype.prod_sum (fun i (b : Bool) => 1 + t * sgn (ε i) * sgn b)]
  have : ∀ i : Fin n, ∑ b : Bool, (1 + t * sgn (ε i) * sgn b) = 2 := by
    intro i
    simp only [Fintype.sum_bool, sgn_true, sgn_false]
    ring
  rw [Finset.prod_congr rfl fun i _ => this i]
  simp

lemma kern_eq_sum {n : ℕ} (t : ℝ) (ε δ : Fin n → Bool) :
    kern t ε δ = ∑ D : Finset (Fin n), t ^ D.card * walsh D ε * walsh D δ := by
  rw [kern, prod_one_add, powerset_univ]
  refine sum_congr rfl fun D _ => ?_
  simp only [walsh, prod_mul_distrib, prod_const]

/-! ### Antisymmetric weights -/

/-- The weight of the level `k ≥ 3` (odd) in the residual of Lemma `mixed`, `t^{(k-1)/2}`. -/
def tailWeight (t : ℝ) (k : ℕ) : ℝ := if 3 ≤ k ∧ Odd k then t ^ ((k - 1) / 2) else 0

lemma abs_tailWeight_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) : |tailWeight t k| ≤ t := by
  unfold tailWeight
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    calc t ^ ((k - 1) / 2) ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 (by omega)
      _ = t := pow_one t
  · simpa using ht0

lemma antisym_weight {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    (t ^ k - (-t) ^ k) / (2 * t) = (if k = 1 then 1 else 0) + tailWeight t k ^ 2 := by
  unfold tailWeight
  rcases Nat.even_or_odd k with he | ho
  · have h1 : k ≠ 1 := by rintro rfl; exact (Nat.not_even_one) he
    have h3 : ¬ (3 ≤ k ∧ Odd k) := fun h => (Nat.not_odd_iff_even.2 he) h.2
    rw [he.neg_pow, sub_self, zero_div, ite_eq_right h1, ite_eq_right h3]
    ring
  · rw [ho.neg_pow, sub_neg_eq_add]
    by_cases h1 : k = 1
    · subst h1
      have h3 : ¬ (3 ≤ 1 ∧ Odd 1) := by omega
      rw [ite_eq_left rfl, ite_eq_right h3]
      field_simp
      ring
    · have h3 : 3 ≤ k ∧ Odd k := by
        obtain ⟨r, rfl⟩ := ho
        refine ⟨by omega, ⟨r, rfl⟩⟩
      rw [ite_eq_right h1, ite_eq_left h3, ← pow_mul]
      obtain ⟨r, rfl⟩ := ho
      have hr : (2 * r + 1 - 1) / 2 * 2 = 2 * r := by omega
      rw [hr, pow_succ]
      field_simp
      ring

end NormAttainment.Nuclear
