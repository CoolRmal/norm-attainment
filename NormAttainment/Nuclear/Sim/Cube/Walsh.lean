module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Round.Khintchine

/-!
# Sign calculus on the cube (helpers for `Sim/Noise.lean` and `Sim/Kahane.lean`)

Finite identities on the uniform cube `{±1}ⁿ = Fin n → Bool`, with signs `εᵢ = rad i ε`.

* Averages: `avg` is linear and monotone, the average of a constant is the constant,
  `‖avg f‖ ≤ avg ‖f‖`, and Cauchy–Schwarz `(𝔼 uv)² ≤ 𝔼 u² 𝔼 v²` together with its weighted form
  `(𝔼 w a)² ≤ 𝔼 w 𝔼 w a²` for `w ≥ 0` (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with
  `(w a)² = w · w a²`).
* Products of signs are orthogonal: `∑_ε (∏_{i∈A} εᵢ)(∏_{i∈B} εᵢ) = 2ⁿ [A = B]`
  (`sum_prod_rad_mul_prod_rad`). Write both products over all coordinates and exchange the sum
  over the cube with the product (`Fintype.prod_sum`): a coordinate in exactly one of `A, B`
  contributes `∑_b sgn b = 0`, every other coordinate contributes `2`.
* The coordinatewise product `(ε δ)ᵢ = εᵢ δᵢ` is `fun i => ε i == δ i` (`rad_beq`); for fixed `ε`
  it is an involution of the cube, so sums and averages are invariant under `δ ↦ ε δ`
  (`sum_beq`, `avg_beq`).
* The kernel expansion `∑_A t^{|A|} (∏_{i∈A} εᵢ)(∏_{i∈A} δᵢ) = ∏ᵢ (1 + t εᵢ δᵢ)`
  (`Finset.prod_one_add`); for `t = 1` the product is `2ⁿ [ε = δ]`, since each factor is `2` or
  `0` according as `εᵢ = δᵢ` or not.
* The weights `∏ᵢ (1 + t δᵢ)` are nonnegative for `|t| ≤ 1` (each factor is `1 ± t`) and sum to
  `2ⁿ` (each coordinate contributes `(1 + t) + (1 - t) = 2`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.Cube

/-! ### Averages -/

section Avg

variable {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E]

theorem avg_const [Nonempty Ω] (c : E) : avg (fun _ : Ω => c) = c := by
  simp only [avg, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem avg_le_avg {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => h ω) (by positivity)

theorem avg_mul_left (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  simp only [avg, smul_eq_mul, ← mul_sum]
  ring

theorem avg_mul_right (f : Ω → ℝ) (c : ℝ) : avg (fun ω => f ω * c) = avg f * c := by
  simp only [avg, smul_eq_mul, ← sum_mul]
  ring

theorem avg_comm {Ω' : Type*} [Fintype Ω'] (g : Ω → Ω' → E) :
    avg (fun ω => avg (fun ω' => g ω ω')) = avg (fun ω' => avg (fun ω => g ω ω')) := by
  unfold avg
  simp_rw [← smul_sum]
  rw [sum_comm, smul_comm]

theorem norm_avg_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : Ω → F) :
    ‖avg f‖ ≤ avg (fun ω => ‖f ω‖) := by
  simp only [avg, smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- Cauchy–Schwarz for averages. -/
theorem avg_mul_sq_le (u v : Ω → ℝ) :
    avg (fun ω => u ω * v ω) ^ 2 ≤ avg (fun ω => u ω ^ 2) * avg (fun ω => v ω ^ 2) := by
  simp only [avg, smul_eq_mul]
  have h := sum_mul_sq_le_sq_mul_sq univ u v
  have hc : 0 ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 := sq_nonneg _
  calc ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, u ω * v ω) ^ 2
      = ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * (∑ ω, u ω * v ω) ^ 2 := by ring
    _ ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * ((∑ ω, u ω ^ 2) * ∑ ω, v ω ^ 2) :=
        mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

/-- Weighted Cauchy–Schwarz for averages: `(𝔼 w a)² ≤ 𝔼 w · 𝔼 w a²` for `w ≥ 0`. -/
theorem avg_weight_mul_sq_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (a : Ω → ℝ) :
    avg (fun ω => w ω * a ω) ^ 2 ≤ avg w * avg (fun ω => w ω * a ω ^ 2) := by
  simp only [avg, smul_eq_mul]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun ω => w ω * a ω)
    (fun ω _ => hw ω) (fun ω _ => mul_nonneg (hw ω) (sq_nonneg (a ω)))
    (fun ω _ => le_of_eq (by ring))
  have hc : 0 ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 := sq_nonneg _
  calc ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, w ω * a ω) ^ 2
      = ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * (∑ ω, w ω * a ω) ^ 2 := by ring
    _ ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * ((∑ ω, w ω) * ∑ ω, w ω * a ω ^ 2) :=
        mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

end Avg

variable {n : ℕ}

/-! ### Signs -/

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

theorem rad_mul_self (i : Fin n) (ε : Fin n → Bool) : rad i ε * rad i ε = 1 :=
  sgn_mul_self _

theorem sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

/-- The sign of the coordinatewise product `(ε δ)ᵢ = εᵢ δᵢ`. -/
theorem rad_beq (ε δ : Fin n → Bool) (i : Fin n) :
    rad i (fun j => ε j == δ j) = rad i ε * rad i δ :=
  sgn_beq _ _

/-- The coordinatewise product `δ ↦ ε δ` is an involution of the cube. -/
theorem beq_involutive (ε : Fin n → Bool) :
    Function.Involutive fun δ : Fin n → Bool => fun i => ε i == δ i := by
  intro δ
  funext i
  show (ε i == (ε i == δ i)) = δ i
  cases ε i <;> cases δ i <;> rfl

/-- Sums over the cube are invariant under `δ ↦ ε δ`. -/
theorem sum_beq {M : Type*} [AddCommMonoid M] (ε : Fin n → Bool) (g : (Fin n → Bool) → M) :
    ∑ δ : Fin n → Bool, g (fun i => ε i == δ i) = ∑ δ, g δ :=
  Fintype.sum_equiv ((beq_involutive ε).toPerm _) _ _ fun _ => rfl

/-- Averages over the cube are invariant under `δ ↦ ε δ`. -/
theorem avg_beq {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : Fin n → Bool)
    (g : (Fin n → Bool) → E) : avg (fun δ : Fin n → Bool => g (fun i => ε i == δ i)) = avg g := by
  unfold avg
  rw [sum_beq ε g]

/-- Averages over the cube are invariant under `ε ↦ ε δ`. -/
theorem avg_beq' {E : Type*} [AddCommGroup E] [Module ℝ E] (δ : Fin n → Bool)
    (g : (Fin n → Bool) → E) : avg (fun ε : Fin n → Bool => g (fun i => ε i == δ i)) = avg g := by
  have h : (fun ε : Fin n → Bool => g (fun i => ε i == δ i)) =
      fun ε : Fin n → Bool => g (fun i => δ i == ε i) := by
    funext ε
    congr 1
    funext i
    exact Bool.beq_comm
  rw [h, avg_beq]

theorem avg_cube {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (Fin n → Bool) → E) :
    avg f = ((2 : ℝ) ^ n)⁻¹ • ∑ ε, f ε := by
  simp [avg]

/-! ### Products of signs -/

theorem prod_rad_eq (A : Finset (Fin n)) (ε : Fin n → Bool) :
    ∏ i ∈ A, rad i ε = ∏ i, if i ∈ A then sgn (ε i) else 1 := by
  rw [Fintype.prod_ite_mem]
  rfl

/-- Orthogonality of the products of signs. -/
theorem sum_prod_rad_mul_prod_rad (A B : Finset (Fin n)) :
    ∑ ε : Fin n → Bool, (∏ i ∈ A, rad i ε) * ∏ i ∈ B, rad i ε =
      if A = B then 2 ^ n else 0 := by
  have key : ∀ ε : Fin n → Bool, (∏ i ∈ A, rad i ε) * ∏ i ∈ B, rad i ε =
      ∏ i, ((if i ∈ A then sgn (ε i) else 1) * (if i ∈ B then sgn (ε i) else 1)) := by
    intro ε
    rw [prod_rad_eq, prod_rad_eq, ← prod_mul_distrib]
  simp_rw [key]
  rw [← Fintype.prod_sum
    (fun i (b : Bool) => (if i ∈ A then sgn b else 1) * (if i ∈ B then sgn b else 1))]
  have hb : ∀ i, ∑ b : Bool, (if i ∈ A then sgn b else 1) * (if i ∈ B then sgn b else 1) =
      if (i ∈ A ↔ i ∈ B) then 2 else 0 := by
    intro i
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> norm_num [h1, h2, sgn]
  simp_rw [hb]
  rw [Fintype.prod_ite_zero]
  simp only [prod_const, card_univ, Fintype.card_fin]
  congr 1
  exact propext ⟨fun h => Finset.ext h, fun h i => by rw [h]⟩

/-- The kernel expansion `∑_A t^{|A|} w_A(ε) w_A(δ) = ∏ᵢ (1 + t εᵢ δᵢ)`. -/
theorem sum_pow_card_mul_prod_rad (t : ℝ) (ε δ : Fin n → Bool) :
    ∑ A : Finset (Fin n), t ^ A.card * (∏ i ∈ A, rad i ε) * ∏ i ∈ A, rad i δ =
      ∏ i, (1 + t * rad i ε * rad i δ) := by
  rw [prod_one_add, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  simp only [prod_mul_distrib, prod_const]

/-- The kernel at `t = 1` is `2ⁿ [ε = δ]`. -/
theorem prod_one_add_rad_mul_rad (ε δ : Fin n → Bool) :
    ∏ i, (1 + rad i ε * rad i δ) = if ε = δ then 2 ^ n else 0 := by
  have h : ∀ i, 1 + rad i ε * rad i δ = if ε i = δ i then 2 else 0 := by
    intro i
    unfold rad
    cases ε i <;> cases δ i <;> norm_num [sgn]
  simp_rw [h]
  rw [Fintype.prod_ite_zero]
  simp only [prod_const, card_univ, Fintype.card_fin, funext_iff]

/-- The noise sum `∑_A t^{|A|} w_A(ε) 𝔼_η w_A(η) f(η)` in kernel form
`𝔼_η ∏ᵢ (1 + t εᵢ ηᵢ) f(η)` (this is `noise t f ε` with `walsh` and `walshCoeff` unfolded). -/
theorem sum_smul_avg_eq_avg_kernel {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ)
    (f : (Fin n → Bool) → X) (ε : Fin n → Bool) :
    ∑ A : Finset (Fin n), (t ^ A.card * ∏ i ∈ A, rad i ε) •
        avg (fun η : Fin n → Bool => (∏ i ∈ A, rad i η) • f η) =
      avg (fun η : Fin n → Bool => (∏ i, (1 + t * rad i ε * rad i η)) • f η) := by
  simp_rw [avg_cube, ← sum_pow_card_mul_prod_rad, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun η _ => sum_congr rfl fun A _ => ?_
  congr 1
  ring

/-- The weights `∏ᵢ (1 + t δᵢ)` sum to `2ⁿ`. -/
theorem sum_prod_one_add_mul_rad (t : ℝ) :
    ∑ δ : Fin n → Bool, ∏ i, (1 + t * rad i δ) = 2 ^ n := by
  unfold rad
  rw [← Fintype.prod_sum (fun i (b : Bool) => 1 + t * sgn b)]
  have h : ∀ i : Fin n, ∑ b : Bool, (1 + t * sgn b) = 2 := by
    intro i
    simp only [Fintype.sum_bool, sgn]
    norm_num
    ring
  rw [Finset.prod_congr rfl fun i _ => h i]
  simp

/-- The weights `∏ᵢ (1 + t δᵢ)` average to `1`. -/
theorem avg_prod_one_add_mul_rad (t : ℝ) :
    avg (fun δ : Fin n → Bool => ∏ i, (1 + t * rad i δ)) = 1 := by
  rw [avg_cube, sum_prod_one_add_mul_rad, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

/-- The weights `∏ᵢ (1 + t δᵢ)` are nonnegative for `|t| ≤ 1`. -/
theorem prod_one_add_mul_rad_nonneg {t : ℝ} (ht : |t| ≤ 1) (δ : Fin n → Bool) :
    0 ≤ ∏ i, (1 + t * rad i δ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  refine prod_nonneg fun i _ => ?_
  unfold rad
  cases δ i <;> norm_num [sgn] <;> linarith

end NormAttainment.Nuclear.Sim.Cube
