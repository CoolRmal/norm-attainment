module

public import NormAttainment.Nuclear.Sim.Noise

/-!
# Walsh multipliers and the two-scale operator of Lemma `lift` (blueprint §3.2)

Functions on the uniform sign cube `{±1}ⁿ = Fin n → Bool` with values in a real vector space.

* `l2 f = (𝔼 ‖f‖²)^{1/2}`, the norm of `L₂(X)`. It is `|Ω|^{-1/2}` times the norm of
  `PiLp 2`, hence satisfies the triangle inequality, and `𝔼 ‖f‖ ≤ l2 f` by Cauchy–Schwarz
  against the constant `1`.
* `mult m f = ∑_A m(|A|) f̂(A) w_A`, the Walsh multiplier with a multiplier `m` that depends on
  the level only. It is additive, commutes with linear maps, has Walsh coefficients
  `m(|A|) f̂(A)` (orthonormality), and fixes first-level functions `∑ εᵢ xᵢ` when `m 1 = 1`.
  For a function `g` with values in an inner product space, Parseval gives
  `l2 (mult m g) ≤ c l2 g` as soon as `|m(|A|)| ≤ c` on every `A` with `ĝ(A) ≠ 0`.
* `qm t`, the multiplier of `Q = (4 O_t - O_{2t})/3`, where `O_s = (T_s - T_{-s})/(2s)` has
  multiplier `oddW s k = (s^k - (-s)^k)/(2s)` (`0` on even levels, `s^{k-1}` on odd levels).
  Thus `qm t 1 = 1`, `qm t 3 = (4t² - 4t²)/3 = 0`, `qm t k = 0` for even `k`, and for odd
  `k ≥ 5`, `|qm t k| = ((2t)^{k-1} - 4t^{k-1})/3 ≤ (2t)⁴/3` when `2t ≤ 1`.
  Writing `Q` through the noise operators, which are contractions of `L₂(X)` for `|t| ≤ 1`,
  gives `l2 (Q f) ≤ (2 (4/3) + 2 (1/3)/2)/(2t) l2 f = 3/(2t) l2 f`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.LiftAux

/-! ### Averages -/

section Avg

variable {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E]

theorem avg_add (f g : Ω → E) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, smul_add]

theorem avg_sub (f g : Ω → E) : avg (fun ω => f ω - g ω) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, smul_sub]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → E) :
    avg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, avg (f i) := by
  simp [avg, Finset.smul_sum, Finset.sum_comm (s := s)]

theorem avg_smul_const (c : Ω → ℝ) (v : E) : avg (fun ω => c ω • v) = avg c • v := by
  rw [avg, avg, smul_eq_mul, mul_smul, Finset.sum_smul]

theorem avg_map {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (f : Ω → E) :
    avg (fun ω => L (f ω)) = L (avg f) := by
  simp [avg, map_sum]

theorem avg_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ avg f := by
  simp only [avg, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ => hf ω)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

theorem avg_const_mul (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  simp only [avg, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- `(𝔼 a)² ≤ 𝔼 a²` (Cauchy–Schwarz against the constant `1`). -/
theorem sq_avg_le (a : Ω → ℝ) : avg a ^ 2 ≤ avg (fun ω => a ω ^ 2) := by
  simp only [avg, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast h
    have hcs : (∑ ω, a ω) ^ 2 ≤ (Fintype.card Ω : ℝ) * ∑ ω, a ω ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    rw [mul_pow]
    calc ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * (∑ ω, a ω) ^ 2
        ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * ((Fintype.card Ω : ℝ) * ∑ ω, a ω ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, a ω ^ 2 := by
          field_simp

end Avg

/-! ### The norm of `L₂(X)` -/

section L2

variable {Ω X : Type*} [Fintype Ω] [SeminormedAddCommGroup X]

/-- The norm `(𝔼 ‖f‖²)^{1/2}` of `L₂(X)` for the uniform law on a finite type. -/
def l2 (f : Ω → X) : ℝ := Real.sqrt (avg (fun ω => ‖f ω‖ ^ 2))

theorem l2_nonneg (f : Ω → X) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l2_eq_mul_norm (f : Ω → X) :
    l2 f = Real.sqrt ((Fintype.card Ω : ℝ)⁻¹) *
      ‖(WithLp.toLp 2 f : PiLp 2 (fun _ : Ω => X))‖ := by
  rw [PiLp.norm_eq_of_L2, l2, avg, smul_eq_mul, Real.sqrt_mul (by positivity)]

theorem l2_add_le (f g : Ω → X) : l2 (f + g) ≤ l2 f + l2 g := by
  rw [l2_eq_mul_norm, l2_eq_mul_norm, l2_eq_mul_norm, WithLp.toLp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem l2_neg (f : Ω → X) : l2 (-f) = l2 f := by
  simp [l2]

theorem l2_sub_le (f g : Ω → X) : l2 (f - g) ≤ l2 f + l2 g := by
  rw [sub_eq_add_neg, ← l2_neg g]
  exact l2_add_le f (-g)

theorem l2_le_mul {Y : Type*} [SeminormedAddCommGroup Y] {f : Ω → X} {g : Ω → Y} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ ω, ‖f ω‖ ≤ c * ‖g ω‖) : l2 f ≤ c * l2 g := by
  have h1 : avg (fun ω => ‖f ω‖ ^ 2) ≤ c ^ 2 * avg (fun ω => ‖g ω‖ ^ 2) := by
    rw [← avg_const_mul]
    exact avg_mono fun ω => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h ω) 2
  calc l2 f ≤ Real.sqrt (c ^ 2 * avg (fun ω => ‖g ω‖ ^ 2)) := Real.sqrt_le_sqrt h1
    _ = c * l2 g := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, l2]

theorem l2_le {Y : Type*} [SeminormedAddCommGroup Y] {f : Ω → X} {g : Ω → Y}
    (h : ∀ ω, ‖f ω‖ ≤ ‖g ω‖) : l2 f ≤ l2 g := by
  simpa using l2_le_mul zero_le_one (f := f) (g := g) fun ω => by simpa using h ω

theorem l2_smul_le [NormedSpace ℝ X] (c : ℝ) (f : Ω → X) : l2 (c • f) ≤ |c| * l2 f :=
  l2_le_mul (abs_nonneg c) fun ω => by simp [norm_smul]

/-- `𝔼 ‖f‖ ≤ (𝔼 ‖f‖²)^{1/2}`. -/
theorem avg_norm_le_l2 (f : Ω → X) : avg (fun ω => ‖f ω‖) ≤ l2 f :=
  (le_abs_self _).trans (Real.abs_le_sqrt (sq_avg_le _))

end L2

/-! ### Walsh multipliers -/

section Walsh

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

theorem walsh_singleton (i : Fin n) (ε : Fin n → Bool) : walsh {i} ε = rad i ε :=
  Finset.prod_singleton _ _

theorem walshCoeff_add (f g : (Fin n → Bool) → X) (A : Finset (Fin n)) :
    walshCoeff (f + g) A = walshCoeff f A + walshCoeff g A := by
  simp only [walshCoeff, Pi.add_apply, smul_add]
  exact avg_add _ _

theorem walshCoeff_sub (f g : (Fin n → Bool) → X) (A : Finset (Fin n)) :
    walshCoeff (f - g) A = walshCoeff f A - walshCoeff g A := by
  simp only [walshCoeff, Pi.sub_apply, smul_sub]
  exact avg_sub _ _

theorem walshCoeff_comp (L : X →ₗ[ℝ] Y) (f : (Fin n → Bool) → X) (A : Finset (Fin n)) :
    walshCoeff (fun ε => L (f ε)) A = L (walshCoeff f A) := by
  simp [walshCoeff, avg, map_sum, map_smul]

/-- The Walsh coefficients of a Walsh polynomial are its coefficients (orthonormality). -/
theorem walshCoeff_sum_walsh (v : Finset (Fin n) → X) (A : Finset (Fin n)) :
    walshCoeff (fun ε => ∑ B, walsh B ε • v B) A = v A := by
  simp only [walshCoeff, Finset.smul_sum, smul_smul]
  rw [avg_sum]
  simp [avg_smul_const, avg_walsh_mul_walsh]

/-- The Walsh coefficients of a first-level function `∑ εⱼ cⱼ`. -/
theorem walshCoeff_levelOne (c : Fin n → X) (A : Finset (Fin n)) :
    walshCoeff (fun ε => ∑ j, rad j ε • c j) A =
      ∑ j, (if A = {j} then (1 : ℝ) else 0) • c j := by
  simp only [walshCoeff, Finset.smul_sum, smul_smul, ← walsh_singleton]
  rw [avg_sum]
  simp only [avg_smul_const, avg_walsh_mul_walsh]

theorem walshCoeff_levelOne_singleton (c : Fin n → X) (i : Fin n) :
    walshCoeff (fun ε => ∑ j, rad j ε • c j) {i} = c i := by
  rw [walshCoeff_levelOne]
  simp [Finset.singleton_inj]

/-- The Walsh multiplier `f ↦ ∑_A m(|A|) f̂(A) w_A`. -/
def mult (m : ℕ → ℝ) (f : (Fin n → Bool) → X) (ε : Fin n → Bool) : X :=
  ∑ A : Finset (Fin n), (m A.card * walsh A ε) • walshCoeff f A

theorem walshCoeff_mult (m : ℕ → ℝ) (f : (Fin n → Bool) → X) (A : Finset (Fin n)) :
    walshCoeff (mult m f) A = m A.card • walshCoeff f A := by
  have h : mult m f = fun ε => ∑ B, walsh B ε • (m B.card • walshCoeff f B) := by
    funext ε
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_smul, mul_comm]
  rw [h, walshCoeff_sum_walsh]

theorem mult_add (m : ℕ → ℝ) (f g : (Fin n → Bool) → X) :
    mult m (f + g) = mult m f + mult m g := by
  funext ε
  simp only [mult, Pi.add_apply, walshCoeff_add, smul_add, Finset.sum_add_distrib]

theorem mult_comp (L : X →ₗ[ℝ] Y) (m : ℕ → ℝ) (f : (Fin n → Bool) → X) :
    mult m (fun ε => L (f ε)) = fun ε => L (mult m f ε) := by
  funext ε
  simp only [mult, walshCoeff_comp, map_sum, map_smul]

/-- A multiplier with `m 1 = 1` fixes the first-level functions. -/
theorem mult_levelOne {m : ℕ → ℝ} (hm : m 1 = 1) (c : Fin n → X) :
    mult m (fun ε => ∑ j, rad j ε • c j) = fun ε => ∑ j, rad j ε • c j := by
  funext ε
  simp only [mult, walshCoeff_levelOne, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  simp [hm, walsh_singleton]

/-- Parseval bound for a multiplier on `L₂(H)`: if `|m(|A|)| ≤ c` whenever `ĝ(A) ≠ 0`, then
`l2 (mult m g) ≤ c l2 g`. -/
theorem l2_mult_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (m : ℕ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (g : (Fin n → Bool) → H)
    (hm : ∀ A : Finset (Fin n), walshCoeff g A ≠ 0 → |m A.card| ≤ c) :
    l2 (mult m g) ≤ c * l2 g := by
  have h1 : avg (fun ε => ‖mult m g ε‖ ^ 2) ≤ c ^ 2 * avg (fun ε => ‖g ε‖ ^ 2) := by
    rw [avg_norm_sq_eq_sum_walshCoeff, avg_norm_sq_eq_sum_walshCoeff, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [walshCoeff_mult, norm_smul, mul_pow, Real.norm_eq_abs]
    by_cases hA : walshCoeff g A = 0
    · simp [hA]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm A hA) 2)
        (sq_nonneg _)
  calc l2 (mult m g) ≤ Real.sqrt (c ^ 2 * avg (fun ε => ‖g ε‖ ^ 2)) := Real.sqrt_le_sqrt h1
    _ = c * l2 g := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, l2]

end Walsh

/-! ### The two-scale operator `Q = (4 O_t - O_{2t})/3` -/

section TwoScale

variable {n : ℕ}

/-- `(s^k - (-s)^k)/(2s)`, the multiplier of `O_s = (T_s - T_{-s})/(2s)` on level `k`. -/
def oddW (s : ℝ) (k : ℕ) : ℝ := (s ^ k - (-s) ^ k) / (2 * s)

/-- The multiplier of `Q = (4 O_t - O_{2t})/3`. -/
def qm (t : ℝ) (k : ℕ) : ℝ := 4 / 3 * oddW t k - 1 / 3 * oddW (2 * t) k

theorem oddW_even (s : ℝ) {k : ℕ} (hk : Even k) : oddW s k = 0 := by
  rw [oddW, hk.neg_pow, sub_self, zero_div]

theorem oddW_odd {s : ℝ} (hs : s ≠ 0) (j : ℕ) : oddW s (2 * j + 1) = s ^ (2 * j) := by
  rw [oddW, Odd.neg_pow ⟨j, rfl⟩, pow_succ]
  field_simp
  ring

theorem qm_one {t : ℝ} (ht : t ≠ 0) : qm t 1 = 1 := by
  have h := oddW_odd ht 0
  have h2 := oddW_odd (mul_ne_zero two_ne_zero ht) 0
  simp only [mul_zero, zero_add, pow_zero] at h h2
  rw [qm, h, h2]
  norm_num

/-- `Q` has multipliers at most `(2t)⁴/3` off level `1`. -/
theorem abs_qm_le {t : ℝ} (ht : 0 < t) (ht1 : 2 * t ≤ 1) {k : ℕ} (hk : k ≠ 1) :
    |qm t k| ≤ (2 * t) ^ 4 / 3 := by
  rcases Nat.even_or_odd k with he | ⟨j, rfl⟩
  · rw [qm, oddW_even _ he, oddW_even _ he]
    simp only [mul_zero, sub_zero, abs_zero]
    positivity
  · have h2t : 0 < 2 * t := by linarith
    rw [qm, oddW_odd ht.ne' j, oddW_odd h2t.ne' j]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · have hj1 : j = 1 := by omega
      subst hj1
      have h0 : 4 / 3 * t ^ (2 * 1) - 1 / 3 * (2 * t) ^ (2 * 1) = 0 := by ring
      rw [h0, abs_zero]
      positivity
    · have hpow : (2 * t) ^ (2 * j) = 4 ^ j * t ^ (2 * j) := by
        rw [mul_pow, pow_mul]
        norm_num
      have h4 : (4 : ℝ) ≤ 4 ^ j :=
        calc (4 : ℝ) = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      have htj : 0 ≤ t ^ (2 * j) := by positivity
      have h4t : 4 * t ^ (2 * j) ≤ (2 * t) ^ (2 * j) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right h4 htj
      have hle : (2 * t) ^ (2 * j) ≤ (2 * t) ^ 4 :=
        pow_le_pow_of_le_one h2t.le ht1 (by omega)
      rw [abs_le]
      constructor <;> nlinarith

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- `Q` through the noise operators:
`Q = (4/3)(T_t - T_{-t})/(2t) - (1/3)(T_{2t} - T_{-2t})/(4t)`. -/
theorem mult_qm_eq (t : ℝ) (f : (Fin n → Bool) → X) :
    mult (qm t) f = (4 / 3 / (2 * t)) • (noise t f - noise (-t) f)
      - (1 / 3 / (2 * (2 * t))) • (noise (2 * t) f - noise (-(2 * t)) f) := by
  funext ε
  simp only [mult, noise, Pi.sub_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [qm, oddW, smul_smul, ← sub_smul]
  congr 1
  ring

/-- The noise operators are contractions of `L₂(X)` for `|t| ≤ 1`. -/
theorem l2_noise_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ} (ht : |t| ≤ 1)
    (f : (Fin n → Bool) → X) : l2 (noise t f) ≤ l2 f :=
  Real.sqrt_le_sqrt (avg_norm_noise_sq_le ht f)

/-- `‖Q‖_{L₂(X) → L₂(X)} ≤ 3/(2t)` for `0 < t ≤ 1/2`. -/
theorem l2_mult_qm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ} (ht : 0 < t)
    (ht1 : 2 * t ≤ 1) (f : (Fin n → Bool) → X) : l2 (mult (qm t) f) ≤ 3 / (2 * t) * l2 f := by
  have h1 : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have h2 : |-t| ≤ 1 := by rw [abs_neg]; exact h1
  have h3 : |2 * t| ≤ 1 := by rw [abs_of_pos (by linarith)]; exact ht1
  have h4 : |-(2 * t)| ≤ 1 := by rw [abs_neg]; exact h3
  set a : ℝ := 4 / 3 / (2 * t) with ha
  set b : ℝ := 1 / 3 / (2 * (2 * t)) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hA : l2 (a • (noise t f - noise (-t) f)) ≤ a * (l2 f + l2 f) := by
    refine (l2_smul_le _ _).trans ?_
    rw [abs_of_nonneg ha0]
    refine mul_le_mul_of_nonneg_left ((l2_sub_le _ _).trans ?_) ha0
    exact add_le_add (l2_noise_le h1 f) (l2_noise_le h2 f)
  have hB : l2 (b • (noise (2 * t) f - noise (-(2 * t)) f)) ≤ b * (l2 f + l2 f) := by
    refine (l2_smul_le _ _).trans ?_
    rw [abs_of_nonneg hb0]
    refine mul_le_mul_of_nonneg_left ((l2_sub_le _ _).trans ?_) hb0
    exact add_le_add (l2_noise_le h3 f) (l2_noise_le h4 f)
  rw [mult_qm_eq]
  calc _ ≤ l2 (a • (noise t f - noise (-t) f)) + l2 (b • (noise (2 * t) f - noise (-(2 * t)) f)) :=
        l2_sub_le _ _
    _ ≤ a * (l2 f + l2 f) + b * (l2 f + l2 f) := add_le_add hA hB
    _ = 3 / (2 * t) * l2 f := by
        rw [ha, hb]
        field_simp
        ring

end TwoScale

end NormAttainment.Nuclear.Sim.LiftAux
