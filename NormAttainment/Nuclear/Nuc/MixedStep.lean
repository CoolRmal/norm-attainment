module

public import NormAttainment.Nuclear.Nuc.Cube
public import NormAttainment.Nuclear.Nuc.Euclid

/-!
# One step of Lemma `mixed`

Blueprint `blueprint/Nuclear.md`, §4.1 (draft, Lemma `mixed`). Let `p : {±1}ᵐ → Z` and
`q : {±1}ᵐ → W` represent `U, V : ℓ₂ᵐ → Z, W` as in (rep): `U eᵢ = 𝔼 εᵢ p(ε)`, `‖p‖∞ ≤ B₁`, and
similarly for `q` with `B₂`. Fix `0 < t ≤ 1` and write `p_D = 𝔼 χ_D(ε) p(ε)` (`wcoeff`).

* Coupling. With the kernel `kern t ε δ = ∏ᵢ (1 + t εᵢ δᵢ) = ∑_D t^{|D|} χ_D(ε) χ_D(δ)` and
  `akern t = 4⁻ᵐ (kern t - kern (-t))/(2t)`, for scalar `P, Q` on the cube
  `∑_{ε,δ} akern t ε δ P(ε) Q(δ) = ∑_D ((t^{|D|} - (-t)^{|D|})/(2t)) P_D Q_D`
  (`sum_akern_mul`). The weight is `[|D| = 1] + tailWeight t |D| ²` (`antisym_weight`).
* Elementary terms. `z_{ε,δ} = akern t ε δ • p(ε)` and `w_{ε,δ} = q(δ)`. Both kernels are
  nonnegative with row sums `2ᵐ`, so `∑ |akern| ≤ 1/t` and the cost is at most `B₁ B₂ / t`.
* Residual. `U' e_D = -tailWeight t |D| • p_D` and `V' e_D = tailWeight t |D| • q_D`, with the
  subsets `D` enumerated by `Fin N`. For `‖a‖ ≤ 1`,
  `U' a = 𝔼 φ(ε) p(ε)` with `φ = -∑_D a_D tailWeight t |D| χ_D`, and by Cauchy–Schwarz and
  Parseval (`sum_sq_walsh_sum`) `𝔼 |φ| ≤ (𝔼 φ²)^{1/2} ≤ t ‖a‖`; hence `‖U'‖ ≤ t B₁`, `‖V'‖ ≤ t B₂`.
* Identity. Testing with `f ∈ Z*`, `h ∈ W*` and applying the scalar expansion to
  `P = f ∘ p`, `Q = h ∘ q` (so that `P_D = f(p_D)`) gives
  `∑ᵢ f(U eᵢ) h(V eᵢ) = ∑_{ε,δ} f(z_{ε,δ}) h(w_{ε,δ}) + ∑_D f(U' e_D) h(V' e_D)`
  (`mixed_step_of_rep`).

`mixed_step` packages this for the iteration: the finite family is spread over `ℕ` (padded by
zeros) and the residual pair is the new state (`MState`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Walsh coefficient `p_D = 𝔼 χ_D(ε) p(ε)`. -/
def wcoeff {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (p : (Fin m → Bool) → E)
    (D : Finset (Fin m)) : E :=
  avg (fun ε => walsh D ε • p ε)

lemma wcoeff_singleton {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : (Fin m → Bool) → E) (i : Fin m) :
    wcoeff p {i} = avg (fun ε => rad i ε • p ε) := by
  simp only [wcoeff, walsh_singleton]

lemma map_wcoeff {m : ℕ} (p : (Fin m → Bool) → Z) (f : StrongDual ℝ Z) (D : Finset (Fin m)) :
    f (wcoeff p D) = ((2 : ℝ) ^ m)⁻¹ * ∑ ε, walsh D ε * f (p ε) := by
  rw [wcoeff, map_avg, avg_cube]
  simp [smul_eq_mul]

/-- The normalized antisymmetric coupling kernel `4⁻ᵐ (K_t - K_{-t})/(2t)`. -/
def akern {m : ℕ} (t : ℝ) (ε δ : Fin m → Bool) : ℝ :=
  ((4 : ℝ) ^ m)⁻¹ * ((kern t ε δ - kern (-t) ε δ) / (2 * t))

lemma sum_abs_akern_le {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ ε : Fin m → Bool, ∑ δ : Fin m → Bool, |akern t ε δ| ≤ 1 / t := by
  have hk : ∀ ε δ : Fin m → Bool,
      |akern t ε δ| ≤ ((4 : ℝ) ^ m)⁻¹ * ((kern t ε δ + kern (-t) ε δ) / (2 * t)) := by
    intro ε δ
    have h1 := kern_nonneg (abs_le.2 ⟨by linarith, ht1⟩) ε δ
    have h2 := kern_nonneg (t := -t) (by rw [abs_neg]; exact abs_le.2 ⟨by linarith, ht1⟩) ε δ
    rw [akern, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((4 : ℝ) ^ m)⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
    gcongr
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc ∑ ε : Fin m → Bool, ∑ δ : Fin m → Bool, |akern t ε δ|
      ≤ ∑ ε : Fin m → Bool, ∑ δ : Fin m → Bool,
          ((4 : ℝ) ^ m)⁻¹ * ((kern t ε δ + kern (-t) ε δ) / (2 * t)) :=
        sum_le_sum fun ε _ => sum_le_sum fun δ _ => hk ε δ
    _ = 1 / t := by
        simp_rw [← mul_sum, ← sum_div, sum_add_distrib, sum_kern]
        simp only [sum_const, card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
        rw [h4]
        field_simp
        ring

/-- The scalar expansion of the antisymmetric coupling. -/
lemma sum_akern_mul {m : ℕ} {t : ℝ} (P Q : (Fin m → Bool) → ℝ) :
    ∑ ε, ∑ δ, akern t ε δ * P ε * Q δ =
      ∑ D : Finset (Fin m), ((t ^ D.card - (-t) ^ D.card) / (2 * t)) *
        (((2 : ℝ) ^ m)⁻¹ * ∑ ε, walsh D ε * P ε) * (((2 : ℝ) ^ m)⁻¹ * ∑ δ, walsh D δ * Q δ) := by
  have h4 : ((4 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
    rw [← mul_inv, ← mul_pow]; norm_num
  have hk : ∀ ε δ : Fin m → Bool, akern t ε δ = ∑ D : Finset (Fin m),
      ((4 : ℝ) ^ m)⁻¹ * ((t ^ D.card - (-t) ^ D.card) / (2 * t)) * walsh D ε * walsh D δ := by
    intro ε δ
    rw [akern, kern_eq_sum, kern_eq_sum, ← sum_sub_distrib, sum_div, mul_sum]
    refine sum_congr rfl fun D _ => by ring
  calc ∑ ε, ∑ δ, akern t ε δ * P ε * Q δ
      = ∑ ε, ∑ δ, ∑ D : Finset (Fin m), ((4 : ℝ) ^ m)⁻¹ *
          ((t ^ D.card - (-t) ^ D.card) / (2 * t)) * walsh D ε * walsh D δ * P ε * Q δ := by
        simp_rw [hk, sum_mul]
    _ = ∑ ε, ∑ D : Finset (Fin m), ∑ δ, ((4 : ℝ) ^ m)⁻¹ *
          ((t ^ D.card - (-t) ^ D.card) / (2 * t)) * walsh D ε * walsh D δ * P ε * Q δ :=
        sum_congr rfl fun ε _ => sum_comm
    _ = ∑ D : Finset (Fin m), ∑ ε, ∑ δ, ((4 : ℝ) ^ m)⁻¹ *
          ((t ^ D.card - (-t) ^ D.card) / (2 * t)) * walsh D ε * walsh D δ * P ε * Q δ :=
        sum_comm
    _ = _ := by
        refine sum_congr rfl fun D _ => ?_
        have hr : ((t ^ D.card - (-t) ^ D.card) / (2 * t)) *
            (((2 : ℝ) ^ m)⁻¹ * ∑ ε, walsh D ε * P ε) * (((2 : ℝ) ^ m)⁻¹ * ∑ δ, walsh D δ * Q δ) =
            (((4 : ℝ) ^ m)⁻¹ * ((t ^ D.card - (-t) ^ D.card) / (2 * t))) *
              ((∑ ε, walsh D ε * P ε) * (∑ δ, walsh D δ * Q δ)) := by
          rw [h4]; ring
        rw [hr, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun ε _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun δ _ => by ring

lemma sum_card_eq_one {m : ℕ} {M : Type*} [AddCommMonoid M] (g : Finset (Fin m) → M) :
    ∑ D : Finset (Fin m), (if D.card = 1 then g D else 0) = ∑ i, g {i} := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun i _ => ({i} : Finset (Fin m)))
  · intro i _
    simp
  · intro i _ j _ h
    simpa using h
  · intro D hD
    obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_filter.mp hD).2
    exact ⟨i, mem_univ _, rfl⟩
  · intro i _
    rfl

/-- The residual operator has norm at most `t ‖p‖∞`. -/
lemma norm_ofCols_wcoeff_le {m N : ℕ} {t B : ℝ} (ht : 0 ≤ t) (e : Fin N ≃ Finset (Fin m))
    (β : Finset (Fin m) → ℝ) (hβ : ∀ D, |β D| ≤ t) (p : (Fin m → Bool) → Z)
    (hp : ∀ ε, ‖p ε‖ ≤ B) :
    ‖ofCols (fun j => β (e j) • wcoeff p (e j))‖ ≤ t * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp fun _ => true)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  set φ : (Fin m → Bool) → ℝ := fun ε => ∑ j, (a j * β (e j)) * walsh (e j) ε with hφ
  have h1 : ofCols (fun j => β (e j) • wcoeff p (e j)) a =
      ((2 : ℝ) ^ m)⁻¹ • ∑ ε, φ ε • p ε := by
    rw [ofCols_apply]
    simp only [wcoeff, avg_cube, smul_sum, smul_smul, hφ, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun ε _ => ?_
    congr 1
    ring
  have h2 : (∑ ε, |φ ε|) ^ 2 ≤ (2 ^ m * (t * ‖a‖)) ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → Bool)) (fun _ => (1 : ℝ))
      (fun ε => |φ ε|)
    simp only [one_mul, one_pow, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one,
      sq_abs, Nat.cast_pow, Nat.cast_ofNat] at hcs
    have hpar := sum_sq_walsh_sum e (fun j => a j * β (e j))
    have hβa : ∑ j, (a j * β (e j)) ^ 2 ≤ t ^ 2 * ‖a‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hβ2 : β (e j) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 (hβ _)).1 (abs_le.1 (hβ _)).2
      calc (a j * β (e j)) ^ 2 = a j ^ 2 * β (e j) ^ 2 := mul_pow _ _ _
        _ ≤ a j ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hβ2 (sq_nonneg _)
        _ = t ^ 2 * a j ^ 2 := mul_comm _ _
    calc (∑ ε, |φ ε|) ^ 2 ≤ 2 ^ m * ∑ ε, φ ε ^ 2 := hcs
      _ = 2 ^ m * (2 ^ m * ∑ j, (a j * β (e j)) ^ 2) := by rw [hφ, hpar]
      _ ≤ 2 ^ m * (2 ^ m * (t ^ 2 * ‖a‖ ^ 2)) := by gcongr
      _ = (2 ^ m * (t * ‖a‖)) ^ 2 := by ring
  have h3 : ∑ ε, |φ ε| ≤ 2 ^ m * (t * ‖a‖) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((2 : ℝ) ^ m)⁻¹ * ‖∑ ε, φ ε • p ε‖ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ ε, |φ ε| * B := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun ε _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hp ε) (abs_nonneg _)
    _ = ((2 : ℝ) ^ m)⁻¹ * (∑ ε, |φ ε|) * B := by rw [← sum_mul, mul_assoc]
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 ^ m * (t * ‖a‖)) * B := by gcongr
    _ = t * B * ‖a‖ := by field_simp

/-- **One step of Lemma `mixed`**, from given representing functions `p, q`. -/
theorem mixed_step_of_rep {m : ℕ} {t B₁ B₂ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (U : EuclideanSpace ℝ (Fin m) →L[ℝ] Z) (V : EuclideanSpace ℝ (Fin m) →L[ℝ] W)
    (p : (Fin m → Bool) → Z) (q : (Fin m → Bool) → W)
    (hp : ∀ ε, ‖p ε‖ ≤ B₁) (hq : ∀ ε, ‖q ε‖ ≤ B₂)
    (hU : ∀ i, U (uvec i) = avg (fun ε => rad i ε • p ε))
    (hV : ∀ i, V (uvec i) = avg (fun ε => rad i ε • q ε)) :
    ∃ (z : (Fin m → Bool) × (Fin m → Bool) → Z) (w : (Fin m → Bool) × (Fin m → Bool) → W)
      (m' : ℕ) (U' : EuclideanSpace ℝ (Fin m') →L[ℝ] Z)
      (V' : EuclideanSpace ℝ (Fin m') →L[ℝ] W),
      ∑ k, ‖z k‖ * ‖w k‖ ≤ B₁ * B₂ / t ∧ ‖U'‖ ≤ t * B₁ ∧ ‖V'‖ ≤ t * B₂ ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        ∑ i, f (U (uvec i)) * h (V (uvec i)) =
          ∑ k, f (z k) * h (w k) + ∑ j, f (U' (uvec j)) * h (V' (uvec j)) := by
  classical
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans (hp fun _ => true)
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans (hq fun _ => true)
  let e : Fin (Fintype.card (Finset (Fin m))) ≃ Finset (Fin m) :=
    (Fintype.equivFin (Finset (Fin m))).symm
  let wt : Finset (Fin m) → ℝ := fun D => tailWeight t D.card
  have hwt : ∀ D, |wt D| ≤ t := fun D => abs_tailWeight_le ht0.le ht1 _
  refine ⟨fun k => akern t k.1 k.2 • p k.1, fun k => q k.2, _,
    ofCols (fun j => (-wt (e j)) • wcoeff p (e j)), ofCols (fun j => wt (e j) • wcoeff q (e j)),
    ?_, ?_, ?_, ?_⟩
  · -- the cost of the elementary terms
    calc ∑ k : (Fin m → Bool) × (Fin m → Bool), ‖akern t k.1 k.2 • p k.1‖ * ‖q k.2‖
        ≤ ∑ k : (Fin m → Bool) × (Fin m → Bool), |akern t k.1 k.2| * (B₁ * B₂) := by
          refine sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hp _) (hq _) (norm_nonneg _) hB₁)
            (abs_nonneg _)
      _ = (∑ ε : Fin m → Bool, ∑ δ : Fin m → Bool, |akern t ε δ|) * (B₁ * B₂) := by
          rw [← sum_mul, Fintype.sum_prod_type]
      _ ≤ 1 / t * (B₁ * B₂) :=
          mul_le_mul_of_nonneg_right (sum_abs_akern_le ht0 ht1) (by positivity)
      _ = B₁ * B₂ / t := by ring
  · exact norm_ofCols_wcoeff_le ht0.le e (fun D => -wt D) (fun D => by rw [abs_neg]; exact hwt D)
      p hp
  · exact norm_ofCols_wcoeff_le ht0.le e wt hwt q hq
  · intro f h
    -- the elementary terms, through the scalar expansion
    have hE : ∑ k : (Fin m → Bool) × (Fin m → Bool), f (akern t k.1 k.2 • p k.1) * h (q k.2) =
        ∑ D : Finset (Fin m), ((t ^ D.card - (-t) ^ D.card) / (2 * t)) *
          f (wcoeff p D) * h (wcoeff q D) := by
      rw [Fintype.sum_prod_type]
      simp only [map_smul, smul_eq_mul]
      rw [sum_akern_mul (fun ε => f (p ε)) (fun δ => h (q δ))]
      simp only [map_wcoeff]
    -- the residual terms
    have hT : ∑ j, f (ofCols (fun j => (-wt (e j)) • wcoeff p (e j)) (uvec j)) *
          h (ofCols (fun j => wt (e j) • wcoeff q (e j)) (uvec j)) =
        -∑ D : Finset (Fin m), wt D ^ 2 * f (wcoeff p D) * h (wcoeff q D) := by
      simp only [ofCols_uvec, map_smul, smul_eq_mul]
      rw [← e.sum_comp (fun D => wt D ^ 2 * f (wcoeff p D) * h (wcoeff q D)), ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => by ring
    -- the first level
    have hS : ∑ D : Finset (Fin m), (if D.card = 1 then (1 : ℝ) else 0) *
          f (wcoeff p D) * h (wcoeff q D) = ∑ i, f (U (uvec i)) * h (V (uvec i)) := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [sum_card_eq_one (fun D => f (wcoeff p D) * h (wcoeff q D))]
      simp only [wcoeff_singleton, hU, hV]
    rw [hT, hE]
    simp_rw [antisym_weight ht0.ne', add_mul, sum_add_distrib, hS]
    ring

/-- The state `(m, U, V)` of the iteration in Lemma `mixed`. -/
abbrev MState (Z W : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] :=
  Σ m : ℕ, (EuclideanSpace ℝ (Fin m) →L[ℝ] Z) × (EuclideanSpace ℝ (Fin m) →L[ℝ] W)

/-- The tested tensor `∑ᵢ f(U eᵢ) h(V eᵢ)` of a state. -/
def MState.pair (s : MState Z W) (f : StrongDual ℝ Z) (h : StrongDual ℝ W) : ℝ :=
  ∑ i, f (s.2.1 (uvec i)) * h (s.2.2 (uvec i))

lemma abs_MState_pair_le (s : MState Z W) (f : StrongDual ℝ Z) (h : StrongDual ℝ W) :
    |s.pair f h| ≤ ‖f‖ * ‖h‖ * (‖s.2.1‖ * ‖s.2.2‖) := by
  have := abs_sum_pairing_le s.2.1 s.2.2 f h
  rw [MState.pair]
  linarith [this]

/-- A finite family of pairs, spread over `ℕ` and padded by zeros. -/
lemma exists_nat_family {ι : Type*} [Fintype ι] (z : ι → Z) (w : ι → W) :
    ∃ (z' : ℕ → Z) (w' : ℕ → W),
      HasSum (fun k => ‖z' k‖ * ‖w' k‖) (∑ i, ‖z i‖ * ‖w i‖) ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        HasSum (fun k => f (z' k) * h (w' k)) (∑ i, f (z i) * h (w i)) := by
  classical
  let e := Fintype.equivFin ι
  let z' : ℕ → Z := fun k => if hk : k < Fintype.card ι then z (e.symm ⟨k, hk⟩) else 0
  let w' : ℕ → W := fun k => if hk : k < Fintype.card ι then w (e.symm ⟨k, hk⟩) else 0
  have key : ∀ F : Z → W → ℝ, (∀ y, F 0 y = 0) →
      HasSum (fun k => F (z' k) (w' k)) (∑ i, F (z i) (w i)) := by
    intro F hF
    have h1 : ∑ i, F (z i) (w i) = ∑ k ∈ range (Fintype.card ι), F (z' k) (w' k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => F (z' k) (w' k)),
        ← e.symm.sum_comp (fun i => F (z i) (w i))]
      refine sum_congr rfl fun k _ => ?_
      simp [z', w', k.2]
    rw [h1]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    have hk' : ¬ k < Fintype.card ι := by simpa using hk
    simp [z', hk', hF]
  exact ⟨z', w', key (fun a b => ‖a‖ * ‖b‖) (by simp),
    fun f h => key (fun a b => f a * h b) (by simp)⟩

/-- **One step of Lemma `mixed`** in the form used by the iteration. -/
theorem mixed_step {L₁ L₂ : ℝ} (hZ : HasRep Z L₁) (hW : HasRep W L₂) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (s : MState Z W) :
    ∃ (s' : MState Z W) (z : ℕ → Z) (w : ℕ → W),
      Summable (fun k => ‖z k‖ * ‖w k‖) ∧
      ∑' k, ‖z k‖ * ‖w k‖ ≤ L₁ * ‖s.2.1‖ * (L₂ * ‖s.2.2‖) / t ∧
      ‖s'.2.1‖ ≤ t * (L₁ * ‖s.2.1‖) ∧ ‖s'.2.2‖ ≤ t * (L₂ * ‖s.2.2‖) ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        HasSum (fun k => f (z k) * h (w k)) (s.pair f h - s'.pair f h) := by
  obtain ⟨m, U, V⟩ := s
  obtain ⟨p, hp, hpU⟩ := hZ m U
  obtain ⟨q, hq, hqV⟩ := hW m V
  obtain ⟨z, w, m', U', V', hcost, hU', hV', hid⟩ :=
    mixed_step_of_rep ht0 ht1 U V p q hp hq hpU hqV
  obtain ⟨z', w', hc', hid'⟩ := exists_nat_family z w
  refine ⟨⟨m', U', V'⟩, z', w', hc'.summable, hc'.tsum_eq ▸ hcost, hU', hV', fun f h => ?_⟩
  convert hid' f h using 1
  have := hid f h
  simp only [MState.pair] at this ⊢
  linarith

end NormAttainment.Nuclear
