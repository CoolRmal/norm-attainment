module

public import NormAttainment.Construction.SignedSums

/-!
# The signed sums of one record: record atoms, one test label at a time

Notation of `Construction/SignedSums.lean`. Let `v = ∑_{n ∈ A} α_n w_n Q_n` be a record atom
over a set `T` of earlier atoms satisfying the induction hypothesis, and fix a test label
`n ∈ A` with retained entries `j ∈ R_n` (`|R_n| ≤ r = r_n ≤ n`, successive intervals `I'_j`,
functionals `d_j`), so that `w_n |Q_n(u)| ≤ w_n D_n^{-1} r^{-p_n} ∑_j |d_j(u)|`
(`weight_mul_norm_evalOn_Q_le`). The constituents of the `d_j` are atoms of `T` with assigned
intervals inside `I'_j`. Cutting at a level `t` (`sum_le_cut`): the `I'_j` ending before `t`
may give zero, at most one contains `t`, and the others start after `t`.

* **Earlier test labels, `n < m`** (`Primal.earlier_le`), for `s` in the block of label `m`:
  cut at `P(m)`; the entries ending before give zero (the primal entries start after `P(m)`),
  the crossing one costs `A_0 R(s)` (single-block hypothesis on its constituents), and each
  of the at most `r` others costs `b_L d_m R(s)` by Lemma (low:one). As
  `D_n^{-1} r^{1 - p_n} ≤ √n` (`qCoef_mul_le_sqrt`), the total is
  `(w_n / D_n) A_0 R(s) + b_L w_n √n d_m R(s)`.
* **Coincident labels, `n = m`** (`Primal.coincident_le`): the total is at most
  `(w_n / D_n) A_0 R(s) + 20 b_L w_n R(s)`. Let `h = |s|` and let `q_p` count the retained
  entries meeting `I_p`; then `∑_{p ∈ s} q_p ≤ r + h` (interval counting). If `r ≥ h`, by
  (low:q) for entries and Hölder's inequality `∑_j |d_j(x_p)| ≤ c_*^{-1} q_p^{1/q'}`, and by
  concavity `∑_p q_p^{1/q'} ≤ h^{1/q} (2r)^{1/q'}`; the exponents give
  `D_m^{-1} r^{-p_m} m^{-1/2} h^{1/q} (2r)^{1/q'} ≤ 2 (h/m)^{1/q}`. If `r < h`, cut at `P(m)`:
  the crossing entry costs `A_0 R(s)`, and the entry `j` on the right costs
  `6 b_L √(h_j/m)` by the second bound of Lemma (low:one), `h_j` the number of `p ∈ s` with `I_p`
  meeting `I'_j`; `∑_j √(h_j) ≤ √(r (r + h)) ≤ √(2 r h)` and `D_m^{-1} r^{-p_m} √r ≤ 1` give
  `6 √2 b_L w_n √(h/m) ≤ 9 b_L w_n R(s)`.
* **Later test labels, `m < n`**, for `s` in the block of label `m`: if `r < m`
  (`Primal.later_short_le`), by counting `|Q_n(∑_{i ∈ H} θ_i x_i)| ≤ D_n^{-1} (r + h) ≤ 2m/D_n`,
  and `m^{1/2} ≤ τ_n R(s)` (as `m ≤ τ_n` and `m^{-1/2} ≤ R(s)`): at most
  `2 b_L (w_n τ_n / D_n) R(s)`. If `r ≥ m` (`Primal.later_long_le`), the squared-row estimate of
  Lemma (low:one) with the first bound of (low:four): the values `longVal` have, over any set
  of such labels, `ℓ_4` norm at most `3 b_L R(s)` (`Primal.sum_longVal_pow_four_le`).
* **Earlier primal blocks** (`Primal.pre_le`): if every `I_p`, `p ∈ s`, ends by `τ_n`, at most
  `τ_n` retained entries meet them, each costing `B_0 R(s)` (general hypothesis):
  `(w_n τ_n / D_n) B_0 R(s)`.
* **Small test labels** (`Primal.small_le`): cut at `τ_L` (all primal entries start after
  `P(m) > τ_m ≥ τ_L`); the crossing entry costs `B_0 R(s)`, the others `A_0 R(s)` (strong
  hypothesis, as their constituents start after `τ_L`): `(w_n / D_n) B_0 R(s) + w_n √n A_0 R(s)`.

Sums over the labels (`sum_weight_mul_tauN_div_le`, `sum_weight_div_le`,
`sum_weight_mul_sqrt_le`) come from (low:C) and (low:grow).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] {S : Setup}

/-! ### Numerical lemmas -/

section Numerics

/-- `D_n^{-1} r^{1 - p_n} ≤ √n` for `1 ≤ r ≤ n`. -/
theorem qCoef_mul_le_sqrt {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    qCoef n r * r ≤ √(n : ℝ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hr0 (by exact_mod_cast hrn)
  have hD0 := DN_pos n
  have hp : pN n ≤ 1 / 2 := pN_le_half n
  have e : qCoef n r * r = (DN n)⁻¹ * (r : ℝ) ^ (1 - pN n) := by
    rw [qCoef, Real.rpow_sub hr0, Real.rpow_one, Real.rpow_neg hr0.le]
    field_simp
  have h1 : (r : ℝ) ^ (1 - pN n) ≤ (n : ℝ) ^ (1 - pN n) :=
    Real.rpow_le_rpow hr0.le (by exact_mod_cast hrn) (by linarith)
  have h2 : (n : ℝ) ^ (1 - pN n) = √(n : ℝ) * DN n := by
    rw [pN, show 1 - (1 / 2 - epsN n) = 1 / 2 + epsN n by ring, Real.rpow_add hn0,
      Real.sqrt_eq_rpow, DN]
  rw [e]
  calc (DN n)⁻¹ * (r : ℝ) ^ (1 - pN n) ≤ (DN n)⁻¹ * (√(n : ℝ) * DN n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) (inv_nonneg.2 hD0.le)
    _ = √(n : ℝ) := by field_simp

/-- `D_m^{-1} r^{-p_m} √r ≤ 1` for `1 ≤ r ≤ m`. -/
theorem qCoef_mul_sqrt_le_one {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    qCoef m r * √(r : ℝ) ≤ 1 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hD0 := DN_pos m
  have e : qCoef m r * √(r : ℝ) = (DN m)⁻¹ * (r : ℝ) ^ epsN m := by
    rw [qCoef, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hr0, pN]
    congr 2
    ring
  rw [e, inv_mul_le_iff₀ hD0, mul_one]
  exact Real.rpow_le_rpow hr0.le (by exact_mod_cast hrm) (epsN_nonneg m)

/-- The exponent bookkeeping of the coincident labels with `r ≥ h`:
`D_m^{-1} r^{-p_m} m^{-1/2} c_*^{-1} h^{1/q} (2r)^{1/q'} ≤ 20 (h/m)^{1/q}`. -/
theorem coincident_numerics {t₀ m r h : ℕ} (hm : IsLabel t₀ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    qCoef m r * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (cStar⁻¹ * ((h : ℝ) ^ (1 / qExp) *
      (2 * (r : ℝ)) ^ (1 / qDual)))) ≤ 20 * ((h : ℝ) / m) ^ (1 / qExp) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hr0 (by exact_mod_cast hrm)
  have hD0 := DN_pos m
  have hε := hm.epsN_lt
  have hε0 := epsN_nonneg m
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  -- `r^{1/q' - p_m} ≤ m^{1/q' - p_m}` and `m^{1/q' - p_m - 1/2} = D_m m^{-1/q}`
  have h1 : (r : ℝ) ^ (1 / qDual - pN m) ≤ (m : ℝ) ^ (1 / qDual - pN m) :=
    Real.rpow_le_rpow hr0.le (by exact_mod_cast hrm) (by rw [pN]; norm_num [qDual]; linarith)
  have h2 : (m : ℝ) ^ (1 / qDual - pN m) * (m : ℝ) ^ (-(1 / 2 : ℝ)) =
      DN m * (m : ℝ) ^ (-(1 / qExp)) := by
    rw [← Real.rpow_add hm0, DN, ← Real.rpow_add hm0, pN]
    congr 1
    norm_num [qDual, qExp]
    ring
  have h3 : ((h : ℝ) / m) ^ (1 / qExp) = (h : ℝ) ^ (1 / qExp) * (m : ℝ) ^ (-(1 / qExp)) := by
    rw [Real.div_rpow hh0 hm0.le, Real.rpow_neg hm0.le, div_eq_mul_inv]
  have h4 : (2 : ℝ) ^ (1 / qDual) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / qDual) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [qDual])
      _ = 2 := Real.rpow_one 2
  have e : qCoef m r * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (cStar⁻¹ * ((h : ℝ) ^ (1 / qExp) *
      (2 * (r : ℝ)) ^ (1 / qDual)))) =
      cStar⁻¹ * (2 : ℝ) ^ (1 / qDual) * (DN m)⁻¹ * (h : ℝ) ^ (1 / qExp) *
        ((r : ℝ) ^ (1 / qDual - pN m) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [qCoef, Real.mul_rpow (by norm_num) hr0.le, Real.rpow_sub hr0, Real.rpow_neg hr0.le]
    field_simp
  rw [e, h3]
  have hc : cStar⁻¹ = 10 := by norm_num [cStar]
  have hmq : 0 ≤ (m : ℝ) ^ (-(1 / qExp)) := Real.rpow_nonneg hm0.le _
  have hhq : 0 ≤ (h : ℝ) ^ (1 / qExp) := Real.rpow_nonneg hh0 _
  have h5 : (r : ℝ) ^ (1 / qDual - pN m) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      DN m * (m : ℝ) ^ (-(1 / qExp)) := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm0.le _)
  calc cStar⁻¹ * (2 : ℝ) ^ (1 / qDual) * (DN m)⁻¹ * (h : ℝ) ^ (1 / qExp) *
        ((r : ℝ) ^ (1 / qDual - pN m) * (m : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ cStar⁻¹ * (2 : ℝ) ^ (1 / qDual) * (DN m)⁻¹ * (h : ℝ) ^ (1 / qExp) *
        (DN m * (m : ℝ) ^ (-(1 / qExp))) :=
        mul_le_mul_of_nonneg_left h5 (by rw [hc]; positivity)
    _ = cStar⁻¹ * (2 : ℝ) ^ (1 / qDual) * ((h : ℝ) ^ (1 / qExp) * (m : ℝ) ^ (-(1 / qExp))) := by
        field_simp
    _ ≤ 10 * 2 * ((h : ℝ) ^ (1 / qExp) * (m : ℝ) ^ (-(1 / qExp))) := by
        rw [hc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num))
          (mul_nonneg hhq hmq)
    _ = 20 * ((h : ℝ) ^ (1 / qExp) * (m : ℝ) ^ (-(1 / qExp))) := by ring

/-- `m ≤ τ_n` for labels `m < n`. -/
theorem le_tauN_of_lt {t₀ m n : ℕ} (hm : IsLabel t₀ m) (hn : IsLabel t₀ n) (hmn : m < n) :
    m ≤ tauN n := by
  have h := pow_le_DN_of_lt hm hn hmn
  have h' : (m : ℝ) ≤ DN n ^ (1 / 100 : ℝ) := by
    calc (m : ℝ) = ((m : ℝ) ^ 100) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ DN n ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  exact Nat.le_floor h'

/-- `m^{-1/2} ≤ m^{-1/q}` raised: `√(h/m) ≤ (h/m)^{1/q}` for `h ≤ m`. -/
theorem sqrt_div_le_rpow {h m : ℕ} (hhm : h ≤ m) :
    √((h : ℝ) / m) ≤ ((h : ℝ) / m) ^ (1 / qExp) := by
  have h0 : (0 : ℝ) ≤ (h : ℝ) / m := by positivity
  have h1 : (h : ℝ) / m ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast hhm
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num [qExp]) (by norm_num [qExp])

end Numerics

/-! ### One test label -/

section Test

variable {T : Set (Atom 𝕜)} {D : RecordAtomData 𝕜} {ρ : Record 𝕜} {θ : ℕ → ℕ → 𝕜}

theorem RecordAtomData.Valid.not_meets (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j j' : ℕ}
    (hj : j ∈ D.R n) (hj' : j' ∈ D.R n) (hne : j ≠ j') :
    ¬ (D.entry n j).I.Meets (D.entry n j').I := by
  have hjn := Finset.mem_range.1 (hD.R_sub n hn hj)
  have hj'n := Finset.mem_range.1 (hD.R_sub n hn hj')
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hD.precedes hn h hj'n).not_meets
  · exact (hD.precedes hn h hjn).not_meets'

/-- `w_n |Q_n(u)| ≤ w_n D_n^{-1} r^{-p_n} ∑_j |d_j(u)|`. -/
theorem weight_mul_norm_evalOn_Q_le (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    (s : Finset (ℕ × ℕ)) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      D.weight n * qCoef n (D.r n) * ∑ j ∈ D.R n, ‖evalOn S ρ θ (D.entry n j).d s‖ := by
  rw [evalOn_Q, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (qCoef_nonneg _ _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq
    (Finset.sum_congr rfl fun j hj => ?_))) (mul_nonneg (D.weight_nonneg n) (qCoef_nonneg _ _))
  rw [norm_mul, hD.norm_θ hn hj, one_mul]

/-- **Cutting at a level** `t`: the intervals ending before `t` contribute nothing, at most one
contains `t`. -/
theorem sum_le_cut {ι : Type*} (R : Finset ι) (I : ι → LevelInterval)
    (hI : ∀ j ∈ R, ∀ j' ∈ R, j ≠ j' → ¬ (I j).Meets (I j')) (t : ℕ) (z : ι → ℝ)
    {X : ℝ} (h0 : ∀ j ∈ R, (I j).hi < t → z j = 0) (hX : ∀ j ∈ R, t ∈ I j → z j ≤ X)
    (hX0 : 0 ≤ X) :
    ∑ j ∈ R, z j ≤ X + ∑ j ∈ R.filter (fun j => t < (I j).lo), z j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not R (fun j => t < (I j).lo), add_comm]
  refine add_le_add ?_ le_rfl
  have hsub : ∑ j ∈ R.filter (fun j => ¬ t < (I j).lo), z j =
      ∑ j ∈ R.filter (fun j => t ∈ I j), z j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases h1 : t < (I j).lo
    · have : ¬ t ∈ I j := fun h => by rw [LevelInterval.mem_def] at h; omega
      simp [h1, this]
    · by_cases h2 : t ∈ I j
      · simp [h1, h2]
      · have : (I j).hi < t := by rw [LevelInterval.mem_def] at h2; omega
        simp [h1, h2, h0 j hj this]
  rw [hsub]
  calc ∑ j ∈ R.filter (fun j => t ∈ I j), z j ≤ ∑ j ∈ R.filter (fun j => t ∈ I j), X :=
        Finset.sum_le_sum fun j hj => hX j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
    _ = (R.filter (fun j => t ∈ I j)).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * X := mul_le_mul_of_nonneg_right
        (by exact_mod_cast LevelInterval.card_filter_mem_le_one hI t) hX0
    _ = X := one_mul X

variable {P : ℕ → ℕ}

/-- The constituents of the retained entries are atoms of `T`. -/
theorem norm_evalOn_entry_le (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j : ℕ} (hj : j ∈ D.R n)
    {s : Finset (ℕ × ℕ)} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ b ∈ T, (D.entry n j).I.lo ≤ b.I.lo → ‖evalOn S ρ θ b.f s‖ ≤ X) :
    ‖evalOn S ρ θ (D.entry n j).d s‖ ≤ X :=
  norm_evalOn_d_le (hD.entry_valid_of_mem hn hj) hX fun i hi =>
    h _ ((hD.entry_valid_of_mem hn hj).atom_mem i hi)
      ((hD.entry_valid_of_mem hn hj).atom_I i hi).1

/-- The functional of a retained entry vanishes on the primal entries not meeting it. -/
theorem Primal.evalOn_entry_eq_zero (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {j : ℕ} (hj : j ∈ D.R n) {s : Finset (ℕ × ℕ)}
    (hs : InRecord S ρ s) (h : ∀ p ∈ s, ¬ (ρ.entry p.1 p.2).I.Meets (D.entry n j).I) :
    evalOn S ρ θ (D.entry n j).d s = 0 :=
  hpr.evalOn_eq_zero hs ((hD.entry_valid_of_mem hn hj).mono hT).support_d_subset h

/-- **Earlier test labels** `n < m` (the bound holds for every label, it is used for `n < m`). -/
theorem Primal.earlier_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {k : ℕ}
    (hk : k < ρ.root) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) (hsk : ∀ p ∈ s, p.1 = k) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      D.weight n / DN n * indA ρ.root * dens S ρ s +
        bL ρ.root * D.weight n * √(n : ℝ) * dN (ρ.label S k) * dens S ρ s := by
  set m := ρ.label S k with hm
  have hsingle : SingleBlock s := fun p hp p' hp' => (hsk p hp).trans (hsk p' hp').symm
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg ρ.root
  have hb := bL_nonneg ρ.root
  have hd : 0 ≤ dN m := Real.rpow_nonneg (DN_pos m).le _
  have hw := D.weight_nonneg n
  have hcut := sum_le_cut (D.R n) (fun j => (D.entry n j).I) (fun j hj j' hj' => hD.not_meets hn hj hj')
    (P m) (fun j => ‖evalOn S ρ θ (D.entry n j).d s‖) (X := indA ρ.root * dens S ρ s)
    (fun j hj hlt => by
      rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs fun p hp hm' => ?_, norm_zero]
      have h1 : P (ρ.label S p.1) < (ρ.entry p.1 p.2).I.lo := hpr.cut _ (hs p hp).1 _ (hs p hp).2
      have h2 : ρ.label S p.1 = m := by rw [hsk p hp]
      rw [h2] at h1
      unfold LevelInterval.Meets at hm'
      omega)
    (fun j hj _ => norm_evalOn_entry_le hD hn hj (mul_nonneg hA hR) fun b hb _ =>
      (ih b hb s hs).2 (Or.inr hsingle)) (mul_nonneg hA hR)
  have hright : ∑ j ∈ (D.R n).filter (fun j => P m < (D.entry n j).I.lo),
      ‖evalOn S ρ θ (D.entry n j).d s‖ ≤ D.r n * (bL ρ.root * dN m * dens S ρ s) := by
    calc ∑ j ∈ (D.R n).filter (fun j => P m < (D.entry n j).I.lo),
          ‖evalOn S ρ θ (D.entry n j).d s‖
        ≤ ∑ j ∈ (D.R n).filter (fun j => P m < (D.entry n j).I.lo),
            bL ρ.root * dN m * dens S ρ s := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hjR, hlo⟩ := Finset.mem_filter.1 hj
          exact norm_evalOn_entry_le hD hn hjR (mul_nonneg (mul_nonneg hb hd) hR)
            fun b hbT hbI => hpr.norm_evalOn_block_le_dens hk hs hsk (hT hbT)
              (lt_of_lt_of_le hlo hbI)
      _ = ((D.R n).filter (fun j => P m < (D.entry n j).I.lo)).card *
            (bL ρ.root * dN m * dens S ρ s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D.r n * (bL ρ.root * dN m * dens S ρ s) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast ((Finset.card_filter_le _ _).trans (hD.card_R n hn)))
            (mul_nonneg (mul_nonneg hb hd) hR)
  have hnl := (hD.isBlockLabel hn).isLabel
  have hq := qCoef_le_inv_DN (hD.r_pos n hn) hnl.pN_nonneg
  have hqr := qCoef_mul_le_sqrt (hD.r_pos n hn) (hD.r_le n hn)
  have hq0 := qCoef_nonneg n (D.r n)
  calc D.weight n * ‖evalOn S ρ θ (D.Q n) s‖
      ≤ D.weight n * qCoef n (D.r n) * ∑ j ∈ D.R n, ‖evalOn S ρ θ (D.entry n j).d s‖ :=
        weight_mul_norm_evalOn_Q_le hD hn s
    _ ≤ D.weight n * qCoef n (D.r n) *
          (indA ρ.root * dens S ρ s + D.r n * (bL ρ.root * dN m * dens S ρ s)) :=
        mul_le_mul_of_nonneg_left (hcut.trans (add_le_add le_rfl hright))
          (mul_nonneg hw hq0)
    _ = D.weight n * qCoef n (D.r n) * indA ρ.root * dens S ρ s +
          bL ρ.root * D.weight n * (qCoef n (D.r n) * D.r n) * dN m * dens S ρ s := by ring
    _ ≤ D.weight n * (DN n)⁻¹ * indA ρ.root * dens S ρ s +
          bL ρ.root * D.weight n * √(n : ℝ) * dN m * dens S ρ s := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq hw) hA) hR
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqr (mul_nonneg hb hw)) hd) hR
    _ = _ := by rw [div_eq_mul_inv]

/-! ### Auxiliary lemmas on one primal block -/

theorem sum_sqrt_le {ι : Type*} (t : Finset ι) {z : ι → ℝ} (hz : ∀ i ∈ t, 0 ≤ z i) :
    ∑ i ∈ t, √(z i) ≤ √(t.card : ℝ) * √(∑ i ∈ t, z i) := by
  have h := sum_rpow_le_card_rpow_mul_rpow_sum t hz (p := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  simp only [Real.sqrt_eq_rpow]
  exact h

theorem card_filter_eq_blockSet {s : Finset (ℕ × ℕ)} {k : ℕ} (hs : InRecord S ρ s)
    (hk : ∀ p ∈ s, p.1 = k) (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
    (s.filter Q).card =
      ((blockSet S ρ s k).filter fun i : Fin (ρ.label S k) => Q (k, (i : ℕ))).card := by
  rw [Finset.card_filter, Finset.card_filter, sum_blockSet hs hk]

theorem norm_evalOn_eq_block {s : Finset (ℕ × ℕ)} {k : ℕ} (hs : InRecord S ρ s)
    (hk : ∀ p ∈ s, p.1 = k) (f : ℕ →₀ 𝕜) :
    ‖evalOn S ρ θ f s‖ = bL ρ.root * (ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ)) *
      ‖∑ j ∈ blockSet S ρ s k, θ k j * pair f (ρ.entry k j).x‖ := by
  rw [evalOn_eq_block hs hk, pair_smul_right, pair_sum_right, norm_mul, norm_mul,
    RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (bL_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun j _ => pair_smul_right _ _ _

/-- **(low:q) for the retained entries on one vector**: `∑_{j ∈ R_n} |d_j(x)| ≤ c_*^{-1} q^{1/q'}`,
`q` the number of entry intervals meeting an interval `K` carrying `x`. -/
theorem sum_norm_pair_entry_le (hT : T ⊆ V 𝕜 S) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {x : ℕ →₀ 𝕜} (hx : ‖ι 𝕜 S x‖ ≤ 1) {K : LevelInterval} (hxK : x.support ⊆ K.coords S.t₀) :
    ∑ j ∈ D.R n, ‖pair (D.entry n j).d x‖ ≤
      cStar⁻¹ * (((D.R n).filter fun j => (D.entry n j).I.Meets K).card : ℝ) ^ (1 / qDual) := by
  classical
  set C := (D.R n).filter fun j => (D.entry n j).I.Meets K with hC
  have hv : ∀ j ∈ D.R n, (D.entry n j).Valid S (V 𝕜 S) := fun j hj =>
    (hD.entry_valid_of_mem hn hj).mono hT
  have h1 : ∑ j ∈ D.R n, ‖pair (D.entry n j).d x‖ = ∑ j ∈ C, ‖pair (D.entry n j).d x‖ := by
    rw [hC, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with h
    · rfl
    · rw [pair_eq_zero_of_disjoint _ _ (Finset.disjoint_of_subset_left (hv j hj).support_d_subset
        (Finset.disjoint_of_subset_right hxK (LevelInterval.disjoint_coords h))), norm_zero]
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg C holderConjugate_qExp
    (f := fun j => ‖pair (D.entry n j).d x‖) (g := fun _ => (1 : ℝ))
    (fun _ _ => norm_nonneg _) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hH
  have hsucc := sum_rpow_entry_le S (s := D.R n) (fun j => D.entry n j) hv
    (fun j _ j' hj' hjj' => hD.precedes hn hjj' (Finset.mem_range.1 (hD.R_sub n hn hj')))
    (ι 𝕜 S x)
  simp only [toDual_ι] at hsucc
  have h2 : (∑ j ∈ C, ‖pair (D.entry n j).d x‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ := by
    refine le_trans (Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _) (by norm_num [qExp])) ?_
    exact hsucc.trans (mul_le_of_le_one_right (inv_nonneg.2 cStar_pos.le) hx)
  rw [h1]
  exact hH.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by simp) _))

/-- **Coincident labels** `n = m`. -/
theorem Primal.coincident_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) {k : ℕ}
    (hk : k < ρ.root) (hnk : ρ.label S k = n) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    (hsk : ∀ p ∈ s, p.1 = k) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      D.weight n / DN n * indA ρ.root * dens S ρ s +
        20 * bL ρ.root * D.weight n * dens S ρ s := by
  classical
  subst hnk
  set m := ρ.label S k with hm
  set h := s.card with hh
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg ρ.root
  have hb := bL_nonneg ρ.root
  have hw := D.weight_nonneg m
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (hpr.two_le_label k)
  have hr1 := hD.r_pos m hn
  have hrm := hD.r_le m hn
  have hq0 := qCoef_nonneg m (D.r m)
  have hhm : h ≤ m := card_le_label hs hsk
  have hml : IsLabel S.t₀ m := hpr.isLabel k
  have hdens : dens S ρ s = ((h : ℝ) / m) ^ (1 / qExp) := by rw [dens, mass_eq_block hsk]
  have hsqrt : √((h : ℝ) / m) ≤ dens S ρ s := hdens ▸ sqrt_div_le_rpow hhm
  have hfirst : 0 ≤ D.weight m / DN m * indA ρ.root * dens S ρ s :=
    mul_nonneg (mul_nonneg (div_nonneg hw (DN_pos m).le) hA) hR
  have hHF := hpr.succFamily hk (blockSet S ρ s k)
  have hDV := hD.mono S hT
  rcases le_or_gt h (D.r m) with hhr | hhr
  · -- `h ≤ r`: Hölder on each primal vector
    have hc : ∀ p ∈ s, ‖sgnCoef S ρ θ p‖ ≤ bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro p hp
      have := hpr.norm_sgnCoef_le p
      rwa [hsk p hp] at this
    have hc0 : 0 ≤ bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg hb (Real.rpow_nonneg hm0.le _)
    set q : ℕ × ℕ → ℝ := fun p =>
      (((D.R m).filter fun j => (D.entry m j).I.Meets (ρ.entry p.1 p.2).I).card : ℝ) with hq
    have hq0' : ∀ p, 0 ≤ q p := fun p => Nat.cast_nonneg _
    have hd : ∀ j ∈ D.R m, ‖evalOn S ρ θ (D.entry m j).d s‖ ≤
        ∑ p ∈ s, bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖ := by
      intro j _
      unfold evalOn
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hc p hp) (norm_nonneg _)
    have hp : ∀ p ∈ s, ∑ j ∈ D.R m, ‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖ ≤
        cStar⁻¹ * q p ^ (1 / qDual) := fun p hp =>
      sum_norm_pair_entry_le hT hD hn (hpr.norm_x _ (hs p hp).1 _ (hs p hp).2)
        (hpr.entry_valid (hs p hp).1 (hs p hp).2).x_support
    have hsumq : ∑ p ∈ s, q p ≤ 2 * D.r m := by
      have e : ∑ p ∈ s, q p = ((∑ i ∈ blockSet S ρ s k,
          ((D.R m).filter fun j => (D.entry m j).I.Meets (ρ.entry k i).I).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum, sum_blockSet hs hsk]
      rw [e]
      have h1 := sum_card_filter_entry_meets_le hHF hDV hn
      rw [card_blockSet hs hsk] at h1
      have h2 : (((∑ i ∈ blockSet S ρ s k,
          ((D.R m).filter fun j => (D.entry m j).I.Meets (ρ.entry k i).I).card : ℕ)) : ℝ) ≤
          D.r m + h := by exact_mod_cast h1
      have h3 : (h : ℝ) ≤ D.r m := by exact_mod_cast hhr
      linarith
    have hpow : ∑ p ∈ s, q p ^ (1 / qDual) ≤ (h : ℝ) ^ (1 / qExp) * (2 * D.r m) ^ (1 / qDual) := by
      have h1 := sum_rpow_le_card_rpow_mul_rpow_sum s (fun p _ => hq0' p) (p := 1 / qDual)
        (by norm_num [qDual]) (by norm_num [qDual])
      rw [show (1 : ℝ) - 1 / qDual = 1 / qExp by norm_num [qDual, qExp]] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Finset.sum_nonneg fun p _ => hq0' p) hsumq (by norm_num [qDual]))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hmain : ‖evalOn S ρ θ (D.Q m) s‖ ≤ 20 * bL ρ.root * dens S ρ s := by
      rw [evalOn_Q, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hq0]
      calc qCoef m (D.r m) * ‖∑ j ∈ D.R m, D.θ m j * evalOn S ρ θ (D.entry m j).d s‖
          ≤ qCoef m (D.r m) * ∑ j ∈ D.R m, ‖evalOn S ρ θ (D.entry m j).d s‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))) hq0
            rw [norm_mul, hD.norm_θ hn hj, one_mul]
        _ ≤ qCoef m (D.r m) * ∑ j ∈ D.R m, ∑ p ∈ s, bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
              ‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) hq0
        _ = qCoef m (D.r m) * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
              ∑ p ∈ s, ∑ j ∈ D.R m, ‖pair (D.entry m j).d (ρ.entry p.1 p.2).x‖) := by
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum]
        _ ≤ qCoef m (D.r m) * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
              ∑ p ∈ s, cStar⁻¹ * q p ^ (1 / qDual)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp) hc0) hq0
        _ ≤ qCoef m (D.r m) * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
              (cStar⁻¹ * ((h : ℝ) ^ (1 / qExp) * (2 * D.r m) ^ (1 / qDual)))) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (inv_nonneg.2 cStar_pos.le)) hc0) hq0
        _ = bL ρ.root * (qCoef m (D.r m) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) *
              (cStar⁻¹ * ((h : ℝ) ^ (1 / qExp) * (2 * (D.r m : ℝ)) ^ (1 / qDual))))) := by ring
        _ ≤ bL ρ.root * (20 * ((h : ℝ) / m) ^ (1 / qExp)) :=
            mul_le_mul_of_nonneg_left (coincident_numerics hml hr1 hrm) hb
        _ = 20 * bL ρ.root * dens S ρ s := by rw [hdens]; ring
    calc D.weight m * ‖evalOn S ρ θ (D.Q m) s‖ ≤ D.weight m * (20 * bL ρ.root * dens S ρ s) :=
          mul_le_mul_of_nonneg_left hmain hw
      _ ≤ _ := by nlinarith
  · -- `r < h`: cut at `P(m)`
    have hsingle : SingleBlock s := fun p hp p' hp' => (hsk p hp).trans (hsk p' hp').symm
    have hcut := sum_le_cut (D.R m) (fun j => (D.entry m j).I)
      (fun j hj j' hj' => hD.not_meets hn hj hj') (P m)
      (fun j => ‖evalOn S ρ θ (D.entry m j).d s‖) (X := indA ρ.root * dens S ρ s)
      (fun j hj hlt => by
        rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs fun p hp hm' => ?_, norm_zero]
        have h1 : P (ρ.label S p.1) < (ρ.entry p.1 p.2).I.lo :=
          hpr.cut _ (hs p hp).1 _ (hs p hp).2
        have h2 : ρ.label S p.1 = m := by rw [hsk p hp]
        rw [h2] at h1
        unfold LevelInterval.Meets at hm'
        omega)
      (fun j hj _ => norm_evalOn_entry_le hD hn hj (mul_nonneg hA hR) fun b hb _ =>
        (ih b hb s hs).2 (Or.inr hsingle)) (mul_nonneg hA hR)
    set Rr := (D.R m).filter (fun j => P m < (D.entry m j).I.lo) with hRr
    set hj : ℕ → ℕ := fun j =>
      (s.filter fun p => (ρ.entry p.1 p.2).I.Meets (D.entry m j).I).card with hhj
    have hright1 : ∀ j ∈ Rr, ‖evalOn S ρ θ (D.entry m j).d s‖ ≤
        bL ρ.root * (6 * √((hj j : ℝ) / m)) := by
      intro j hjr
      obtain ⟨hjR, hlo⟩ := Finset.mem_filter.1 hjr
      have hv := (hD.entry_valid_of_mem hn hjR).mono hT
      rw [hpr.evalOn_eq_filter hs hv.support_d_subset]
      have hs' := hs.filter fun p => (ρ.entry p.1 p.2).I.Meets (D.entry m j).I
      have hsk' : ∀ p ∈ s.filter (fun p => (ρ.entry p.1 p.2).I.Meets (D.entry m j).I),
          p.1 = k := fun p hp => hsk p (Finset.mem_filter.1 hp).1
      exact norm_evalOn_entry_le hD hn hjR (mul_nonneg hb (by positivity)) fun b hbT hbI =>
        hpr.norm_evalOn_block_le_sqrt hk hs' hsk' (hT hbT) (lt_of_lt_of_le hlo hbI)
    have hsumhj : ∑ j ∈ Rr, (hj j : ℝ) ≤ 2 * h := by
      have e : ∀ j, hj j = ((blockSet S ρ s k).filter
          fun i : Fin (ρ.label S k) => (ρ.entry k i).I.Meets (D.entry m j).I).card := fun j =>
        card_filter_eq_blockSet hs hsk _
      have h1 := LevelInterval.sum_card_filter_meets_le' (s := blockSet S ρ s k) (t := D.R m)
        (I := fun i : Fin (ρ.label S k) => (ρ.entry k i).I) (K := fun j => (D.entry m j).I)
        hHF.successive
        (fun j _ j' hj' hjj' => hD.precedes hn hjj' (Finset.mem_range.1 (hD.R_sub m hn hj')))
      rw [card_blockSet hs hsk] at h1
      have h2 : ∑ j ∈ Rr, hj j ≤ ∑ j ∈ D.R m, hj j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Nat.zero_le _
      have h3 : ∑ j ∈ D.R m, hj j ≤ h + (D.R m).card := by
        simp only [e]; exact h1
      have h4 := hD.card_R m hn
      have h5 : ∑ j ∈ Rr, hj j ≤ 2 * h := by omega
      exact_mod_cast h5
    have hcardRr : (Rr.card : ℝ) ≤ D.r m := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (hD.card_R m hn)
    have hright : ∑ j ∈ Rr, ‖evalOn S ρ θ (D.entry m j).d s‖ ≤
        6 * √2 * bL ρ.root * √(D.r m : ℝ) * √((h : ℝ) / m) := by
      calc ∑ j ∈ Rr, ‖evalOn S ρ θ (D.entry m j).d s‖
          ≤ ∑ j ∈ Rr, bL ρ.root * (6 * √((hj j : ℝ) / m)) := Finset.sum_le_sum hright1
        _ = 6 * bL ρ.root * ∑ j ∈ Rr, √((hj j : ℝ) / m) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 6 * bL ρ.root * (√(Rr.card : ℝ) * √(∑ j ∈ Rr, (hj j : ℝ) / m)) :=
            mul_le_mul_of_nonneg_left (sum_sqrt_le Rr fun j _ => by positivity) (by positivity)
        _ ≤ 6 * bL ρ.root * (√(D.r m : ℝ) * √(2 * ((h : ℝ) / m))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hcardRr)
              (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
            rw [← Finset.sum_div, mul_div_assoc']
            exact div_le_div_of_nonneg_right hsumhj hm0.le
        _ = 6 * √2 * bL ρ.root * √(D.r m : ℝ) * √((h : ℝ) / m) := by
            rw [Real.sqrt_mul (by norm_num)]; ring
    have hqr : qCoef m (D.r m) * √(D.r m : ℝ) ≤ 1 := qCoef_mul_sqrt_le_one hr1 hrm
    have hq := qCoef_le_inv_DN hr1 hml.pN_nonneg
    have h62 : 6 * √2 ≤ (9 : ℝ) := by
      have : √2 ≤ (3 / 2 : ℝ) := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc D.weight m * ‖evalOn S ρ θ (D.Q m) s‖
        ≤ D.weight m * qCoef m (D.r m) * ∑ j ∈ D.R m, ‖evalOn S ρ θ (D.entry m j).d s‖ :=
          weight_mul_norm_evalOn_Q_le hD hn s
      _ ≤ D.weight m * qCoef m (D.r m) * (indA ρ.root * dens S ρ s +
            6 * √2 * bL ρ.root * √(D.r m : ℝ) * √((h : ℝ) / m)) :=
          mul_le_mul_of_nonneg_left (hcut.trans (add_le_add le_rfl hright))
            (mul_nonneg hw hq0)
      _ = D.weight m * qCoef m (D.r m) * indA ρ.root * dens S ρ s +
            6 * √2 * bL ρ.root * D.weight m * (qCoef m (D.r m) * √(D.r m : ℝ)) *
              √((h : ℝ) / m) := by ring
      _ ≤ D.weight m * (DN m)⁻¹ * indA ρ.root * dens S ρ s +
            9 * bL ρ.root * D.weight m * 1 * dens S ρ s := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq hw) hA) hR
          · refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h62 hb) hw) hqr
              (mul_nonneg hq0 (Real.sqrt_nonneg _)) (by positivity)) hsqrt
              (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by
          rw [div_eq_mul_inv]
          have := mul_nonneg (mul_nonneg hb hw) hR
          linarith

/-- **Later test labels with short tests**, `m < n` and `r_n < m`: by counting,
`|Q_n(∑_i θ_i x_i)| ≤ D_n^{-1} (r_n + h) ≤ 2m / D_n`, and `√m ≤ τ_n R(s)`. -/
theorem Primal.later_short_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S) (hD : D.Valid S T)
    {n : ℕ} (hn : n ∈ D.A) {k : ℕ} (hk : k < ρ.root) (hmn : ρ.label S k < n)
    (hr : D.r n < ρ.label S k) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    (hsk : ∀ p ∈ s, p.1 = k) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      2 * bL ρ.root * (D.weight n * tauN n / DN n) * dens S ρ s := by
  classical
  set m := ρ.label S k with hm
  have hw := D.weight_nonneg n
  have hb := bL_nonneg ρ.root
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hD0 := DN_pos n
  rcases s.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he, evalOn_empty, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (dens_nonneg _)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (hpr.two_le_label k)
  have hHF := hpr.succFamily hk (blockSet S ρ s k)
  have hcount := norm_sum_pair_Q_le hHF (θ := fun i => θ k i)
    (fun i _ => hpr.norm_θ k i) (hD.mono S hT) hn
  rw [card_blockSet hs hsk] at hcount
  have hhm : s.card ≤ m := card_le_label hs hsk
  have hq := qCoef_le_inv_DN (hD.r_pos n hn) (hD.isBlockLabel hn).isLabel.pN_nonneg
  have h2m : ((D.r n : ℝ) + s.card) ≤ 2 * m := by
    have : D.r n + s.card ≤ 2 * m := by omega
    exact_mod_cast this
  have hτ : (m : ℝ) ≤ tauN n := by
    exact_mod_cast le_tauN_of_lt (hpr.isLabel k) (hD.isBlockLabel hn).isLabel hmn
  have hdens : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ dens S ρ s := by
    have := hpr.rpow_neg_half_le_dens hp₀
    rwa [hsk p₀ hp₀] at this
  rw [norm_evalOn_eq_block hs hsk]
  have hmhalf : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * m) ≤ 2 * (tauN n * dens S ρ s) := by
    have e : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * m) = 2 * (m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    rw [e]
    have : (m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ tauN n * dens S ρ s :=
      mul_le_mul hτ hdens (Real.rpow_nonneg hm0.le _) (Nat.cast_nonneg _)
    linarith
  calc D.weight n * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
        ‖∑ j ∈ blockSet S ρ s k, θ k j * pair (D.Q n) (ρ.entry k j).x‖)
      ≤ D.weight n * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          (qCoef n (D.r n) * ((D.r n : ℝ) + s.card))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount
          (mul_nonneg hb (Real.rpow_nonneg hm0.le _))) hw
    _ ≤ D.weight n * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) * ((DN n)⁻¹ * (2 * m))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hq h2m (by positivity) (inv_nonneg.2 hD0.le))
          (mul_nonneg hb (Real.rpow_nonneg hm0.le _))) hw
    _ = D.weight n * bL ρ.root * (DN n)⁻¹ * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * m)) := by ring
    _ ≤ D.weight n * bL ρ.root * (DN n)⁻¹ * (2 * (tauN n * dens S ρ s)) :=
        mul_le_mul_of_nonneg_left hmhalf
          (mul_nonneg (mul_nonneg hw hb) (inv_nonneg.2 hD0.le))
    _ = 2 * bL ρ.root * (D.weight n * tauN n / DN n) * dens S ρ s := by ring

/-- **Later test labels with long tests** (squared-row estimate): for a set `N` of labels
`n > m` with `r_n ≥ m`, the `ℓ_4(N)` norm of `w_n |Q_n(u(s))|` is at most `3 b_L R(s)`. -/
theorem Primal.sum_long_pow_four_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S) (hD : D.Valid S T)
    {k : ℕ} (hk : k < ρ.root) {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    (hsk : ∀ p ∈ s, p.1 = k) (N : Finset ℕ) (hN : N ⊆ D.A)
    (hNm : ∀ n ∈ N, ρ.label S k < n ∧ ρ.label S k ≤ D.r n) :
    ∑ n ∈ N, (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ^ 4 ≤ (3 * bL ρ.root * dens S ρ s) ^ 4 := by
  classical
  set m := ρ.label S k with hm
  set H := blockSet S ρ s k with hH
  have hDV := hD.mono S hT
  have hHF := hpr.succFamily hk H
  have hb := bL_nonneg ρ.root
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (hpr.two_le_label k)
  have hmh0 : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hm0.le _
  set c : ℕ → Fin m → ℝ := fun n i =>
    bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((((D.R n).filter fun j => (D.entry n j).I.Meets (ρ.entry k i).I).card : ℝ) / D.r n) ^
        pN n with hc
  set Pn : ℕ → Fin m → ℝ := fun n i => D.testFamily.blockSup S n (ι 𝕜 S (ρ.entry k i).x)
    with hPn
  have hrow : ∀ n ∈ N, D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤ ∑ i ∈ H, c n i * Pn n i := by
    intro n hn
    have hnA := hN hn
    rw [norm_evalOn_eq_block hs hsk]
    calc D.weight n * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖∑ j ∈ H, θ k j * pair (D.Q n) (ρ.entry k j).x‖)
        ≤ D.weight n * (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ j ∈ H, ‖pair (D.Q n) (ρ.entry k j).x‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
            (mul_nonneg hb hmh0)) (D.weight_nonneg n)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hpr.norm_θ k j)
      _ = bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ H, D.weight n * ‖pair (D.Q n) (ρ.entry k j).x‖ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ H, ((((D.R n).filter fun j' => (D.entry n j').I.Meets (ρ.entry k j).I).card :
              ℝ) / D.r n) ^ pN n * Pn n j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
            weight_mul_norm_pair_Q_le hHF hDV hnA hj) (mul_nonneg hb hmh0)
      _ = ∑ i ∈ H, c n i * Pn n i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hrow0 : ∀ n ∈ N, 0 ≤ D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ := fun n _ =>
    mul_nonneg (D.weight_nonneg n) (norm_nonneg _)
  have hcs : ∀ n ∈ N, ∑ i ∈ H, c n i ^ 2 ≤ (3 * bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    intro n hn
    have h9 := sum_sq_rpow_card_div_le hHF hDV (hN hn) (hpr.isLabel k) (hNm n hn).1
      ((card_blockSet hs hsk).trans_le (card_le_label hs hsk)) (hNm n hn).2
    calc ∑ i ∈ H, c n i ^ 2 = (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 *
          ∑ i ∈ H, (((((D.R n).filter fun j => (D.entry n j).I.Meets (ρ.entry k i).I).card :
            ℝ) / D.r n) ^ pN n) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * 9 :=
          mul_le_mul_of_nonneg_left h9 (sq_nonneg _)
      _ = (3 * bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
  have hB : ∀ i ∈ H, ∑ n ∈ N, Pn n i ^ 4 ≤ (1 : ℝ) ^ 4 := by
    intro i hi
    have h1 := sum_blockSup_pow_four_le S hDV.testFamily_valid (ι 𝕜 S (ρ.entry k i).x)
    have h2 : ‖ι 𝕜 S (ρ.entry k i).x‖ ^ 4 ≤ (1 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpr.norm_x k hk i i.2) 4
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN fun n _ _ => by positivity)
      (h1.trans h2)
  have h4 := sum_pow_four_sum_mul_le H N c Pn hcs (fun _ => 1) hB
  have hsq : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 * ((H.card : ℝ)) ^ 2 ≤ dens S ρ s ^ 4 := by
    have hH' : (H.card : ℝ) = s.card := by rw [hH, card_blockSet hs hsk]
    have e : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 * ((H.card : ℝ)) ^ 2 = (√((s.card : ℝ) / m)) ^ 4 := by
      rw [hH', Real.sqrt_div' _ hm0.le, Real.rpow_neg hm0.le, ← Real.sqrt_eq_rpow, div_pow,
        inv_pow]
      have e1 : (√(s.card : ℝ)) ^ 4 = (s.card : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [e1]
      ring
    rw [e]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
      have := sqrt_div_le_rpow (card_le_label hs hsk) (h := s.card) (m := m)
      rwa [dens, mass_eq_block hsk]) 4
  calc ∑ n ∈ N, (D.weight n * ‖evalOn S ρ θ (D.Q n) s‖) ^ 4
      ≤ ∑ n ∈ N, (∑ i ∈ H, c n i * Pn n i) ^ 4 :=
        Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (hrow0 n hn) (hrow n hn) 4
    _ ≤ (3 * bL ρ.root * (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 * (∑ i ∈ H, (1 : ℝ) ^ 2) ^ 2 := h4
    _ = (3 * bL ρ.root) ^ 4 * (((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 * ((H.card : ℝ)) ^ 2) := by
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring
    _ ≤ (3 * bL ρ.root) ^ 4 * dens S ρ s ^ 4 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (3 * bL ρ.root * dens S ρ s) ^ 4 := by ring

/-- **Earlier primal blocks**: if every `I_p`, `p ∈ s`, ends by `τ_n`, at most `τ_n` retained
entries meet them, each costing `B_0 R(s)`. -/
theorem Primal.pre_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    (hsτ : ∀ p ∈ s, (ρ.entry p.1 p.2).I.hi ≤ tauN n) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      D.weight n * tauN n / DN n * indB ρ.root * dens S ρ s := by
  classical
  have hnl := (hD.isBlockLabel hn).isLabel
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hB := indB_nonneg ρ.root
  have hw := D.weight_nonneg n
  have hq0 := qCoef_nonneg n (D.r n)
  have hq := qCoef_le_inv_DN (hD.r_pos n hn) hnl.pN_nonneg
  have hτt : S.t₀ ≤ tauN n := by have := hnl.two_t₀_le_tauN; omega
  obtain ⟨K, hKlo, hKhi⟩ : ∃ K : LevelInterval, K.lo = S.t₀ ∧ K.hi = tauN n :=
    ⟨⟨S.t₀, tauN n, hτt⟩, rfl, rfl⟩
  set Rl := (D.R n).filter fun j => (D.entry n j).I.Meets K with hRl
  have hsplit : ∑ j ∈ D.R n, ‖evalOn S ρ θ (D.entry n j).d s‖ =
      ∑ j ∈ Rl, ‖evalOn S ρ θ (D.entry n j).d s‖ := by
    rw [hRl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with h
    · rfl
    · rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs fun p hp hm => h ?_, norm_zero]
      have h1 := hsτ p hp
      have h2 := (hD.entry_valid_of_mem hn hj).t₀_le
      have h3 := (D.entry n j).I.lo_le_hi
      unfold LevelInterval.Meets at hm ⊢
      omega
  have hcount : (Rl.card : ℝ) ≤ tauN n := by
    have h1 := LevelInterval.card_filter_meets_le_of_pairwise (s := D.R n)
      (I := fun j => (D.entry n j).I) (fun j hj j' hj' hne => hD.not_meets hn hj hj' hne) K
    have h2 : Rl.card ≤ tauN n := by
      refine le_trans h1 ?_
      rw [hKlo, hKhi]
      have := S.four_le_t₀
      omega
    exact_mod_cast h2
  have hterm : ∀ j ∈ Rl, ‖evalOn S ρ θ (D.entry n j).d s‖ ≤ indB ρ.root * dens S ρ s :=
    fun j hj => norm_evalOn_entry_le hD hn (Finset.mem_filter.1 hj).1 (mul_nonneg hB hR)
      fun b hb _ => (ih b hb s hs).1
  calc D.weight n * ‖evalOn S ρ θ (D.Q n) s‖
      ≤ D.weight n * qCoef n (D.r n) * ∑ j ∈ D.R n, ‖evalOn S ρ θ (D.entry n j).d s‖ :=
        weight_mul_norm_evalOn_Q_le hD hn s
    _ = D.weight n * qCoef n (D.r n) * ∑ j ∈ Rl, ‖evalOn S ρ θ (D.entry n j).d s‖ := by
        rw [hsplit]
    _ ≤ D.weight n * qCoef n (D.r n) * (Rl.card * (indB ρ.root * dens S ρ s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw hq0)
        calc ∑ j ∈ Rl, ‖evalOn S ρ θ (D.entry n j).d s‖
            ≤ ∑ j ∈ Rl, indB ρ.root * dens S ρ s := Finset.sum_le_sum hterm
          _ = Rl.card * (indB ρ.root * dens S ρ s) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.weight n * (DN n)⁻¹ * (tauN n * (indB ρ.root * dens S ρ s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq hw)
          (mul_le_mul_of_nonneg_right hcount (mul_nonneg hB hR)) (by positivity)
          (mul_nonneg hw (inv_nonneg.2 (DN_pos n).le))
    _ = D.weight n * tauN n / DN n * indB ρ.root * dens S ρ s := by rw [div_eq_mul_inv]; ring

/-- **Small test labels**: cut at `τ_L`; the crossing entry costs `B_0 R(s)`, the others
`A_0 R(s)`. -/
theorem Primal.small_le (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (ih : ∀ b ∈ T, IndBound S ρ θ b) (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A)
    {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s) :
    D.weight n * ‖evalOn S ρ θ (D.Q n) s‖ ≤
      D.weight n / DN n * indB ρ.root * dens S ρ s +
        D.weight n * √(n : ℝ) * indA ρ.root * dens S ρ s := by
  classical
  have hR := dens_nonneg (S := S) (ρ := ρ) s
  have hA := indA_nonneg ρ.root
  have hB := indB_nonneg ρ.root
  have hw := D.weight_nonneg n
  have hnl := (hD.isBlockLabel hn).isLabel
  have hq0 := qCoef_nonneg n (D.r n)
  have hq := qCoef_le_inv_DN (hD.r_pos n hn) hnl.pN_nonneg
  have hqr := qCoef_mul_le_sqrt (hD.r_pos n hn) (hD.r_le n hn)
  have hlo : ∀ p ∈ s, tauN ρ.root < (ρ.entry p.1 p.2).I.lo := by
    intro p hp
    have h1 := hpr.cut _ (hs p hp).1 _ (hs p hp).2
    have h2 := hpr.cutP (ρ.label S p.1)
    have h3 : tauN ρ.root ≤ tauN (ρ.label S p.1) := tauN_mono (hpr.root_lt_label p.1).le
    omega
  have hcut := sum_le_cut (D.R n) (fun j => (D.entry n j).I)
    (fun j hj j' hj' => hD.not_meets hn hj hj') (tauN ρ.root)
    (fun j => ‖evalOn S ρ θ (D.entry n j).d s‖) (X := indB ρ.root * dens S ρ s)
    (fun j hj hlt => by
      rw [hpr.evalOn_entry_eq_zero hT hD hn hj hs fun p hp hm' => ?_, norm_zero]
      have := hlo p hp
      unfold LevelInterval.Meets at hm'
      omega)
    (fun j hj _ => norm_evalOn_entry_le hD hn hj (mul_nonneg hB hR) fun b hb _ =>
      (ih b hb s hs).1) (mul_nonneg hB hR)
  have hright : ∑ j ∈ (D.R n).filter (fun j => tauN ρ.root < (D.entry n j).I.lo),
      ‖evalOn S ρ θ (D.entry n j).d s‖ ≤ D.r n * (indA ρ.root * dens S ρ s) := by
    calc ∑ j ∈ (D.R n).filter (fun j => tauN ρ.root < (D.entry n j).I.lo),
          ‖evalOn S ρ θ (D.entry n j).d s‖
        ≤ ∑ j ∈ (D.R n).filter (fun j => tauN ρ.root < (D.entry n j).I.lo),
            indA ρ.root * dens S ρ s := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hjR, hjlo⟩ := Finset.mem_filter.1 hj
          exact norm_evalOn_entry_le hD hn hjR (mul_nonneg hA hR) fun b hb hbI =>
            (ih b hb s hs).2 (Or.inl (lt_of_lt_of_le hjlo hbI))
      _ = ((D.R n).filter (fun j => tauN ρ.root < (D.entry n j).I.lo)).card *
            (indA ρ.root * dens S ρ s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D.r n * (indA ρ.root * dens S ρ s) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast ((Finset.card_filter_le _ _).trans (hD.card_R n hn)))
            (mul_nonneg hA hR)
  calc D.weight n * ‖evalOn S ρ θ (D.Q n) s‖
      ≤ D.weight n * qCoef n (D.r n) * ∑ j ∈ D.R n, ‖evalOn S ρ θ (D.entry n j).d s‖ :=
        weight_mul_norm_evalOn_Q_le hD hn s
    _ ≤ D.weight n * qCoef n (D.r n) *
          (indB ρ.root * dens S ρ s + D.r n * (indA ρ.root * dens S ρ s)) :=
        mul_le_mul_of_nonneg_left (hcut.trans (add_le_add le_rfl hright)) (mul_nonneg hw hq0)
    _ = D.weight n * qCoef n (D.r n) * indB ρ.root * dens S ρ s +
          D.weight n * (qCoef n (D.r n) * D.r n) * indA ρ.root * dens S ρ s := by ring
    _ ≤ D.weight n * (DN n)⁻¹ * indB ρ.root * dens S ρ s +
          D.weight n * √(n : ℝ) * indA ρ.root * dens S ρ s := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq hw) hB) hR
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqr hw) hA) hR
    _ = _ := by rw [div_eq_mul_inv]

/-- **Shared earlier labels vanish under the strong rule**: if two coincident labels `n < n'`
belong to the same test record, then (injectivity of the code) the test entries of label `n` are
the primal entries of the same block, and `d_j(x_{j'}) = 0` for all `j, j'` (`d_j(x_j) = 0`, and
disjoint intervals otherwise). -/
theorem Primal.evalOn_Q_eq_zero_of_strong (hpr : Primal S P ρ θ) (hT : T ⊆ V 𝕜 S)
    (hD : D.Valid S T) (hstrong : D.strong = true) {n n' : ℕ} (hn : n ∈ D.A)
    (hn' : n' ∈ D.A) {k k' : ℕ} (hkk' : k < k') (hk' : k' < ρ.root) (hnk : ρ.label S k = n)
    (hnk' : ρ.label S k' = n') {s : Finset (ℕ × ℕ)} (hs : InRecord S ρ s)
    (hsk : ∀ p ∈ s, p.1 = k) :
    evalOn S ρ θ (D.Q n) s = 0 := by
  classical
  have hk : k < ρ.root := hkk'.trans hk'
  have hV : ∀ a ∈ V 𝕜 S, ∀ j, a.f j ∈ F₀ 𝕜 S := fun a ha j => mem_F₀_of_mem_V S ha j
  have hTF : ∀ a ∈ T, ∀ j, a.f j ∈ F₀ 𝕜 S := fun a ha => hV a (hT ha)
  have hroot : ∀ {n₀ k₀ : ℕ}, n₀ ∈ D.A → ρ.label S k₀ = n₀ →
      (D.record n₀).root = ρ.root := by
    intro n₀ k₀ hn₀ he
    rw [← (hD.record_valid n₀ hn₀).rootOf_label hTF (D.blk n₀), hD.label_eq n₀ hn₀, ← he,
      hpr.valid.rootOf_label hV k₀]
  have hrec : D.record n = D.record n' :=
    hD.strong_rule hstrong n hn n' hn' ((hroot hn hnk).trans (hroot hn' hnk').symm)
  have hv : (D.record n).Valid S T := hD.record_valid n hn
  have hpre : ρ.prefixAt k = (D.record n).prefixAt (D.blk n) :=
    hpr.valid.prefixAt_eq_of_label_eq hv hV hTF (by rw [hnk, hD.label_eq n hn])
  have hpre' : ρ.prefixAt k' = (D.record n).prefixAt (D.blk n') := by
    rw [hrec]
    exact hpr.valid.prefixAt_eq_of_label_eq (hD.record_valid n' hn') hV hTF
      (by rw [hnk', hD.label_eq n' hn'])
  have hlen : ∀ {k₀ : ℕ}, k₀ < ρ.root → ∀ {b : ℕ}, b < (D.record n).root →
      ρ.prefixAt k₀ = (D.record n).prefixAt b → k₀ = b := by
    intro k₀ hk₀ b hb h
    have h1 := congrArg (fun P : Prefix 𝕜 => P.2.length) h
    simp only [Record.prefixAt, List.length_map, List.length_take] at h1
    rw [hpr.valid.length_blocks, hv.length_blocks] at h1
    omega
  have hblk : D.blk n = k := (hlen hk (hD.blk_lt n hn) hpre).symm
  have hblk' : D.blk n' = k' := by
    have hb : D.blk n' < (D.record n).root := by rw [hrec]; exact hD.blk_lt n' hn'
    exact (hlen hk' hb hpre').symm
  -- block `k` of the two records agree formally
  have hblock : (ρ.block k).map Entry.formal = ((D.record n).block k).map Entry.formal := by
    have h1 := congrArg (fun P : Prefix 𝕜 => P.2[k]?) hpre'
    simp only [Record.prefixAt, List.getElem?_map] at h1
    rw [List.getElem?_take_of_lt hkk', hblk', List.getElem?_take_of_lt hkk'] at h1
    have key : ∀ l : List (List (Entry 𝕜)), (l.getD k []).map Entry.formal =
        ((l[k]?).map (List.map Entry.formal)).getD [] := by
      intro l
      rw [List.getD_eq_getElem?_getD]
      cases l[k]? <;> rfl
    unfold Record.block
    rw [key, key, h1]
  have hentry : ∀ j, (D.entry n j).d = (ρ.entry k j).d := by
    intro j
    have h1 : (ρ.entry k j).formal = (D.entry n j).formal := by
      unfold RecordAtomData.entry Record.entry
      rw [hblk, ← List.getD_map _ _ Entry.formal, ← List.getD_map _ _ Entry.formal, hblock]
    exact (congrArg FormalEntry.d h1).symm
  rw [evalOn_Q]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
  have hjn : j < ρ.label S k := hnk ▸ Finset.mem_range.1 (hD.R_sub n hn hj)
  have hvj := hpr.entry_valid hk hjn
  rw [hentry j]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
  refine mul_eq_zero_of_right _ ?_
  have hp1 := hsk p hp
  by_cases hpj : p = (k, j)
  · rw [hpj]
    exact hvj.annihilates
  · exact hpr.pair_eq_zero (hs p hp) hvj.support_d_subset
      (hpr.not_meets (hs p hp) ⟨hk, hjn⟩ hpj)

/-! ### Sums over the test labels -/

theorem RecordAtomData.Valid.weight_le_sqrt (hD : D.Valid S T) {n : ℕ} (hn : n ∈ D.A) :
    D.weight n ≤ √(n : ℝ) := by
  refine (D.weight_le_sL n).trans ?_
  have hK := hD.root_lt hn
  have hn1 : (1 : ℝ) ≤ n := by
    have := (hD.isBlockLabel hn).isLabel.two_le
    exact_mod_cast (by omega : 1 ≤ n)
  rw [sL, Real.sqrt_eq_rpow]
  calc ((D.record n).root : ℝ) ^ (3 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hK.le) (by norm_num)
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- Labels below a label `m` are at most `D_m^{1/100}` (`low:grow`), so
`∑_{n ∈ A, n < m} w_n √n ≤ 2 D_m^{1/50}` when `w_n ≤ √n`. -/
theorem sum_mul_sqrt_le {t₀ m : ℕ} (hm : IsLabel t₀ m) (A : Finset ℕ) (w : ℕ → ℝ)
    (hA : ∀ n ∈ A, IsLabel t₀ n) (hw : ∀ n ∈ A, w n ≤ √(n : ℝ)) :
    ∑ n ∈ A.filter (· < m), w n * √(n : ℝ) ≤ 2 * DN m ^ (1 / 50 : ℝ) := by
  classical
  set X := DN m ^ (1 / 100 : ℝ) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow (one_le_DN m) (by norm_num)
  have hle : ∀ n ∈ A.filter (· < m), (n : ℝ) ≤ X := by
    intro n hn
    obtain ⟨hnA, hnm⟩ := Finset.mem_filter.1 hn
    have h := pow_le_DN_of_lt (hA n hnA) hm hnm
    calc (n : ℝ) = ((n : ℝ) ^ 100) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ X := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hcard : ((A.filter (· < m)).card : ℝ) ≤ 2 * X := by
    have hsub : A.filter (· < m) ⊆ Finset.range (⌊X⌋₊ + 1) := by
      intro n hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (hle n hn)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ X + 1 := by
      push_cast
      linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ X)]
    have h3 : ((A.filter (· < m)).card : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hterm : ∀ n ∈ A.filter (· < m), w n * √(n : ℝ) ≤ X := by
    intro n hn
    calc w n * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right (hw n (Finset.mem_filter.1 hn).1) (Real.sqrt_nonneg _)
      _ = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      _ ≤ X := hle n hn
  calc ∑ n ∈ A.filter (· < m), w n * √(n : ℝ) ≤ ∑ n ∈ A.filter (· < m), X :=
        Finset.sum_le_sum hterm
    _ = (A.filter (· < m)).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * X * X := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 2 * DN m ^ (1 / 50 : ℝ) := by
        rw [hX, mul_assoc, ← Real.rpow_add (DN_pos m)]; norm_num

/-- `d_m D_m^{1/50} ≤ L^{-23}` for labels `L < m` (as `L^{100} ≤ D_m`). -/
theorem dN_mul_DN_rpow_le {t₀ L m : ℕ} (hL : IsLabel t₀ L) (hm : IsLabel t₀ m) (hLm : L < m) :
    dN m * DN m ^ (1 / 50 : ℝ) ≤ (L : ℝ) ^ (-(23 : ℝ)) := by
  have hD0 := DN_pos m
  have hL0 : (0 : ℝ) < L := by
    have := hL.two_le
    exact_mod_cast (by omega : 0 < L)
  have h := pow_le_DN_of_lt hL hm hLm
  rw [dN, ← Real.rpow_add hD0]
  calc DN m ^ (-(1 / 4 : ℝ) + 1 / 50) ≤ ((L : ℝ) ^ 100) ^ (-(1 / 4 : ℝ) + 1 / 50) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
    _ = (L : ℝ) ^ (-(23 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num

end Test

end NormAttainment.Construction
