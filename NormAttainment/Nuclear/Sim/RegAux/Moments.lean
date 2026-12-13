module

public import NormAttainment.Nuclear.Mixed
public import NormAttainment.Nuclear.Sim.Reg
public import NormAttainment.Nuclear.Sim.Represent
public import NormAttainment.Nuclear.Sim.RegAux.Mix

/-!
# The moment functions on abstract quotients (helpers for `exists_moments`)

Steps 1–4 of the proof of `exists_moments`, for abstract finite-dimensional spaces `P, Q` with
`g(P), g(Q) ≤ G₀` (later the quotients `F / V ℓ₂ⁿ` and `E / U ℓ₂ⁿ`) and operators
`A : ℓ₂ⁿ → P*`, `B : ℓ₂ⁿ → Q*` of norm at most `1`. Write `R = (2(4G₀³ + G₀² + 1))^{1/2}`.

* `exists_mixedRep` (steps 1–2): `hasRep_dual` gives `a_*` on the cube with
  `𝔼 εᵢ a_* = Aeᵢ` and `‖a_*‖ ≤ G₀`, similarly `d_*` for `B`. `exists_mixed`
  (`L₁ = L₂ = G₀`) gives a series `∑ zⱼ ⊗ wⱼ = ∑ᵢ Aeᵢ ⊗ Beᵢ` of cost `≤ 4G₀³`; together
  with the `2ⁿ` terms `-2⁻ⁿ a_*(ε) ⊗ d_*(ε)` (cost `≤ G₀²`) `exists_represent` gives `m, l` on
  a finite uniform `Ω_m` with `‖m‖, ‖l‖ ≤ R` and, tested at points `p ∈ P`, `q ∈ Q`
  (evaluations, elements of `P**`, `Q**`),
  `𝔼 m(p) l(q) = ∑ᵢ (Aeᵢ)(p) (Beᵢ)(q) - 𝔼 a_*(p) d_*(q)`.
* `exists_core` (steps 3–4): on `{±1}ⁿ × (Ω_m × Bool)` put `a₀ = a_* + σ m`,
  `d₀ = d_* + σ l` (`σ` the sign of the bit), bounded by `L = G₀ + R`. Lemma `reg`
  (`exists_reg`) for `a₀` gives `w` on `Ω₂` with mean zero; Lemma `reg` for `d₀`, regarded as
  a function on `{±1}ⁿ × ((Ω_m × Bool) × Ω₂)`, gives `w'` on `Ω₂'`. On
  `Ω₀ = ((Ω_m × Bool) × Ω₂) × Ω₂'` put `a = a₀ + w` and `d = d₀ + w'`, bounded by `2L`.
  Since `σ`, `w` and `w'` are independent with mean zero, `𝔼 εᵢ a = 𝔼 εᵢ a_* = Aeᵢ`,
  `𝔼 εᵢ d = Beᵢ` and `𝔼 d(q) a(p) = 𝔼 d_*(q) a_*(p) + 𝔼 l(q) m(p) = ∑ᵢ (Beᵢ)(q) (Aeᵢ)(p)`
  (`σ² = 1`). The distortion bounds are those of Lemma `reg`: for `a` the factor `Ω₂'` is
  unused and does not change `l1Norm`, `l2Norm` (`l1Norm_drop`, `l2Norm_drop`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

/-- **Steps 1–2 of `exists_moments`**: the Walsh representations `a_*`, `d_*` and the
finite representation `m ⊗ l` of `∑ᵢ Aeᵢ ⊗ Beᵢ - 𝔼 a_* ⊗ d_*`. -/
theorem exists_mixedRep {G₀ : ℝ} (hG₀ : 1 ≤ G₀) {P Q : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (hP : HasG P G₀) (hQ : HasG Q G₀) {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ P)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ Q) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ∃ (Ωm : Type) (_ : Fintype Ωm) (_ : Nonempty Ωm) (pA : (Fin n → Bool) → StrongDual ℝ P)
      (pB : (Fin n → Bool) → StrongDual ℝ Q) (m : Ωm → StrongDual ℝ P)
      (l : Ωm → StrongDual ℝ Q),
      (∀ ε, ‖pA ε‖ ≤ G₀) ∧ (∀ ε, ‖pB ε‖ ≤ G₀) ∧
      (∀ ω, ‖m ω‖ ≤ Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1))) ∧
      (∀ ω, ‖l ω‖ ≤ Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1))) ∧
      (∀ i p, avg (fun ε => rad i ε * pA ε p) = A (uvec i) p) ∧
      (∀ i q, avg (fun ε => rad i ε * pB ε q) = B (uvec i) q) ∧
      (∀ p q, avg (fun ε => pB ε q * pA ε p) + avg (fun ω => l ω q * m ω p) =
        ∑ i, B (uvec i) q * A (uvec i) p) := by
  have hG₀0 : 0 ≤ G₀ := by linarith
  -- step 1: `hasRep_dual`
  obtain ⟨pA, hpA, hApA⟩ := hasRep_dual hP n A
  obtain ⟨pB, hpB, hBpB⟩ := hasRep_dual hQ n B
  have hpA' : ∀ ε, ‖pA ε‖ ≤ G₀ := fun ε => (hpA ε).trans (mul_le_of_le_one_right hG₀0 hA)
  have hpB' : ∀ ε, ‖pB ε‖ ≤ G₀ := fun ε => (hpB ε).trans (mul_le_of_le_one_right hG₀0 hB)
  -- step 2: `exists_mixed` and `exists_represent`
  obtain ⟨z, w, hsum, hcost, hzw⟩ :=
    exists_mixed hG₀ hG₀ (hasRep_dual hP) (hasRep_dual hQ) A B
  obtain ⟨N, hN_def⟩ : ∃ N : ℝ, N = (Fintype.card (Fin n → Bool) : ℝ) := ⟨_, rfl⟩
  have hN : 0 < N := by
    rw [hN_def]
    exact_mod_cast Fintype.card_pos
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool)) :=
    ⟨(Fintype.equivFin _).symm⟩
  have hcost1 : ∑' j, ‖z j‖ * ‖w j‖ ≤ 4 * G₀ ^ 3 := by
    have hsq : Real.sqrt (G₀ * G₀) = G₀ := Real.sqrt_mul_self hG₀0
    have hAB : ‖A‖ * ‖B‖ ≤ 1 :=
      (mul_le_mul hA hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1)
    calc ∑' j, ‖z j‖ * ‖w j‖ ≤ 4 * (G₀ * G₀) * Real.sqrt (G₀ * G₀) * ‖A‖ * ‖B‖ := hcost
      _ = 4 * G₀ ^ 3 * (‖A‖ * ‖B‖) := by rw [hsq]; ring
      _ ≤ 4 * G₀ ^ 3 * 1 := mul_le_mul_of_nonneg_left hAB (by positivity)
      _ = 4 * G₀ ^ 3 := mul_one _
  have hcost2 : ∑ k, ‖-(N⁻¹) • pA (e k)‖ * ‖pB (e k)‖ ≤ G₀ ^ 2 := by
    calc ∑ k, ‖-(N⁻¹) • pA (e k)‖ * ‖pB (e k)‖
        ≤ ∑ _k : Fin (Fintype.card (Fin n → Bool)), N⁻¹ * G₀ ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hN.le)]
          calc N⁻¹ * ‖pA (e k)‖ * ‖pB (e k)‖ ≤ N⁻¹ * G₀ * G₀ := by
                gcongr
                · exact hpA' _
                · exact hpB' _
            _ = N⁻¹ * G₀ ^ 2 := by ring
      _ = G₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hN_def,
            ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  obtain ⟨Ωm, _, _, m, l, hml, hrep⟩ :=
    exists_represent z w hsum (fun k => -(N⁻¹) • pA (e k)) (fun k => pB (e k))
      (C := 4 * G₀ ^ 3 + G₀ ^ 2) (add_le_add hcost1 hcost2)
  refine ⟨Ωm, inferInstance, inferInstance, pA, pB, m, l, hpA', hpB', fun ω => (hml ω).1,
    fun ω => (hml ω).2, ?_, ?_, ?_⟩
  · intro i p
    rw [hApA i, avg_apply]
    simp only [_root_.smul_apply, smul_eq_mul]
  · intro i q
    rw [hBpB i, avg_apply]
    simp only [_root_.smul_apply, smul_eq_mul]
  · intro p q
    have h1 : avg (fun ω => m ω p * l ω q) =
        ∑' j, z j p * w j q + ∑ k, (-(N⁻¹) • pA (e k)) p * pB (e k) q :=
      hrep (NormedSpace.inclusionInDoubleDual ℝ P p) (NormedSpace.inclusionInDoubleDual ℝ Q q)
    have h2 : HasSum (fun j => z j p * w j q) (∑ i, A (uvec i) p * B (uvec i) q) :=
      hzw (NormedSpace.inclusionInDoubleDual ℝ P p) (NormedSpace.inclusionInDoubleDual ℝ Q q)
    have h3 : ∑ k, (-(N⁻¹) • pA (e k)) p * pB (e k) q =
        -avg (fun ε => pA ε p * pB ε q) := by
      have h4 : ∀ k, (-(N⁻¹) • pA (e k)) p * pB (e k) q =
          -(N⁻¹ * (pA (e k) p * pB (e k) q)) := by
        intro k
        rw [_root_.smul_apply, smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl (fun k _ => h4 k), Finset.sum_neg_distrib, ← Finset.mul_sum,
        Equiv.sum_comp e (fun ε => pA ε p * pB ε q), avg, smul_eq_mul, hN_def]
    rw [h2.tsum_eq, h3] at h1
    have h5 : avg (fun ω => l ω q * m ω p) = avg (fun ω => m ω p * l ω q) := by
      congr 1
      funext ω
      ring
    have h6 : avg (fun ε => pB ε q * pA ε p) = avg (fun ε => pA ε p * pB ε q) := by
      congr 1
      funext ε
      ring
    have h7 : ∑ i, B (uvec i) q * A (uvec i) p = ∑ i, A (uvec i) p * B (uvec i) q :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h5, h6, h7, h1]
    ring

/-- **Steps 3–4 of `exists_moments`** on abstract spaces `P, Q`. -/
theorem exists_core : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ G₀ : ℝ, 1 ≤ G₀ →
    ∀ (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q],
      HasG P G₀ → HasG Q G₀ → ∀ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ P)
        (B : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ Q), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : Nonempty Ω₀)
        (a : (Fin n → Bool) × Ω₀ → StrongDual ℝ P) (d : (Fin n → Bool) × Ω₀ → StrongDual ℝ Q),
        (∀ ω, ‖a ω‖ ≤ 2 * (G₀ + Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1)))) ∧
        (∀ ω, ‖d ω‖ ≤ 2 * (G₀ + Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1)))) ∧
        (∀ i p, avg (fun ω => rad i ω.1 * a ω p) = A (uvec i) p) ∧
        (∀ i q, avg (fun ω => rad i ω.1 * d ω q) = B (uvec i) q) ∧
        (∀ p q, avg (fun ω => d ω q * a ω p) = ∑ i, B (uvec i) q * A (uvec i) p) ∧
        (∀ (v : Fin n → ℝ) (p : P), l2Norm (fun ω => ∑ i, v i * rad i ω.1 + a ω p) ≤
          C₁ * G₀ ^ 2 * l1Norm (fun ω => ∑ i, v i * rad i ω.1 + a ω p)) ∧
        (∀ (v : Fin n → ℝ) (q : Q), l2Norm (fun ω => ∑ i, v i * rad i ω.1 + d ω q) ≤
          C₁ * G₀ ^ 2 * l1Norm (fun ω => ∑ i, v i * rad i ω.1 + d ω q)) := by
  obtain ⟨C₁, hC₁, hreg⟩ := exists_reg
  refine ⟨C₁, hC₁, ?_⟩
  intro G₀ hG₀ P Q _ _ _ _ _ _ hP hQ n A B hA hB
  obtain ⟨Ωm, _, _, pA, pB, m, l, hpA, hpB, hm, hl, hAp, hBp, hid⟩ :=
    exists_mixedRep hG₀ hP hQ A B hA hB
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1)) := ⟨_, rfl⟩
  rw [← hR] at hm hl
  rw [← hR]
  have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
  have hL : 0 < G₀ + R := by linarith
  -- step 3: the sign-mixed functions on `{±1}ⁿ × (Ω_m × Bool)`
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : (Fin n → Bool) × (Ωm × Bool) → StrongDual ℝ P,
      ∀ ω, a₀ ω = pA ω.1 + sgn ω.2.2 • m ω.2.1 := ⟨_, fun ω => rfl⟩
  have hna₀ : ∀ ω, ‖a₀ ω‖ ≤ G₀ + R := by
    intro ω
    rw [ha₀]
    refine (norm_add_le _ _).trans (add_le_add (hpA _) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
    exact hm _
  -- step 4 for `P`
  obtain ⟨Ω₂, _, _, w, hw, hw0, hregP⟩ :=
    hreg P G₀ (G₀ + R) hG₀ hL hP n (Ωm × Bool) a₀ hna₀
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) → StrongDual ℝ Q,
      ∀ ω, d₀ ω = pB ω.1 + sgn ω.2.1.2 • l ω.2.1.1 := ⟨_, fun ω => rfl⟩
  have hnd₀ : ∀ ω, ‖d₀ ω‖ ≤ G₀ + R := by
    intro ω
    rw [hd₀]
    refine (norm_add_le _ _).trans (add_le_add (hpB _) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
    exact hl _
  -- step 4 for `Q`
  obtain ⟨Ω₂', _, _, w', hw', hw'0, hregQ⟩ :=
    hreg Q G₀ (G₀ + R) hG₀ hL hQ n ((Ωm × Bool) × Ω₂) d₀ hnd₀
  have hwp : ∀ p, avg (fun ω₂ => w ω₂ p) = 0 := fun p => by
    rw [← avg_apply, hw0]
    rfl
  have hw'q : ∀ q, avg (fun ω₂ => w' ω₂ q) = 0 := fun q => by
    rw [← avg_apply, hw'0]
    rfl
  -- the final functions on `{±1}ⁿ × Ω₀`
  obtain ⟨a, ha⟩ : ∃ a : (Fin n → Bool) × (((Ωm × Bool) × Ω₂) × Ω₂') → StrongDual ℝ P,
      ∀ ω, a ω = a₀ (ω.1, ω.2.1.1) + w ω.2.1.2 := ⟨_, fun ω => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin n → Bool) × (((Ωm × Bool) × Ω₂) × Ω₂') → StrongDual ℝ Q,
      ∀ ω, d ω = d₀ (ω.1, ω.2.1) + w' ω.2.2 := ⟨_, fun ω => rfl⟩
  have ha₀p : ∀ ω p, a₀ ω p = pA ω.1 p + sgn ω.2.2 * m ω.2.1 p := by
    intro ω p
    rw [ha₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hd₀q : ∀ ω q, d₀ ω q = pB ω.1 q + sgn ω.2.1.2 * l ω.2.1.1 q := by
    intro ω q
    rw [hd₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hap : ∀ ω p, a ω p = a₀ (ω.1, ω.2.1.1) p + w ω.2.1.2 p := by
    intro ω p
    rw [ha, _root_.add_apply]
  have hdq : ∀ ω q, d ω q = d₀ (ω.1, ω.2.1) q + w' ω.2.2 q := by
    intro ω q
    rw [hd, _root_.add_apply]
  refine ⟨((Ωm × Bool) × Ω₂) × Ω₂', inferInstance, inferInstance, a, d, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro ω
    rw [ha]
    calc ‖a₀ (ω.1, ω.2.1.1) + w ω.2.1.2‖ ≤ ‖a₀ (ω.1, ω.2.1.1)‖ + ‖w ω.2.1.2‖ :=
          norm_add_le _ _
      _ ≤ (G₀ + R) + (G₀ + R) := add_le_add (hna₀ _) (hw _)
      _ = 2 * (G₀ + R) := by ring
  · intro ω
    rw [hd]
    calc ‖d₀ (ω.1, ω.2.1) + w' ω.2.2‖ ≤ ‖d₀ (ω.1, ω.2.1)‖ + ‖w' ω.2.2‖ := norm_add_le _ _
      _ ≤ (G₀ + R) + (G₀ + R) := add_le_add (hnd₀ _) (hw' _)
      _ = 2 * (G₀ + R) := by ring
  · -- first moments of `a`
    intro i p
    calc avg (fun ω => rad i ω.1 * a ω p)
        = avg (fun ω : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) =>
            rad i ω.1 * (a₀ (ω.1, ω.2.1) p + w ω.2.2 p)) := by
          refine Eq.trans ?_ (avg_drop (Y := Ω₂')
            (fun ω : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) =>
              rad i ω.1 * (a₀ (ω.1, ω.2.1) p + w ω.2.2 p)))
          congr 1
          funext ω
          rw [hap]
      _ = avg (fun ω : (Fin n → Bool) × (Ωm × Bool) => rad i ω.1 * a₀ ω p) :=
          avg_mul_add_mean_zero (fun ω => rad i ω.1) (fun ω => a₀ ω p) (fun ω₂ => w ω₂ p)
            (hwp p)
      _ = avg (fun ε => rad i ε * pA ε p) := by
          refine Eq.trans ?_
            (avg_mix_moment (fun ε => rad i ε) (fun ε => pA ε p) (fun o => m o p))
          congr 1
          funext ω
          rw [ha₀p]
      _ = A (uvec i) p := hAp i p
  · -- first moments of `d`
    intro i q
    calc avg (fun ω => rad i ω.1 * d ω q)
        = avg (fun ω : (Fin n → Bool) × (((Ωm × Bool) × Ω₂) × Ω₂') =>
            rad i ω.1 * (d₀ (ω.1, ω.2.1) q + w' ω.2.2 q)) := by
          congr 1
          funext ω
          rw [hdq]
      _ = avg (fun ω : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) => rad i ω.1 * d₀ ω q) :=
          avg_mul_add_mean_zero (fun ω => rad i ω.1) (fun ω => d₀ ω q) (fun ω₂ => w' ω₂ q)
            (hw'q q)
      _ = avg (fun ω : (Fin n → Bool) × (Ωm × Bool) =>
            rad i ω.1 * (pB ω.1 q + sgn ω.2.2 * l ω.2.1 q)) := by
          refine Eq.trans ?_ (avg_drop (Y := Ω₂)
            (fun ω : (Fin n → Bool) × (Ωm × Bool) =>
              rad i ω.1 * (pB ω.1 q + sgn ω.2.2 * l ω.2.1 q)))
          congr 1
          funext ω
          rw [hd₀q]
      _ = avg (fun ε => rad i ε * pB ε q) :=
          avg_mix_moment (fun ε => rad i ε) (fun ε => pB ε q) (fun o => l o q)
      _ = B (uvec i) q := hBp i q
  · -- the tensor identity
    intro p q
    calc avg (fun ω => d ω q * a ω p)
        = avg (fun ω : (Fin n → Bool) × (((Ωm × Bool) × Ω₂) × Ω₂') =>
            (d₀ (ω.1, ω.2.1) q + w' ω.2.2 q) * (a₀ (ω.1, ω.2.1.1) p + w ω.2.1.2 p)) := by
          congr 1
          funext ω
          rw [hdq, hap]
      _ = avg (fun ω : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) =>
            d₀ ω q * (a₀ (ω.1, ω.2.1) p + w ω.2.2 p)) :=
          avg_add_mean_zero_mul (fun ω : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) =>
            a₀ (ω.1, ω.2.1) p + w ω.2.2 p) (fun ω => d₀ ω q) (fun ω₂ => w' ω₂ q) (hw'q q)
      _ = avg (fun ω : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) =>
            (pB ω.1 q + sgn ω.2.1.2 * l ω.2.1.1 q) * (a₀ (ω.1, ω.2.1) p + w ω.2.2 p)) := by
          congr 1
          funext ω
          rw [hd₀q]
      _ = avg (fun ω : (Fin n → Bool) × (Ωm × Bool) =>
            (pB ω.1 q + sgn ω.2.2 * l ω.2.1 q) * a₀ ω p) :=
          avg_mul_add_mean_zero (fun ω : (Fin n → Bool) × (Ωm × Bool) =>
            pB ω.1 q + sgn ω.2.2 * l ω.2.1 q) (fun ω => a₀ ω p) (fun ω₂ => w ω₂ p) (hwp p)
      _ = avg (fun ω : (Fin n → Bool) × (Ωm × Bool) =>
            (pB ω.1 q + sgn ω.2.2 * l ω.2.1 q) * (pA ω.1 p + sgn ω.2.2 * m ω.2.1 p)) := by
          congr 1
          funext ω
          rw [ha₀p]
      _ = avg (fun ε => pB ε q * pA ε p) + avg (fun o => l o q * m o p) :=
          avg_mix_tensor (fun ε => pB ε q) (fun ε => pA ε p) (fun o => l o q) (fun o => m o p)
      _ = ∑ i, B (uvec i) q * A (uvec i) p := hid p q
  · -- distortion on `H + a(P)`: Lemma `reg` for `a₀`, the factor `Ω₂'` being unused
    intro v p
    set g : (Fin n → Bool) × ((Ωm × Bool) × Ω₂) → ℝ := fun ω =>
      ∑ i, v i * rad i ω.1 + (a₀ (ω.1, ω.2.1) + w ω.2.2) p with hg
    have hfun : (fun ω : (Fin n → Bool) × (((Ωm × Bool) × Ω₂) × Ω₂') =>
        ∑ i, v i * rad i ω.1 + a ω p) = fun ω => g (ω.1, ω.2.1) := by
      funext ω
      rw [ha]
    rw [hfun, l2Norm_drop g, l1Norm_drop g]
    exact hregP v p
  · -- distortion on `H + d(Q)`: Lemma `reg` for `d₀`
    intro v q
    have hfun : (fun ω : (Fin n → Bool) × (((Ωm × Bool) × Ω₂) × Ω₂') =>
        ∑ i, v i * rad i ω.1 + d ω q) = fun ω =>
          ∑ i, v i * rad i ω.1 + (d₀ (ω.1, ω.2.1) + w' ω.2.2) q := by
      funext ω
      rw [hd]
    rw [hfun]
    exact hregQ v q

end NormAttainment.Nuclear.Sim.RegAux
