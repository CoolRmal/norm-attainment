module

public import NormAttainment.Nuclear.Sim.RegAux.Signs

/-!
# The final estimate of Lemma `reg`

On `Ω = {±1}ⁿ × (Ω₀ × ({±1}^{m+1} × Γ))` let `r = ξ·v + u + X` with `ξ·v = ∑ vᵢ ξᵢ`, `u` a
function of the first two coordinates and `X = ∑ⱼ σⱼ sⱼ` (fresh signs `σ`, coefficients
`sⱼ` on `Γ`). Write `‖·‖₁, ‖·‖₂` for `l1Norm, l2Norm` and `S = (∑ⱼ (𝔼|sⱼ|)²)^{1/2}`. Assume the
domination inequalities produced by the chain of Lemma `dom`:
`‖u‖₂ ≤ 128 G² 𝔼|s₀|`, `‖sⱼ‖₂ ≤ 64 G² 𝔼|sⱼ₊₁|` (`j < m`) and `‖sₘ‖₂ ≤ 𝔼|s₀|`.

*Proof.* By `Sim/RegAux/Signs.lean`, `S ≤ √3 ‖r‖₁` and `‖X‖₂² = ∑ⱼ ‖sⱼ‖₂²`. The hypotheses
give `‖X‖₂² ≤ (64G²)² ∑_{j ≥ 1} (𝔼|sⱼ|)² + (𝔼|s₀|)² ≤ (64G²)² S²` and `‖u‖₂ ≤ 128 G² S`.
Khintchine gives `‖ξ·v‖₂ = ‖v‖₂ ≤ √3 ‖ξ·v‖₁ ≤ √3 (‖r‖₁ + ‖u‖₂ + ‖X‖₂)`, hence
`‖r‖₂ ≤ √3 ‖r‖₁ + (1 + √3)(‖u‖₂ + ‖X‖₂) ≤ (√3 + 192 (3 + √3) G²) ‖r‖₁ ≤ 2¹⁰ G² ‖r‖₁`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

/-- **The final estimate of Lemma `reg`** (constant `C₁ = 2¹⁰`). -/
theorem l2Norm_le_of_chain {Ω₀ Γ : Type*} [Fintype Ω₀] [Nonempty Ω₀] [Fintype Γ] [Nonempty Γ]
    {n m : ℕ} {G : ℝ} (hG : 1 ≤ G) (v : Fin n → ℝ) (u : (Fin n → Bool) × Ω₀ → ℝ)
    (s : Fin (m + 1) → Γ → ℝ)
    (hu : l2Norm u ≤ 128 * G ^ 2 * avg (fun γ => |s 0 γ|))
    (hs : ∀ j : Fin m, l2Norm (s j.castSucc) ≤ 64 * G ^ 2 * avg (fun γ => |s j.succ γ|))
    (hlast : l2Norm (s (Fin.last m)) ≤ avg (fun γ => |s 0 γ|)) :
    l2Norm (fun ω : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) =>
        ∑ i, v i * rad i ω.1 + (u (ω.1, ω.2.1) + ∑ j, rad j ω.2.2.1 * s j ω.2.2.2)) ≤
      2 ^ 10 * G ^ 2 * l1Norm (fun ω : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) =>
        ∑ i, v i * rad i ω.1 + (u (ω.1, ω.2.1) + ∑ j, rad j ω.2.2.1 * s j ω.2.2.2)) := by
  -- the pieces
  set r : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) → ℝ := fun ω =>
    ∑ i, v i * rad i ω.1 + (u (ω.1, ω.2.1) + ∑ j, rad j ω.2.2.1 * s j ω.2.2.2) with hr
  let V : (Fin n → Bool) → ℝ := fun ε => ∑ i, rad i ε * v i
  let N : (Fin (m + 1) → Bool) × Γ → ℝ := fun q => ∑ j, rad j q.1 * s j q.2
  set ξv : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) → ℝ := fun ω => V ω.1 with hξv
  set uu : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) → ℝ :=
    fun ω => u (ω.1, ω.2.1) with huu_def
  set nz : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) → ℝ := fun ω => N ω.2.2 with hnz_def
  have hrsum : r = fun ω => ξv ω + (uu ω + nz ω) := by
    funext ω
    simp only [r, ξv, uu, nz, V, N, mul_comm (v _)]
  -- the reassociation `((ε, ω₀), q) ↦ (ε, (ω₀, q))`
  let e := Equiv.prodAssoc (Fin n → Bool) Ω₀ ((Fin (m + 1) → Bool) × Γ)
  -- norms of the pieces
  have hξ2 : l2Norm ξv = Real.sqrt (∑ i, v i ^ 2) := by
    rw [hξv, l2Norm_fst V]
    unfold l2Norm
    rw [avg_sign_sum_sq]
  have hξ1 : Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt 3 * l1Norm ξv := by
    rw [hξv, l1Norm_fst V]
    exact Round.sqrt_sum_sq_le v
  have huu : l2Norm uu = l2Norm u := by
    rw [← l2Norm_comp_equiv e uu]
    exact l2Norm_fst u
  have hnz : l2Norm nz ^ 2 = ∑ j, l2Norm (s j) ^ 2 := by
    rw [hnz_def, l2Norm_snd (fun q : Ω₀ × ((Fin (m + 1) → Bool) × Γ) => N q.2), l2Norm_snd N]
    exact l2Norm_sign_sum_sq s
  set T := ∑ j, avg (fun γ => |s j γ|) ^ 2 with hT
  have hK : Real.sqrt T ≤ Real.sqrt 3 * l1Norm r := by
    rw [← l1Norm_comp_equiv e r]
    have h := sqrt_sum_sq_avg_le_l1Norm (fun a : (Fin n → Bool) × Ω₀ => V a.1 + u a) s
    convert h using 3
    funext p
    simp only [r, e, V, Equiv.prodAssoc_apply, mul_comm (v _), add_assoc]
  -- the domination estimates
  have havg0 : ∀ j, 0 ≤ avg (fun γ => |s j γ|) := fun j => avg_nonneg' fun γ => abs_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => sq_nonneg _
  have ha0 : avg (fun γ => |s 0 γ|) ≤ Real.sqrt T := by
    refine Real.le_sqrt_of_sq_le ?_
    exact single_le_sum (f := fun j => avg (fun γ => |s j γ|) ^ 2) (fun j _ => sq_nonneg _)
      (mem_univ 0)
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG
  have hA : l2Norm uu ≤ 128 * G ^ 2 * Real.sqrt T := by
    rw [huu]
    exact hu.trans (mul_le_mul_of_nonneg_left ha0 (by positivity))
  have hB : l2Norm nz ≤ 64 * G ^ 2 * Real.sqrt T := by
    have hsq : l2Norm nz ^ 2 ≤ (64 * G ^ 2 * Real.sqrt T) ^ 2 := by
      rw [hnz, Fin.sum_univ_castSucc, mul_pow, Real.sq_sqrt hT0]
      have hT' : T = avg (fun γ => |s 0 γ|) ^ 2 +
          ∑ j : Fin m, avg (fun γ => |s j.succ γ|) ^ 2 := by
        rw [hT, Fin.sum_univ_succ]
      have h1 : ∑ j : Fin m, l2Norm (s j.castSucc) ^ 2 ≤
          ∑ j : Fin m, (64 * G ^ 2) ^ 2 * avg (fun γ => |s j.succ γ|) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (l2Norm_nonneg _) (hs j) 2
      have h2 : l2Norm (s (Fin.last m)) ^ 2 ≤ avg (fun γ => |s 0 γ|) ^ 2 :=
        pow_le_pow_left₀ (l2Norm_nonneg _) hlast 2
      rw [← mul_sum] at h1
      have h64 : 1 ≤ (64 * G ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
      have h0 : 0 ≤ avg (fun γ => |s 0 γ|) ^ 2 := sq_nonneg _
      rw [hT']
      nlinarith
    exact (pow_le_pow_iff_left₀ (l2Norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  -- the Khintchine part
  have hξ : l2Norm ξv ≤ Real.sqrt 3 * (l1Norm r + l2Norm uu + l2Norm nz) := by
    have h1 : l1Norm ξv ≤ l1Norm r + l1Norm uu + l1Norm nz := by
      have hξr : ξv = fun ω => r ω - (uu ω + nz ω) := by
        funext ω
        rw [hrsum]
        ring
      rw [hξr]
      have := l1Norm_sub_le r (fun ω => uu ω + nz ω)
      have := l1Norm_add_le uu nz
      linarith
    have h2 : l1Norm uu ≤ l2Norm uu := l1Norm_le_l2Norm _
    have h3 : l1Norm nz ≤ l2Norm nz := l1Norm_le_l2Norm _
    rw [hξ2]
    refine hξ1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    linarith
  -- the triangle inequality
  have htri : l2Norm r ≤ l2Norm ξv + l2Norm uu + l2Norm nz := by
    rw [hrsum]
    have h1 := l2Norm_add_le ξv (fun ω => uu ω + nz ω)
    have h2 := l2Norm_add_le uu nz
    linarith
  -- arithmetic
  set t := Real.sqrt 3 with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht3 : t * t = 3 := Real.mul_self_sqrt (by norm_num)
  have ht74 : t ≤ 7 / 4 := by nlinarith
  set L1 := l1Norm r
  have hL1 : 0 ≤ L1 := l1Norm_nonneg _
  set A := l2Norm uu
  set B := l2Norm nz
  set S := Real.sqrt T
  have hAB : A + B ≤ 192 * G ^ 2 * S := by linarith
  have h1 : l2Norm r ≤ t * L1 + (1 + t) * (A + B) := by
    have : t * (L1 + A + B) = t * L1 + t * A + t * B := by ring
    nlinarith
  have h2 : (1 + t) * (A + B) ≤ (1 + t) * (192 * G ^ 2 * (t * L1)) := by
    refine mul_le_mul_of_nonneg_left (hAB.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have h3 : (1 + t) * (192 * G ^ 2 * (t * L1)) = 192 * G ^ 2 * (t + 3) * L1 := by
    have : (1 + t) * (192 * G ^ 2 * (t * L1)) = 192 * G ^ 2 * (t + t * t) * L1 := by ring
    rw [this, ht3]
  have h4 : t * L1 + 192 * G ^ 2 * (t + 3) * L1 ≤ 2 ^ 10 * G ^ 2 * L1 := by
    have hc : t + 192 * G ^ 2 * (t + 3) ≤ 2 ^ 10 * G ^ 2 := by
      have : G ^ 2 * t ≤ G ^ 2 * (7 / 4) := mul_le_mul_of_nonneg_left ht74 (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_right hc hL1
    nlinarith
  linarith

end NormAttainment.Nuclear.Sim.RegAux
