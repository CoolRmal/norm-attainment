module

public import NormAttainment.Nuclear.Sim.DomAux.Basic

/-!
# Lemma `dom`: the minimax step and the replication of atoms

Helpers for `NormAttainment/Nuclear/Sim/Dom.lean` (blueprint `blueprint/Nuclear.md`, §4.2).

* `exists_weights` (minimax by separation). Let `w : α → ℝ^ι` (`ι` finite, `α` nonempty) be
  such that every finite nonnegative combination `∑ⱼ tⱼ w(aⱼ)` has a nonnegative coordinate.
  Then there is a probability `μ` on `ι` with `⟨μ, w(a)⟩ ≥ 0` for all `a`.
  *Proof.* The open convex cone `N = {v | ∀ k, v_k < 0}` is disjoint from the convex hull `W`
  of the range of `w`, whose points are exactly such combinations with `∑ tⱼ = 1`. Separation
  (`geometric_hahn_banach_open`) gives `φ(v) = ∑ μ_k v_k` and `u` with `φ < u` on `N` and
  `φ ≥ u` on `W`. Each `μ_k ≥ 0`: otherwise `φ(-1 - T e_k) > u` for large `T`, although
  `-1 - T e_k ∈ N`. Next `u ≥ 0`: otherwise the point `u/(2(∑ μ + 1))·(1, …, 1)` of `N` has
  `φ`-value `> u`. Hence `φ(w(a)) ≥ u ≥ 0`. Finally `∑ μ > 0`: otherwise `φ = 0`, so `0 < u`
  (test `N`) and `u ≤ 0` (test `W ≠ ∅`). Normalize `μ`.
  This replaces the draft's separation on finite lists followed by compactness of the simplex:
  separating in `ℝ^ι` directly from the convex hull of all constraint vectors needs no
  compactness.
* `exists_replicate` (rational probabilities, replicated atoms). For a probability `μ` on
  `Fin K` and functionals `d_k` in the unit ball, put `n_k = ⌈K μ_k⌉`; then `K μ_k ≤ n_k` and
  `∑ n_k ≤ ∑ (K μ_k + 1) = 2K`, and some `n_k ≥ 1`. On `Ω' = Σ_k Fin n_k` (uniform) let
  `Z'(k, j) = d_k`. Then `𝔼|Z'(x)| = (∑ n_k |d_k(x)|) / ∑ n_k ≥ (∑ K μ_k |d_k(x)|) / (2K)`, i.e.
  `∑ μ_k |d_k(x)| ≤ 2 𝔼|Z'(x)|`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.DomAux

/-- A functional on `ℝ^ι` is the pairing with its values on the unit vectors. -/
theorem strongDual_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : StrongDual ℝ (ι → ℝ))
    (v : ι → ℝ) : φ v = ∑ k, φ (Pi.single k 1) * v k := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show (Pi.single k (v k) : ι → ℝ) = v k • Pi.single k 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- **Minimax by separation**: if every finite nonnegative combination of the vectors `w a`
has a nonnegative coordinate, a probability on the coordinates makes all `w a` nonnegative on
average. -/
theorem exists_weights {α ι : Type*} [Fintype ι] [Nonempty α] (w : α → ι → ℝ)
    (h : ∀ (β : Type) [Fintype β] (t : β → ℝ) (a : β → α), (∀ j, 0 ≤ t j) →
      ∃ k, 0 ≤ ∑ j, t j * w (a j) k) :
    ∃ μ : ι → ℝ, (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1 ∧ ∀ a, 0 ≤ ∑ k, μ k * w a k := by
  classical
  set N : Set (ι → ℝ) := {v | ∀ k, v k < 0} with hN
  set W : Set (ι → ℝ) := convexHull ℝ (Set.range w) with hW
  have hNeq : N = ⋂ k, {v : ι → ℝ | v k < 0} := by
    ext v
    simp [hN]
  have hNo : IsOpen N := by
    rw [hNeq]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_apply k) continuous_const
  have hNc : Convex ℝ N := by
    rw [hNeq]
    exact convex_iInter fun k =>
      convex_halfSpace_lt (LinearMap.proj k : (ι → ℝ) →ₗ[ℝ] ℝ).isLinear 0
  have hdisj : Disjoint N W := by
    rw [Set.disjoint_left]
    intro v hvN hvW
    obtain ⟨β, _, t, z, ht0, -, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hvW
    choose a ha using hz
    obtain ⟨k, hk⟩ := h β t a ht0
    have hv := hvN k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← ha] at hv
    linarith
  obtain ⟨φ, u, hφN, hφW⟩ := geometric_hahn_banach_open hNc hNo (convex_convexHull ℝ _) hdisj
  set μ : ι → ℝ := fun k => φ (Pi.single k 1) with hμ
  have hφ : ∀ v, φ v = ∑ k, μ k * v k := strongDual_pi_apply φ
  have hwW : ∀ a, w a ∈ W := fun a => subset_convexHull ℝ _ (Set.mem_range_self a)
  -- the weights are nonnegative
  have hμ0 : ∀ k, 0 ≤ μ k := by
    intro k
    by_contra hk
    push Not at hk
    set T : ℝ := (|u| + |φ 1| + 1) / (-μ k) with hT
    have hT0 : 0 ≤ T := div_nonneg (by positivity) (by linarith)
    have hv : (-1 - T • (Pi.single k 1 : ι → ℝ)) ∈ N := by
      intro j
      have h0 : 0 ≤ T * (Pi.single k (1 : ℝ) : ι → ℝ) j :=
        mul_nonneg hT0 (by rw [Pi.single_apply]; split_ifs <;> norm_num)
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h1 := hφN _ hv
    rw [map_sub, map_neg, map_smul, smul_eq_mul] at h1
    have h2 : T * μ k = -(|u| + |φ 1| + 1) := by
      rw [hT, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hk.ne, mul_neg, mul_one]
    have h3 : φ (Pi.single k 1) = μ k := rfl
    rw [h3, h2] at h1
    linarith [le_abs_self u, le_abs_self (φ 1)]
  set S : ℝ := ∑ k, μ k with hS
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => hμ0 k
  -- the separating level is nonnegative
  have hu : 0 ≤ u := by
    by_contra hu
    push Not at hu
    set c : ℝ := u / (2 * (S + 1)) with hc
    have hc0 : c < 0 := div_neg_of_neg_of_pos hu (by positivity)
    have h1 := hφN (fun _ => c) (fun _ => hc0)
    rw [hφ, ← sum_mul, ← hS] at h1
    have h2 : S * c - u / 2 = -u / (2 * (S + 1)) := by
      rw [hc]
      field_simp
      ring
    have h3 : 0 < -u / (2 * (S + 1)) := div_pos (by linarith) (by positivity)
    linarith
  have hwa : ∀ a, 0 ≤ ∑ k, μ k * w a k := by
    intro a
    have := hφW (w a) (hwW a)
    rw [hφ] at this
    linarith
  -- the total weight is positive
  have hSpos : 0 < S := by
    rcases hS0.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hμz : ∀ k, μ k = 0 := fun k =>
        (sum_eq_zero_iff_of_nonneg (fun k _ => hμ0 k)).1 hzero.symm k (mem_univ k)
      obtain ⟨a⟩ := ‹Nonempty α›
      have h1 := hφW (w a) (hwW a)
      have h2 := hφN (fun _ => -1) (fun _ => by norm_num)
      rw [hφ] at h1 h2
      simp only [hμz, zero_mul, sum_const_zero] at h1 h2
      linarith
  refine ⟨fun k => μ k / S, fun k => div_nonneg (hμ0 k) hSpos.le, ?_, fun a => ?_⟩
  · rw [← sum_div, ← hS, div_self hSpos.ne']
  · simp only [div_mul_eq_mul_div, ← sum_div]
    exact div_nonneg (hwa a) hSpos.le

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Replication of atoms**: a probability on finitely many functionals of norm `≤ 1` is
dominated, up to the factor `2`, by the uniform law on a finite family of them. -/
theorem exists_replicate {K : ℕ} (d : Fin K → StrongDual ℝ P) (hd : ∀ k, ‖d k‖ ≤ 1)
    (μ : Fin K → ℝ) (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k = 1) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Z' : Ω' → StrongDual ℝ P),
      (∀ ω', ‖Z' ω'‖ ≤ 1) ∧ ∀ x, ∑ k, μ k * |d k x| ≤ 2 * l1Norm (fun ω' => Z' ω' x) := by
  set n : Fin K → ℕ := fun k => ⌈(K : ℝ) * μ k⌉₊ with hn
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < μ k := by
    by_contra hcon
    push Not at hcon
    have : ∑ k, μ k ≤ 0 := sum_nonpos fun k _ => hcon k
    linarith
  have hK : (0 : ℝ) < K := by
    have : 0 < K := Fin.pos k₀
    exact_mod_cast this
  have hn₀ : 0 < n k₀ := Nat.ceil_pos.2 (mul_pos hK hk₀)
  refine ⟨Σ k : Fin K, Fin (n k), inferInstance, ⟨⟨k₀, ⟨0, hn₀⟩⟩⟩, fun ω' => d ω'.1,
    fun ω' => hd _, fun x => ?_⟩
  have hcard : (Fintype.card (Σ k : Fin K, Fin (n k)) : ℝ) = ∑ k, (n k : ℝ) := by
    simp
  have hsum : ∑ ω' : (Σ k : Fin K, Fin (n k)), |d ω'.1 x| = ∑ k, (n k : ℝ) * |d k x| := by
    rw [Fintype.sum_sigma]
    simp
  have hnge : ∀ k, (K : ℝ) * μ k ≤ n k := fun k => Nat.le_ceil _
  have hnle : ∑ k, (n k : ℝ) ≤ 2 * K := by
    calc ∑ k, (n k : ℝ) ≤ ∑ k, ((K : ℝ) * μ k + 1) :=
          sum_le_sum fun k _ => (Nat.ceil_lt_add_one (mul_nonneg hK.le (hμ0 k))).le
      _ = 2 * K := by
          rw [sum_add_distrib, ← mul_sum, hμ1]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
  have hNpos : 0 < ∑ k, (n k : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hn₀)
      (single_le_sum (fun k _ => Nat.cast_nonneg (n k)) (mem_univ k₀))
  have hA0 : 0 ≤ ∑ k, μ k * |d k x| := sum_nonneg fun k _ => mul_nonneg (hμ0 k) (abs_nonneg _)
  rw [l1Norm, DomAux.avg_real, hcard, hsum, ← div_eq_inv_mul, mul_div_assoc', le_div_iff₀ hNpos]
  calc (∑ k, μ k * |d k x|) * ∑ k, (n k : ℝ) ≤ (∑ k, μ k * |d k x|) * (2 * K) :=
        mul_le_mul_of_nonneg_left hnle hA0
    _ = 2 * ∑ k, ((K : ℝ) * μ k) * |d k x| := by
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ 2 * ∑ k, (n k : ℝ) * |d k x| :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hnge k) (abs_nonneg _))
          (by norm_num)

end NormAttainment.Nuclear.Sim.DomAux
