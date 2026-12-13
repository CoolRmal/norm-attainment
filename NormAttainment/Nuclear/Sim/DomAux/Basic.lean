module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Lemma `dom`: finite `L₂` spaces, weak `ℓ₁` lists and finite norming sets

Helpers for `NormAttainment/Nuclear/Sim/Dom.lean` (blueprint `blueprint/Nuclear.md`, §4.2).

* Averages over a finite uniform space (`avg`) are monotone and linear, and satisfy
  Cauchy–Schwarz `𝔼 uv ≤ ‖u‖_{L₂} ‖v‖_{L₂}` (`avg_mul_le`): write `𝔼 = N⁻¹ ∑` and use the
  Cauchy–Schwarz inequality for finite sums.
* `l2Map q`: for a finite family `q : Ω → P*` the operator `x ↦ (N^{-1/2} q(ω)(x))_ω` into
  `ℓ₂ᴺ`, `N = |Ω|` (indexed through `Fintype.equivFin`). The square of its norm at `x` is
  `N⁻¹ ∑_ω q(ω)(x)² = ‖q(·)(x)‖²_{L₂}` (`norm_l2Map_apply`), so it has operator norm `≤ c` if every
  `‖q(ω)‖ ≤ c` (`norm_l2Map_le`). This identifies `x ↦ q(·)(x)` with an operator into a finite
  Hilbert space.
* Weak `ℓ₁` lists: if `∑ |p(xᵢ)| ≤ c` for all `p` in the unit ball of `P*` then
  `∑ |p(xᵢ)| ≤ c ‖p‖` for all `p` (apply the hypothesis to `p / ‖p‖`).
* `exists_half_norming`: a finite-dimensional `P` has a finite `1/2`-norming family `d_k` in the
  unit ball of `P*`: every `x` has some `k` with `‖x‖ ≤ 2 |d_k(x)|`. Cover the compact unit
  sphere by finitely many balls of radius `1/2` with centres `c` on the sphere, and take norming
  functionals `g_c` (`‖g_c‖ ≤ 1`, `g_c(c) = 1`); for `y` on the sphere in the ball around `c`,
  `g_c(y) = 1 - g_c(c - y) ≥ 1 - ‖c - y‖ > 1/2`. A zero functional is added in front so that
  the family is nonempty.
* `sum_abs_le_of_norming`: with such a family, `∑ |p(yⱼ)| ≤ 2 max_k ∑ |d_k(yⱼ)|` for `‖p‖ ≤ 1`.
  With the signs `σⱼ` of `p(yⱼ)`, `∑ |p(yⱼ)| = p(∑ σⱼ yⱼ) ≤ ‖∑ σⱼ yⱼ‖ ≤ 2 |d_k(∑ σⱼ yⱼ)|`.
* `exists_sum_norm_le`: in finite dimensions weak `ℓ₁` lists are bounded in `ℓ₁`:
  `∑ ‖xᵢ‖ ≤ 2 ∑_k ∑ᵢ |d_k(xᵢ)| ≤ 2 (K + 1)`.
* `sum_le_of_weak`: a bound `∑ g(xᵢ) ≤ M` (`M ≥ 0`) over weak `ℓ₁` lists of norm `≤ 1`, for a
  positively homogeneous `g`, gives `∑ g(yⱼ) ≤ M c` for lists of weak `ℓ₁` norm `≤ c`
  indexed by any finite type (reindex, and rescale by `c + δ` for every `δ > 0`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.DomAux

section Avg

variable {Ω : Type*} [Fintype Ω]

theorem avg_real (f : Ω → ℝ) : avg f = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω := by
  rw [avg, smul_eq_mul]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  rw [avg_real, avg_real]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => h ω) (by positivity)

theorem avg_add (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  simp only [avg_real, sum_add_distrib, mul_add]

theorem avg_const_mul (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  simp only [avg_real, ← mul_sum]
  ring

theorem avg_sum {β : Type*} (s : Finset β) (f : β → Ω → ℝ) :
    avg (fun ω => ∑ b ∈ s, f b ω) = ∑ b ∈ s, avg (f b) := by
  simp only [avg_real]
  rw [sum_comm, mul_sum]

theorem avg_le_of_le [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) : avg f ≤ c := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc avg f ≤ avg (fun _ : Ω => c) := avg_mono h
    _ = c := by
        rw [avg_real, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN,
          one_mul]

theorem avg_le_of_le_of_nonneg {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω, f ω ≤ c) :
    avg f ≤ c := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · rw [avg_real, univ_eq_empty, sum_empty, mul_zero]
    exact hc
  · exact avg_le_of_le h

/-- **Cauchy–Schwarz** for the uniform average. -/
theorem avg_mul_le (u v : Ω → ℝ) : avg (fun ω => u ω * v ω) ≤ l2Norm u * l2Norm v := by
  have hc : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := by positivity
  simp only [l2Norm, avg_real]
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
  calc (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, u ω * v ω
      ≤ (Fintype.card Ω : ℝ)⁻¹ * (√(∑ ω, u ω ^ 2) * √(∑ ω, v ω ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hc
    _ = (√((Fintype.card Ω : ℝ)⁻¹) * √((Fintype.card Ω : ℝ)⁻¹)) *
          (√(∑ ω, u ω ^ 2) * √(∑ ω, v ω ^ 2)) := by rw [Real.mul_self_sqrt hc]
    _ = √((Fintype.card Ω : ℝ)⁻¹) * √(∑ ω, u ω ^ 2) *
          (√((Fintype.card Ω : ℝ)⁻¹) * √(∑ ω, v ω ^ 2)) := by ring

theorem l2Norm_nonneg (v : Ω → ℝ) : 0 ≤ l2Norm v := Real.sqrt_nonneg _

theorem l2Norm_abs (v : Ω → ℝ) : l2Norm (fun ω => |v ω|) = l2Norm v := by
  simp only [l2Norm, sq_abs]

theorem l2Norm_le {v : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω, |v ω| ≤ c) : l2Norm v ≤ c := by
  rw [l2Norm, ← Real.sqrt_sq hc]
  refine Real.sqrt_le_sqrt (avg_le_of_le_of_nonneg (sq_nonneg c) fun ω => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h ω) 2

end Avg

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

section L2Map

variable {Ω : Type*} [Fintype Ω]

/-- The operator `x ↦ (N^{-1/2} q(ω)(x))_ω` into `ℓ₂ᴺ`, `N = |Ω|`. -/
def l2Map (q : Ω → StrongDual ℝ P) : P →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card Ω)) :=
  (EuclideanSpace.equiv (Fin (Fintype.card Ω)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t =>
      (√(Fintype.card Ω : ℝ))⁻¹ • q ((Fintype.equivFin Ω).symm t))

theorem l2Map_apply (q : Ω → StrongDual ℝ P) (x : P) (t : Fin (Fintype.card Ω)) :
    l2Map q x t = (√(Fintype.card Ω : ℝ))⁻¹ * q ((Fintype.equivFin Ω).symm t) x := rfl

theorem norm_l2Map_apply (q : Ω → StrongDual ℝ P) (x : P) :
    ‖l2Map q x‖ = l2Norm (fun ω => q ω x) := by
  rw [EuclideanSpace.norm_eq, l2Norm, avg_real]
  congr 1
  simp only [l2Map_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← mul_sum]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin Ω).symm (fun ω => q ω x ^ 2)

theorem norm_l2Map_le {q : Ω → StrongDual ℝ P} {c : ℝ} (hc : 0 ≤ c) (hq : ∀ ω, ‖q ω‖ ≤ c) :
    ‖l2Map q‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [norm_l2Map_apply]
  refine l2Norm_le (by positivity) fun ω => ?_
  calc |q ω x| = ‖q ω x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖q ω‖ * ‖x‖ := (q ω).le_opNorm x
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right (hq ω) (norm_nonneg x)

end L2Map

section Weak

/-- A weak `ℓ₁` bound on the unit ball of `P*` scales to all functionals. -/
theorem sum_abs_le_mul_norm {β : Type*} [Fintype β] {x : β → P} {c : ℝ}
    (hx : ∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ c) (p : StrongDual ℝ P) :
    ∑ i, |p (x i)| ≤ c * ‖p‖ := by
  rcases eq_or_ne ‖p‖ 0 with h0 | h0
  · obtain rfl := norm_eq_zero.1 h0
    simp
  · have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 := hx (‖p‖⁻¹ • p) (le_of_eq (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ h0]))
    simp only [smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm,
      ← mul_sum] at h1
    rwa [inv_mul_le_iff₀ hpos, mul_comm] at h1

/-- **A finite `1/2`-norming family** in the unit ball of the dual of a finite-dimensional
space. -/
theorem exists_half_norming [FiniteDimensional ℝ P] :
    ∃ (K : ℕ) (d : Fin (K + 1) → StrongDual ℝ P), (∀ k, ‖d k‖ ≤ 1) ∧
      ∀ x, ∃ k, ‖x‖ ≤ 2 * |d k x| := by
  have hdual : ∀ c : P, ∃ g : StrongDual ℝ P, ‖g‖ ≤ 1 ∧ g c = ‖c‖ := by
    intro c
    rcases eq_or_ne ‖c‖ 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨g, hg1, hgc⟩ := exists_dual_vector ℝ c h0
      exact ⟨g, hg1.le, by simpa using hgc⟩
  choose g hg1 hgc using hdual
  obtain ⟨t, hts, htf, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : P) 1) (by norm_num : (0 : ℝ) < 1 / 2)
  set s := htf.toFinset with hs
  let e := s.equivFin
  refine ⟨s.card, Fin.cons 0 (fun i => g (e.symm i)), fun k => ?_, fun x => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp only [Fin.cons_succ]
      exact hg1 _
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    set y : P := ‖x‖⁻¹ • x with hy
    have hysph : y ∈ Metric.sphere (0 : P) 1 := by
      simp [hy, norm_smul, hxn.ne']
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hcover hysph)
    have hcs : c ∈ s := htf.mem_toFinset.2 hc
    refine ⟨Fin.succ (e ⟨c, hcs⟩), ?_⟩
    simp only [Fin.cons_succ, Equiv.symm_apply_apply]
    have hc1 : ‖c‖ = 1 := by simpa using hts hc
    have hcy : ‖c - y‖ < 1 / 2 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hyc
    have hgcy : 1 / 2 ≤ g c y := by
      have h1 : g c y = g c c - g c (c - y) := by rw [map_sub]; ring
      have h2 : |g c (c - y)| ≤ ‖c - y‖ := by
        have h3 := (g c).le_opNorm (c - y)
        rw [Real.norm_eq_abs] at h3
        exact h3.trans (by nlinarith [hg1 c, norm_nonneg (c - y)])
      rw [hgc c, hc1] at h1
      have h4 := le_abs_self (g c (c - y))
      linarith
    have hgx : g c x = ‖x‖ * g c y := by
      rw [hy, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul]
    rw [hgx, abs_mul, abs_of_pos hxn, abs_of_nonneg (by linarith : (0 : ℝ) ≤ g c y)]
    nlinarith

/-- With a `1/2`-norming family, the weak `ℓ₁` norm is at most twice the maximum over the
family. -/
theorem sum_abs_le_of_norming {ι : Type*} {d : ι → StrongDual ℝ P}
    (hd : ∀ x, ∃ k, ‖x‖ ≤ 2 * |d k x|) {β : Type*} [Fintype β] (y : β → P) {T : ℝ}
    (hT : ∀ k, ∑ j, |d k (y j)| ≤ T) {p : StrongDual ℝ P} (hp : ‖p‖ ≤ 1) :
    ∑ j, |p (y j)| ≤ 2 * T := by
  classical
  set σ : β → ℝ := fun j => if 0 ≤ p (y j) then 1 else -1 with hσ
  set z : P := ∑ j, σ j • y j with hz
  have hσabs : ∀ j, |σ j| = 1 := fun j => by
    simp only [hσ]
    split_ifs <;> simp
  have h1 : ∑ j, |p (y j)| = p z := by
    simp only [hz, map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [hσ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have h2 : p z ≤ ‖z‖ :=
    calc p z ≤ |p z| := le_abs_self _
      _ = ‖p z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p‖ * ‖z‖ := p.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  obtain ⟨k, hk⟩ := hd z
  have h3 : |d k z| ≤ ∑ j, |d k (y j)| := by
    simp only [hz, map_sum, map_smul, smul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [abs_mul, hσabs, one_mul]
  linarith [hT k]

/-- In finite dimensions, weak `ℓ₁` lists of norm `≤ 1` are bounded in `ℓ₁`. -/
theorem exists_sum_norm_le [FiniteDimensional ℝ P] :
    ∃ C : ℝ, ∀ (k : ℕ) (x : Fin k → P),
      (∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ 1) → ∑ i, ‖x i‖ ≤ C := by
  obtain ⟨K, d, hd1, hd⟩ := exists_half_norming (P := P)
  refine ⟨2 * (K + 1), fun k x hx => ?_⟩
  have h1 : ∀ i, ‖x i‖ ≤ 2 * ∑ j, |d j (x i)| := by
    intro i
    obtain ⟨j, hj⟩ := hd (x i)
    exact hj.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (fun j _ => abs_nonneg (d j (x i))) (mem_univ j)) (by norm_num))
  calc ∑ i, ‖x i‖ ≤ ∑ i, 2 * ∑ j, |d j (x i)| := sum_le_sum fun i _ => h1 i
    _ = 2 * ∑ j, ∑ i, |d j (x i)| := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _j : Fin (K + 1), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hx _ (hd1 j)) (by norm_num)
    _ = 2 * (K + 1) := by simp

/-- Rescaling a bound over weak `ℓ₁` lists of norm `≤ 1` to lists of weak `ℓ₁` norm `≤ c`
indexed by any finite type. -/
theorem sum_le_of_weak {g : P → ℝ} (hg : ∀ (t : ℝ) (x : P), 0 ≤ t → g (t • x) = t * g x)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (k : ℕ) (x : Fin k → P),
      (∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ 1) → ∑ i, g (x i) ≤ M)
    {β : Type*} [Fintype β] (y : β → P) {c : ℝ} (hc : 0 ≤ c)
    (hy : ∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ j, |p (y j)| ≤ c) :
    ∑ j, g (y j) ≤ M * c := by
  set e := Fintype.equivFin β
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hM1 : 0 < M + 1 := by linarith
  set c' : ℝ := c + δ / (M + 1) with hc'
  have hδ' : 0 < δ / (M + 1) := div_pos hδ hM1
  have hc'pos : 0 < c' := by linarith
  have h1 := hM (Fintype.card β) (fun i => c'⁻¹ • y (e.symm i)) (fun p hp => by
    simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc'pos, ← mul_sum]
    rw [Equiv.sum_comp e.symm (fun j => |p (y j)|), inv_mul_le_iff₀ hc'pos, mul_one]
    linarith [hy p hp])
  simp only [hg _ _ (inv_nonneg.2 hc'pos.le), ← mul_sum] at h1
  rw [Equiv.sum_comp e.symm (fun j => g (y j)), inv_mul_le_iff₀ hc'pos] at h1
  have h2 : M * (δ / (M + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hM1]
    nlinarith
  calc ∑ j, g (y j) ≤ c' * M := h1
    _ = M * c + M * (δ / (M + 1)) := by rw [hc']; ring
    _ ≤ M * c + δ := by linarith

end Weak

end NormAttainment.Nuclear.Sim.DomAux
