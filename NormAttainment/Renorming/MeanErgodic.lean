module

public import NormAttainment.Renorming.Norms.Dual

/-!
# The mean ergodic theorem and the case `‖T‖ = |λ|`

Let `S` be a power-bounded operator (`‖S ^ k‖ ≤ C`) on a separable reflexive space. Its Cesàro
means `A_n = (n + 1)⁻¹ ∑_{k ≤ n} S ^ k` converge strongly; the limit of `A_n x` is a fixed vector
of `S` (`exists_fixed_tendsto_cesaro`). The proof is the classical one: bounded weak cluster
points of `A_n x` are fixed, `x - A_n x` lies in the range of `1 - S`, a closed subspace is weakly
closed, and `A_n y → 0` on the closure of the range of `1 - S`.

Consequences used in Section 3 of the draft:

* `exists_fixed_of_isCompactOperator`: if moreover `S - 1` is compact and the space carries the
  tensor `z` of `HasScalarTrace`, then `S` has a nonzero fixed vector: `A_n - 1` is compact, so
  `z (A_n) = 1`; `z (A_n) → z (P)` for the strong limit `P` of `A_n` because `z` is a norm limit of
  finite sums of `ev x f` and `sup ‖A_n‖ < ∞`; hence `z (P) = 1` and `P ≠ 0`.
* `exists_eigenvector_of_opNorm_le`: if `T = c I + K` with `K` compact, `c ≠ 0` and
  `‖T‖_N ≤ ‖c‖` for an equivalent norm `N`, then `T x = c x` for some `x ≠ 0`.
* `norm_le_opNorm`: `‖c‖ ≤ ‖c I + K‖_N` on an infinite-dimensional separable reflexive space
  (test on a normalized weakly null sequence).
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The Cesàro means `A_n = (n + 1)⁻¹ ∑_{k ≤ n} S ^ k`. -/
def cesaro (S : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  ((n : 𝕜) + 1)⁻¹ • ∑ k ∈ range (n + 1), S ^ k

/-- An auxiliary operator with `1 - A_n = (1 - S) W_n`. -/
def cesaroAux (S : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  ((n : 𝕜) + 1)⁻¹ • ∑ k ∈ range (n + 1), ∑ j ∈ range k, S ^ j

variable {S : X →L[𝕜] X}

theorem natCast_add_one_ne_zero (n : ℕ) : ((n : 𝕜) + 1) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

theorem one_sub_cesaro (n : ℕ) : 1 - cesaro S n = (1 - S) * cesaroAux S n := by
  rw [cesaroAux, mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_neg_geom_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, cesaro]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_add, Nat.cast_one, inv_smul_smul₀
    (natCast_add_one_ne_zero n)]

theorem one_sub_mul_cesaro (n : ℕ) :
    (1 - S) * cesaro S n = ((n : 𝕜) + 1)⁻¹ • (1 - S ^ (n + 1)) := by
  rw [cesaro, mul_smul_comm, mul_neg_geom_sum]

theorem cesaro_mul_one_sub (n : ℕ) :
    cesaro S n * (1 - S) = ((n : 𝕜) + 1)⁻¹ • (1 - S ^ (n + 1)) := by
  rw [cesaro, smul_mul_assoc, geom_sum_mul_neg]

theorem norm_cesaro_le {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (n : ℕ) : ‖cesaro S n‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  rw [cesaro, norm_smul, norm_inv]
  have h1 : ‖∑ k ∈ range (n + 1), S ^ k‖ ≤ (n + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hS k).trans ?_
    simp
  have h2 : ‖((n : 𝕜) + 1)‖ = n + 1 := by
    rw [show ((n : 𝕜) + 1) = ((n + 1 : ℕ) : 𝕜) by push_cast; ring, RCLike.norm_natCast]
    push_cast; ring
  rw [h2]
  have h3 : (0 : ℝ) < n + 1 := by positivity
  rw [inv_mul_le_iff₀ h3]
  exact h1

theorem cesaro_apply_of_fixed {x : X} (hx : S x = x) (n : ℕ) : cesaro S n x = x := by
  have hk : ∀ k : ℕ, (S ^ k) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ContinuousLinearMap.mul_apply, hx, ih]
  rw [cesaro, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  simp_rw [hk]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_add,
    Nat.cast_one, inv_smul_smul₀ (natCast_add_one_ne_zero n)]

theorem tendsto_inv_natCast_add_one_smul {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (y : X) :
    Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹ • (y - (S ^ (n + 1)) y)) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, ‖y - (S ^ (n + 1)) y‖ ≤ ‖y‖ + C * ‖y‖ := fun n =>
    (norm_sub_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _))))
  have h0 : Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)
    simpa [one_div] using this
  exact h0.zero_smul_isBoundedUnder_le ⟨‖y‖ + C * ‖y‖, eventually_map.2 (Eventually.of_forall hb)⟩

theorem tendsto_cesaro_one_sub {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (y : X) :
    Tendsto (fun n => cesaro S n ((1 - S) y)) atTop (𝓝 0) := by
  have : ∀ n, cesaro S n ((1 - S) y) = ((n : 𝕜) + 1)⁻¹ • (y - (S ^ (n + 1)) y) := fun n => by
    rw [← ContinuousLinearMap.mul_apply, cesaro_mul_one_sub]
    simp
  simp_rw [this]
  exact tendsto_inv_natCast_add_one_smul hS y

theorem tendsto_cesaro_of_mem_closure {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) {w : X}
    (hw : w ∈ (LinearMap.range (((1 : X →L[𝕜] X) - S : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure) :
    Tendsto (fun n => cesaro S n w) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hw
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, hwv⟩ := hw (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_cesaro_one_sub hS y) (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 : ‖cesaro S n (w - (1 - S) y)‖ ≤ C * ‖w - (1 - S) y‖ :=
    ((cesaro S n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_cesaro_le hS n)
      (norm_nonneg _))
  rw [dist_eq_norm] at hwv
  have h3 : C * ‖w - (1 - S) y‖ ≤ C * (ε / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hwv.le hC
  have h4 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖cesaro S n w‖ = ‖cesaro S n (w - (1 - S) y) + cesaro S n ((1 - S) y)‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖cesaro S n (w - (1 - S) y)‖ + ‖cesaro S n ((1 - S) y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        have := h2.trans (h3.trans h4)
        linarith
    _ = ε := by ring

/-- **Mean ergodic theorem** (reflexive, separable case). -/
theorem exists_fixed_tendsto_cesaro [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (x : X) :
    ∃ y, S y = y ∧ Tendsto (fun n => cesaro S n x) atTop (𝓝 y) := by
  have hb : ∀ n, ‖cesaro S n x‖ ≤ C * ‖x‖ := fun n =>
    ((cesaro S n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_cesaro_le hS n)
      (norm_nonneg _))
  obtain ⟨φ, y, hφ, hy, -⟩ := exists_weakTendsto_subseq hX hb
  -- the weak limit is fixed
  have hfix : S y = y := by
    have h1 : WeakTendsto 𝕜 (fun n => ((1 : X →L[𝕜] X) - S) (cesaro S (φ n) x))
        (((1 : X →L[𝕜] X) - S) y) :=
      WeakTendsto.map ((1 : X →L[𝕜] X) - S) hy
    have h2 : Tendsto (fun n => ((1 : X →L[𝕜] X) - S) (cesaro S (φ n) x)) atTop (𝓝 0) := by
      have : ∀ n, ((1 : X →L[𝕜] X) - S) (cesaro S n x) =
          ((n : 𝕜) + 1)⁻¹ • (x - (S ^ (n + 1)) x) := by
        intro n
        rw [← ContinuousLinearMap.mul_apply, one_sub_mul_cesaro]
        simp
      simp_rw [this]
      exact (tendsto_inv_natCast_add_one_smul hS x).comp hφ.tendsto_atTop
    have h3 := h1.unique (weakTendsto_of_tendsto h2)
    have : y - S y = 0 := by simpa using h3
    exact (sub_eq_zero.1 this).symm
  -- the difference lies in the closure of the range of `1 - S`
  set F := (LinearMap.range (((1 : X →L[𝕜] X) - S : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure with hF
  have hxy : x - y ∈ F := by
    refine Submodule.mem_of_weakTendsto F (Submodule.isClosed_topologicalClosure _)
      (u := fun n => x - cesaro S (φ n) x) (fun n => ?_) ((WeakTendsto.const x).sub hy)
    refine Submodule.le_topologicalClosure _ ⟨cesaroAux S (φ n) x, ?_⟩
    show ((1 : X →L[𝕜] X) - S) (cesaroAux S (φ n) x) = x - cesaro S (φ n) x
    rw [← ContinuousLinearMap.mul_apply, ← one_sub_cesaro]
    rfl
  refine ⟨y, hfix, ?_⟩
  have h := tendsto_cesaro_of_mem_closure hS hxy
  have : ∀ n, cesaro S n x = y + cesaro S n (x - y) := fun n => by
    rw [map_sub, cesaro_apply_of_fixed hfix]
    abel
  simp_rw [this]
  simpa using tendsto_const_nhds.add h

/-- Elements of `projTensor` are continuous for bounded strong convergence of operators. -/
theorem tendsto_apply_of_mem_projTensor {A : ℕ → X →L[𝕜] X} {P : X →L[𝕜] X} {C : ℝ}
    (hA : ∀ n, ‖A n‖ ≤ C) (hAP : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x)))
    {w : StrongDual 𝕜 (X →L[𝕜] X)} (hw : w ∈ projTensor 𝕜 X) :
    Tendsto (fun n => w (A n)) atTop (𝓝 (w P)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  let V : Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
    { carrier := {w | Tendsto (fun n => w (A n)) atTop (𝓝 (w P))}
      add_mem' := fun {a b} ha hb => by
        simpa only [Set.mem_setOf_eq, ContinuousLinearMap.add_apply] using
          (show Tendsto _ _ _ from ha).add (show Tendsto _ _ _ from hb)
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simpa only [Set.mem_setOf_eq, ContinuousLinearMap.smul_apply, smul_eq_mul] using
          (show Tendsto _ _ _ from ha).const_mul c }
  have hV : IsClosed (V : Set (StrongDual 𝕜 (X →L[𝕜] X))) := by
    have heq : Equicontinuous (fun n (w : StrongDual 𝕜 (X →L[𝕜] X)) => w (A n)) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun t => C * t) ?_
        (fun n (w : StrongDual 𝕜 (X →L[𝕜] X)) => w (A n)) ?_
      · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C
      · intro a b n
        calc dist (a (A n)) (b (A n)) = ‖(a - b) (A n)‖ := by rw [dist_eq_norm]; rfl
          _ ≤ ‖a - b‖ * ‖A n‖ := (a - b).le_opNorm _
          _ ≤ ‖a - b‖ * C := mul_le_mul_of_nonneg_left (hA n) (a - b).opNorm_nonneg
          _ = C * dist a b := by rw [mul_comm]; congr 1; exact (dist_eq_norm a b).symm
    exact Equicontinuous.isClosed_setOfPred_tendsto heq
      ((ContinuousLinearMap.apply 𝕜 𝕜 P).continuous)
  have hle : projTensor 𝕜 X ≤ V := by
    refine Submodule.topologicalClosure_minimal _ ?_ hV
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, f⟩, rfl⟩
    show Tendsto (fun n => f (A n x)) atTop (𝓝 (f (P x)))
    exact (f.continuous.tendsto _).comp (hAP x)
  exact hle hw

theorem isCompactOperator_cesaro_sub_one {S : X →L[𝕜] X}
    (hS : IsCompactOperator ((S - 1 : X →L[𝕜] X))) (n : ℕ) :
    IsCompactOperator ((cesaro S n - 1 : X →L[𝕜] X)) := by
  have : cesaro S n - 1 = (S - 1) * cesaroAux S n := by
    rw [← neg_sub, one_sub_cesaro, ← neg_mul, neg_sub]
  rw [this]
  exact hS.comp_clm _

/-- A power-bounded operator `S` with `S - 1` compact on a separable reflexive Banach space
carrying the tensor `z` of `HasScalarTrace` has a nonzero fixed vector. -/
theorem exists_fixed_of_isCompactOperator [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) {S : X →L[𝕜] X} {C : ℝ}
    (hS : ∀ k, ‖S ^ k‖ ≤ C) (hSK : IsCompactOperator ((S - 1 : X →L[𝕜] X))) :
    ∃ x, x ≠ 0 ∧ S x = x := by
  choose P hPfix hP using exists_fixed_tendsto_cesaro hX hS
  have hlim : Tendsto (fun n x => cesaro S n x) atTop (𝓝 P) := tendsto_pi_nhds.2 hP
  let Pl : X →L[𝕜] X := continuousLinearMapOfTendsto (fun n => cesaro S n) hlim
  have hPl : ∀ x, Pl x = P x := fun x => rfl
  obtain ⟨z, hzmem, hz1, hzK⟩ := hz
  have hzA : ∀ n, z (cesaro S n) = 1 := by
    intro n
    have h1 := hzK _ (isCompactOperator_cesaro_sub_one hSK n)
    rw [map_sub] at h1
    have h2 : z 1 = 1 := hz1
    rw [h2, sub_eq_zero] at h1
    exact h1
  have hzP : z Pl = 1 := by
    have h := tendsto_apply_of_mem_projTensor (norm_cesaro_le hS)
      (P := Pl) (fun x => by rw [hPl]; exact hP x) hzmem
    simp_rw [hzA] at h
    exact tendsto_nhds_unique tendsto_const_nhds h |>.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Pl x₀ ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have : Pl = 0 := ContinuousLinearMap.ext h
    rw [this, map_zero] at hzP
    exact zero_ne_one hzP
  exact ⟨Pl x₀, hx₀, hPfix x₀⟩

/-- **The case `‖T‖_N = |λ|`.** If `T = c I + K` with `K` compact, `c ≠ 0` and `‖T‖_N ≤ ‖c‖`,
then `c` is an eigenvalue of `T`. -/
theorem exists_eigenvector_of_opNorm_le [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X) {c : 𝕜} (hc : c ≠ 0)
    {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ ‖c‖) :
    ∃ x, x ≠ 0 ∧ (c • ContinuousLinearMap.id 𝕜 X + K) x = c • x := by
  set S : X →L[𝕜] X := c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) with hSdef
  have hS1 : N.opNorm S ≤ 1 := by
    rw [hSdef, EquivNorm.opNorm_smul, norm_inv]
    calc ‖c‖⁻¹ * N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ ‖c‖⁻¹ * ‖c‖ :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 (norm_nonneg c))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)
  have hpow : ∀ k, ‖S ^ k‖ ≤ N.upper * N.lower⁻¹ * 1 := fun k =>
    (N.norm_le_opNorm_mul _).trans (mul_le_mul_of_nonneg_left (N.opNorm_pow_le_one hS1 k)
      (by have := N.upper_pos; have := N.lower_pos; positivity))
  have hSK : IsCompactOperator ((S - 1 : X →L[𝕜] X)) := by
    have : S - 1 = c⁻¹ • K := by
      rw [hSdef, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
      ext x
      simp
    rw [this]
    exact hK.smul c⁻¹
  obtain ⟨x, hx, hSx⟩ := exists_fixed_of_isCompactOperator hX hz hpow hSK
  refine ⟨x, hx, ?_⟩
  have : c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) x = x := hSx
  calc (c • ContinuousLinearMap.id 𝕜 X + K) x
      = c • (c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) x) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • x := by rw [this]

/-- `‖c‖ ≤ ‖c I + K‖_N` for compact `K` on an infinite-dimensional separable reflexive space. -/
theorem norm_le_opNorm [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNorm 𝕜 X) (c : 𝕜) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) : ‖c‖ ≤ N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) := by
  obtain ⟨u, hu1, hu0⟩ := exists_unit_weakTendsto_zero hX hinf
  have hNu : ∀ n, N.lower ≤ N (u n) := fun n => by
    simpa [hu1 n] using N.lower_mul_le (u n)
  have hNpos : ∀ n, 0 < N (u n) := fun n => lt_of_lt_of_le N.lower_pos (hNu n)
  set v : ℕ → X := fun n => (((N (u n))⁻¹ : ℝ) : 𝕜) • u n with hv
  have hNv : ∀ n, N (v n) = 1 := fun n => by
    rw [hv, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n)),
      inv_mul_cancel₀ (hNpos n).ne']
  have hv0 : WeakTendsto 𝕜 v 0 := by
    refine hu0.smul_zero_of_bounded (A := N.lower⁻¹) fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n))]
    exact inv_anti₀ N.lower_pos (hNu n)
  have hKv : Tendsto (fun n => N (K (v n))) atTop (𝓝 0) := by
    have := tendsto_of_isCompactOperator_of_weakTendsto hK hv0
    rw [map_zero] at this
    exact N.tendsto_zero_of_tendsto_zero this
  have hle : ∀ n, ‖c‖ - N (K (v n)) ≤ N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) := by
    intro n
    have h1 := N.le_opNorm (c • ContinuousLinearMap.id 𝕜 X + K) (v n)
    rw [hNv, mul_one] at h1
    have h2 : (c • ContinuousLinearMap.id 𝕜 X + K) (v n) = c • v n + K (v n) := by simp
    have h3 := N.abs_sub_le (c • v n + K (v n)) (c • v n)
    rw [add_sub_cancel_left, map_smul_eq_mul, hNv, mul_one] at h3
    have h4 := (abs_le.1 h3).1
    rw [h2] at h1
    linarith
  have := tendsto_const_nhds (x := ‖c‖) |>.sub hKv
  rw [sub_zero] at this
  exact le_of_tendsto' this hle

end NormAttainment
