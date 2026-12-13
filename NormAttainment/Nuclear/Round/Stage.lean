module

public import NormAttainment.Nuclear.Round.Iterate

/-!
# The first stage of a round: free and norming `ℓ₁` summands, nets, and the jobs

Blueprint `blueprint/Nuclear.md`, §5.2 (draft, Section 5, "The finite rounds"). Fix a round `m`,
finite-dimensional `E, F` with a contractive pairing `b`, and finite `(1 - 2⁻ᵐ)`-norming families
`f : Fin kE → B_{E*}`, `g : Fin kF → B_{F*}` (`exists_norming`: a finite `δ`-net of the compact
dual unit ball, and Hahn–Banach).

* **The first stage** is `Stage1 E m kF = E ⊕₁ ℓ₁({±1}ᵐ ⊕ Fin kF)` (and symmetrically for `F`):
  the atoms `ω` of the first block, of weight `2⁻ᵐ`, form the free summand `L₁({±1}ᵐ)`, and the
  atoms `j` of the second block are the norming summand. For `x = (x', x'')`, `y = (y', y'')` the
  new pairing (`pairing1`) is `b(x', y') + ∑ⱼ x''(j) g_j(y') + ∑ⱼ f_j(x') y''(j)`. It is
  contractive, being at most `‖x'‖‖y'‖ + ‖x''‖‖y'‖ + ‖x'‖‖y''‖ ≤ (‖x'‖ + ‖x''‖)(‖y'‖ + ‖y''‖)`,
  and the free summands pair to `0` with everything.
* **The free map** `freeMap : ℓ₂ᵐ → L₁({±1}ᵐ)`, `eᵢ ↦ εᵢ`, has `‖freeMap h‖ = 𝔼|∑ hᵢ εᵢ|`, which
  lies between `‖h‖/√3` and `‖h‖` by Khintchine's inequality, and `‖freeMap e₀‖ = 1`.
* **Nets.** The annihilating pairs of contractions `ℓ₂ⁿ → E, F` form a compact set (closed and
  bounded in a finite-dimensional space), so it has a finite `r`-net with centres in the set.
* **The jobs** of a centre `(U, V)` (`n ≤ m`) are the four pairs `U_± = (U ± J)/2`,
  `V_± = (V ± K)/2`, where `J, K` are the free maps on the first `n` signs (`padMap` pads `ℓ₂ⁿ`
  into `ℓ₂ᵐ`). Since the first stage is an `ℓ₁` sum, `‖U_± h‖ = (‖U h‖ + ‖J h‖)/2`, which lies
  between `‖h‖/(2√3) ≥ ‖h‖/4` and `‖h‖`; the pairing of `U_±` with `V_±` is `b(U, V)/4 = 0`.
  Thus every job satisfies the hypotheses of Proposition `sim` (`jobHyp_halfU`), and
  `U_+ + U_- = U` (`halfU_add`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Round

/-! ### Finite `ℓ₁` spaces and `ℓ₂ⁿ` -/

/-- `ℓ₁` over a finite type. -/
abbrev L1 (T : Type) : Type := PiLp 1 (fun _ : T => ℝ)

theorem norm_L1 {T : Type} [Fintype T] (v : L1 T) : ‖v‖ = ∑ t, |v t| := by
  rw [PiLp.norm_eq_of_L1]; simp

theorem sum_abs_inr_le {A T : Type} [Fintype A] [Fintype T] (v : L1 (A ⊕ T)) :
    ∑ j, |v (Sum.inr j)| ≤ ‖v‖ := by
  rw [norm_L1, Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem norm_euclidean {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    ‖h‖ = Real.sqrt (∑ i, h i ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp

theorem sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem abs_sgn (σ : Bool) : |sgn σ| = 1 := by cases σ <;> simp [sgn]

/-! ### Padding `ℓ₂ⁿ → ℓ₂ᵐ` -/

/-- Padding by zeros, `ℓ₂ⁿ → ℓ₂ᵐ` (an isometry when `n ≤ m`). -/
def padMap (n m : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => WithLp.toLp 2 (fun j => if hj : (j : ℕ) < n then h ⟨j, hj⟩ else 0)
      map_add' := fun h h' => by
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c h => by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem padMap_apply {n m : ℕ} (h : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    padMap n m h j = if hj : (j : ℕ) < n then h ⟨j, hj⟩ else 0 := rfl

theorem norm_padMap {n m : ℕ} (hnm : n ≤ m) (h : EuclideanSpace ℝ (Fin n)) :
    ‖padMap n m h‖ = ‖h‖ := by
  rw [norm_euclidean, norm_euclidean]
  congr 1
  symm
  refine Fintype.sum_of_injective (Fin.castLE hnm) (Fin.castLE_injective hnm) _ _ ?_ ?_
  · intro j hj
    have hjn : ¬ (j : ℕ) < n := fun hjn => hj ⟨⟨j, hjn⟩, rfl⟩
    simp [padMap_apply, hjn]
  · intro i
    simp [padMap_apply]

/-! ### The free summand `L₁({±1}ᵐ)` -/

section Free

variable (m : ℕ) (T : Type) [Fintype T]

/-- The `i`-th coordinate sign of the free summand `L₁({±1}ᵐ)`, inside `ℓ₁({±1}ᵐ ⊕ T)` (the atoms
of `L₁` carry the weight `2⁻ᵐ`). -/
def freeVec (i : Fin m) : L1 ((Fin m → Bool) ⊕ T) :=
  WithLp.toLp 1 (Sum.elim (fun ω => (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * rad i ω) 0)

/-- The free map `ℓ₂ᵐ → L₁({±1}ᵐ)`, `eᵢ ↦ εᵢ`. -/
def freeMap : EuclideanSpace ℝ (Fin m) →L[ℝ] L1 ((Fin m → Bool) ⊕ T) :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight (freeVec m T i)

variable {m T}

theorem freeMap_inl (h : EuclideanSpace ℝ (Fin m)) (ω : Fin m → Bool) :
    freeMap m T h (Sum.inl ω) =
      (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ i, rad i ω * h i := by
  simp [freeMap, freeVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem freeMap_inr (h : EuclideanSpace ℝ (Fin m)) (j : T) : freeMap m T h (Sum.inr j) = 0 := by
  simp [freeMap, freeVec]

theorem norm_freeMap (h : EuclideanSpace ℝ (Fin m)) :
    ‖freeMap m T h‖ = avg (fun ω : Fin m → Bool => |∑ i, rad i ω * h i|) := by
  rw [norm_L1, Fintype.sum_sum_type]
  simp only [freeMap_inl, freeMap_inr, abs_zero, Finset.sum_const_zero, add_zero, abs_mul,
    abs_inv, Nat.abs_cast]
  simp [avg, Finset.mul_sum]

theorem norm_freeMap_le (h : EuclideanSpace ℝ (Fin m)) : ‖freeMap m T h‖ ≤ ‖h‖ := by
  rw [norm_freeMap, norm_euclidean]
  exact avg_abs_le_sqrt _

theorem le_norm_freeMap (h : EuclideanSpace ℝ (Fin m)) :
    ‖h‖ / Real.sqrt 3 ≤ ‖freeMap m T h‖ := by
  rw [norm_freeMap, norm_euclidean, div_le_iff₀ (by positivity), mul_comm]
  exact sqrt_sum_sq_le _

theorem norm_freeMap_uvec (hm : 0 < m) : ‖freeMap m T (uvec ⟨0, hm⟩)‖ = 1 := by
  rw [norm_freeMap]
  have : ∀ ω : Fin m → Bool,
      |∑ i, rad i ω * (uvec ⟨0, hm⟩ : EuclideanSpace ℝ (Fin m)) i| = 1 := by
    intro ω
    simp [uvec, rad, sgn]
    split_ifs <;> simp
  simp only [this]
  simp [avg]

end Free

/-! ### Finite norming sets -/

/-- A finite `(1 - δ)`-norming family of functionals of norm at most one. -/
theorem exists_norming (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (f : Fin k → StrongDual ℝ E), (∀ j, ‖f j‖ ≤ 1) ∧
      ∀ x, ∃ j, (1 - δ) * ‖x‖ ≤ f j x := by
  obtain ⟨t, htB, htfin, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : StrongDual ℝ E) 1) hδ
  obtain ⟨s, rfl⟩ := htfin.exists_finset_coe
  refine ⟨s.card, fun j => (s.equivFin.symm j : StrongDual ℝ E), fun j => ?_, fun x => ?_⟩
  · have := htB (s.equivFin.symm j).2
    simpa using this
  · obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℝ x
    have hφB : φ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by simpa using hφ
    obtain ⟨ψ, hψs, hψ⟩ := Set.mem_iUnion₂.1 (hcover hφB)
    refine ⟨s.equivFin ⟨ψ, hψs⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 : ‖φ - ψ‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hψ
    have h2 : ‖(φ - ψ) x‖ ≤ ‖φ - ψ‖ * ‖x‖ := (φ - ψ).le_opNorm x
    have h3 : φ x = ‖x‖ := by simpa using hφx
    rw [sub_apply, Real.norm_eq_abs] at h2
    have h4 : ‖φ - ψ‖ * ‖x‖ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg x)
    have h5 := (abs_le.1 h2).2
    nlinarith

/-! ### Finite nets of annihilating pairs of contractions -/

section Net

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The annihilating pairs of contractions `ℓ₂ⁿ → E, F`. -/
def pairSet (b : E →L[ℝ] F →L[ℝ] ℝ) (n : ℕ) :
    Set ((EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F)) :=
  {c | ‖c.1‖ ≤ 1 ∧ ‖c.2‖ ≤ 1 ∧ ∀ i j, b (c.1 (uvec i)) (c.2 (uvec j)) = 0}

theorem isCompact_pairSet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (b : E →L[ℝ] F →L[ℝ] ℝ) (n : ℕ) : IsCompact (pairSet b n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {c : (EuclideanSpace ℝ (Fin n) →L[ℝ] E) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] F) | ‖c.1‖ ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {c : (EuclideanSpace ℝ (Fin n) →L[ℝ] E) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] F) | ‖c.2‖ ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {c : (EuclideanSpace ℝ (Fin n) →L[ℝ] E) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] F) | ∀ i j, b (c.1 (uvec i)) (c.2 (uvec j)) = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun c hc => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hc.1 hc.2.1

/-- A finite `r`-net, with centres in the set, of the annihilating pairs of contractions. -/
theorem exists_net [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (b : E →L[ℝ] F →L[ℝ] ℝ)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset ((EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F)),
      (∀ c ∈ t, c ∈ pairSet b n) ∧
      ∀ c ∈ pairSet b n, ∃ c₀ ∈ t, ‖c.1 - c₀.1‖ < r ∧ ‖c.2 - c₀.2‖ < r := by
  obtain ⟨t, hts, htfin, hcover⟩ := finite_cover_balls_of_compact (isCompact_pairSet b n) hr
  refine ⟨htfin.toFinset, fun c hc => hts (htfin.mem_toFinset.1 hc), fun c hc => ?_⟩
  obtain ⟨c₀, hc₀, hcc₀⟩ := Set.mem_iUnion₂.1 (hcover hc)
  refine ⟨c₀, htfin.mem_toFinset.2 hc₀, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hcc₀
  exact hcc₀

end Net

/-! ### The first stage and its pairing -/

section Pairing

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable (E) in
/-- The first stage over `E`: the `ℓ₁` sum `E ⊕₁ ℓ₁({±1}ᵐ ⊕ Fin k)`. -/
abbrev Stage1 (m k : ℕ) : Type := WithLp 1 (E × L1 ((Fin m → Bool) ⊕ Fin k))

variable (E) in
/-- The coordinate functional of the `j`-th norming atom of the first stage. -/
def coordInr (m : ℕ) {k : ℕ} (j : Fin k) : StrongDual ℝ (Stage1 E m k) :=
  (PiLp.proj (𝕜 := ℝ) 1 (fun _ => ℝ) (Sum.inr j)).comp (WithLp.sndL 1 ℝ E _)

@[simp] theorem coordInr_apply (m : ℕ) {k : ℕ} (j : Fin k) (x : Stage1 E m k) :
    coordInr E m j x = x.snd (Sum.inr j) := rfl

/-- The pairing of the first stages: the old pairing, plus the norming atoms of each side paired
with the old part of the other side through the norming functionals. -/
def pairing1 (m : ℕ) {kE kF : ℕ} (b : E →L[ℝ] F →L[ℝ] ℝ) (f : Fin kE → StrongDual ℝ E)
    (g : Fin kF → StrongDual ℝ F) : Stage1 E m kF →L[ℝ] Stage1 F m kE →L[ℝ] ℝ :=
  b.bilinearComp (WithLp.fstL 1 ℝ E (L1 ((Fin m → Bool) ⊕ Fin kF)))
      (WithLp.fstL 1 ℝ F (L1 ((Fin m → Bool) ⊕ Fin kE))) +
    ∑ j, (coordInr E m j).smulRight
      ((g j).comp (WithLp.fstL 1 ℝ F (L1 ((Fin m → Bool) ⊕ Fin kE)))) +
    ∑ j, ((f j).comp (WithLp.fstL 1 ℝ E (L1 ((Fin m → Bool) ⊕ Fin kF)))).smulRight
      (coordInr F m j)

variable {m kE kF : ℕ} {b : E →L[ℝ] F →L[ℝ] ℝ} {f : Fin kE → StrongDual ℝ E}
  {g : Fin kF → StrongDual ℝ F}

theorem pairing1_apply (x : Stage1 E m kF) (y : Stage1 F m kE) :
    pairing1 m b f g x y = b x.fst y.fst + ∑ j, x.snd (Sum.inr j) * g j y.fst +
      ∑ j, f j x.fst * y.snd (Sum.inr j) := by
  simp [pairing1]

theorem norm_pairing1_le (hb : ‖b‖ ≤ 1) (hf : ∀ j, ‖f j‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1) :
    ‖pairing1 m b f g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y => ?_
  rw [pairing1_apply, Real.norm_eq_abs, one_mul, WithLp.prod_norm_eq_of_L1,
    WithLp.prod_norm_eq_of_L1]
  have h1 : |b x.fst y.fst| ≤ ‖x.fst‖ * ‖y.fst‖ := by
    have := b.le_of_opNorm₂_le_of_le hb (le_refl ‖x.fst‖) (le_refl ‖y.fst‖)
    rw [Real.norm_eq_abs, one_mul] at this
    exact this
  have h2 : |∑ j, x.snd (Sum.inr j) * g j y.fst| ≤ ‖x.snd‖ * ‖y.fst‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |x.snd (Sum.inr j) * g j y.fst| ≤ ∑ j, |x.snd (Sum.inr j)| * ‖y.fst‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          gcongr
          have := (g j).le_of_opNorm_le (hg j) y.fst
          rwa [Real.norm_eq_abs, one_mul] at this
      _ = (∑ j, |x.snd (Sum.inr j)|) * ‖y.fst‖ := by rw [Finset.sum_mul]
      _ ≤ ‖x.snd‖ * ‖y.fst‖ := by gcongr; exact sum_abs_inr_le _
  have h3 : |∑ j, f j x.fst * y.snd (Sum.inr j)| ≤ ‖x.fst‖ * ‖y.snd‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |f j x.fst * y.snd (Sum.inr j)| ≤ ∑ j, ‖x.fst‖ * |y.snd (Sum.inr j)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          gcongr
          have := (f j).le_of_opNorm_le (hf j) x.fst
          rwa [Real.norm_eq_abs, one_mul] at this
      _ = ‖x.fst‖ * ∑ j, |y.snd (Sum.inr j)| := by rw [Finset.mul_sum]
      _ ≤ ‖x.fst‖ * ‖y.snd‖ := by gcongr; exact sum_abs_inr_le _
  have h4 : 0 ≤ ‖x.snd‖ * ‖y.snd‖ := by positivity
  calc |b x.fst y.fst + ∑ j, x.snd (Sum.inr j) * g j y.fst + ∑ j, f j x.fst * y.snd (Sum.inr j)|
      ≤ |b x.fst y.fst| + |∑ j, x.snd (Sum.inr j) * g j y.fst| +
          |∑ j, f j x.fst * y.snd (Sum.inr j)| := abs_add_three _ _ _
    _ ≤ (‖x.fst‖ + ‖x.snd‖) * (‖y.fst‖ + ‖y.snd‖) := by nlinarith

end Pairing

/-! ### The arrays `U_± = (U ± J)/2` -/

section Halves

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The free map of the first stage, `ℓ₂ᵐ → L₁({±1}ᵐ) ⊆ Stage1 E m k`. -/
def stageFree (m k : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] Stage1 E m k :=
  (inrL1 E (L1 ((Fin m → Bool) ⊕ Fin k))).toContinuousLinearMap.comp (freeMap m (Fin k))

/-- The arrays `U_± = (U ± J)/2` of the round, `J` the free map on the first `n` signs. -/
def halfU (m k : ℕ) {n : ℕ} (σ : Bool) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Stage1 E m k :=
  (2 : ℝ)⁻¹ • ((inlL1 E (L1 ((Fin m → Bool) ⊕ Fin k))).toContinuousLinearMap.comp U +
    sgn σ • (stageFree E m k).comp (padMap n m))

variable {E} {m k n : ℕ}

theorem stageFree_apply (h : EuclideanSpace ℝ (Fin m)) :
    stageFree E m k h = WithLp.toLp 1 (0, freeMap m (Fin k) h) := rfl

theorem halfU_apply (σ : Bool) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (h : EuclideanSpace ℝ (Fin n)) :
    halfU E m k σ U h = WithLp.toLp 1 ((2 : ℝ)⁻¹ • U h,
      ((2 : ℝ)⁻¹ * sgn σ) • freeMap m (Fin k) (padMap n m h)) := by
  refine withLp_prod_ext ?_ ?_ <;> simp [halfU, stageFree, mul_smul]

theorem halfU_fst (σ : Bool) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (h : EuclideanSpace ℝ (Fin n)) : (halfU E m k σ U h).fst = (2 : ℝ)⁻¹ • U h := by
  simp [halfU_apply]

theorem halfU_snd_inr (σ : Bool) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (h : EuclideanSpace ℝ (Fin n)) (j : Fin k) : (halfU E m k σ U h).snd (Sum.inr j) = 0 := by
  rw [halfU_apply]
  simp [freeMap_inr]

theorem norm_halfU_apply (σ : Bool) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (h : EuclideanSpace ℝ (Fin n)) :
    ‖halfU E m k σ U h‖ = (2 : ℝ)⁻¹ * (‖U h‖ + ‖freeMap m (Fin k) (padMap n m h)‖) := by
  rw [halfU_apply, WithLp.prod_norm_eq_of_L1]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, abs_mul, abs_sgn]
  norm_num
  ring

/-- `U_+ + U_- = U`. -/
theorem halfU_add (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (h : EuclideanSpace ℝ (Fin n)) :
    halfU E m k true U h + halfU E m k false U h =
      inlL1 E (L1 ((Fin m → Bool) ⊕ Fin k)) (U h) := by
  rw [halfU_apply, halfU_apply]
  refine withLp_prod_ext ?_ ?_
  · simp only [WithLp.add_fst, WithLp.toLp_fst, inlL1_apply]
    rw [← add_smul]; norm_num
  · simp only [WithLp.add_snd, WithLp.toLp_snd, inlL1_apply, sgn]
    rw [← add_smul]; norm_num

theorem norm_halfU_le (hnm : n ≤ m) (σ : Bool) {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    (hU : ‖U‖ ≤ 1) : ‖halfU E m k σ U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
  rw [norm_halfU_apply, one_mul]
  have h1 : ‖U h‖ ≤ ‖h‖ := by simpa using U.le_of_opNorm_le hU h
  have h2 : ‖freeMap m (Fin k) (padMap n m h)‖ ≤ ‖h‖ :=
    (norm_freeMap_le _).trans (norm_padMap hnm h).le
  linarith

theorem le_norm_halfU (hnm : n ≤ m) (σ : Bool) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (h : EuclideanSpace ℝ (Fin n)) : ‖h‖ / 4 ≤ ‖halfU E m k σ U h‖ := by
  rw [norm_halfU_apply]
  have h1 : ‖h‖ / Real.sqrt 3 ≤ ‖freeMap m (Fin k) (padMap n m h)‖ := by
    simpa [norm_padMap hnm h] using le_norm_freeMap (T := Fin k) (padMap n m h)
  have h2 : ‖h‖ / 2 ≤ ‖h‖ / Real.sqrt 3 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) sqrt_three_le_two
  have h3 := norm_nonneg (U h)
  linarith

end Halves

/-! ### The jobs of the round -/

section JobList

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m kE kF : ℕ}

/-- Every job `(U_±, V_±)` of a centre `(U, V)` (`n ≤ m`) satisfies the hypotheses of
Proposition `sim` for the first-stage pairing. -/
theorem jobHyp_halfU {b : E →L[ℝ] F →L[ℝ] ℝ} {f : Fin kE → StrongDual ℝ E}
    {g : Fin kF → StrongDual ℝ F} {n : ℕ} (hnm : n ≤ m)
    {c : (EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F)}
    (hc : c ∈ pairSet b n) (σ τ : Bool) :
    JobHyp (pairing1 m b f g) ⟨n, (halfU E m kF σ c.1, halfU F m kE τ c.2)⟩ := by
  obtain ⟨hU, hV, hUV⟩ := hc
  refine ⟨norm_halfU_le hnm σ hU, norm_halfU_le hnm τ hV, le_norm_halfU hnm σ c.1,
    le_norm_halfU hnm τ c.2, fun i k => ?_⟩
  rw [pairing1_apply]
  simp [halfU_fst, halfU_snd_inr, hUV i k]

variable (m kE kF) in
/-- The jobs of round `m`: the four pairs `(U_±, V_±)` for every centre of the nets `t n`,
`n ≤ m`. -/
def jobList (t : ∀ n : ℕ,
      Finset ((EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F))) :
    List (Job (Stage1 E m kF) (Stage1 F m kE)) :=
  (List.range (m + 1)).flatMap fun n => (t n).toList.flatMap fun c =>
    [true, false].flatMap fun σ => [true, false].map fun τ =>
      ⟨n, (halfU E m kF σ c.1, halfU F m kE τ c.2)⟩

theorem mem_jobList {t : ∀ n : ℕ,
      Finset ((EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F))}
    {n : ℕ} (hn : n ≤ m) {c} (hc : c ∈ t n) (σ τ : Bool) :
    (⟨n, (halfU E m kF σ c.1, halfU F m kE τ c.2)⟩ : Job (Stage1 E m kF) (Stage1 F m kE)) ∈
      jobList m kE kF t := by
  simp only [jobList, List.mem_flatMap, List.mem_range, Finset.mem_toList, List.mem_map]
  exact ⟨n, by omega, c, hc, σ, by cases σ <;> simp, τ, by cases τ <;> simp, rfl⟩

theorem exists_of_mem_jobList {t : ∀ n : ℕ,
      Finset ((EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F))}
    {j : Job (Stage1 E m kF) (Stage1 F m kE)} (hj : j ∈ jobList m kE kF t) :
    ∃ n, n ≤ m ∧ ∃ c ∈ t n, ∃ σ τ : Bool,
      j = ⟨n, (halfU E m kF σ c.1, halfU F m kE τ c.2)⟩ := by
  simp only [jobList, List.mem_flatMap, List.mem_range, Finset.mem_toList, List.mem_map] at hj
  obtain ⟨n, hn, c, hc, σ, -, τ, -, rfl⟩ := hj
  exact ⟨n, by omega, c, hc, σ, τ, rfl⟩

end JobList

end NormAttainment.Nuclear.Round
