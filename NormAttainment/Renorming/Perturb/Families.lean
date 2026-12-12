module

public import NormAttainment.OperatorSpace.Reflexive
public import NormAttainment.Renorming.Perturb.Families.AbsMazur
public import NormAttainment.Renorming.Perturb.Families.Extract
public import NormAttainment.Renorming.Perturb.Scheme

/-!
# Existence of the partition and of the finite families

Blueprint `blueprint/Perturb.md`, §6 and §7.2–§7.5.

* `exists_partition` (leaf, §6): regions and cells from a dense sequence of parameters.
* `ResidualFamily N z p ε xs fs`: a finite residual family of `p ∈ 𝒲` at tolerance `ε`, tested
  against finite sets `xs ⊆ X`, `fs ⊆ X*`, with Mazur weights (§7.2).
  `exists_residual_seq` (leaf: thinning of a defining sequence) and `exists_mazur` (leaf: Mazur's
  lemma in `X × X* × 𝓛(X)* × C(K₁) × C(K₂)`) give `exists_residualFamily`;
  `ResidualFamily.exists_allowed` (leaf, §7.3) is the deletion step (`seminorm_sum_filter_le`).
  The Mazur conditions, including (renorm:abs), all come from one convex combination
  (`exists_convexCombination_sum_norm_le_three`, Mazur's lemma with absolute values).
* `CodeFamily N z ε xs fs`: a finite code family (§7.4); `exists_code_seq` (leaf) and
  `exists_mazur` give `exists_codeFamily`.
* `exists_families` (leaf, §7.5): the recursion over the regions (`exists_residual_regions`)
  and over the cells (`exists_code_cells`) via `exists_accum_choice`; the uniform weak nullity
  (R4), (C5) comes from dense sequences (`exists_forall_norm_apply_le`,
  `exists_forall_norm_apply_le'`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### The partition -/

/-- **Regions and cells** (blueprint §6, leaf): the parameters form a separable space for the
norm metric `D`; regions are the first-hit cells of a dense sequence at radius `r / 2`, cells
those at radius `d / 2`. -/
theorem exists_partition [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (N : EquivNorm 𝕜 X) (ρ : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    Nonempty (Partition N ρ r d) := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  -- a `D`-dense sequence of parameters
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (X × StrongDual 𝕜 X × 𝕜)
  let q' : ℕ → Param 𝕜 X := fun n => ⟨(q n).1, (q n).2.1, (q n).2.2⟩
  have hdense : ∀ (p : Param 𝕜 X) {ε : ℝ}, 0 < ε → ∃ n, Param.D N p (q' n) < ε := by
    intro p ε hε
    have hu := N.upper_pos
    have hu' := N.dual.upper_pos
    set L := N.upper + N.dual.upper + 1 with hLdef
    have hL : 0 < L := by positivity
    obtain ⟨n, hn⟩ := hq.exists_dist_lt (p.x, p.f, p.a) (div_pos hε hL)
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hn
    have h1 : ‖p.x - (q n).1‖ < ε / L := (le_max_left _ _).trans_lt hn
    have h2 : ‖p.f - (q n).2.1‖ < ε / L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
    have h3 : ‖p.a - (q n).2.2‖ < ε / L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
    refine ⟨n, ?_⟩
    calc Param.D N p (q' n)
        = N (p.x - (q n).1) + N.dual (p.f - (q n).2.1) + ‖p.a - (q n).2.2‖ := rfl
      _ ≤ N.upper * ‖p.x - (q n).1‖ + N.dual.upper * ‖p.f - (q n).2.1‖ +
          ‖p.a - (q n).2.2‖ := by
        gcongr
        · exact N.le_upper_mul _
        · exact N.dual.le_upper_mul _
      _ < N.upper * (ε / L) + N.dual.upper * (ε / L) + ε / L := by gcongr
      _ = ε := by rw [hLdef]; field_simp
  -- regions and cells: first hits of the dense sequence at radius `r / 2`, resp. `d / 2`
  let reg : Param 𝕜 X → ℕ := fun p => Nat.find (hdense p (half_pos hr))
  let cel : Param 𝕜 X → ℕ := fun p => Nat.find (hdense p (half_pos hd))
  have hreg : ∀ p, Param.D N p (q' (reg p)) < r / 2 := fun p =>
    Nat.find_spec (hdense p (half_pos hr))
  have hreg_min : ∀ p i, i < reg p → ¬ Param.D N p (q' i) < r / 2 := fun p i hi =>
    Nat.find_min (hdense p (half_pos hr)) hi
  have hcel : ∀ p, Param.D N p (q' (cel p)) < d / 2 := fun p =>
    Nat.find_spec (hdense p (half_pos hd))
  let active : ℕ → ℕ → Prop := fun n m =>
    ∃ p : Param 𝕜 X, p.IsGood N ρ ∧ reg p = n ∧ cel p = m
  let rep : ℕ → ℕ → Param 𝕜 X := fun n m => if h : active n m then h.choose else ⟨0, 0, 0⟩
  have hrep : ∀ n m, active n m →
      (rep n m).IsGood N ρ ∧ reg (rep n m) = n ∧ cel (rep n m) = m := by
    intro n m h
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let base : ℕ → Param 𝕜 X := fun n =>
    if h : ∃ m, active n m then rep n h.choose else ⟨0, 0, 0⟩
  have hbase : ∀ n m, active n m → (base n).IsGood N ρ ∧ reg (base n) = n := by
    intro n m h
    have h' : ∃ m, active n m := ⟨m, h⟩
    simp only [base, dite_eq_left h']
    exact ⟨(hrep n _ h'.choose_spec).1, (hrep n _ h'.choose_spec).2.1⟩
  refine ⟨⟨active, rep, base, fun n m => ?_, fun n => ?_, fun p hp => ?_,
    fun n m h => (hrep n m h).1, fun n m h => (hbase n m h).1, fun n m h => ?_, fun q₀ => ?_⟩⟩
  · by_cases h : active n m
    · exact (hrep n m h).1.isParam
    · simp only [rep, dite_eq_right h]
      exact Param.IsParam.zero
  · by_cases h : ∃ m, active n m
    · simp only [base, dite_eq_left h]
      exact (hrep n _ h.choose_spec).1.isParam
    · simp only [base, dite_eq_right h]
      exact Param.IsParam.zero
  · have hact : active (reg p) (cel p) := ⟨p, hp, rfl, rfl⟩
    refine ⟨reg p, cel p, hact, ?_⟩
    have h1 := hcel p
    have h2 := hcel (rep (reg p) (cel p))
    rw [(hrep _ _ hact).2.2] at h2
    have h3 := Param.D_triangle (N := N) p (q' (cel p)) (rep (reg p) (cel p))
    rw [Param.D_comm (q' _)] at h3
    linarith
  · have h1 := hreg (rep n m)
    rw [(hrep n m h).2.1] at h1
    have h2 := hreg (base n)
    rw [(hbase n m h).2] at h2
    have h3 := Param.D_triangle (N := N) (rep n m) (q' n) (base n)
    rw [Param.D_comm (q' n)] at h3
    linarith
  · obtain ⟨i, hi⟩ := hdense q₀ (show 0 < r / 4 by positivity)
    refine ⟨i + 1, fun n m h hn => ?_⟩
    have hlt : i < reg (rep n m) := by
      rw [(hrep n m h).2.1]
      omega
    have h1 := not_lt.1 (hreg_min (rep n m) i hlt)
    have h2 := Param.D_triangle (N := N) (rep n m) q₀ (q' i)
    linarith

/-! ### Residual families -/

/-- A finite residual family of a parameter `p ∈ 𝒲` at tolerance `ε`, tested against the finite
sets `xs` and `fs`, with Mazur weights `w` (blueprint §7.2). -/
structure ResidualFamily (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X)
    (ε : ℝ) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  R : Finset ℕ
  u : ℕ → X
  v : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_add_u : ∀ k ∈ R, N (p.x + u k) ≤ 1
  dual_add_v : ∀ k ∈ R, N.dual (p.f + v k) ≤ 1
  diag : ∀ k ∈ R, ‖v k (u k) - p.c‖ ≤ ε
  offdiag : ∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → ‖v k' (u k)‖ ≤ ε
  head : ∀ k ∈ R, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε
  test_x : ∀ k ∈ R, ∀ x ∈ xs, ‖v k x‖ ≤ ε
  test_f : ∀ k ∈ R, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε
  w_nonneg : ∀ k, 0 ≤ w k
  w_sum : ∑ k ∈ R, w k = 1
  mazur_u : N (∑ k ∈ R, ((w k : ℝ) : 𝕜) • u k) ≤ ε
  mazur_v : N.dual (∑ k ∈ R, ((w k : ℝ) : 𝕜) • v k) ≤ ε
  mazur_uv : ∀ T : X →L[𝕜] X,
    ‖∑ k ∈ R, ((w k : ℝ) : 𝕜) * v k (T (u k)) - p.c * z T‖ ≤ ε * N.opNorm T
  /-- (renorm:abs) -/
  abs_u : ∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ R, w k * ‖g (u k)‖ ≤ ε ^ 2
  /-- (renorm:abs) -/
  abs_v : ∀ y : X, N y ≤ 1 → ∑ k ∈ R, w k * ‖v k y‖ ≤ ε ^ 2

/-- **Thinning a defining sequence** (blueprint §7.2, leaf): residual sequences of `p ∈ 𝒲` that
are weakly (weak-star) null, with `v k (T (u k)) → c_p z(T)`, and with all diagonal,
off-diagonal, head and test pairings within `ε`. -/
theorem exists_residual_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℕ → X) (v : ℕ → StrongDual 𝕜 X), (∀ k, N (p.x + u k) ≤ 1) ∧
      (∀ k, N.dual (p.f + v k) ≤ 1) ∧ WeakTendsto 𝕜 u 0 ∧ WeakStarTendsto v 0 ∧
      (∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T))) ∧
      (∀ k, ‖v k (u k) - p.c‖ ≤ ε) ∧ (∀ k k', k ≠ k' → ‖v k' (u k)‖ ≤ ε) ∧
      (∀ k, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧ (∀ k, ∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧
      (∀ k, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε) := by
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  -- the residuals of the defining sequence
  set u : ℕ → X := fun k => y k - p.x with hudef
  set v : ℕ → StrongDual 𝕜 X := fun k => g k - p.f with hvdef
  have hu0 : WeakTendsto 𝕜 u 0 := weakTendsto_sub_iff.1 hyx
  have hv0 : WeakStarTendsto v 0 := by
    simpa [hvdef] using hgf.sub (WeakStarTendsto.const p.f)
  have huv : ∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T)) := by
    intro T
    have h1 := Param.tendsto_apply_of_defining hT hz1 hzK hg hyx hgf ha T
    have h2 : Tendsto (fun k => g k (T p.x)) atTop (𝓝 (p.f (T p.x))) := hgf (T p.x)
    have h3 : Tendsto (fun k => p.f (T (y k))) atTop (𝓝 (p.f (T p.x))) := hyx (p.f.comp T)
    have h4 := ((h1.sub h2).sub h3).add_const (p.f (T p.x))
    have hlim : p.W z T - p.f (T p.x) - p.f (T p.x) + p.f (T p.x) = p.c * z T := by
      rw [Param.W_apply]
      ring
    rw [hlim] at h4
    refine h4.congr fun k => ?_
    simp only [hudef, hvdef, map_sub, sub_apply]
    ring
  have hdiag : Tendsto (fun k => v k (u k)) atTop (𝓝 p.c) := by
    simpa [hz1] using huv (ContinuousLinearMap.id 𝕜 X)
  have hev : ∀ {t : ℕ → 𝕜} {c : 𝕜}, Tendsto t atTop (𝓝 c) → ∀ᶠ k in atTop, ‖t k - c‖ ≤ ε :=
    fun h => (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun k hk => by
      rwa [dist_eq_norm] at hk
  have hev0 : ∀ {t : ℕ → 𝕜}, Tendsto t atTop (𝓝 0) → ∀ᶠ k in atTop, ‖t k‖ ≤ ε :=
    fun h => (hev h).mono fun k hk => by rwa [sub_zero] at hk
  have hu0' : ∀ φ : StrongDual 𝕜 X, Tendsto (fun k => φ (u k)) atTop (𝓝 0) := fun φ => by
    simpa using hu0 φ
  have hv0' : ∀ x : X, Tendsto (fun k => v k x) atTop (𝓝 0) := fun x => by
    simpa using hv0 x
  -- the conditions on single terms hold eventually, the pairwise ones after thinning
  have hS : ∀ᶠ k in atTop, ‖v k (u k) - p.c‖ ≤ ε ∧ (‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧
      (∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧ ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε :=
    (hev hdiag).and (((hev0 (hu0' p.f)).and (hev0 (hv0' p.x))).and
      (((eventually_all_finset xs).2 fun x _ => hev0 (hv0' x)).and
        ((eventually_all_finset fs).2 fun φ _ => hev0 (hu0' φ))))
  have hQ : ∀ j, ∀ᶠ k in atTop, ‖v k (u j)‖ ≤ ε ∧ ‖v j (u k)‖ ≤ ε := fun j =>
    (hev0 (hv0' (u j))).and (hev0 (hu0' (v j)))
  obtain ⟨χ, hχ, hSχ, hQχ⟩ :=
    exists_strictMono_pairwise hS (Q := fun a b => ‖v b (u a)‖ ≤ ε) hQ
  refine ⟨fun k => u (χ k), fun k => v (χ k), fun k => ?_, fun k => ?_,
    hu0.comp_strictMono hχ, hv0.comp_strictMono hχ, fun T => (huv T).comp hχ.tendsto_atTop,
    fun k => (hSχ k).1, fun k k' hkk' => hQχ k k' hkk', fun k => (hSχ k).2.1,
    fun k => (hSχ k).2.2.1, fun k => (hSχ k).2.2.2⟩
  · simpa only [hudef, add_sub_cancel] using hy (χ k)
  · simpa only [hvdef, add_sub_cancel] using hg (χ k)

/-- **Mazur's lemma for pairs** (blueprint §7.2, leaf). For bounded sequences `u k ⇀ 0` in `X`
and `v k → 0` weak-star in `X*` with `v k (T (u k)) → Φ T` for every operator `T`, a single
convex combination of a tail makes small: `∑ w u`, `∑ w v`, `∑ w (u ⊗ v) - Φ` (in `𝓛(X)*`), and
the averages of `|g (u k)|` over `g ∈ B*` and of `|v k y|` over `y ∈ B` (via weak nullity in
`C(K₁, ℝ)` and `C(K₂, ℝ)`, `K₁ = B*` weak-star and `K₂ = B` weak, both compact). Uses the
reflexivity of `𝓛(X)` (`isReflexive_opSpace`). -/
theorem exists_mazur [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X)
    {u : ℕ → X} {v : ℕ → StrongDual 𝕜 X} {B : ℝ} (hu : ∀ k, N (u k) ≤ B)
    (hv : ∀ k, N.dual (v k) ≤ B) (hu0 : WeakTendsto 𝕜 u 0) (hv0 : WeakStarTendsto v 0)
    {Φ : StrongDual 𝕜 (X →L[𝕜] X)} (huv : ∀ T, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (Φ T)))
    (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) ≤ ε ∧ N.dual (∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) ≤ ε ∧
      (∀ T : X →L[𝕜] X, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T‖ ≤ ε * N.opNorm T) ∧
      (∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ S, w k * ‖g (u k)‖ ≤ ε) ∧
      (∀ y : X, N y ≤ 1 → ∑ k ∈ S, w k * ‖v k y‖ ≤ ε) := by
  have hL : IsReflexive 𝕜 (X →L[𝕜] X) := isReflexive_opSpace hX hT hz
  -- the sequence `(u k, v k, ev (u k) (v k) - Φ)` is weakly null in `X × X* × 𝓛(X)*`
  have hlam : WeakTendsto 𝕜 (fun k => ev (u k) (v k) - Φ) 0 := by
    refine weakTendsto_of_weakStarTendsto hL fun T => ?_
    simpa [ev] using (huv T).sub_const (Φ T)
  have hl₁ := N.dual.lower_pos
  have hl₂ := N.lower_pos
  have hl₃ := N.upper_pos
  set C : ℝ := N.dual.lower⁻¹ + N.lower⁻¹ + N.upper * N.lower⁻¹ + 1 with hCdef
  have hC : 0 < C := by positivity
  have hC₀ : 0 ≤ N.lower⁻¹ := inv_nonneg.2 hl₂.le
  have hC₀' : 0 ≤ N.upper * N.lower⁻¹ := mul_nonneg hl₃.le hC₀
  have hC₁ : N.dual.lower⁻¹ ≤ C := by rw [hCdef]; linarith
  have hC₂ : N.lower⁻¹ ≤ C := by rw [hCdef]; linarith [inv_nonneg.2 hl₁.le]
  have hC₃ : N.upper * N.lower⁻¹ ≤ C := by rw [hCdef]; linarith [inv_nonneg.2 hl₁.le]
  have hεC : ∀ a, 0 ≤ a → a ≤ C → ε / C * a ≤ ε := fun a ha0 haC => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    nlinarith
  -- one convex combination for `u k ∈ X`, `v k ∈ X*` and `ev (u k) (v k) - Φ ∈ 𝓛(X)*`
  obtain ⟨S, w, hS, hw0, hw1, hg, hy, hT'⟩ := exists_convexCombination_sum_norm_le_three hu0
    (weakTendsto_of_weakStarTendsto hX hv0) hlam k₀ (div_pos hε hC)
  simp only [sub_apply, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hT'
  have hsumle : ∀ c : ℕ → 𝕜, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * c k‖ ≤ ∑ k ∈ S, w k * ‖c k‖ :=
    fun c => (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 k)]))
  refine ⟨S, w, hS, hw0, hw1, ?_, ?_, fun T => ?_, fun g hg1 => ?_, fun y hy1 => ?_⟩
  · obtain ⟨g, hg1, hgx⟩ := N.exists_dual_le_one (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k)
    have hgn : ‖g‖ ≤ N.dual.lower⁻¹ := (N.dual.norm_le_mul g).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₁.le) hg1)
    calc N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) = ‖g (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k)‖ := by
          rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg _)]
      _ = ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * g (u k)‖ := by simp [map_sum, map_smul]
      _ ≤ ∑ k ∈ S, w k * ‖g (u k)‖ := hsumle _
      _ ≤ ε / C * ‖g‖ := hg g
      _ ≤ ε / C * N.dual.lower⁻¹ := mul_le_mul_of_nonneg_left hgn (div_pos hε hC).le
      _ ≤ ε := hεC _ (inv_nonneg.2 hl₁.le) hC₁
  · refine N.dual_le hε.le fun x => ?_
    calc ‖(∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) x‖ = ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k x‖ := by
          simp
      _ ≤ ∑ k ∈ S, w k * ‖v k x‖ := hsumle _
      _ ≤ ε / C * ‖x‖ := hy x
      _ ≤ ε / C * (N.lower⁻¹ * N x) :=
          mul_le_mul_of_nonneg_left (N.norm_le_mul x) (div_pos hε hC).le
      _ = ε / C * N.lower⁻¹ * N x := by ring
      _ ≤ ε * N x := mul_le_mul_of_nonneg_right
          (hεC _ hC₀ hC₂)
          (N.nonneg x)
  · have hsplit : ∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T =
        ∑ k ∈ S, ((w k : ℝ) : 𝕜) * (v k (T (u k)) - Φ T) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← RCLike.ofReal_sum, hw1,
        RCLike.ofReal_one, one_mul]
    rw [hsplit]
    calc _ ≤ ∑ k ∈ S, w k * ‖v k (T (u k)) - Φ T‖ := hsumle _
      _ ≤ ε / C * ‖T‖ := hT' T
      _ ≤ ε / C * (N.upper * N.lower⁻¹ * N.opNorm T) :=
          mul_le_mul_of_nonneg_left (N.norm_le_opNorm_mul T) (div_pos hε hC).le
      _ = ε / C * (N.upper * N.lower⁻¹) * N.opNorm T := by ring
      _ ≤ ε * N.opNorm T := mul_le_mul_of_nonneg_right
          (hεC _ hC₀' hC₃)
          (N.opNorm_nonneg T)
  · have hgn : ‖g‖ ≤ N.dual.lower⁻¹ := (N.dual.norm_le_mul g).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₁.le) hg1)
    calc _ ≤ ε / C * ‖g‖ := hg g
      _ ≤ ε / C * N.dual.lower⁻¹ := mul_le_mul_of_nonneg_left hgn (div_pos hε hC).le
      _ ≤ ε := hεC _ (inv_nonneg.2 hl₁.le) hC₁
  · have hyn : ‖y‖ ≤ N.lower⁻¹ := (N.norm_le_mul y).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₂.le) hy1)
    calc _ ≤ ε / C * ‖y‖ := hy y
      _ ≤ ε / C * N.lower⁻¹ := mul_le_mul_of_nonneg_left hyn (div_pos hε hC).le
      _ ≤ ε := hεC _ hC₀ hC₂

/-- **Residual families exist** (blueprint §7.2): `exists_residual_seq` followed by
`exists_mazur` at tolerance `ε ^ 2`. -/
theorem exists_residualFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : Nonempty (ResidualFamily N z p ε xs fs) := by
  obtain ⟨u, v, hu1, hv1, hu0, hv0, huv, hdiag, hoff, hhead, htx, htf⟩ :=
    exists_residual_seq hX hT hz1 hzK hp xs fs hε
  obtain ⟨hpx, hpf, -⟩ := hp.bounds
  have hu2 : ∀ k, N (u k) ≤ 2 := fun k => by
    have h := map_sub_le_add N (p.x + u k) p.x
    rw [add_sub_cancel_left] at h
    linarith [hu1 k]
  have hv2 : ∀ k, N.dual (v k) ≤ 2 := fun k => by
    have h := map_sub_le_add N.dual (p.f + v k) p.f
    rw [add_sub_cancel_left] at h
    linarith [hv1 k]
  have huv' : ∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 ((p.c • z) T)) :=
    fun T => by simpa using huv T
  obtain ⟨S, w, -, hw0, hw1, hmu, hmv, hmuv, habsu, habsv⟩ :=
    exists_mazur hX hT hz N hu2 hv2 hu0 hv0 huv' 0 (pow_pos hε 2)
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨⟨S, u, v, w, fun k _ => hu1 k, fun k _ => hv1 k, fun k _ => hdiag k,
    fun k _ k' _ hkk' => hoff k k' hkk', fun k _ => hhead k, fun k _ => htx k, fun k _ => htf k,
    hw0, hw1, hmu.trans hεε, hmv.trans hεε, fun T => ?_, habsu, habsv⟩⟩
  have h := hmuv T
  rw [smul_apply, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hεε (N.opNorm_nonneg T))

/-- A convex combination of the differences `b k - c` is the convex combination of the `b k`
minus `c`. -/
theorem sum_ofReal_mul_sub_eq {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∑ k ∈ S, w k = 1) (b : ℕ → 𝕜)
    (c : 𝕜) : ∑ k ∈ S, ((w k : ℝ) : 𝕜) * (b k - c) = ∑ k ∈ S, ((w k : ℝ) : 𝕜) * b k - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← RCLike.ofReal_sum, hw,
    RCLike.ofReal_one, one_mul]

/-- **Deleting part of a convex combination.** If `ν (∑_{k ∈ R} w_k a_k) ≤ α` and `ν (a_k) ≤ β`
for the deleted indices (those failing `p`), then the combination of the kept indices with the
weights multiplied by `t⁻¹` has `ν ≤ t⁻¹ (α + β m)`, `m` the deleted weight. -/
theorem seminorm_sum_filter_le {E : Type*} [AddCommGroup E] [Module 𝕜 E] {F : Type*}
    [FunLike F E ℝ] [SeminormClass F 𝕜 E] (ν : F) (R : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (a : ℕ → E) {α β t : ℝ} (ht : 0 < t)
    (hα : ν (∑ k ∈ R, ((w k : ℝ) : 𝕜) • a k) ≤ α) (hβ : ∀ k ∈ R, ¬ p k → ν (a k) ≤ β) :
    ν (∑ k ∈ R.filter p, ((t⁻¹ * w k : ℝ) : 𝕜) • a k) ≤
      t⁻¹ * (α + β * ∑ k ∈ R.filter (fun k => ¬ p k), w k) := by
  have heq : ∑ k ∈ R.filter p, ((t⁻¹ * w k : ℝ) : 𝕜) • a k = ((t⁻¹ : ℝ) : 𝕜) •
      (∑ k ∈ R, ((w k : ℝ) : 𝕜) • a k -
        ∑ k ∈ R.filter (fun k => ¬ p k), ((w k : ℝ) : 𝕜) • a k) := by
    rw [← Finset.sum_filter_add_sum_filter_not R p, add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.ofReal_mul, mul_smul]
  have hD : ν (∑ k ∈ R.filter (fun k => ¬ p k), ((w k : ℝ) : 𝕜) • a k) ≤
      β * ∑ k ∈ R.filter (fun k => ¬ p k), w k := by
    refine (Finset.map_sum_le_sum ν _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkR, hkp⟩ := Finset.mem_filter.1 hk
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (hw k), mul_comm β]
    exact mul_le_mul_of_nonneg_left (hβ k hkR hkp) (hw k)
  rw [heq, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht)]
  exact mul_le_mul_of_nonneg_left ((map_sub_le_add ν _ _).trans (add_le_add hα hD))
    (inv_nonneg.2 ht.le)

/-- **Deletion** (blueprint §7.3, leaf): for heads `(x, f) ∈ B × B*`, discarding the residuals
with `|f (u k)| > ε` or `|v k x| > ε` (mass `≤ 2 ε` by Markov and (renorm:abs)) and
renormalizing keeps the Mazur bounds at level `26 ε`. -/
theorem ResidualFamily.exists_allowed {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : Param 𝕜 X} (hp : p.IsParam N) {ε : ℝ}
    {xs : Finset X} {fs : Finset (StrongDual 𝕜 X)} (F : ResidualFamily N z p ε xs fs)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {x : X} {f : StrongDual 𝕜 X} (hx : N x ≤ 1)
    (hf : N.dual f ≤ 1) :
    ∃ (R' : Finset ℕ) (w' : ℕ → ℝ), R' ⊆ F.R ∧ (∀ k, 0 ≤ w' k) ∧ ∑ k ∈ R', w' k = 1 ∧
      (∀ k ∈ R', ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε) ∧
      N (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.u k) ≤ 26 * ε ∧
      N.dual (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.v k) ≤ 26 * ε ∧
      ∀ T : X →L[𝕜] X,
        ‖∑ k ∈ R', ((w' k : ℝ) : 𝕜) * F.v k (T (F.u k)) - p.c * z T‖ ≤ 26 * ε * N.opNorm T := by
  classical
  obtain ⟨hpx, hpf, hpa⟩ := hp.bounds
  have hu2 : ∀ k ∈ F.R, N (F.u k) ≤ 2 := fun k hk => by
    have h := map_sub_le_add N (p.x + F.u k) p.x
    rw [add_sub_cancel_left] at h
    linarith [F.norm_add_u k hk]
  have hv2 : ∀ k ∈ F.R, N.dual (F.v k) ≤ 2 := fun k hk => by
    have h := map_sub_le_add N.dual (p.f + F.v k) p.f
    rw [add_sub_cancel_left] at h
    linarith [F.dual_add_v k hk]
  have hc2 : ‖p.c‖ ≤ 2 := by
    have h1 := N.norm_apply_le_dual_mul p.f p.x
    have h2 : N.dual p.f * N p.x ≤ 1 * 1 := mul_le_mul hpf hpx (N.nonneg _) zero_le_one
    calc ‖p.c‖ = ‖p.a - p.f p.x‖ := rfl
      _ ≤ ‖p.a‖ + ‖p.f p.x‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  -- the kept indices and the deleted weight `m`
  let good : ℕ → Prop := fun k => ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε
  set m := ∑ k ∈ F.R.filter (fun k => ¬ good k), F.w k with hmdef
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun k _ => F.w_nonneg k
  have hsplit : ∑ k ∈ F.R.filter good, F.w k = 1 - m := by
    rw [← F.w_sum, ← Finset.sum_filter_add_sum_filter_not F.R good]
    ring
  -- Markov's inequality with (renorm:abs): `ε m ≤ 2 ε ^ 2`
  have hmarkov : ε * m ≤ 2 * ε ^ 2 := by
    rw [hmdef, Finset.mul_sum]
    calc ∑ k ∈ F.R.filter (fun k => ¬ good k), ε * F.w k
        ≤ ∑ k ∈ F.R.filter (fun k => ¬ good k), (F.w k * ‖f (F.u k)‖ + F.w k * ‖F.v k x‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := (Finset.mem_filter.1 hk).2
          have : ε ≤ ‖f (F.u k)‖ + ‖F.v k x‖ := by
            simp only [good, not_and_or, not_le] at hk'
            rcases hk' with h | h <;> linarith [norm_nonneg (f (F.u k)), norm_nonneg (F.v k x)]
          nlinarith [F.w_nonneg k]
      _ ≤ ∑ k ∈ F.R, (F.w k * ‖f (F.u k)‖ + F.w k * ‖F.v k x‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
            have := F.w_nonneg k
            positivity
      _ = ∑ k ∈ F.R, F.w k * ‖f (F.u k)‖ + ∑ k ∈ F.R, F.w k * ‖F.v k x‖ :=
          Finset.sum_add_distrib
      _ ≤ ε ^ 2 + ε ^ 2 := add_le_add (F.abs_u f hf) (F.abs_v x hx)
      _ = 2 * ε ^ 2 := by ring
  have hm : m ≤ 2 * ε := by nlinarith
  set t := 1 - m with htdef
  have htpos : 0 < t := by linarith
  have htinv : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ htpos two_pos]
    linarith
  have hw' : ∑ k ∈ F.R.filter good, t⁻¹ * F.w k = 1 := by
    rw [← Finset.mul_sum, hsplit, inv_mul_cancel₀ htpos.ne']
  refine ⟨F.R.filter good, fun k => t⁻¹ * F.w k, Finset.filter_subset _ _,
    fun k => mul_nonneg (inv_nonneg.2 htpos.le) (F.w_nonneg k), hw',
    fun k hk => (Finset.mem_filter.1 hk).2, ?_, ?_, fun T => ?_⟩
  · have h := seminorm_sum_filter_le N F.R good F.w_nonneg F.u htpos F.mazur_u
      (fun k hk _ => hu2 k hk)
    calc _ ≤ t⁻¹ * (ε + 2 * m) := h
      _ ≤ 2 * (ε + 2 * (2 * ε)) := by gcongr
      _ ≤ 26 * ε := by linarith
  · have h := seminorm_sum_filter_le N.dual F.R good F.w_nonneg F.v htpos F.mazur_v
      (fun k hk _ => hv2 k hk)
    calc _ ≤ t⁻¹ * (ε + 2 * m) := h
      _ ≤ 2 * (ε + 2 * (2 * ε)) := by gcongr
      _ ≤ 26 * ε := by linarith
  · have hT := N.opNorm_nonneg T
    have ha6 : ∀ k ∈ F.R, ‖F.v k (T (F.u k)) - p.c * z T‖ ≤ 6 * N.opNorm T := by
      intro k hk
      have h1 : ‖F.v k (T (F.u k))‖ ≤ 4 * N.opNorm T :=
        calc ‖F.v k (T (F.u k))‖ ≤ N.dual (F.v k) * N (T (F.u k)) := N.norm_apply_le_dual_mul _ _
          _ ≤ 2 * (N.opNorm T * 2) := mul_le_mul (hv2 k hk)
              ((N.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hu2 k hk) hT))
              (N.nonneg _) zero_le_two
          _ = 4 * N.opNorm T := by ring
      have h2 : ‖p.c * z T‖ ≤ 2 * N.opNorm T := by
        rw [norm_mul]
        exact mul_le_mul hc2 (hzN T) (norm_nonneg _) zero_le_two
      calc _ ≤ ‖F.v k (T (F.u k))‖ + ‖p.c * z T‖ := norm_sub_le _ _
        _ ≤ 6 * N.opNorm T := by linarith
    have hα : ‖∑ k ∈ F.R, ((F.w k : ℝ) : 𝕜) • (F.v k (T (F.u k)) - p.c * z T)‖ ≤
        ε * N.opNorm T := by
      simp only [smul_eq_mul]
      rw [sum_ofReal_mul_sub_eq F.w_sum]
      exact F.mazur_uv T
    have h := seminorm_sum_filter_le (normSeminorm 𝕜 𝕜) F.R good F.w_nonneg
      (fun k => F.v k (T (F.u k)) - p.c * z T) htpos hα (fun k hk _ => ha6 k hk)
    simp only [coe_normSeminorm, smul_eq_mul] at h
    rw [← sum_ofReal_mul_sub_eq hw']
    calc _ ≤ t⁻¹ * (ε * N.opNorm T + 6 * N.opNorm T * m) := h
      _ ≤ 2 * (ε * N.opNorm T + 6 * N.opNorm T * (2 * ε)) := by gcongr
      _ = 26 * ε * N.opNorm T := by ring

/-! ### Code families -/

/-- A finite code family at tolerance `ε`, tested against the finite sets `xs` and `fs`, with
Mazur weights `w` (blueprint §7.4). -/
structure CodeFamily (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (ε : ℝ)
    (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  Q : Finset ℕ
  e : ℕ → X
  e' : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_e : ∀ j ∈ Q, N (e j) ≤ 3
  dual_e' : ∀ j ∈ Q, N.dual (e' j) ≤ 3
  e'_e : ∀ j ∈ Q, e' j (e j) = 1
  offdiag : ∀ j ∈ Q, ∀ j' ∈ Q, j ≠ j' → ‖e' j' (e j)‖ ≤ ε
  test_x : ∀ j ∈ Q, ∀ x ∈ xs, ‖e' j x‖ ≤ ε
  test_f : ∀ j ∈ Q, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j ∈ Q, w j = 1
  mazur : ∀ T : X →L[𝕜] X, ‖∑ j ∈ Q, ((w j : ℝ) : 𝕜) * e' j (T (e j)) - z T‖ ≤ ε * N.opNorm T

/-- **Code sequences** (blueprint §7.4, leaf): a weakly null normalized sequence `e`, with
functionals `e'` (`N* e' ≤ 3`, `e' j (e j) = 1`) that are weak-star null, thinned so that all
off-diagonal and test pairings are within `ε`. -/
theorem exists_code_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNorm 𝕜 X) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ → X) (e' : ℕ → StrongDual 𝕜 X), (∀ j, N (e j) ≤ 3) ∧ (∀ j, N.dual (e' j) ≤ 3) ∧
      (∀ j, e' j (e j) = 1) ∧ WeakTendsto 𝕜 e 0 ∧ WeakStarTendsto e' 0 ∧
      (∀ j j', j ≠ j' → ‖e' j' (e j)‖ ≤ ε) ∧ (∀ j, ∀ x ∈ xs, ‖e' j x‖ ≤ ε) ∧
      (∀ j, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε) := by
  -- a weakly null sequence `w` of `N`-unit vectors
  obtain ⟨u₀, hu₀1, hu₀⟩ := exists_unit_weakTendsto_zero hX hinf
  have hu₀ne : ∀ n, u₀ n ≠ 0 := fun n h => by
    have := hu₀1 n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hNpos : ∀ n, 0 < N (u₀ n) := fun n => N.pos_of_ne_zero (hu₀ne n)
  set w : ℕ → X := fun n => (((N (u₀ n))⁻¹ : ℝ) : 𝕜) • u₀ n with hwdef
  have hNw : ∀ n, N (w n) = 1 := fun n => by
    rw [hwdef, N.apply_ofReal_smul (inv_nonneg.2 (hNpos n).le), inv_mul_cancel₀ (hNpos n).ne']
  have hw0 : WeakTendsto 𝕜 w 0 := by
    refine hu₀.smul_zero_of_bounded (A := N.lower⁻¹) fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n))]
    have h := N.lower_mul_le (u₀ n)
    rw [hu₀1 n, mul_one] at h
    exact inv_anti₀ N.lower_pos h
  have hwne : ∀ n, w n ≠ 0 := fun n h => by
    have := hNw n
    rw [h, map_zero] at this
    exact zero_ne_one this
  -- norming functionals and a weak-star convergent subsequence
  choose φ hφ1 hφw using fun n => N.exists_dual_eq_one (hwne n)
  have hφb : ∀ n, ‖φ n‖ ≤ N.dual.lower⁻¹ := fun n => by
    simpa [hφ1 n] using N.dual.norm_le_mul (φ n)
  obtain ⟨ψ, φ₀, hψ, hφ₀, -⟩ := exists_weakStarTendsto_subseq hφb
  have hNφ₀ : N.dual φ₀ ≤ 1 :=
    N.dual_le_of_weakStarTendsto hφ₀ (Eventually.of_forall fun n => (hφ1 (ψ n)).le)
  -- the codes `e' n = (φ (ψ n) - φ₀) / (1 - φ₀ (w (ψ n)))`
  have hw'0 : WeakTendsto 𝕜 (fun n => w (ψ n)) 0 := hw0.comp_strictMono hψ
  have hc0 : Tendsto (fun n => φ₀ (w (ψ n))) atTop (𝓝 0) := by simpa using hw'0 φ₀
  set c : ℕ → 𝕜 := fun n => (1 - φ₀ (w (ψ n)))⁻¹ with hcdef
  have hc1 : Tendsto c atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : 𝕜))).sub hc0).inv₀ (by simp)
    simpa [hcdef] using this
  set e' : ℕ → StrongDual 𝕜 X := fun n => c n • (φ (ψ n) - φ₀) with he'def
  have he'0 : WeakStarTendsto e' 0 := by
    have h1 : WeakStarTendsto (fun n => φ (ψ n) - φ₀) 0 := by
      simpa using hφ₀.sub (WeakStarTendsto.const φ₀)
    simpa [he'def] using h1.smul hc1
  have hckey : ∀ n, ‖φ₀ (w (ψ n))‖ ≤ 1 / 3 → ‖c n‖ ≤ 3 / 2 ∧ c n * (1 - φ₀ (w (ψ n))) = 1 := by
    intro n hn
    have h1 : 2 / 3 ≤ ‖1 - φ₀ (w (ψ n))‖ := by
      have := norm_sub_norm_le (1 : 𝕜) (φ₀ (w (ψ n)))
      rw [norm_one] at this
      linarith
    have hne : 1 - φ₀ (w (ψ n)) ≠ 0 := fun h => by
      rw [h, norm_zero] at h1
      linarith
    refine ⟨?_, inv_mul_cancel₀ hne⟩
    rw [hcdef, norm_inv]
    calc ‖1 - φ₀ (w (ψ n))‖⁻¹ ≤ (2 / 3)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 3 / 2 := by norm_num
  -- thinning
  have hev0 : ∀ {t : ℕ → 𝕜}, Tendsto t atTop (𝓝 0) → ∀ᶠ k in atTop, ‖t k‖ ≤ ε :=
    fun h => (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun k hk => by
      rwa [dist_zero_right] at hk
  have he'0' : ∀ x : X, Tendsto (fun n => e' n x) atTop (𝓝 0) := fun x => by simpa using he'0 x
  have hw'0' : ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (w (ψ n))) atTop (𝓝 0) := fun f => by
    simpa using hw'0 f
  have hS : ∀ᶠ n in atTop, ‖φ₀ (w (ψ n))‖ ≤ 1 / 3 ∧ (∀ x ∈ xs, ‖e' n x‖ ≤ ε) ∧
      ∀ f ∈ fs, ‖f (w (ψ n))‖ ≤ ε :=
    ((hc0.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 3))).mono
      fun n hn => by rwa [dist_zero_right] at hn).and
      (((eventually_all_finset xs).2 fun x _ => hev0 (he'0' x)).and
        ((eventually_all_finset fs).2 fun f _ => hev0 (hw'0' f)))
  have hQ : ∀ j, ∀ᶠ k in atTop, ‖e' k (w (ψ j))‖ ≤ ε ∧ ‖e' j (w (ψ k))‖ ≤ ε := fun j =>
    (hev0 (he'0' (w (ψ j)))).and (hev0 (hw'0' (e' j)))
  obtain ⟨χ, hχ, hSχ, hQχ⟩ :=
    exists_strictMono_pairwise hS (Q := fun a b => ‖e' b (w (ψ a))‖ ≤ ε) hQ
  refine ⟨fun j => w (ψ (χ j)), fun j => e' (χ j), fun j => ?_, fun j => ?_, fun j => ?_,
    hw'0.comp_strictMono hχ, he'0.comp_strictMono hχ, fun j j' hjj' => hQχ j j' hjj',
    fun j => (hSχ j).2.1, fun j => (hSχ j).2.2⟩
  · rw [hNw]
    norm_num
  · obtain ⟨hc, -⟩ := hckey _ (hSχ j).1
    calc N.dual (e' (χ j)) = ‖c (χ j)‖ * N.dual (φ (ψ (χ j)) - φ₀) := map_smul_eq_mul _ _ _
      _ ≤ 3 / 2 * (1 + 1) := mul_le_mul hc ((map_sub_le_add _ _ _).trans
          (add_le_add (hφ1 _).le hNφ₀)) (N.dual.nonneg _) (by norm_num)
      _ = 3 := by norm_num
  · obtain ⟨-, hc⟩ := hckey _ (hSχ j).1
    have h1 : φ (ψ (χ j)) (w (ψ (χ j))) = 1 := by
      rw [hφw, hNw, RCLike.ofReal_one]
    calc e' (χ j) (w (ψ (χ j))) = c (χ j) * (φ (ψ (χ j)) (w (ψ (χ j))) - φ₀ (w (ψ (χ j)))) := by
          rw [he'def]
          simp only [smul_apply, sub_apply, smul_eq_mul]
      _ = 1 := by rw [h1, hc]

/-- **Code families exist** (blueprint §7.4): `exists_code_seq` followed by `exists_mazur`
(`e' j (T (e j)) = λ + e' j (K (e j)) → z T` for `T = λ I + K`). -/
theorem exists_codeFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (CodeFamily N z ε xs fs) := by
  obtain ⟨e, e', hne, hne', hee', he0, he'0, hoff, htx, htf⟩ :=
    exists_code_seq hX hinf N xs fs hε
  -- `e' j (T (e j)) = λ + e' j (K (e j)) → λ = z T` for `T = λ I + K`
  have hconv : ∀ T : X →L[𝕜] X, Tendsto (fun j => e' j (T (e j))) atTop (𝓝 (z T)) := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    have hzT : z (c • ContinuousLinearMap.id 𝕜 X + K) = c := by
      rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
    rw [hzT]
    have hKe : Tendsto (fun j => N (K (e j))) atTop (𝓝 0) := by
      have := tendsto_of_isCompactOperator_of_weakTendsto hK he0
      rw [map_zero] at this
      exact N.tendsto_zero_of_tendsto_zero this
    have hK' : Tendsto (fun j => e' j (K (e j))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) (by simpa using hKe.const_mul 3)
      exact (N.norm_apply_le_dual_mul _ _).trans
        (mul_le_mul_of_nonneg_right (hne' j) (N.nonneg _))
    have := hK'.const_add c
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp [hee']
  obtain ⟨S, w, -, hw0, hw1, -, -, hmaz, -, -⟩ :=
    exists_mazur hX hT hz N hne hne' he0 he'0 hconv 0 hε
  exact ⟨⟨S, e, e', w, fun j _ => hne j, fun j _ => hne' j, fun j _ => hee' j,
    fun j _ j' _ hjj' => hoff j j' hjj', fun j _ => htx j, fun j _ => htf j, hw0, hw1, hmaz⟩⟩

/-! ### The recursion -/

/-- **Uniform weak nullity from a dense sequence of functionals** ((R4), (C5)): if
`‖a n i‖ ≤ C` and `|φs j (a n i)| ≤ 1 / (n + 1)` for `j ≤ n`, where `φs` is dense in `X*`, then
`φ (a n i) → 0` uniformly in `i` for every `φ ∈ X*`. -/
theorem exists_forall_norm_apply_le {ι : Type*} {I : ℕ → ι → Prop} {a : ℕ → ι → X} {C : ℝ}
    (ha : ∀ n i, I n i → ‖a n i‖ ≤ C) {φs : ℕ → StrongDual 𝕜 X} (hφs : DenseRange φs)
    (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖φs j (a n i)‖ ≤ 1 / ((n : ℝ) + 1))
    (φ : StrongDual 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖φ (a n i)‖ ≤ ε :=
  exists_forall_norm_le_of_denseRange (L := fun n i ψ => ψ (a n i)) (C := C)
    (fun n i hi ψ ψ' => by
      have h := (ψ - ψ').le_opNorm (a n i)
      rw [sub_apply] at h
      rw [dist_eq_norm, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left (ha n i hi) (norm_nonneg _)))
    hφs hsmall φ hε

/-- **Uniform weak-star nullity from a dense sequence of vectors** ((R4), (C5)). -/
theorem exists_forall_norm_apply_le' {ι : Type*} {I : ℕ → ι → Prop}
    {b : ℕ → ι → StrongDual 𝕜 X} {C : ℝ} (hb : ∀ n i, I n i → ‖b n i‖ ≤ C) {ws : ℕ → X}
    (hws : DenseRange ws) (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖b n i (ws j)‖ ≤ 1 / ((n : ℝ) + 1))
    (w : X) {ε : ℝ} (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖b n i w‖ ≤ ε :=
  exists_forall_norm_le_of_denseRange (L := fun n i x => b n i x) (C := C)
    (fun n i hi x y => by
      have h := (b n i).le_opNorm (x - y)
      rw [map_sub] at h
      rw [dist_eq_norm]
      exact h.trans (mul_le_mul_of_nonneg_right (hb n i hi) (norm_nonneg _)))
    hws hsmall w hε

/-- **The residuals of the regions** (blueprint §7.5, first part): residual families
(`exists_residualFamily`) at `base n`, region by region, each tested against the heads and the
residuals of the earlier regions and against `φ i`, `w i` (`i ≤ n`) for dense sequences `φ`, `w`
of `X*`, `X`, with tolerance `τ n ≤ min (η / 26) (1 / (4 (n + 1)))`; then the allowed
distributions of the cells (`ResidualFamily.exists_allowed` with the heads of `rep n m`). The
conclusions are the fields (R1)–(R4), (A1), (A2) of `Families`. -/
theorem exists_residual_regions [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : Partition N ρ r d) {η : ℝ}
    (hη : 0 < η) :
    ∃ (R : ℕ → Finset ℕ) (u : ℕ → ℕ → X) (v : ℕ → ℕ → StrongDual 𝕜 X)
      (Ra : ℕ → ℕ → Finset ℕ) (wa : ℕ → ℕ → ℕ → ℝ),
      (∀ n, ∀ k ∈ R n, N ((P.base n).x + u n k) ≤ 1) ∧
      (∀ n, ∀ k ∈ R n, N.dual ((P.base n).f + v n k) ≤ 1) ∧
      (∀ n, ∀ k ∈ R n, ‖v n k (u n k) - (P.base n).c‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n', ∀ k' ∈ R n', (n, k) ≠ (n', k') → ‖v n' k' (u n k)‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖(P.base n').f (u n k)‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖v n k (P.base n').x‖ ≤ η) ∧
      (∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖φ (u n k)‖ ≤ ε) ∧
      (∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖v n k w‖ ≤ ε) ∧
      (∀ n m, Ra n m ⊆ R n) ∧ (∀ n m k, 0 ≤ wa n m k) ∧
      (∀ n m, ∑ k ∈ Ra n m, wa n m k = 1) ∧
      (∀ n m, ∀ k ∈ Ra n m, ‖(P.rep n m).f (u n k)‖ ≤ η) ∧
      (∀ n m, ∀ k ∈ Ra n m, ‖v n k (P.rep n m).x‖ ≤ η) ∧
      (∀ n m, N (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • u n k) ≤ η) ∧
      (∀ n m, N.dual (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • v n k) ≤ η) ∧
      ∀ n m (T : X →L[𝕜] X),
        ‖∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) * v n k (T (u n k)) - (P.base n).c * z T‖ ≤
          η * N.opNorm T := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨φs, hφs⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨ws, hws⟩ := TopologicalSpace.exists_dense_seq X
  -- the tolerances
  obtain ⟨τ, hτ0, hτη, hτn⟩ : ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ (∀ n, 26 * τ n ≤ η) ∧
      ∀ n, 4 * τ n ≤ 1 / ((n : ℝ) + 1) := by
    refine ⟨fun n => min (η / 26) (1 / (4 * ((n : ℝ) + 1))), fun n => lt_min (by positivity)
      (by positivity), fun n => ?_, fun n => ?_⟩
    · linarith [min_le_left (η / 26) (1 / (4 * ((n : ℝ) + 1)))]
    · have h := min_le_right (η / 26) (1 / (4 * ((n : ℝ) + 1)))
      calc 4 * min (η / 26) (1 / (4 * ((n : ℝ) + 1))) ≤ 4 * (1 / (4 * ((n : ℝ) + 1))) := by
            linarith
        _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hn1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hτη' : ∀ n, τ n ≤ η := fun n => by linarith [hτ0 n, hτη n]
  have hτ4 : ∀ n, τ n ≤ 1 / 4 := fun n => by linarith [hτn n, hn1 n]
  have hτn' : ∀ n, τ n ≤ 1 / ((n : ℝ) + 1) := fun n => by linarith [hτn n, hτ0 n]
  have hrange : ∀ n i, i ≤ n → i ∈ Finset.range (n + 1) := fun n i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  -- the recursion over the regions
  obtain ⟨st, G, hG⟩ := exists_accum_choice
    (Fam := fun n s => ResidualFamily N z (P.base n) (τ n)
      (s.1 ∪ (Finset.range (n + 1)).image ws) (s.2 ∪ (Finset.range (n + 1)).image φs))
    (fun n s => exists_residualFamily hX hT hz hz1 hzK (P.base_isParam n) _ _ (hτ0 n)
      ((hτ4 n).trans (by norm_num)))
    (fun n s F => (insert (P.base n).x (F.R.image F.u), insert (P.base n).f (F.R.image F.v)))
  have hcross : ∀ n' n, n' < n → (P.base n').x ∈ (st n).1 ∧ (P.base n').f ∈ (st n).2 ∧
      ∀ k ∈ (G n').R, (G n').u k ∈ (st n).1 ∧ (G n').v k ∈ (st n).2 := by
    intro n' n h
    obtain ⟨h1, h2⟩ := hG n' n h
    exact ⟨h1 (Finset.mem_insert_self _ _), h2 (Finset.mem_insert_self _ _), fun k hk =>
      ⟨h1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)),
        h2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))⟩⟩
  have hu2 : ∀ n, ∀ k ∈ (G n).R, ‖(G n).u k‖ ≤ N.lower⁻¹ * 2 := fun n k hk => by
    have h := map_sub_le_add N ((P.base n).x + (G n).u k) (P.base n).x
    rw [add_sub_cancel_left] at h
    have h2 : N ((G n).u k) ≤ 2 := by
      linarith [(G n).norm_add_u k hk, (P.base_isParam n).bounds.1]
    exact (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 N.lower_pos.le))
  have hv2 : ∀ n, ∀ k ∈ (G n).R, ‖(G n).v k‖ ≤ N.dual.lower⁻¹ * 2 := fun n k hk => by
    have h := map_sub_le_add N.dual ((P.base n).f + (G n).v k) (P.base n).f
    rw [add_sub_cancel_left] at h
    have h2 : N.dual ((G n).v k) ≤ 2 := by
      linarith [(G n).dual_add_v k hk, (P.base_isParam n).bounds.2.1]
    exact (N.dual.norm_le_mul _).trans
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 N.dual.lower_pos.le))
  -- the allowed distributions of the cells
  choose Ra wa hRa hwa0 hwa1 hA1 hA2u hA2v hA2uv using fun n m =>
    (G n).exists_allowed hzN (P.base_isParam n) (hτ0 n) (hτ4 n)
      (P.rep_isParam n m).bounds.1 (P.rep_isParam n m).bounds.2.1
  refine ⟨fun n => (G n).R, fun n => (G n).u, fun n => (G n).v, Ra, wa,
    fun n k hk => (G n).norm_add_u k hk, fun n k hk => (G n).dual_add_v k hk,
    fun n k hk => ((G n).diag k hk).trans (hτη' n), ?_, ?_, ?_, ?_, ?_, hRa, hwa0, hwa1,
    fun n m k hk => (hA1 n m k hk).1.trans (hτη' n),
    fun n m k hk => (hA1 n m k hk).2.trans (hτη' n),
    fun n m => (hA2u n m).trans (hτη n), fun n m => (hA2v n m).trans (hτη n),
    fun n m T => (hA2uv n m T).trans (mul_le_mul_of_nonneg_right (hτη n) (N.opNorm_nonneg T))⟩
  · -- (R2) off-diagonal: within a region, or tested by the later region
    intro n k hk n' k' hk' hne
    rcases lt_trichotomy n n' with h | rfl | h
    · exact ((G n').test_x k' hk' _
        (Finset.mem_union_left _ ((hcross n n' h).2.2 k hk).1)).trans (hτη' n')
    · exact ((G _).offdiag k hk k' hk' fun h => hne (by rw [h])).trans (hτη' _)
    · exact ((G n).test_f k hk _
        (Finset.mem_union_left _ ((hcross n' n h).2.2 k' hk').2)).trans (hτη' n)
  · -- (R3): the own head, or tested by the later region
    intro n k hk n' hn'
    rcases hn'.lt_or_eq with h | rfl
    · exact ((G n).test_f k hk _ (Finset.mem_union_left _ (hcross n' n h).2.1)).trans (hτη' n)
    · exact ((G _).head k hk).1.trans (hτη' _)
  · intro n k hk n' hn'
    rcases hn'.lt_or_eq with h | rfl
    · exact ((G n).test_x k hk _ (Finset.mem_union_left _ (hcross n' n h).1)).trans (hτη' n)
    · exact ((G _).head k hk).2.trans (hτη' _)
  · -- (R4)
    intro φ ε hε
    exact exists_forall_norm_apply_le (I := fun n k => k ∈ (G n).R)
      (a := fun n k => (G n).u k) hu2 hφs
      (fun n k hk i hi => ((G n).test_f k hk _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hrange n i hi)))).trans (hτn' n)) φ hε
  · intro w ε hε
    exact exists_forall_norm_apply_le' (I := fun n k => k ∈ (G n).R)
      (b := fun n k => (G n).v k) hv2 hws
      (fun n k hk i hi => ((G n).test_x k hk _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hrange n i hi)))).trans (hτn' n)) w hε

/-- **The codes of the cells** (blueprint §7.5, second part): code families (`exists_codeFamily`)
cell by cell along the enumeration `Nat.pair` of `ℕ × ℕ`, each tested against the codes of the
earlier cells, the heads of the own base point and representative, the residuals `u n k`,
`v n k` (`k ∈ R n`) of the own region, and `φ i`, `w i` (`i ≤ n`) for dense sequences `φ`, `w`
of `X*`, `X`, with tolerance `min η (1 / (n + 1))`. The conclusions are the fields (C1)–(C5) of
`Families`. -/
theorem exists_code_cells [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ρ r d : ℝ}
    (P : Partition N ρ r d) (R : ℕ → Finset ℕ) (u : ℕ → ℕ → X) (v : ℕ → ℕ → StrongDual 𝕜 X)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ → ℕ → Finset ℕ) (wc : ℕ → ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → X)
      (e' : ℕ → ℕ → ℕ → StrongDual 𝕜 X),
      (∀ n m j, 0 ≤ wc n m j) ∧ (∀ n m, ∑ j ∈ Q n m, wc n m j = 1) ∧
      (∀ n m, ∀ j ∈ Q n m, N (e n m j) ≤ 3) ∧ (∀ n m, ∀ j ∈ Q n m, N.dual (e' n m j) ≤ 3) ∧
      (∀ n m, ∀ j ∈ Q n m, e' n m j (e n m j) = 1) ∧
      (∀ n m (T : X →L[𝕜] X),
        ‖∑ j ∈ Q n m, ((wc n m j : ℝ) : 𝕜) * e' n m j (T (e n m j)) - z T‖ ≤ η * N.opNorm T) ∧
      (∀ n m, ∀ j ∈ Q n m, ∀ n' m', ∀ j' ∈ Q n' m', (n, m, j) ≠ (n', m', j') →
        ‖e' n' m' j' (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.base n).x‖ ≤ η ∧ ‖(P.base n).f (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ∀ k ∈ R n, ‖e' n m j (u n k)‖ ≤ η ∧ ‖v n k (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.rep n m).x‖ ≤ η ∧ ‖(P.rep n m).f (e n m j)‖ ≤ η) ∧
      (∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖φ (e n m j)‖ ≤ ε) ∧
      ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖e' n m j w‖ ≤ ε := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨φs, hφs⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨ws, hws⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨σ, hσ0, hση, hσn⟩ : ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ (∀ n, σ n ≤ η) ∧
      ∀ n, σ n ≤ 1 / ((n : ℝ) + 1) :=
    ⟨fun n => min η (1 / ((n : ℝ) + 1)), fun n => lt_min hη (by positivity),
      fun n => min_le_left _ _, fun n => min_le_right _ _⟩
  have hrange : ∀ n i, i ≤ n → i ∈ Finset.range (n + 1) := fun n i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  -- the test sets of the cell `(n, m)`
  obtain ⟨CX, hCX⟩ : ∃ CX : ℕ × ℕ → Finset X, ∀ n m, (P.base n).x ∈ CX (n, m) ∧
      (P.rep n m).x ∈ CX (n, m) ∧ (∀ k ∈ R n, u n k ∈ CX (n, m)) ∧
      ∀ i ≤ n, ws i ∈ CX (n, m) :=
    ⟨fun c => insert (P.base c.1).x (insert (P.rep c.1 c.2).x
      ((R c.1).image (u c.1) ∪ (Finset.range (c.1 + 1)).image ws)), fun n m =>
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))),
        fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrange n i hi))))⟩⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℕ × ℕ → Finset (StrongDual 𝕜 X), ∀ n m, (P.base n).f ∈ CF (n, m) ∧
      (P.rep n m).f ∈ CF (n, m) ∧ (∀ k ∈ R n, v n k ∈ CF (n, m)) ∧
      ∀ i ≤ n, φs i ∈ CF (n, m) :=
    ⟨fun c => insert (P.base c.1).f (insert (P.rep c.1 c.2).f
      ((R c.1).image (v c.1) ∪ (Finset.range (c.1 + 1)).image φs)), fun n m =>
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))),
        fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrange n i hi))))⟩⟩
  -- the recursion over the cells, enumerated by `Nat.pair`
  obtain ⟨ct, H, hH⟩ := exists_accum_choice
    (Fam := fun t s => CodeFamily N z (σ (Nat.unpair t).1) (s.1 ∪ CX (Nat.unpair t))
      (s.2 ∪ CF (Nat.unpair t)))
    (fun t s => exists_codeFamily hinf hX hT hz N hz1 hzK _ _ (hσ0 _))
    (fun t s F => (F.Q.image F.e, F.Q.image F.e'))
  have hσt : ∀ n m, σ (Nat.unpair (Nat.pair n m)).1 = σ n := fun n m => by
    rw [Nat.unpair_pair]
  have htx : ∀ n m, ∀ j ∈ (H (Nat.pair n m)).Q, ∀ x,
      x ∈ (ct (Nat.pair n m)).1 ∨ x ∈ CX (n, m) → ‖(H (Nat.pair n m)).e' j x‖ ≤ σ n := by
    intro n m j hj x hx
    refine ((H (Nat.pair n m)).test_x j hj x (Finset.mem_union.2 ?_)).trans (hσt n m).le
    rwa [Nat.unpair_pair]
  have htf : ∀ n m, ∀ j ∈ (H (Nat.pair n m)).Q, ∀ φ,
      φ ∈ (ct (Nat.pair n m)).2 ∨ φ ∈ CF (n, m) → ‖φ ((H (Nat.pair n m)).e j)‖ ≤ σ n := by
    intro n m j hj φ hφ
    refine ((H (Nat.pair n m)).test_f j hj φ (Finset.mem_union.2 ?_)).trans (hσt n m).le
    rwa [Nat.unpair_pair]
  have hcross : ∀ t' t, t' < t → ∀ j ∈ (H t').Q, (H t').e j ∈ (ct t).1 ∧ (H t').e' j ∈ (ct t).2 :=
    fun t' t h j hj => ⟨(hH t' t h).1 (Finset.mem_image_of_mem _ hj),
      (hH t' t h).2 (Finset.mem_image_of_mem _ hj)⟩
  have he3 : ∀ n (i : ℕ × ℕ), i.2 ∈ (H (Nat.pair n i.1)).Q →
      ‖(H (Nat.pair n i.1)).e i.2‖ ≤ N.lower⁻¹ * 3 := fun n i hi =>
    (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left ((H _).norm_e _ hi)
      (inv_nonneg.2 N.lower_pos.le))
  have he'3 : ∀ n (i : ℕ × ℕ), i.2 ∈ (H (Nat.pair n i.1)).Q →
      ‖(H (Nat.pair n i.1)).e' i.2‖ ≤ N.dual.lower⁻¹ * 3 := fun n i hi =>
    (N.dual.norm_le_mul _).trans (mul_le_mul_of_nonneg_left ((H _).dual_e' _ hi)
      (inv_nonneg.2 N.dual.lower_pos.le))
  refine ⟨fun n m => (H (Nat.pair n m)).Q, fun n m => (H (Nat.pair n m)).w,
    fun n m => (H (Nat.pair n m)).e, fun n m => (H (Nat.pair n m)).e',
    fun n m => (H (Nat.pair n m)).w_nonneg, fun n m => (H (Nat.pair n m)).w_sum,
    fun n m => (H (Nat.pair n m)).norm_e, fun n m => (H (Nat.pair n m)).dual_e',
    fun n m => (H (Nat.pair n m)).e'_e, fun n m T => ?_, ?_,
    fun n m j hj => ⟨(htx n m j hj _ (Or.inr (hCX n m).1)).trans (hση n),
      (htf n m j hj _ (Or.inr (hCF n m).1)).trans (hση n)⟩,
    fun n m j hj k hk => ⟨(htx n m j hj _ (Or.inr ((hCX n m).2.2.1 k hk))).trans (hση n),
      (htf n m j hj _ (Or.inr ((hCF n m).2.2.1 k hk))).trans (hση n)⟩,
    fun n m j hj => ⟨(htx n m j hj _ (Or.inr (hCX n m).2.1)).trans (hση n),
      (htf n m j hj _ (Or.inr (hCF n m).2.1)).trans (hση n)⟩,
    fun φ ε hε => ?_, fun w ε hε => ?_⟩
  · -- (C2)
    exact ((H (Nat.pair n m)).mazur T).trans (mul_le_mul_of_nonneg_right
      ((hσt n m).le.trans (hση n)) (N.opNorm_nonneg T))
  · -- (C3): within a cell, or tested by the later cell
    intro n m j hj n' m' j' hj' hne
    by_cases hc : n = n' ∧ m = m'
    · obtain ⟨rfl, rfl⟩ := hc
      exact ((H _).offdiag j hj j' hj' fun h => hne (by rw [h])).trans
        ((hσt _ _).le.trans (hση _))
    · have hp : Nat.pair n m ≠ Nat.pair n' m' := fun h => hc (Nat.pair_eq_pair.1 h)
      rcases lt_or_gt_of_ne hp with h | h
      · exact (htx n' m' j' hj' _ (Or.inl (hcross _ _ h j hj).1)).trans (hση n')
      · exact (htf n m j hj _ (Or.inl (hcross _ _ h j' hj').2)).trans (hση n)
  · -- (C5)
    obtain ⟨n₀, hn₀⟩ := exists_forall_norm_apply_le
      (I := fun n (i : ℕ × ℕ) => i.2 ∈ (H (Nat.pair n i.1)).Q)
      (a := fun n i => (H (Nat.pair n i.1)).e i.2) he3 hφs
      (fun n i hi k hk => (htf n i.1 i.2 hi _ (Or.inr ((hCF n i.1).2.2.2 k hk))).trans (hσn n))
      φ hε
    exact ⟨n₀, fun n hn m j hj => hn₀ n hn (m, j) hj⟩
  · obtain ⟨n₀, hn₀⟩ := exists_forall_norm_apply_le'
      (I := fun n (i : ℕ × ℕ) => i.2 ∈ (H (Nat.pair n i.1)).Q)
      (b := fun n i => (H (Nat.pair n i.1)).e' i.2) he'3 hws
      (fun n i hi k hk => (htx n i.1 i.2 hi _ (Or.inr ((hCX n i.1).2.2.2 k hk))).trans (hσn n))
      w hε
    exact ⟨n₀, fun n hn m j hj => hn₀ n hn (m, j) hj⟩

/-- **The finite families exist** (blueprint §7.5, leaf): residual families region by region
(`exists_residualFamily` at `base n`, then `ResidualFamily.exists_allowed` for every cell), then
code families cell by cell along an enumeration of `ℕ × ℕ` (`exists_codeFamily`), each tested
against the finitely many earlier objects and against `φ i`, `w i` (`i ≤ n`) for dense sequences
`φ`, `w` of `X*`, `X`, with tolerance `≤ 1 / (n + 1)`. -/
theorem exists_families [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : Partition N ρ r d) {η : ℝ}
    (hη : 0 < η) : Nonempty (Families N z P η) := by
  obtain ⟨R, u, v, Ra, wa, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16⟩ := exists_residual_regions hX hT hz hz1 hzK hzN P hη
  obtain ⟨Q, wc, e, e', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    exists_code_cells hinf hX hT hz hz1 hzK P R u v hη
  exact ⟨⟨R, u, v, Ra, wa, Q, wc, e, e', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩⟩

end NormAttainment
