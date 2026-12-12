module

public import NormAttainment.Construction.Legal

/-!
# (low:escapeop): the scalar `λ` of an operator

For an operator `T` on `X` write `T_{jk} = e_j^*(T e_k)`.

**Informal proof, adapted to the Lean definitions.** Everything rests on (low:legal)
(`tendsto_entry_apply_of_valid`) applied to *symmetrized entries* (`symEntry`). Let `a ∈ V` be
an atom, `y` a finitely supported vector over `F₀`, `b = a(y)` (`= pair a.f y`), and `k` a
coordinate with `a.f k = 0 = y k`. For `σ = ±1` the entry

  `x_σ = y / 2 + (σ b / 2) e_k`,  `d_σ = a / 2 - (σ / 2) e_k^*`

is valid over `V` as soon as its interval `I` contains `a.I`, the level of `k` and the support
of `y` (`symEntry_valid`): the coefficients lie in `F₀`, `‖1/2‖ + ‖σ/2‖ = 1`, and
`d_σ(x_σ) = b/4 - σ² b/4 = 0`. Moreover `‖x_σ‖ ≤ ‖y‖/2 + ‖b‖/2` (`norm_symEntry_x_le`), and the
terms odd in `σ` cancel (`sum_symEntry`):

  `d_1(T x_1) + d_{-1}(T x_{-1}) = (a(T y) - b T_{kk}) / 2`.

Hence (`tendsto_sym`): along such data with `‖y_i‖ ≤ 1`, `|b_i| ≤ 1` and entry intervals going to
infinity, `a_i(T y_i) - b_i T_{k_i k_i} → 0`.

1. *The diagonal converges* (`cauchySeq_diag`). Otherwise there are `ε > 0` and `n_N ≥ N` with
   `|T_{n_N n_N} - T_{NN}| ≥ ε` for every `N` (then `n_N ≠ N`). Take `a = e_{n_N}^*`,
   `y = e_{n_N}`, `b = 1`, `k = N` and `I` the hull of the levels of `n_N` and `N`, whose left
   end is the level of `N`, which tends to infinity: `T_{n_N n_N} - T_{NN} → 0`, a contradiction.
   Let `λ` be the limit (`𝕜` is complete).
2. *Escaping atoms* (`tendsto_escape`). Let `x_i` be vectors over `F₀` supported above level
   `l_i → ∞` with `‖x_i‖ ≤ 1`, and `v_i` escaping atoms. Put `b_i = v_i(x_i)` (in `F₀`,
   `|b_i| ≤ 1`), let `B_i` be a level beyond `v_i.I` and the support of `x_i`, `k_i` the first
   coordinate of level `B_i` (so `v_i.f k_i = 0 = x_i k_i`), and
   `I_i = [min (lo v_i.I) (max (l_i + 1) t₀), B_i]`. Then `lo I_i → ∞`, so
   `v_i(T x_i) - b_i T_{k_i k_i} → 0`, while `b_i (T_{k_i k_i} - λ) → 0` since `k_i → ∞`. The sum
   of the two is `v_i((T - λ I) x_i)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The levels of the coordinates tend to infinity. -/
theorem tendsto_lev (t₀ : ℕ) : Tendsto (lev t₀) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨levelStart t₀ b, fun j hj => ?_⟩
  by_contra h
  push Not at h
  have h1 := lt_levelStart_lev_succ t₀ j
  have h2 := levelStart_mono t₀ (show lev t₀ j + 1 ≤ b by omega)
  omega

theorem lev_levelStart {t₀ t : ℕ} (ht : t₀ ≤ t) : lev t₀ (levelStart t₀ t) = t := by
  simpa using lev_levelStart_add (c := 0) ht (pow_pos (by norm_num) t)

theorem half_mem_F₀ : (1 / 2 : 𝕜) ∈ F₀ 𝕜 S := div_mem (one_mem _) (ofNat_mem _ 2)

/-- The symmetrized entry: interval `I`, vector `y / 2 + (σ b / 2) e_k` and functional
`a / 2 - (σ / 2) e_k^*`. -/
def symEntry (I : LevelInterval) (a : Atom 𝕜) (y : ℕ →₀ 𝕜) (k : ℕ) (b σ : 𝕜) : Entry 𝕜 :=
  ⟨I, (1 / 2 : 𝕜) • y + (σ * b / 2) • Finsupp.single k 1, ![1 / 2, -σ / 2],
    ![a, coordAtom 𝕜 S k]⟩

variable {S}

theorem symEntry_x (I : LevelInterval) (a : Atom 𝕜) (y : ℕ →₀ 𝕜) (k : ℕ) (b σ : 𝕜) :
    (symEntry S I a y k b σ).x = (1 / 2 : 𝕜) • y + (σ * b / 2) • Finsupp.single k 1 := rfl

theorem symEntry_d (I : LevelInterval) (a : Atom 𝕜) (y : ℕ →₀ 𝕜) (k : ℕ) (b σ : 𝕜) :
    (symEntry S I a y k b σ).d = (1 / 2 : 𝕜) • a.f + (-σ / 2) • Finsupp.single k 1 := by
  simp [Entry.d, symEntry, Fin.sum_univ_two, coordAtom]

/-- Validity of the symmetrized entries. -/
theorem symEntry_valid {I : LevelInterval} {a : Atom 𝕜} {y : ℕ →₀ 𝕜} {k : ℕ} {b σ : 𝕜}
    (hσ : σ = 1 ∨ σ = -1) (ht₀ : S.t₀ ≤ I.lo) (ha : a ∈ V 𝕜 S) (haI : a.I ⊆ I)
    (hkI : lev S.t₀ k ∈ I) (hy : y.support ⊆ I.coords S.t₀) (hyF : ∀ j, y j ∈ F₀ 𝕜 S)
    (hb : b ∈ F₀ 𝕜 S) (hak : a.f k = 0) (hyk : y k = 0) (hpair : pair a.f y = b) :
    (symEntry S I a y k b σ).Valid S (V 𝕜 S) := by
  classical
  have hσF : σ ∈ F₀ 𝕜 S := by
    rcases hσ with rfl | rfl
    exacts [one_mem _, neg_mem (one_mem _)]
  have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨ht₀, ?_, fun j => ?_, fun i => ?_, ?_,
    fun i _ => ?_, fun i _ => ?_, ?_⟩
  · intro j hj
    rw [symEntry_x] at hj
    rcases Finset.mem_union.1 (Finsupp.support_add hj) with h | h
    · exact hy (Finsupp.support_smul h)
    · have h' := Finsupp.support_single_subset (Finsupp.support_smul h)
      rw [Finset.mem_singleton] at h'
      subst h'
      exact LevelInterval.mem_coords.2 hkI
  · rw [symEntry_x]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    refine add_mem (mul_mem (half_mem_F₀ S) (hyF j)) (mul_mem ?_ ?_)
    · exact div_mem (mul_mem hσF hb) (ofNat_mem _ 2)
    · split_ifs
      exacts [one_mem _, zero_mem _]
  · fin_cases i
    · exact half_mem_F₀ S
    · exact div_mem (neg_mem hσF) (ofNat_mem _ 2)
  · simp only [symEntry, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, norm_neg, hσn]
    norm_num
  · fin_cases i
    · exact ha
    · exact coordAtom_mem_V k
  · fin_cases i
    · exact haI
    · exact ⟨hkI.1, hkI.2⟩
  · rw [symEntry_d, symEntry_x]
    simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
      pair_single_left, pair_single_right, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hak, hyk, hpair]
    rcases hσ with rfl | rfl <;> ring

theorem norm_symEntry_x_le (I : LevelInterval) (a : Atom 𝕜) {y : ℕ →₀ 𝕜} (k : ℕ) {b σ : 𝕜}
    (hσ : σ = 1 ∨ σ = -1) (hy : ‖ι 𝕜 S y‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖ι 𝕜 S (symEntry S I a y k b σ).x‖ ≤ 1 := by
  have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [symEntry_x, map_add, map_smul, map_smul]
  calc _ ≤ ‖(1 / 2 : 𝕜) • ι 𝕜 S y‖ + ‖(σ * b / 2) • ι 𝕜 S (Finsupp.single k 1)‖ :=
        norm_add_le _ _
    _ = 1 / 2 * ‖ι 𝕜 S y‖ + ‖b‖ / 2 := by
        simp only [norm_smul, norm_ι_single, norm_div, norm_mul, hσn, norm_one,
          RCLike.norm_ofNat]
        ring
    _ ≤ 1 / 2 * 1 + 1 / 2 := by gcongr
    _ = 1 := by norm_num

/-- The terms odd in `σ` cancel: `d_1(T x_1) + d_{-1}(T x_{-1}) = (a(T y) - b T_{kk}) / 2`. -/
theorem sum_symEntry (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (I : LevelInterval) (a : Atom 𝕜)
    (y : ℕ →₀ 𝕜) (k : ℕ) (b : 𝕜) :
    toDual 𝕜 S (symEntry S I a y k b 1).d (T (ι 𝕜 S (symEntry S I a y k b 1).x)) +
      toDual 𝕜 S (symEntry S I a y k b (-1)).d (T (ι 𝕜 S (symEntry S I a y k b (-1)).x)) =
    (toDual 𝕜 S a.f (T (ι 𝕜 S y)) -
      b * coordFun 𝕜 S k (T (ι 𝕜 S (Finsupp.single k 1)))) / 2 := by
  simp only [symEntry_d, symEntry_x, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    ← coordFun_eq_toDual]
  ring

/-- **The symmetrization argument**: along valid data with entry intervals going to infinity,
`a_i(T y_i) - b_i T_{k_i k_i} → 0`. -/
theorem tendsto_sym (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) {I : ℕ → LevelInterval}
    {a : ℕ → Atom 𝕜} {y : ℕ → ℕ →₀ 𝕜} {k : ℕ → ℕ} {b : ℕ → 𝕜} (ha : ∀ i, a i ∈ V 𝕜 S)
    (haI : ∀ i, (a i).I ⊆ I i) (hkI : ∀ i, lev S.t₀ (k i) ∈ I i)
    (hy : ∀ i, (y i).support ⊆ (I i).coords S.t₀) (hyF : ∀ i j, y i j ∈ F₀ 𝕜 S)
    (hb : ∀ i, b i ∈ F₀ 𝕜 S) (hak : ∀ i, (a i).f (k i) = 0) (hyk : ∀ i, y i (k i) = 0)
    (hpair : ∀ i, pair (a i).f (y i) = b i) (hy1 : ∀ i, ‖ι 𝕜 S (y i)‖ ≤ 1)
    (hb1 : ∀ i, ‖b i‖ ≤ 1) (ht₀ : ∀ i, S.t₀ ≤ (I i).lo)
    (hI : Tendsto (fun i => (I i).lo) atTop atTop) :
    Tendsto (fun i => toDual 𝕜 S (a i).f (T (ι 𝕜 S (y i))) -
      b i * coordFun 𝕜 S (k i) (T (ι 𝕜 S (Finsupp.single (k i) 1)))) atTop (𝓝 0) := by
  have h : ∀ σ : 𝕜, (σ = 1 ∨ σ = -1) → Tendsto (fun i =>
      toDual 𝕜 S (symEntry S (I i) (a i) (y i) (k i) (b i) σ).d
        (T (ι 𝕜 S (symEntry S (I i) (a i) (y i) (k i) (b i) σ).x))) atTop (𝓝 0) :=
    fun σ hσ => tendsto_entry_apply_of_valid S T _
      (fun i => symEntry_valid hσ (ht₀ i) (ha i) (haI i) (hkI i) (hy i) (hyF i) (hb i) (hak i)
        (hyk i) (hpair i))
      (fun i => norm_symEntry_x_le _ _ _ hσ (hy1 i) (hb1 i)) hI
  have h2 := ((h 1 (Or.inl rfl)).add (h (-1) (Or.inr rfl))).const_mul 2
  rw [add_zero, mul_zero] at h2
  refine h2.congr fun i => ?_
  rw [sum_symEntry]
  ring

variable (S)

/-- **(low:escapeop), first part**: the diagonal entries `T_{jj}` form a Cauchy sequence. -/
theorem cauchySeq_diag (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) :
    CauchySeq fun j => coordFun 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1))) := by
  classical
  rw [Metric.cauchySeq_iff']
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose n hn hdist using hcon
  have hne : ∀ N, n N ≠ N := fun N h => by
    have := hdist N
    rw [h, dist_self] at this
    linarith
  have hlim := tendsto_sym T
    (I := fun N => LevelInterval.hull (.single (lev S.t₀ (n N))) (.single (lev S.t₀ N)))
    (a := fun N => coordAtom 𝕜 S (n N)) (y := fun N => Finsupp.single (n N) 1) (k := fun N => N)
    (b := fun _ => 1) (fun N => coordAtom_mem_V _)
    (fun N => LevelInterval.subset_hull_left _ _)
    (fun N => LevelInterval.mem_of_subset (LevelInterval.subset_hull_right _ _)
      (LevelInterval.lev_mem_single _ _))
    (fun N => Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2
      (LevelInterval.coords_mono (LevelInterval.subset_hull_left _ _)
        (LevelInterval.mem_coords_single _ _))))
    (fun N j => by
      simp only [Finsupp.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _])
    (fun _ => one_mem _)
    (fun N => by simp [coordAtom, hne N])
    (fun N => by simp [hne N])
    (fun N => by simp [coordAtom])
    (fun N => (norm_ι_single _).le) (fun _ => by rw [norm_one])
    (fun N => le_min (t₀_le_lev _ _) (t₀_le_lev _ _))
    (tendsto_atTop_mono (fun N => le_min (lev_mono _ (hn N)) le_rfl) (tendsto_lev S.t₀))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim ε hε
  have h1 := hN₀ N₀ le_rfl
  have h2 : ε ≤ dist (coordFun 𝕜 S (n N₀) (T (ι 𝕜 S (Finsupp.single (n N₀) 1))))
      (coordFun 𝕜 S N₀ (T (ι 𝕜 S (Finsupp.single N₀ 1)))) := hdist N₀
  have h3 : toDual 𝕜 S (coordAtom 𝕜 S (n N₀)).f = coordFun 𝕜 S (n N₀) :=
    (coordFun_eq_toDual _).symm
  rw [dist_zero_right, h3, one_mul, ← dist_eq_norm] at h1
  linarith

/-- **(low:escapeop), second part**: if `T_{jj} → λ`, then `v_i((T - λ I) x_i) → 0` for vectors
`x_i` over `F₀` in the unit ball supported above levels `l_i → ∞` and escaping atoms `v_i`. -/
theorem tendsto_escape (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) {c : 𝕜}
    (hc : Tendsto (fun j => coordFun 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1)))) atTop (𝓝 c))
    (x : ℕ → ℕ →₀ 𝕜) (l : ℕ → ℕ) (v : ℕ → ↥(V 𝕜 S)) (hl : Tendsto l atTop atTop)
    (hxF : ∀ i j, x i j ∈ F₀ 𝕜 S) (hxl : ∀ i, ∀ j ∈ (x i).support, l i < lev S.t₀ j)
    (hx1 : ∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1) (hv : Escaping S v) :
    Tendsto (fun i => atomEval 𝕜 S (v i)
      ((T - c • ContinuousLinearMap.id 𝕜 (Space 𝕜 S)) (ι 𝕜 S (x i)))) atTop (𝓝 0) := by
  classical
  have hbasic : ∀ i, (v i).1.Basic S := fun i => basic_of_mem_V S _ (v i).2
  set B : ℕ → ℕ := fun i => (v i).1.I.hi + (x i).support.sup (lev S.t₀) + S.t₀ + 1 with hBdef
  set k : ℕ → ℕ := fun i => levelStart S.t₀ (B i) with hkdef
  have hlevk : ∀ i, lev S.t₀ (k i) = B i := fun i => lev_levelStart (by simp only [hBdef]; omega)
  have hloB : ∀ i, min (v i).1.I.lo (max (l i + 1) S.t₀) ≤ B i := fun i => by
    have := (v i).1.I.lo_le_hi
    have := min_le_left (v i).1.I.lo (max (l i + 1) S.t₀)
    simp only [hBdef]
    omega
  set I : ℕ → LevelInterval := fun i => ⟨min (v i).1.I.lo (max (l i + 1) S.t₀), B i, hloB i⟩
    with hIdef
  set b : ℕ → 𝕜 := fun i => pair (v i).1.f (x i) with hbdef
  have hsym := tendsto_sym T (I := I) (a := fun i => (v i).1) (y := x) (k := k) (b := b)
    (fun i => (v i).2)
    (fun i => ⟨min_le_left _ _, by simp only [hIdef, hBdef]; omega⟩)
    (fun i => by rw [hlevk]; exact ⟨hloB i, le_rfl⟩)
    (fun i j hj => by
      have h1 := hxl i j hj
      have h2 := t₀_le_lev S.t₀ j
      have h3 : lev S.t₀ j ≤ (x i).support.sup (lev S.t₀) := Finset.le_sup hj
      refine LevelInterval.mem_coords.2 ⟨?_, ?_⟩
      · exact (min_le_right _ _).trans (max_le (by omega) h2)
      · simp only [hIdef, hBdef]
        omega)
    hxF
    (fun i => by
      show pair (v i).1.f (x i) ∈ F₀ 𝕜 S
      rw [pair_eq_sum_of_subset _ _ subset_rfl]
      exact sum_mem fun j _ => mul_mem (mem_F₀_of_mem_V S (v i).2 j) (hxF i j))
    (fun i => (hbasic i).support_I fun h => by
      have h' := (LevelInterval.mem_coords.1 h).2
      rw [hlevk] at h'
      simp only [hBdef] at h'
      omega)
    (fun i => by
      by_contra h
      have h3 : lev S.t₀ (k i) ≤ (x i).support.sup (lev S.t₀) :=
        Finset.le_sup (Finsupp.mem_support_iff.2 h)
      rw [hlevk] at h3
      simp only [hBdef] at h3
      omega)
    (fun i => rfl) hx1 (fun i => (norm_pair_le_norm_ι (v i).2 (x i)).trans (hx1 i))
    (fun i => le_min (hbasic i).t₀_le (le_max_right _ _))
    (tendsto_atTop.2 fun N => ((hv.eventually_ge_atTop N).and
      ((tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (le_max_left _ _)) hl).eventually_ge_atTop
        N)).mono fun i h => le_min h.1 h.2)
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => by
    have := sub_le_levelStart S.t₀ (B i)
    have := (v i).1.I.lo_le_hi
    simp only [hkdef, hBdef] at *
    omega) hv
  have h2 : Tendsto (fun i => b i * (coordFun 𝕜 S (k i) (T (ι 𝕜 S (Finsupp.single (k i) 1))) - c))
      atTop (𝓝 0) := by
    have hT : Tendsto (fun i => ‖coordFun 𝕜 S (k i) (T (ι 𝕜 S (Finsupp.single (k i) 1))) - c‖)
        atTop (𝓝 0) := by
      have := (tendsto_sub_nhds_zero_iff.2 (hc.comp hk)).norm
      rwa [norm_zero] at this
    refine squeeze_zero_norm (fun i => ?_) hT
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((norm_pair_le_norm_ι (v i).2 (x i)).trans (hx1 i))
  have h3 := hsym.add h2
  rw [add_zero] at h3
  refine h3.congr fun i => ?_
  have hev : atomEval 𝕜 S (v i) = toDual 𝕜 S (v i).1.f := (toDual_eq_atomEval (v i).2).symm
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
    smul_eq_mul, atomEval_ι, hbdef]
  rw [hev]
  ring

/-- **(low:escapeop)**: this is `exists_escapeop` of `Construction/Operators.lean`. -/
theorem exists_tendsto_diag_and_escape (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) :
    ∃ c : 𝕜, Tendsto (fun j => coordFun 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1)))) atTop (𝓝 c) ∧
      ∀ (x : ℕ → ℕ →₀ 𝕜) (l : ℕ → ℕ) (v : ℕ → ↥(V 𝕜 S)), Tendsto l atTop atTop →
        (∀ i j, x i j ∈ F₀ 𝕜 S) → (∀ i, ∀ j ∈ (x i).support, l i < lev S.t₀ j) →
        (∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1) → Escaping S v →
        Tendsto (fun i => atomEval 𝕜 S (v i)
          ((T - c • ContinuousLinearMap.id 𝕜 (Space 𝕜 S)) (ι 𝕜 S (x i)))) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_diag S T)
  exact ⟨c, hc, fun x l v hl hxF hxl hx1 hv => tendsto_escape S T hc x l v hl hxF hxl hx1 hv⟩

end NormAttainment.Construction
