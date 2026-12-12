module

public import NormAttainment.Construction.Counting

/-!
# The selection (low:select)

**Informal proof, adapted to the definitions of `Construction/Tests.lean`.** Let `x_i` be a
sequence in the unit ball of `X`.

1. *Extraction.* The values `R_K(x_i) = rootSup S K (x i)` and `P_n^0(x_i) = weakSup S n (x i)`
   lie in `[0, 1]` (by (low:four)). A countable product of compact intervals is compact and
   first countable, so a subsequence (`φ`) makes both lists converge coordinatewise, to `ℓ¹_K`
   and `ℓ²_n`. Every finite partial sum of `(ℓ¹_K)^4` and of `(ℓ²_n)^4` is at most `1`
   (limits of the bounds (low:four)), so both are summable.
2. *Choice of `K₀` and `P(m)`.* Fix a block label `m`, `δ = D_m^{-1/2}`, `η = δ^4 / 4`. By
   summability there are finite sets `s₁, s₂` off which the sums of `(ℓ¹)^4` are `< η/4` and of
   `(ℓ²)^4` are `< η/(4K₀)`, where `K₀ = max s₁ + 1`. Put `N = max s₂` and
   `P(m) = τ_m + t₀ + m^{10} + τ_N + 1`. Then `τ_n > P(m)` forces `n > N` (`τ` is monotone).
3. *The combined list.* On the index type `ℕ ⊕ ℕ` put
   `c(y)(inl K) = R_K(y)` for `K > K₀` and `c(y)(inr n) = K₀^{1/4} P_n^0(y)` for `τ_n > P(m)`
   (and `0` otherwise). Each `c(y)^4` is summable, and the coordinatewise limit `λ` of `c(x_i)`
   has all finite sums of `λ^4` at most `η/2`.
4. *Gliding hump* (`exists_gliding_hump`). Choose the `m` terms in turn: the next term `x_j`
   has `∑_{k ∈ U} c(x_j)(k)^4 < η` on the finite set `U` of coordinates used so far (pointwise
   convergence), and its own finite set `F_j` outside which its sums are `< η` (summability);
   its exceptional set is `E = F_j \ U`. The sets `E_i` are pairwise disjoint and outside `E_i`
   the sums of `c(x_{ψ i})^4` are `< 2η ≤ δ^4`.
5. *The decomposition* (any valid test family `F`). Assign to each label `n` of `F` the
   coordinate `inl K(n)` if `F` is strong and `K(n) = (F.record n).root > K₀`, and `inr n`
   otherwise. Let `e_{in} = P_n^A(x_i)` if the coordinate of `n` lies in `E_i` and `β_{in}` the
   rest. Then `‖e_i‖_4 ≤ ‖x_i‖ ≤ 1` (low:four), the `e_i` have disjoint supports, and
   `‖β_i‖_4^4` is at most the sum of `c(x_i)(k)^4` over the coordinates `k ∉ E_i` used: for
   `k = inl K` the strong rule puts all labels of root `K` in one record, and
   `∑_{K(n) = K} (P_n^A)^4 ≤ R_K^4` (`sum_blockSup_pow_four_le_rootSup`); for `k = inr n`,
   `P_n^A ≤ (s_K/t_K) P_n^0 = K^{1/4} P_n^0 ≤ K₀^{1/4} P_n^0` for strong families with `K ≤ K₀`
   and `P_n^A = P_n^0`-bounded for weak ones (`blockSup_le_rpow_mul_weakSup`).
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-! ### Bounds for the suprema of block tests -/

/-- A valid block test evaluates with modulus at most `‖y‖` (with either weight). -/
theorem ruleWeight_mul_eval_le (strong : Bool) {B : BlockTest 𝕜} {n : ℕ} (hB : B.Valid S n)
    (y : Space 𝕜 S) : ruleWeight strong B.record.root * B.eval S n y ≤ ‖y‖ := by
  have h := sum_norm_blockTestVal_pow_four_le S strong {n} (fun _ => B)
    (fun n' hn' => by rw [Finset.mem_singleton.1 hn']; exact hB) (fun _ _ _ _ _ _ => rfl) y
  rw [Finset.sum_singleton, norm_blockTestVal] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h

theorem BlockTest.eval_nonneg (B : BlockTest 𝕜) (n : ℕ) (y : Space 𝕜 S) : 0 ≤ B.eval S n y :=
  mul_nonneg (qCoef_nonneg _ _) (norm_nonneg _)

theorem TestFamily.weight_nonneg (F : TestFamily 𝕜) (n : ℕ) : 0 ≤ F.weight n := by
  unfold TestFamily.weight; split_ifs; exacts [sL_nonneg _, tL_nonneg _]

theorem TestFamily.weight_eq (F : TestFamily 𝕜) (n : ℕ) :
    F.weight n = ruleWeight F.strong (F.record n).root := rfl

theorem TestFamily.blockSup_nonneg (F : TestFamily 𝕜) (n : ℕ) (y : Space 𝕜 S) :
    0 ≤ F.blockSup S n y :=
  Real.iSup_nonneg fun B => mul_nonneg (F.weight_nonneg n) (B.1.eval_nonneg S n y)

theorem TestFamily.blockSup_bddAbove (F : TestFamily 𝕜) (n : ℕ) (y : Space 𝕜 S) :
    BddAbove (Set.range fun B : {B : BlockTest 𝕜 // B.Valid S n ∧ B.record = F.record n ∧
      B.blk = F.blk n} => F.weight n * B.1.eval S n y) := by
  refine ⟨‖y‖, ?_⟩
  rintro _ ⟨B, rfl⟩
  have := ruleWeight_mul_eval_le S F.strong B.2.1 y
  rw [B.2.2.1] at this
  exact this

/-- Every admissible block test is below the block supremum. -/
theorem TestFamily.le_blockSup (F : TestFamily 𝕜) {n : ℕ} {B : BlockTest 𝕜} (hB : B.Valid S n)
    (hr : B.record = F.record n) (hb : B.blk = F.blk n) (y : Space 𝕜 S) :
    F.weight n * B.eval S n y ≤ F.blockSup S n y :=
  le_ciSup (f := fun B : {B : BlockTest 𝕜 // B.Valid S n ∧ B.record = F.record n ∧
      B.blk = F.blk n} => F.weight n * B.1.eval S n y) (F.blockSup_bddAbove S n y)
    ⟨B, hB, hr, hb⟩

theorem weakSup_nonneg (n : ℕ) (y : Space 𝕜 S) : 0 ≤ weakSup S n y :=
  Real.iSup_nonneg fun B => mul_nonneg (tL_nonneg _) (B.1.eval_nonneg S n y)

theorem weakSup_bddAbove (n : ℕ) (y : Space 𝕜 S) :
    BddAbove (Set.range fun B : {B : BlockTest 𝕜 // B.Valid S n} =>
      tL B.1.record.root * B.1.eval S n y) :=
  ⟨‖y‖, by rintro _ ⟨B, rfl⟩; exact ruleWeight_mul_eval_le S false B.2 y⟩

theorem le_weakSup {n : ℕ} {B : BlockTest 𝕜} (hB : B.Valid S n) (y : Space 𝕜 S) :
    tL B.record.root * B.eval S n y ≤ weakSup S n y :=
  le_ciSup (f := fun B : {B : BlockTest 𝕜 // B.Valid S n} => tL B.1.record.root * B.1.eval S n y)
    (weakSup_bddAbove S n y) ⟨B, hB⟩

theorem weakSup_le (n : ℕ) (y : Space 𝕜 S) : weakSup S n y ≤ ‖y‖ :=
  Real.iSup_le (fun B => ruleWeight_mul_eval_le S false B.2 y) (norm_nonneg _)

theorem recordBlockSup_nonneg (ρ : Record 𝕜) (k : ℕ) (y : Space 𝕜 S) :
    0 ≤ recordBlockSup S ρ k y :=
  Real.iSup_nonneg fun B => mul_nonneg (sL_nonneg _) (B.1.eval_nonneg S _ y)

theorem recordBlockSup_bddAbove (ρ : Record 𝕜) (k : ℕ) (y : Space 𝕜 S) :
    BddAbove (Set.range fun B : {B : BlockTest 𝕜 // B.Valid S (ρ.label S k) ∧ B.record = ρ ∧
      B.blk = k} => sL ρ.root * B.1.eval S (ρ.label S k) y) := by
  refine ⟨‖y‖, ?_⟩
  rintro _ ⟨B, rfl⟩
  have := ruleWeight_mul_eval_le S true B.2.1 y
  rw [B.2.2.1] at this
  exact this

/-- The `ℓ_4` sum of the block suprema of one record is at most `‖y‖^4`. -/
theorem sum_recordBlockSup_pow_four_le {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S))
    (y : Space 𝕜 S) :
    ∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4 ≤ ‖y‖ ^ 4 := by
  refine sum_iSup_pow_four_le (T := BlockTest 𝕜) (Finset.range ρ.root)
    (fun k (B : BlockTest 𝕜) => B.Valid S (ρ.label S k) ∧ B.record = ρ ∧ B.blk = k)
    (fun k (B : BlockTest 𝕜) => sL ρ.root * B.eval S (ρ.label S k) y)
    (fun k B => mul_nonneg (sL_nonneg _) (B.eval_nonneg S _ y)) (by positivity) ?_
  intro A' hA' B hB
  have hinj : Set.InjOn (ρ.label S) A' := by
    intro k hk k' hk' h
    exact hρ.label_strictMonoOn.injOn (Finset.mem_range.1 (hA' hk))
      (Finset.mem_range.1 (hA' hk')) h
  have h := sum_norm_blockTestVal_pow_four_le' S true A' (ρ.label S) hinj B
    (fun k hk => (hB k hk).1)
    (fun _ k hk k' hk' _ => by rw [(hB k hk).2.1, (hB k' hk').2.1]) y
  refine (Finset.sum_congr rfl fun k hk => ?_).trans_le h
  rw [norm_blockTestVal, (hB k hk).2.1]
  rfl

theorem rootSup_nonneg (K : ℕ) (y : Space 𝕜 S) : 0 ≤ rootSup S K y :=
  Real.iSup_nonneg fun _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _

theorem rpow_sum_recordBlockSup_le {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S)) (y : Space 𝕜 S) :
    (∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4) ^ (1 / 4 : ℝ) ≤ ‖y‖ := by
  have h := sum_recordBlockSup_pow_four_le S hρ y
  have h0 : 0 ≤ ∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4 :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4) ^ (1 / 4 : ℝ)
      ≤ (‖y‖ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h0 h (by norm_num)
    _ = ‖y‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num

theorem rootSup_bddAbove (K : ℕ) (y : Space 𝕜 S) :
    BddAbove (Set.range fun ρ : {ρ : Record 𝕜 // ρ.Valid S (V 𝕜 S) ∧ ρ.root = K} =>
      (∑ k ∈ Finset.range K, recordBlockSup S ρ.1 k y ^ 4) ^ (1 / 4 : ℝ)) := by
  refine ⟨‖y‖, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  have := rpow_sum_recordBlockSup_le S ρ.2.1 y
  rw [ρ.2.2] at this
  exact this

theorem le_rootSup {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S)) (y : Space 𝕜 S) :
    (∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4) ^ (1 / 4 : ℝ) ≤
      rootSup S ρ.root y :=
  le_ciSup (f := fun ρ' : {ρ' : Record 𝕜 // ρ'.Valid S (V 𝕜 S) ∧ ρ'.root = ρ.root} =>
      (∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ'.1 k y ^ 4) ^ (1 / 4 : ℝ))
    (rootSup_bddAbove S ρ.root y) ⟨ρ, hρ, rfl⟩

theorem rootSup_le (K : ℕ) (y : Space 𝕜 S) : rootSup S K y ≤ ‖y‖ :=
  Real.iSup_le (fun ρ => by
    have := rpow_sum_recordBlockSup_le S ρ.2.1 y
    rw [ρ.2.2] at this
    exact this) (norm_nonneg _)

theorem le_recordBlockSup {ρ : Record 𝕜} {k : ℕ} {B : BlockTest 𝕜}
    (hB : B.Valid S (ρ.label S k)) (hr : B.record = ρ) (hb : B.blk = k) (y : Space 𝕜 S) :
    sL ρ.root * B.eval S (ρ.label S k) y ≤ recordBlockSup S ρ k y :=
  le_ciSup (f := fun B : {B : BlockTest 𝕜 // B.Valid S (ρ.label S k) ∧ B.record = ρ ∧
      B.blk = k} => sL ρ.root * B.1.eval S (ρ.label S k) y)
    (recordBlockSup_bddAbove S ρ k y) ⟨B, hB, hr, hb⟩

/-- In a strong family the block supremum is a block supremum of the record. -/
theorem blockSup_le_recordBlockSup {F : TestFamily 𝕜} (hF : F.Valid S) {n : ℕ} (hn : n ∈ F.A)
    (hs : F.strong = true) (y : Space 𝕜 S) :
    F.blockSup S n y ≤ recordBlockSup S (F.record n) (F.blk n) y := by
  have hlab := hF.label_eq n hn
  refine Real.iSup_le (fun B => ?_) (recordBlockSup_nonneg S _ _ y)
  have hB : B.1.Valid S ((F.record n).label S (F.blk n)) := by rw [hlab]; exact B.2.1
  have hw : F.weight n = sL (F.record n).root := by simp [TestFamily.weight, hs]
  have := le_recordBlockSup S hB B.2.2.1 B.2.2.2 y
  rw [hlab] at this
  rw [hw]
  exact this

/-- **Labels of one root in a strong family**: `∑_{K(n) = K} (P_n^A)^4 ≤ R_K^4`. -/
theorem sum_blockSup_pow_four_le_rootSup {F : TestFamily 𝕜} (hF : F.Valid S)
    (hs : F.strong = true) {N : Finset ℕ} (hN : N ⊆ F.A) {K : ℕ}
    (hK : ∀ n ∈ N, (F.record n).root = K) (y : Space 𝕜 S) :
    ∑ n ∈ N, F.blockSup S n y ^ 4 ≤ rootSup S K y ^ 4 := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨n₀, hn₀⟩
  · simp only [Finset.sum_empty]; positivity
  set ρ := F.record n₀ with hρdef
  have hρ : ρ.Valid S (V 𝕜 S) := hF.record_valid n₀ (hN hn₀)
  have hrec : ∀ n ∈ N, F.record n = ρ := fun n hn =>
    hF.strong_rule hs n (hN hn) n₀ (hN hn₀) (by rw [hK n hn, hK n₀ hn₀])
  have hroot : ρ.root = K := hK n₀ hn₀
  have hinj : Set.InjOn F.blk N := by
    intro n hn n' hn' h
    have e1 := hF.label_eq n (hN hn)
    have e2 := hF.label_eq n' (hN hn')
    rw [hrec n hn] at e1
    rw [hrec n' hn', ← h] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ n ∈ N, F.blk n ∈ Finset.range ρ.root := fun n hn => by
    have := hF.blk_lt n (hN hn)
    rw [hrec n hn] at this
    exact Finset.mem_range.2 this
  calc ∑ n ∈ N, F.blockSup S n y ^ 4 ≤ ∑ n ∈ N, recordBlockSup S ρ (F.blk n) y ^ 4 := by
        refine Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (F.blockSup_nonneg S n y) ?_ 4
        have := blockSup_le_recordBlockSup S hF (hN hn) hs y
        rw [hrec n hn] at this
        exact this
    _ = ∑ k ∈ N.image F.blk, recordBlockSup S ρ k y ^ 4 :=
        (Finset.sum_image (f := fun k => recordBlockSup S ρ k y ^ 4) hinj).symm
    _ ≤ ∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
        exact hmaps n hn
    _ ≤ rootSup S K y ^ 4 := by
        have h1 := le_rootSup S hρ y
        rw [← hroot]
        have h0 : 0 ≤ ∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4 :=
          Finset.sum_nonneg fun _ _ => by positivity
        calc ∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4
            = ((∑ k ∈ Finset.range ρ.root, recordBlockSup S ρ k y ^ 4) ^ (1 / 4 : ℝ)) ^ 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
          _ ≤ rootSup S ρ.root y ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h1 4

/-- **Labels assigned individually**: `P_n^A ≤ K₀^{1/4} P_n^0` unless the family is strong and
`K(n) > K₀` (`s_K / t_K = K^{1/4}`). -/
theorem blockSup_le_rpow_mul_weakSup (F : TestFamily 𝕜) {n K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (h : ¬ (F.strong = true ∧ K₀ < (F.record n).root)) (y : Space 𝕜 S) :
    F.blockSup S n y ≤ (K₀ : ℝ) ^ (1 / 4 : ℝ) * weakSup S n y := by
  have hK₀' : (1 : ℝ) ≤ (K₀ : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hK₀) (by norm_num)
  refine Real.iSup_le (fun B => ?_)
    (mul_nonneg (le_trans zero_le_one hK₀') (weakSup_nonneg S n y))
  have hw := le_weakSup S B.2.1 y
  rw [B.2.2.1] at hw
  have hev := B.1.eval_nonneg S n y
  have htl := tL_nonneg (F.record n).root
  have hweight : F.weight n ≤ (K₀ : ℝ) ^ (1 / 4 : ℝ) * tL (F.record n).root := by
    unfold TestFamily.weight
    by_cases hs : F.strong = true
    · rw [ite_eq_left hs]
      have hK : (F.record n).root ≤ K₀ := by
        by_contra hc; exact h ⟨hs, by omega⟩
      rw [sL_eq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hK) (by norm_num)) htl
    · rw [ite_eq_right hs]
      exact le_mul_of_one_le_left htl hK₀'
  calc F.weight n * B.1.eval S n y ≤ (K₀ : ℝ) ^ (1 / 4 : ℝ) * tL (F.record n).root *
        B.1.eval S n y := mul_le_mul_of_nonneg_right hweight hev
    _ = (K₀ : ℝ) ^ (1 / 4 : ℝ) * (tL (F.record n).root * B.1.eval S n y) := by ring
    _ ≤ (K₀ : ℝ) ^ (1 / 4 : ℝ) * weakSup S n y :=
        mul_le_mul_of_nonneg_left hw (le_trans zero_le_one hK₀')

/-! ### Extraction and the gliding hump -/

/-- A sequence of functions `ℕ → [0, 1]` has a coordinatewise convergent subsequence. -/
theorem exists_subseq_tendsto_pi (f : ℕ → ℕ → ℝ) (hf : ∀ i k, f i k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l : ℕ → ℝ,
      ∀ k, Tendsto (fun i => f (φ i) k) atTop (𝓝 (l k)) := by
  have hc : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨l, -, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := f) fun i => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    exact fun k => hf i k
  refine ⟨φ, hφ, l, fun k => ?_⟩
  exact (tendsto_pi_nhds.1 hlim) k

/-- **Gliding hump.** Let `g_j ≥ 0` be functions on a type `ι` such that on every finite set the
sums of `g_j` are eventually `< η`, and each `g_j` has sums `< η` off some finite set. Then from
any tail one can choose `m` indices in increasing order with pairwise disjoint finite exceptional
sets `E_i`, off which the sums of `g_{ψ i}` are `< 2 η`. -/
theorem exists_gliding_hump {ι : Type*} [DecidableEq ι] (g : ℕ → ι → ℝ)
    (hg : ∀ j k, 0 ≤ g j k) {η : ℝ}
    (hhead : ∀ U : Finset ι, ∀ᶠ j in atTop, ∑ k ∈ U, g j k < η)
    (htail : ∀ j, ∃ F : Finset ι, ∀ t : Finset ι, Disjoint t F → ∑ k ∈ t, g j k < η)
    (m i₀ : ℕ) :
    ∃ ψ : Fin m → ℕ, StrictMono ψ ∧ (∀ i, i₀ ≤ ψ i) ∧ ∃ E : Fin m → Finset ι,
      (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
      ∀ i (t : Finset ι), Disjoint t (E i) → ∑ k ∈ t, g (ψ i) k < 2 * η := by
  have key : ∀ (j' : ℕ) (U : Finset ι), ∃ j : ℕ, ∃ F : Finset ι, j' < j ∧
      ∑ k ∈ U, g j k < η ∧ ∀ t : Finset ι, Disjoint t F → ∑ k ∈ t, g j k < η := by
    intro j' U
    obtain ⟨j, hj1, hj2⟩ := ((hhead U).and (eventually_gt_atTop j')).exists
    obtain ⟨F, hF⟩ := htail j
    exact ⟨j, F, hj2, hj1, hF⟩
  choose J Fj hJ using key
  let st : ℕ → ℕ × Finset ι := fun n => Nat.rec (motive := fun _ => ℕ × Finset ι) (i₀, ∅)
    (fun _ p => (J p.1 p.2, p.2 ∪ Fj p.1 p.2)) n
  have st_succ : ∀ n, st (n + 1) = (J (st n).1 (st n).2, (st n).2 ∪ Fj (st n).1 (st n).2) :=
    fun n => rfl
  have st_zero : st 0 = (i₀, ∅) := rfl
  -- the indices increase and the used sets grow
  have hlt : ∀ n, (st n).1 < (st (n + 1)).1 := fun n => by
    rw [st_succ]; exact (hJ _ _).1
  have hge : ∀ n, i₀ ≤ (st n).1 := by
    intro n
    induction n with
    | zero => rw [st_zero]
    | succ n ih => exact le_trans ih (hlt n).le
  have hmono : ∀ n n', n ≤ n' → (st n).2 ⊆ (st n').2 := by
    intro n n' h
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (by rw [st_succ]; exact Finset.subset_union_left)
  let Ψ : ℕ → ℕ := fun n => (st (n + 1)).1
  have hΨ : StrictMono Ψ := strictMono_nat_of_lt_succ fun n => hlt (n + 1)
  let E : ℕ → Finset ι := fun n => Fj (st n).1 (st n).2 \ (st n).2
  refine ⟨fun i => Ψ i.1, fun i i' h => hΨ h, fun i => le_trans (hge _) (hlt i.1).le,
    fun i => E i.1, ?_, ?_⟩
  · -- disjointness
    have hd : ∀ n n', n < n' → Disjoint (E n) (E n') := by
      intro n n' h
      rw [Finset.disjoint_left]
      intro k hk hk'
      have h1 : k ∈ (st n').2 := by
        apply hmono (n + 1) n' h
        rw [st_succ]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.1 hk).1
      exact (Finset.mem_sdiff.1 hk').2 h1
    intro i i' hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
    · exact hd _ _ h
    · exact (hd _ _ h).symm
  · -- the sums off the exceptional sets
    intro i t ht
    classical
    set n := i.1
    have hΨn : Ψ n = J (st n).1 (st n).2 := by simp only [Ψ, st_succ]
    rw [← Finset.sum_filter_add_sum_filter_not t (fun k => k ∈ (st n).2)]
    have h1 : ∑ k ∈ t.filter (fun k => k ∈ (st n).2), g (Ψ n) k < η := by
      refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (t := (st n).2) ?_
        fun _ _ _ => hg _ _) ?_
      · exact fun k hk => (Finset.mem_filter.1 hk).2
      · rw [hΨn]; exact (hJ _ _).2.1
    have h2 : ∑ k ∈ t.filter (fun k => k ∉ (st n).2), g (Ψ n) k < η := by
      rw [hΨn]
      refine (hJ _ _).2.2 _ ?_
      rw [Finset.disjoint_left]
      intro k hk hkF
      obtain ⟨hkt, hkU⟩ := Finset.mem_filter.1 hk
      exact Finset.disjoint_left.1 ht hkt (Finset.mem_sdiff.2 ⟨hkF, hkU⟩)
    show ∑ k ∈ t.filter (fun k => k ∈ (st n).2), g (Ψ n) k +
      ∑ k ∈ t.filter (fun k => k ∉ (st n).2), g (Ψ n) k < 2 * η
    linarith

/-- Limits of coordinatewise convergent lists with `ℓ_4` sums at most `1`. -/
theorem sum_pow_four_le_of_tendsto {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ}
    (hl : ∀ k, Tendsto (fun i => f i k) atTop (𝓝 (l k)))
    (hf : ∀ i (U : Finset ℕ), ∑ k ∈ U, f i k ^ 4 ≤ 1) (U : Finset ℕ) :
    ∑ k ∈ U, l k ^ 4 ≤ 1 := by
  have h : Tendsto (fun i => ∑ k ∈ U, f i k ^ 4) atTop (𝓝 (∑ k ∈ U, l k ^ 4)) :=
    tendsto_finsetSum U fun k _ => (hl k).pow 4
  exact le_of_tendsto' h fun i => hf i U

/-! ### The selection -/

/-- **(low:select)**, see the module docstring. -/
theorem exists_select_of_norm_le_one (x : ℕ → Space 𝕜 S) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ℕ → ℕ, ∀ m, IsBlockLabel S.t₀ m →
      tauN m + S.t₀ + m ^ 10 < P m ∧
      ∀ i₀ : ℕ, ∃ ψ : Fin m → ℕ, StrictMono ψ ∧ (∀ i, i₀ ≤ ψ i) ∧
        SelectCondition S m (P m) (fun i => x (φ (ψ i))) := by
  classical
  -- extraction of a subsequence along which `R_K` and `P_n^0` converge
  have hR : ∀ y : Space 𝕜 S, ‖y‖ ≤ 1 → ∀ K, rootSup S K y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y hy K => ⟨rootSup_nonneg S K y, (rootSup_le S K y).trans hy⟩
  have hW : ∀ y : Space 𝕜 S, ‖y‖ ≤ 1 → ∀ n, weakSup S n y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y hy n => ⟨weakSup_nonneg S n y, (weakSup_le S n y).trans hy⟩
  obtain ⟨φ₁, hφ₁, l₁, hl₁⟩ := exists_subseq_tendsto_pi (fun i K => rootSup S K (x i))
    fun i K => hR _ (hx i) K
  obtain ⟨φ₂, hφ₂, l₂, hl₂⟩ := exists_subseq_tendsto_pi (fun i n => weakSup S n (x (φ₁ i)))
    fun i n => hW _ (hx _) n
  set φ : ℕ → ℕ := φ₁ ∘ φ₂ with hφ
  have hL₁ : ∀ K, Tendsto (fun i => rootSup S K (x (φ i))) atTop (𝓝 (l₁ K)) :=
    fun K => (hl₁ K).comp hφ₂.tendsto_atTop
  have hL₂ : ∀ n, Tendsto (fun i => weakSup S n (x (φ i))) atTop (𝓝 (l₂ n)) := hl₂
  have hy4 : ∀ i, ‖x i‖ ^ 4 ≤ 1 := fun i => pow_le_one₀ (norm_nonneg _) (hx i)
  have hs₁ : Summable fun K => l₁ K ^ 4 :=
    summable_of_sum_le (fun K => by positivity) fun U =>
      sum_pow_four_le_of_tendsto hL₁ (fun i U => (sum_rootSup_pow_four_le S U _).trans (hy4 _)) U
  have hs₂ : Summable fun n => l₂ n ^ 4 :=
    summable_of_sum_le (fun n => by positivity) fun U =>
      sum_pow_four_le_of_tendsto hL₂ (fun i U => (sum_weakSup_pow_four_le S U _).trans (hy4 _)) U
  refine ⟨φ, hφ₁.comp hφ₂, ?_⟩
  have main : ∀ m, ∃ P : ℕ, IsBlockLabel S.t₀ m → tauN m + S.t₀ + m ^ 10 < P ∧
      ∀ i₀ : ℕ, ∃ ψ : Fin m → ℕ, StrictMono ψ ∧ (∀ i, i₀ ≤ ψ i) ∧
        SelectCondition S m P (fun i => x (φ (ψ i))) := by
    intro m
    set δ : ℝ := DN m ^ (-(1 / 2 : ℝ)) with hδ
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos (DN_pos m) _
    set η : ℝ := δ ^ 4 / 4 with hη
    have hη0 : 0 < η := by positivity
    -- the choice of `K₀`
    obtain ⟨s₁, hs₁'⟩ := hs₁.vanishing (Iio_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    set K₀ : ℕ := s₁.sup id + 1 with hK₀
    have hK₀1 : 1 ≤ K₀ := Nat.le_add_left 1 _
    have hK₀s : ∀ K, K₀ < K → K ∉ s₁ := fun K hK hKs => by
      have := Finset.le_sup (f := id) hKs
      simp only [id] at this
      omega
    -- the choice of `P(m)`
    obtain ⟨s₂, hs₂'⟩ := (hs₂.mul_left (K₀ : ℝ)).vanishing
      (Iio_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    set N : ℕ := s₂.sup id with hN
    set P : ℕ := tauN m + S.t₀ + m ^ 10 + tauN N + 1 with hP
    have hPs : ∀ n, P < tauN n → n ∉ s₂ := fun n hn hns => by
      have h1 : n ≤ N := Finset.le_sup (f := id) hns
      have h2 := tauN_mono h1
      omega
    refine ⟨P, fun _ => ⟨by omega, fun i₀ => ?_⟩⟩
    -- the combined list
    have hK4 : ((K₀ : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = K₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    let c : Space 𝕜 S → ℕ ⊕ ℕ → ℝ := fun y => Sum.elim
      (fun K => if K₀ < K then rootSup S K y else 0)
      (fun n => if P < tauN n then (K₀ : ℝ) ^ (1 / 4 : ℝ) * weakSup S n y else 0)
    let cl : ℕ ⊕ ℕ → ℝ := Sum.elim (fun K => if K₀ < K then l₁ K else 0)
      (fun n => if P < tauN n then (K₀ : ℝ) ^ (1 / 4 : ℝ) * l₂ n else 0)
    let g : ℕ → ℕ ⊕ ℕ → ℝ := fun j k => c (x (φ j)) k ^ 4
    have hg0 : ∀ j k, 0 ≤ g j k := fun j k => by positivity
    have hconv : ∀ k, Tendsto (fun j => g j k) atTop (𝓝 (cl k ^ 4)) := by
      intro k
      refine Tendsto.pow ?_ 4
      rcases k with K | n
      · simp only [c, cl, Sum.elim_inl]
        split_ifs
        · exact hL₁ K
        · exact tendsto_const_nhds
      · simp only [c, cl, Sum.elim_inr]
        split_ifs
        · exact (hL₂ n).const_mul _
        · exact tendsto_const_nhds
    have hcl : ∀ U : Finset (ℕ ⊕ ℕ), ∑ k ∈ U, cl k ^ 4 < η := by
      intro U
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
      have h1 : ∑ K ∈ U.toLeft, cl (Sum.inl K) ^ 4 < η / 4 := by
        have e : ∑ K ∈ U.toLeft, cl (Sum.inl K) ^ 4 =
            ∑ K ∈ U.toLeft.filter (fun K => K₀ < K), l₁ K ^ 4 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun K _ => ?_
          simp only [cl, Sum.elim_inl]
          split_ifs <;> simp
        rw [e]
        refine Set.mem_Iio.1 (hs₁' _ ?_)
        rw [Finset.disjoint_left]
        intro K hK
        exact hK₀s K (Finset.mem_filter.1 hK).2
      have h2 : ∑ n ∈ U.toRight, cl (Sum.inr n) ^ 4 < η / 4 := by
        have e : ∑ n ∈ U.toRight, cl (Sum.inr n) ^ 4 =
            ∑ n ∈ U.toRight.filter (fun n => P < tauN n), (K₀ : ℝ) * l₂ n ^ 4 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [cl, Sum.elim_inr]
          split_ifs
          · rw [mul_pow, hK4]
          · simp
        rw [e]
        refine Set.mem_Iio.1 (hs₂' _ ?_)
        rw [Finset.disjoint_left]
        intro n hn
        exact hPs n (Finset.mem_filter.1 hn).2
      linarith
    have hhead : ∀ U : Finset (ℕ ⊕ ℕ), ∀ᶠ j in atTop, ∑ k ∈ U, g j k < η := by
      intro U
      have h := tendsto_finsetSum U fun k _ => hconv k
      exact (h.eventually (Iio_mem_nhds (hcl U))).mono fun j hj => hj
    have htail : ∀ j, ∃ F : Finset (ℕ ⊕ ℕ), ∀ t : Finset (ℕ ⊕ ℕ), Disjoint t F →
        ∑ k ∈ t, g j k < η := by
      intro j
      have hsum : Summable (g j) := by
        refine summable_of_sum_le (c := 1 + K₀) (fun k => hg0 j k) fun U => ?_
        rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
        have h1 : ∑ K ∈ U.toLeft, g j (Sum.inl K) ≤ 1 := by
          refine le_trans (Finset.sum_le_sum fun K _ => ?_)
            ((sum_rootSup_pow_four_le S U.toLeft (x (φ j))).trans (hy4 _))
          simp only [g, c, Sum.elim_inl]
          split_ifs
          · exact le_rfl
          · have := rootSup_nonneg S K (x (φ j))
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            positivity
        have h2 : ∑ n ∈ U.toRight, g j (Sum.inr n) ≤ K₀ := by
          calc ∑ n ∈ U.toRight, g j (Sum.inr n)
              ≤ ∑ n ∈ U.toRight, (K₀ : ℝ) * weakSup S n (x (φ j)) ^ 4 := by
                refine Finset.sum_le_sum fun n _ => ?_
                simp only [g, c, Sum.elim_inr]
                split_ifs
                · rw [mul_pow, hK4]
                · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                  positivity
            _ = K₀ * ∑ n ∈ U.toRight, weakSup S n (x (φ j)) ^ 4 := by rw [Finset.mul_sum]
            _ ≤ K₀ * 1 := mul_le_mul_of_nonneg_left
                ((sum_weakSup_pow_four_le S _ _).trans (hy4 _)) (Nat.cast_nonneg _)
            _ = K₀ := mul_one _
        linarith
      obtain ⟨F, hF⟩ := hsum.vanishing (Iio_mem_nhds hη0)
      exact ⟨F, fun t ht => Set.mem_Iio.1 (hF t ht)⟩
    obtain ⟨ψ, hψ, hψi₀, E, hEdisj, hE⟩ := exists_gliding_hump g hg0 hhead htail m i₀
    refine ⟨ψ, hψ, hψi₀, ?_⟩
    intro F hF
    let coord : ℕ → ℕ ⊕ ℕ := fun n =>
      if F.strong = true ∧ K₀ < (F.record n).root then Sum.inl (F.record n).root else Sum.inr n
    let y : Fin m → Space 𝕜 S := fun i => x (φ (ψ i))
    refine ⟨fun i n => if coord n ∈ E i then 0 else F.blockSup S n (y i),
      fun i n => if coord n ∈ E i then F.blockSup S n (y i) else 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i n
      simp only
      constructor <;> split_ifs <;> first | exact le_rfl | exact F.blockSup_nonneg S n _
    · intro i n _ _
      simp only
      split_ifs <;> simp [y]
    · intro i
      obtain ⟨A', hA'⟩ : ∃ A', A' = F.A.filter (fun n => P < tauN n) := ⟨_, rfl⟩
      obtain ⟨N', hN'⟩ : ∃ N', N' = A'.filter (fun n => coord n ∉ E i) := ⟨_, rfl⟩
      have e1 : ∑ n ∈ A', (if coord n ∈ E i then 0 else F.blockSup S n (y i)) ^ 4 =
          ∑ n ∈ N', F.blockSup S n (y i) ^ 4 := by
        rw [hN', Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
      rw [← hA', e1, ← Finset.sum_fiberwise_of_maps_to (g := coord) (t := N'.image coord)
        (fun n hn => Finset.mem_image_of_mem coord hn)]
      have hfiber : ∀ k ∈ N'.image coord,
          ∑ n ∈ N'.filter (fun n => coord n = k), F.blockSup S n (y i) ^ 4 ≤ g (ψ i) k := by
        intro k hk
        obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.1 hk
        have hn₀A' : n₀ ∈ A' := by rw [hN'] at hn₀; exact (Finset.mem_filter.1 hn₀).1
        have hn₀P : P < tauN n₀ := by rw [hA'] at hn₀A'; exact (Finset.mem_filter.1 hn₀A').2
        have hsubA : ∀ k', N'.filter (fun n => coord n = k') ⊆ F.A := fun k' n hn => by
          have h1 := (Finset.mem_filter.1 hn).1
          rw [hN', hA'] at h1
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).1
        by_cases hc : F.strong = true ∧ K₀ < (F.record n₀).root
        · -- the coordinate `inl K`
          have hcoord : coord n₀ = Sum.inl (F.record n₀).root := ite_eq_left hc
          rw [hcoord]
          have hK : ∀ n ∈ N'.filter (fun n => coord n = Sum.inl (F.record n₀).root),
              (F.record n).root = (F.record n₀).root := by
            intro n hn
            have h := (Finset.mem_filter.1 hn).2
            simp only [coord] at h
            split_ifs at h with h'
            · exact Sum.inl_injective h
          refine (sum_blockSup_pow_four_le_rootSup S hF hc.1 (hsubA _) hK _).trans ?_
          simp only [g, c, Sum.elim_inl, ite_eq_left hc.2]
          exact le_rfl
        · -- the coordinate `inr n`
          have hcoord : coord n₀ = Sum.inr n₀ := ite_eq_right hc
          rw [hcoord]
          have hfib : N'.filter (fun n => coord n = Sum.inr n₀) = {n₀} := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, h⟩
              simp only [coord] at h
              split_ifs at h
              exact Sum.inr_injective h
            · rintro rfl
              exact ⟨hn₀, hcoord⟩
          rw [hfib, Finset.sum_singleton]
          simp only [g, c, Sum.elim_inr, ite_eq_left hn₀P]
          have h1 := blockSup_le_rpow_mul_weakSup S F hK₀1 hc (y i)
          calc F.blockSup S n₀ (y i) ^ 4 ≤ ((K₀ : ℝ) ^ (1 / 4 : ℝ) * weakSup S n₀ (y i)) ^ 4 :=
                pow_le_pow_left₀ (F.blockSup_nonneg S n₀ _) h1 4
            _ = _ := rfl
      have hdisj : Disjoint (N'.image coord) (E i) := by
        rw [Finset.disjoint_left]
        intro k hk hkE
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
        rw [hN'] at hn
        exact (Finset.mem_filter.1 hn).2 hkE
      calc ∑ k ∈ N'.image coord, ∑ n ∈ N'.filter (fun n => coord n = k),
            F.blockSup S n (y i) ^ 4 ≤ ∑ k ∈ N'.image coord, g (ψ i) k :=
            Finset.sum_le_sum hfiber
        _ ≤ 2 * η := (hE i _ hdisj).le
        _ ≤ δ ^ 4 := by rw [hη]; linarith [pow_pos hδ0 4]
    · intro i
      calc ∑ n ∈ F.A.filter (fun n => P < tauN n),
            (if coord n ∈ E i then F.blockSup S n (y i) else 0) ^ 4
          ≤ ∑ n ∈ F.A, F.blockSup S n (y i) ^ 4 := by
            refine (Finset.sum_le_sum fun n _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity)
            split_ifs
            · exact le_rfl
            · have := F.blockSup_nonneg S n (y i)
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity
        _ ≤ ‖y i‖ ^ 4 := sum_blockSup_pow_four_le S hF _
        _ ≤ 1 := hy4 _
    · intro i i' hii' n
      by_cases h : coord n ∈ E i
      · right
        have : coord n ∉ E i' := Finset.disjoint_left.1 (hEdisj i i' hii') h
        simp only [this, ite_false]
      · left
        simp only [h, ite_false]
  choose P hP using main
  exact ⟨P, fun m hm => hP m hm⟩

end NormAttainment.Construction
