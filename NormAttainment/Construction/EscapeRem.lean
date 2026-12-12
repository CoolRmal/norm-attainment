module

public import NormAttainment.Construction.EscapeBasic

/-!
# The remainders of the escape decomposition and their bound

`Rem S k g J`: the functional `g ∈ X*` is a remainder of rank `k` with footprint in `J` (see the
informal proof in `EscapeBasic`). The main estimate `Rem.sum_le` says that for remainders of rank
`k` with pairwise disjoint footprints and coefficients `b_p ≥ 0` with `∑_p b_p^{q'} ≤ 1`,
`∑_p b_p |g_p(y)| ≤ c_*⁻¹ (c_* + C₀)^k ‖y‖`; in particular `‖g‖ ≤ c_*⁻¹ (c_* + C₀)^k`
(`Rem.norm_le`). This is the corrected invariant of the audit: up to the factor
`(c_* + C₀)^k`, the remainder is a convex combination of lists.
-/

@[expose] public section

noncomputable section

open Filter Topology

universe u

namespace NormAttainment.Construction

namespace Escape

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- `C₀ = 2 · 10^{-9}`, the bound of (low:C) for `∑_n s_{K(n)} / D_n`. -/
def remConst : ℝ := 2 / 10 ^ 9

theorem remConst_nonneg : 0 ≤ remConst := by norm_num [remConst]

theorem remConst_le_one : remConst ≤ 1 := by norm_num [remConst]

theorem cStar_add_remConst_lt_one : cStar + remConst < 1 := by norm_num [cStar, remConst]

/-- The index type of the constituents of the head of a record atom: a label `n`, an entry `j`
of the block of label `n` and a constituent `κ < 2` of the functional of the entry. -/
abbrev Triple := ℕ × ℕ × Fin 2

/-- **Remainders.** `Rem S 0 g J`: `g` is an atom with footprint in `J`.
`Rem S (k + 1) g J`: `g = c_* ∑_{l ∈ L} α_l g_l + ∑_{c ∈ C} γ_c g_c` with remainders `g_l`, `g_c`
of rank `k` with footprints `J_l, J_c ⊆ J`, the `J_l` pairwise disjoint, `∑ |α_l|^{q'} ≤ 1` and
`∑ |γ_c| ≤ C₀`. -/
def Rem : ℕ → StrongDual 𝕜 (Space 𝕜 S) → LevelInterval → Prop
  | 0, g, J => ∃ a : ↥(V 𝕜 S), a.1.J ⊆ J ∧ g = atomEval 𝕜 S a
  | k + 1, g, J => ∃ (L : Finset ℕ) (C : Finset Triple) (α : ℕ → 𝕜) (γ : Triple → 𝕜)
      (gl : ℕ → StrongDual 𝕜 (Space 𝕜 S)) (gc : Triple → StrongDual 𝕜 (Space 𝕜 S))
      (Jl : ℕ → LevelInterval) (Jc : Triple → LevelInterval),
      (∀ l ∈ L, Rem k (gl l) (Jl l) ∧ Jl l ⊆ J) ∧
      (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ¬ (Jl l).Meets (Jl l')) ∧
      ∑ l ∈ L, ‖α l‖ ^ qDual ≤ 1 ∧
      (∀ c ∈ C, Rem k (gc c) (Jc c) ∧ Jc c ⊆ J) ∧
      ∑ c ∈ C, ‖γ c‖ ≤ remConst ∧
      g = ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • gl l + ∑ c ∈ C, γ c • gc c

theorem meets_mono {I I' J J' : LevelInterval} (h : I.Meets J) (hI : I ⊆ I') (hJ : J ⊆ J') :
    I'.Meets J' := by
  rw [LevelInterval.subset_def] at hI hJ
  exact ⟨le_trans hI.1 (le_trans h.1 hJ.2), le_trans hJ.1 (le_trans h.2 hI.2)⟩

/-- Intervals which do not meet, ordered by their left endpoints, are strictly successive. -/
theorem precedes_of_not_meets {I J : LevelInterval} (h : ¬ I.Meets J) (hlo : I.lo < J.lo) :
    I.Precedes J := by
  simp only [LevelInterval.Meets, not_and_or, not_le] at h
  have := J.lo_le_hi
  unfold LevelInterval.Precedes
  omega

/-- **(low:q) for pairwise disjoint footprints**, in any order. -/
theorem sum_rpow_atomEval_le_of_disjoint {κ : Type*} (P : Finset κ) (a : κ → ↥(V 𝕜 S))
    (ha : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ¬ (a p).1.J.Meets (a p').1.J) (y : Space 𝕜 S) :
    (∑ p ∈ P, ‖atomEval 𝕜 S (a p) y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [Finset.eq_empty_of_isEmpty P, Finset.sum_empty,
      Real.zero_rpow (by norm_num [qExp])]
    exact mul_nonneg (inv_nonneg.2 cStar_pos.le) (norm_nonneg _)
  · let f : κ → ℕ := fun p => (a p).1.J.lo
    have hinj : Set.InjOn f P := by
      intro p hp p' hp' h
      by_contra hne
      have h' : (a p).1.J.lo = (a p').1.J.lo := h
      exact ha p hp p' hp' hne ⟨by have := (a p').1.J.lo_le_hi; omega,
        by have := (a p).1.J.lo_le_hi; omega⟩
    let inv : ℕ → κ := Function.invFunOn f P
    have hinv : ∀ p ∈ P, inv (f p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
    have hsucc : ∀ n ∈ P.image f, ∀ n' ∈ P.image f, n < n' →
        (a (inv n)).1.J.Precedes (a (inv n')).1.J := by
      intro n hn n' hn' hlt
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hn'
      rw [hinv p hp, hinv p' hp']
      have hne : p ≠ p' := fun h => by subst h; exact lt_irrefl _ hlt
      exact precedes_of_not_meets (ha p hp p' hp' hne) hlt
    have h := sum_rpow_atomEval_le S (fun n => a (inv n)) hsucc y
    rwa [Finset.sum_image hinj, Finset.sum_congr rfl fun p hp => by rw [hinv p hp]] at h

theorem qDual_holderConjugate : qDual.HolderConjugate qExp :=
  Real.holderConjugate_iff.2 ⟨one_lt_qDual, by norm_num [qDual, qExp]⟩

/-- **(low:q) and Hölder's inequality**: `∑_p b_p |a_p(y)| ≤ ‖b‖_{q'} c_*⁻¹ ‖y‖` for atoms with
pairwise disjoint footprints and `b_p ≥ 0`. -/
theorem sum_mul_norm_atomEval_le {κ : Type*} (P : Finset κ) (a : κ → ↥(V 𝕜 S))
    (ha : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ¬ (a p).1.J.Meets (a p').1.J) (b : κ → ℝ)
    (hb : ∀ p ∈ P, 0 ≤ b p) (y : Space 𝕜 S) :
    ∑ p ∈ P, b p * ‖atomEval 𝕜 S (a p) y‖ ≤
      (∑ p ∈ P, b p ^ qDual) ^ (1 / qDual) * (cStar⁻¹ * ‖y‖) := by
  have h := Real.inner_le_Lp_mul_Lq P b (fun p => ‖atomEval 𝕜 S (a p) y‖) qDual_holderConjugate
  have e1 : ∑ p ∈ P, |b p| ^ qDual = ∑ p ∈ P, b p ^ qDual :=
    Finset.sum_congr rfl fun p hp => by rw [abs_of_nonneg (hb p hp)]
  have e2 : ∑ p ∈ P, |‖atomEval 𝕜 S (a p) y‖| ^ qExp =
      ∑ p ∈ P, ‖atomEval 𝕜 S (a p) y‖ ^ qExp :=
    Finset.sum_congr rfl fun p _ => by rw [abs_norm]
  rw [e1, e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_rpow_atomEval_le_of_disjoint S P a ha y) ?_)
  exact Real.rpow_nonneg (Finset.sum_nonneg fun p hp => Real.rpow_nonneg (hb p hp) _) _

theorem rpow_sum_le_one {κ : Type*} {P : Finset κ} {b : κ → ℝ} (hb : ∀ p ∈ P, 0 ≤ b p)
    (h : ∑ p ∈ P, b p ^ qDual ≤ 1) : (∑ p ∈ P, b p ^ qDual) ^ (1 / qDual) ≤ 1 :=
  Real.rpow_le_one (Finset.sum_nonneg fun p hp => Real.rpow_nonneg (hb p hp) _) h
    (by norm_num [qDual])

/-- The value of a remainder of rank `k + 1` is bounded by the values of its children. -/
theorem norm_apply_le_of_eq {L : Finset ℕ} {C : Finset Triple} {α : ℕ → 𝕜} {γ : Triple → 𝕜}
    {gl : ℕ → StrongDual 𝕜 (Space 𝕜 S)} {gc : Triple → StrongDual 𝕜 (Space 𝕜 S)}
    {g : StrongDual 𝕜 (Space 𝕜 S)}
    (hg : g = ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • gl l + ∑ c ∈ C, γ c • gc c) (y : Space 𝕜 S) :
    ‖g y‖ ≤ cStar * ∑ l ∈ L, ‖α l‖ * ‖gl l y‖ + ∑ c ∈ C, ‖γ c‖ * ‖gc c y‖ := by
  rw [hg]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) cStar_pos.le
    exact Finset.sum_congr rfl fun l _ => norm_mul _ _
  · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => norm_mul _ _)

/-- **The bound for remainders**: for remainders `g_p` of rank `k` with pairwise disjoint
footprints and `b_p ≥ 0` with `∑_p b_p^{q'} ≤ 1`, `∑_p b_p |g_p(y)| ≤ c_*⁻¹ (c_* + C₀)^k ‖y‖`. -/
theorem Rem.sum_le (k : ℕ) : ∀ {κ : Type u} (P : Finset κ) (g : κ → StrongDual 𝕜 (Space 𝕜 S))
    (J : κ → LevelInterval) (b : κ → ℝ), (∀ p ∈ P, 0 ≤ b p) → (∀ p ∈ P, Rem S k (g p) (J p)) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ¬ (J p).Meets (J p')) → ∑ p ∈ P, b p ^ qDual ≤ 1 →
    ∀ y, ∑ p ∈ P, b p * ‖g p y‖ ≤ cStar⁻¹ * (cStar + remConst) ^ k * ‖y‖ := by
  induction k with
  | zero =>
    intro κ P g J b hb hg hJ hbq y
    simp only [Rem] at hg
    choose! a haJ hga using hg
    have hdisj : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ¬ (a p).1.J.Meets (a p').1.J :=
      fun p hp p' hp' hne hm => hJ p hp p' hp' hne (meets_mono hm (haJ p hp) (haJ p' hp'))
    calc ∑ p ∈ P, b p * ‖g p y‖ = ∑ p ∈ P, b p * ‖atomEval 𝕜 S (a p) y‖ :=
          Finset.sum_congr rfl fun p hp => by rw [hga p hp]
      _ ≤ _ := sum_mul_norm_atomEval_le S P a hdisj b hb y
      _ ≤ 1 * (cStar⁻¹ * ‖y‖) :=
          mul_le_mul_of_nonneg_right (rpow_sum_le_one hb hbq)
            (mul_nonneg (inv_nonneg.2 cStar_pos.le) (norm_nonneg _))
      _ = cStar⁻¹ * (cStar + remConst) ^ 0 * ‖y‖ := by ring
  | succ k ih =>
    intro κ P g J b hb hg hJ hbq y
    classical
    simp only [Rem] at hg
    choose! L C α γ gl gc Jl Jc hL hLd hα hC hγ hgeq using hg
    set B := cStar⁻¹ * (cStar + remConst) ^ k * ‖y‖ with hB
    -- the group parts: one family indexed by pairs
    have hgroup : ∑ p ∈ P, b p * ∑ l ∈ L p, ‖α p l‖ * ‖gl p l y‖ ≤ B := by
      have e : ∑ p ∈ P, b p * ∑ l ∈ L p, ‖α p l‖ * ‖gl p l y‖ =
          ∑ x ∈ P.sigma L, (b x.1 * ‖α x.1 x.2‖) * ‖gl x.1 x.2 y‖ := by
        rw [← Finset.sum_sigma' P L (fun p l => (b p * ‖α p l‖) * ‖gl p l y‖)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e]
      refine ih (P.sigma L) (fun x => gl x.1 x.2) (fun x => Jl x.1 x.2)
        (fun x => b x.1 * ‖α x.1 x.2‖) (fun x hx => ?_) (fun x hx => ?_) (fun x hx x' hx' hne => ?_)
        ?_ y
      · rw [Finset.mem_sigma] at hx
        exact mul_nonneg (hb _ hx.1) (norm_nonneg _)
      · rw [Finset.mem_sigma] at hx
        exact (hL _ hx.1 _ hx.2).1
      · rw [Finset.mem_sigma] at hx hx'
        by_cases h1 : x.1 = x'.1
        · obtain ⟨p, l⟩ := x
          obtain ⟨p', l'⟩ := x'
          simp only at h1 hx hx' ⊢
          subst h1
          have hl : l ≠ l' := fun h => hne (by rw [h])
          exact hLd p hx.1 l hx.2 l' hx'.2 hl
        · intro hm
          exact hJ _ hx.1 _ hx'.1 h1
            (meets_mono hm (hL _ hx.1 _ hx.2).2 (hL _ hx'.1 _ hx'.2).2)
      · rw [← Finset.sum_sigma' P L (fun p l => (b p * ‖α p l‖) ^ qDual)]
        refine le_trans (Finset.sum_le_sum fun p hp => ?_) hbq
        calc ∑ l ∈ L p, (b p * ‖α p l‖) ^ qDual = b p ^ qDual * ∑ l ∈ L p, ‖α p l‖ ^ qDual := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => Real.mul_rpow (hb p hp) (norm_nonneg _)
          _ ≤ b p ^ qDual * 1 :=
              mul_le_mul_of_nonneg_left (hα p hp) (Real.rpow_nonneg (hb p hp) _)
          _ = b p ^ qDual := mul_one _
    -- the record parts: the constituent of largest value
    have hmax : ∀ p, ∃ c : Triple, (C p).Nonempty →
        c ∈ C p ∧ ∀ c' ∈ C p, ‖gc p c' y‖ ≤ ‖gc p c y‖ := by
      intro p
      by_cases hne : (C p).Nonempty
      · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (C p) (fun c => ‖gc p c y‖) hne
        exact ⟨c, fun _ => ⟨hc, hmax⟩⟩
      · exact ⟨default, fun h => absurd h hne⟩
    choose cm hcm using hmax
    set P' := P.filter fun p => (C p).Nonempty
    have hrec_p : ∀ p ∈ P, ∑ c ∈ C p, ‖γ p c‖ * ‖gc p c y‖ ≤
        if (C p).Nonempty then remConst * ‖gc p (cm p) y‖ else 0 := by
      intro p hp
      split_ifs with hne
      · calc ∑ c ∈ C p, ‖γ p c‖ * ‖gc p c y‖ ≤ ∑ c ∈ C p, ‖γ p c‖ * ‖gc p (cm p) y‖ :=
              Finset.sum_le_sum fun c hc =>
                mul_le_mul_of_nonneg_left ((hcm p hne).2 c hc) (norm_nonneg _)
          _ = (∑ c ∈ C p, ‖γ p c‖) * ‖gc p (cm p) y‖ := by rw [Finset.sum_mul]
          _ ≤ remConst * ‖gc p (cm p) y‖ :=
              mul_le_mul_of_nonneg_right (hγ p hp) (norm_nonneg _)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    have hrec : ∑ p ∈ P, b p * ∑ c ∈ C p, ‖γ p c‖ * ‖gc p c y‖ ≤ remConst * B := by
      calc ∑ p ∈ P, b p * ∑ c ∈ C p, ‖γ p c‖ * ‖gc p c y‖
          ≤ ∑ p ∈ P, b p * (if (C p).Nonempty then remConst * ‖gc p (cm p) y‖ else 0) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hrec_p p hp) (hb p hp)
        _ = remConst * ∑ p ∈ P', b p * ‖gc p (cm p) y‖ := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
        _ ≤ remConst * B := by
            refine mul_le_mul_of_nonneg_left ?_ remConst_nonneg
            refine ih P' (fun p => gc p (cm p)) (fun p => Jc p (cm p)) b
              (fun p hp => hb p (Finset.mem_filter.1 hp).1) (fun p hp => ?_)
              (fun p hp p' hp' hne hm => ?_) ?_ y
            · obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
              exact (hC p hp _ (hcm p hne).1).1
            · obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
              obtain ⟨hp', hne'⟩ := Finset.mem_filter.1 hp'
              exact hJ p hp p' hp' ‹p ≠ p'› (meets_mono hm (hC p hp _ (hcm p hne).1).2
                (hC p' hp' _ (hcm p' hne').1).2)
            · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun p hp _ => Real.rpow_nonneg (hb p hp) _) hbq
    calc ∑ p ∈ P, b p * ‖g p y‖
        ≤ ∑ p ∈ P, b p * (cStar * ∑ l ∈ L p, ‖α p l‖ * ‖gl p l y‖ +
            ∑ c ∈ C p, ‖γ p c‖ * ‖gc p c y‖) :=
          Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_left (norm_apply_le_of_eq S (hgeq p hp) y) (hb p hp)
      _ = cStar * ∑ p ∈ P, b p * ∑ l ∈ L p, ‖α p l‖ * ‖gl p l y‖ +
            ∑ p ∈ P, b p * ∑ c ∈ C p, ‖γ p c‖ * ‖gc p c y‖ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ cStar * B + remConst * B :=
          add_le_add (mul_le_mul_of_nonneg_left hgroup cStar_pos.le) hrec
      _ = cStar⁻¹ * (cStar + remConst) ^ (k + 1) * ‖y‖ := by
          rw [hB, pow_succ]; ring

/-- **Norm of remainders**: `‖g‖ ≤ c_*⁻¹ (c_* + C₀)^k` for a remainder of rank `k`. -/
theorem Rem.norm_le {k : ℕ} {g : StrongDual 𝕜 (Space 𝕜 S)} {J : LevelInterval}
    (h : Rem S k g J) : ‖g‖ ≤ cStar⁻¹ * (cStar + remConst) ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.2 cStar_pos.le) (pow_nonneg (by norm_num [cStar, remConst]) _))
    fun y => ?_
  have := Rem.sum_le S k (κ := Unit) {()} (fun _ => g) (fun _ => J) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => h) (fun p hp p' hp' hne => absurd (Subsingleton.elim p p')
      hne) (by simp) y
  simpa using this

/-- The zero functional is a remainder of every positive rank. -/
theorem Rem.zero (k : ℕ) (J : LevelInterval) : Rem S (k + 1) (0 : StrongDual 𝕜 (Space 𝕜 S)) J := by
  simp only [Rem]
  exact ⟨∅, ∅, 0, 0, 0, 0, fun _ => J, fun _ => J, by simp, by simp, by simp, by simp,
    by simp [remConst_nonneg], by simp⟩

end Escape

end NormAttainment.Construction
