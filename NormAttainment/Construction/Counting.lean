module

public import NormAttainment.Construction.Estimates

/-!
# Counting and averaging lemmas for Sections 2.4 and 2.5 of the draft

Facts used silently in the draft (see the audit of Section 2):

* **Interval counting.** For pairwise disjoint intervals, at most `b + 1 - a` of them meet
  `[a, b]` (`LevelInterval.card_filter_meets_le_of_pairwise`). Two families of successive
  intervals of sizes `a, b` have at most `a + b` intersecting pairs
  (`LevelInterval.sum_card_filter_meets_le`): an intersecting pair `(I, K)` is charged to `I` if
  `I` ends first and to `K` otherwise, and each interval is charged at most once.
  If the `I a` are pairwise disjoint and the `K b` successive, an `I a` meeting `K b` and some
  other `K b'` contains an endpoint of `K b`, so at most two of them meet `K b`
  (`LevelInterval.card_crossing_le_two`).
* **Power means.** `∑_{i ∈ s} z_i^p ≤ |s|^{1-p} (∑ z_i)^p` for `0 < p ≤ 1` (Hölder with the
  exponents `1/p` and `1/(1-p)`): `sum_rpow_le_card_rpow_mul_rpow_sum`.
* **Coefficient duality.** `|∑ α_n z_n| ≤ ‖z‖_p` if `‖α‖_{p'} ≤ 1`:
  `norm_sum_mul_le_of_sum_rpow_le_one`.
* **The squared-row estimate** of Lemma (low:one): if `∑_i c_{ni}^2 ≤ C^2` for every `n` and
  `‖(P_{ni})_n‖_4 ≤ B_i`, then `∑_n (∑_i c_{ni} P_{ni})^4 ≤ C^4 (∑_i B_i^2)^2`
  (Cauchy–Schwarz in `i`, then the triangle inequality in `ℓ_2(n)` for the squared rows):
  `sum_pow_four_sum_mul_le`. With rows of disjoint supports and `c ≤ 1` one gets
  `∑_n (∑_i c_{ni} e_{ni})^4 ≤ ∑_i ∑_n e_{ni}^4` (`sum_pow_four_sum_mul_le_of_disjoint`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Construction

namespace LevelInterval

theorem Precedes.not_meets {I J : LevelInterval} (h : I.Precedes J) : ¬ I.Meets J := by
  unfold Precedes at h; unfold Meets; omega

theorem Precedes.not_meets' {I J : LevelInterval} (h : I.Precedes J) : ¬ J.Meets I := by
  unfold Precedes at h; unfold Meets; omega

instance (t : ℕ) (I : LevelInterval) : Decidable (t ∈ I) :=
  inferInstanceAs (Decidable (I.lo ≤ t ∧ t ≤ I.hi))

theorem meets_iff {I J : LevelInterval} : I.Meets J ↔ I.lo ≤ J.hi ∧ J.lo ≤ I.hi := Iff.rfl

/-- For pairwise disjoint intervals, at most `b + 1 - a` members meet a given interval `[a, b]`. -/
theorem card_filter_meets_le_of_pairwise {ι : Type*} {s : Finset ι} {I : ι → LevelInterval}
    (hI : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → ¬ (I i).Meets (I i')) (K : LevelInterval) :
    (s.filter fun i => (I i).Meets K).card ≤ K.hi + 1 - K.lo := by
  classical
  have hmaps : ∀ i ∈ s.filter (fun i => (I i).Meets K),
      max (I i).lo K.lo ∈ Finset.Icc K.lo K.hi := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc]
    exact ⟨le_max_right _ _, max_le hi.2.1 K.lo_le_hi⟩
  have hinj : Set.InjOn (fun i => max (I i).lo K.lo) ↑(s.filter fun i => (I i).Meets K) := by
    intro i hi i' hi' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hi hi'
    by_contra hne
    apply hI i hi.1 i' hi'.1 hne
    have h1 : max (I i).lo K.lo ≤ (I i).hi := max_le (I i).lo_le_hi hi.2.2
    have h2 : max (I i').lo K.lo ≤ (I i').hi := max_le (I i').lo_le_hi hi'.2.2
    have h3 := le_max_left (I i).lo K.lo
    have h4 := le_max_left (I i').lo K.lo
    simp only at heq
    exact ⟨by omega, by omega⟩
  calc (s.filter fun i => (I i).Meets K).card ≤ (Finset.Icc K.lo K.hi).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = K.hi + 1 - K.lo := Nat.card_Icc _ _

/-- At most one member of a family of pairwise disjoint intervals contains a given level. -/
theorem card_filter_mem_le_one {ι : Type*} {s : Finset ι} {I : ι → LevelInterval}
    (hI : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → ¬ (I i).Meets (I i')) (t : ℕ) :
    (s.filter fun i => t ∈ I i).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro i hi i' hi'
  rw [Finset.mem_filter] at hi hi'
  by_contra hne
  exact hI i hi.1 i' hi'.1 hne (meets_of_mem hi.2 hi'.2)

/-- **Interval counting**: two families of successive intervals have at most `a + b` intersecting
pairs, where `a, b` are the sizes of the families. -/
theorem sum_card_filter_meets_le {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} {I : α → LevelInterval} {K : β → LevelInterval}
    (hI : ∀ a ∈ s, ∀ a' ∈ s, a < a' → (I a).Precedes (I a'))
    (hK : ∀ b ∈ t, ∀ b' ∈ t, b < b' → (K b).Precedes (K b')) :
    ∑ a ∈ s, (t.filter fun b => (I a).Meets (K b)).card ≤ s.card + t.card := by
  classical
  -- split each count according to which interval ends first
  have hsplit : ∀ a ∈ s, (t.filter fun b => (I a).Meets (K b)).card =
      (t.filter fun b => (I a).Meets (K b) ∧ (I a).hi ≤ (K b).hi).card +
      (t.filter fun b => (I a).Meets (K b) ∧ (K b).hi < (I a).hi).card := by
    intro a _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hb, hm⟩
        rcases le_or_gt (I a).hi (K b).hi with h | h
        · exact Or.inl ⟨hb, hm, h⟩
        · exact Or.inr ⟨hb, hm, h⟩
      · rintro (⟨hb, hm, _⟩ | ⟨hb, hm, _⟩) <;> exact ⟨hb, hm⟩
    · rw [Finset.disjoint_left]
      intro b hb hb'
      rw [Finset.mem_filter] at hb hb'
      omega
  -- intervals of `t` charged to `a`: at most one
  have h1 : ∀ a ∈ s, (t.filter fun b => (I a).Meets (K b) ∧ (I a).hi ≤ (K b).hi).card ≤ 1 := by
    intro a _
    rw [Finset.card_le_one]
    intro b hb b' hb'
    rw [Finset.mem_filter] at hb hb'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hK b hb.1 b' hb'.1 hlt
      unfold Precedes at this
      have := hb'.2.1.2
      omega
    · have := hK b' hb'.1 b hb.1 hlt
      unfold Precedes at this
      have := hb.2.1.2
      omega
  -- intervals of `s` charged to `b`: at most one
  have h2 : ∀ b ∈ t, (s.filter fun a => (I a).Meets (K b) ∧ (K b).hi < (I a).hi).card ≤ 1 := by
    intro b _
    rw [Finset.card_le_one]
    intro a ha a' ha'
    rw [Finset.mem_filter] at ha ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hI a ha.1 a' ha'.1 hlt
      unfold Precedes at this
      have := ha'.2.1.1
      omega
    · have := hI a' ha'.1 a ha.1 hlt
      unfold Precedes at this
      have := ha.2.1.1
      omega
  have hswap : ∑ a ∈ s, (t.filter fun b => (I a).Meets (K b) ∧ (K b).hi < (I a).hi).card =
      ∑ b ∈ t, (s.filter fun a => (I a).Meets (K b) ∧ (K b).hi < (I a).hi).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hswap]
  have e1 : ∑ a ∈ s, (t.filter fun b => (I a).Meets (K b) ∧ (I a).hi ≤ (K b).hi).card ≤
      ∑ a ∈ s, 1 := Finset.sum_le_sum h1
  have e2 : ∑ b ∈ t, (s.filter fun a => (I a).Meets (K b) ∧ (K b).hi < (I a).hi).card ≤
      ∑ b ∈ t, 1 := Finset.sum_le_sum h2
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at e1 e2
  omega

/-- **Crossing intervals**: if the `I a` are pairwise disjoint and the `K b` successive, then at
most two of the `I a` meeting `K b` also meet another `K b'` (each of them contains an endpoint
of `K b`). -/
theorem card_crossing_le_two {α β : Type*} [LinearOrder β] {s : Finset α} {t : Finset β}
    {I : α → LevelInterval} {K : β → LevelInterval}
    (hI : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ¬ (I a).Meets (I a'))
    (hK : ∀ b ∈ t, ∀ b' ∈ t, b < b' → (K b).Precedes (K b')) {b : β} (hb : b ∈ t) :
    (s.filter fun a => (I a).Meets (K b) ∧ ∃ b' ∈ t, b' ≠ b ∧ (I a).Meets (K b')).card ≤ 2 := by
  classical
  have hsub : (s.filter fun a => (I a).Meets (K b) ∧ ∃ b' ∈ t, b' ≠ b ∧ (I a).Meets (K b')) ⊆
      (s.filter fun a => (K b).hi ∈ I a) ∪ (s.filter fun a => (K b).lo ∈ I a) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨has, hm, b', hb', hne, hm'⟩ := ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `b' < b`: `I a` contains the left endpoint of `K b`
      right
      have := hK b' hb' b hb hlt
      unfold Precedes at this
      refine ⟨has, ?_, ?_⟩
      · have := hm'.1; omega
      · exact hm.2
    · -- `b < b'`: `I a` contains the right endpoint of `K b`
      left
      have := hK b hb b' hb' hlt
      unfold Precedes at this
      refine ⟨has, hm.1, ?_⟩
      have := hm'.2; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (s.filter fun a => (K b).hi ∈ I a).card + (s.filter fun a => (K b).lo ∈ I a).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (card_filter_mem_le_one hI _) (card_filter_mem_le_one hI _)

end LevelInterval

/-! ### Means and duality -/

/-- **Power mean**: `∑_{i ∈ s} z_i^p ≤ |s|^{1-p} (∑ z_i)^p` for `0 < p ≤ 1` and `z ≥ 0`. -/
theorem sum_rpow_le_card_rpow_mul_rpow_sum {ι : Type*} (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑ i ∈ s, z i ^ p ≤ (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, z i) ^ p := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · simp
  have h1p : 0 < 1 - p := by linarith
  have hpq : (1 / p).HolderConjugate (1 / (1 - p)) :=
    ⟨by field_simp; ring, by positivity, by positivity⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => z i ^ p) (g := fun _ => (1 : ℝ))
    hpq (fun i hi => Real.rpow_nonneg (hz i hi) _) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h
  have e1 : ∀ i ∈ s, (z i ^ p) ^ (1 / p) = z i := fun i hi => by
    rw [← Real.rpow_mul (hz i hi), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl e1] at h
  have e2 : (1 : ℝ) / (1 / p) = p := by field_simp
  have e3 : (1 : ℝ) / (1 / (1 - p)) = 1 - p := by field_simp
  rw [e2, e3] at h
  linarith [mul_comm ((∑ i ∈ s, z i) ^ p) ((s.card : ℝ) ^ (1 - p))]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Hölder's inequality** for finite sums in `𝕜`. -/
theorem norm_sum_mul_le_rpow_mul_rpow {ι : Type*} (s : Finset ι) (α z : ι → 𝕜) {p p' : ℝ}
    (hpp : p.HolderConjugate p') :
    ‖∑ i ∈ s, α i * z i‖ ≤
      (∑ i ∈ s, ‖z i‖ ^ p) ^ (1 / p) * (∑ i ∈ s, ‖α i‖ ^ p') ^ (1 / p') := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => ‖z i‖) (g := fun i => ‖α i‖)
    hpp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  calc ‖∑ i ∈ s, α i * z i‖ ≤ ∑ i ∈ s, ‖z i‖ * ‖α i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, mul_comm]
    _ ≤ _ := h

/-- **Coefficient duality**: `|∑ α_n z_n| ≤ (∑ |z_n|^p)^{1/p}` if `∑ |α_n|^{p'} ≤ 1`. -/
theorem norm_sum_mul_le_of_sum_rpow_le_one {ι : Type*} (s : Finset ι) (α z : ι → 𝕜) {p p' : ℝ}
    (hpp : p.HolderConjugate p') (hα : ∑ i ∈ s, ‖α i‖ ^ p' ≤ 1) :
    ‖∑ i ∈ s, α i * z i‖ ≤ (∑ i ∈ s, ‖z i‖ ^ p) ^ (1 / p) := by
  have hα' : (∑ i ∈ s, ‖α i‖ ^ p') ^ (1 / p') ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hα
      hpp.symm.one_div_nonneg
  have h0 : 0 ≤ (∑ i ∈ s, ‖z i‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  calc ‖∑ i ∈ s, α i * z i‖ ≤
        (∑ i ∈ s, ‖z i‖ ^ p) ^ (1 / p) * (∑ i ∈ s, ‖α i‖ ^ p') ^ (1 / p') :=
        norm_sum_mul_le_rpow_mul_rpow s α z hpp
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ p) ^ (1 / p) * 1 := mul_le_mul_of_nonneg_left hα' h0
    _ = _ := mul_one _

/-- `4` and `4/3` are conjugate exponents. -/
theorem holderConjugate_four : (4 : ℝ).HolderConjugate (4 / 3) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- `q = 32` and `q' = 32/31` are conjugate exponents. -/
theorem holderConjugate_qExp : qExp.HolderConjugate qDual :=
  ⟨by norm_num [qExp, qDual], by norm_num [qExp], by norm_num [qDual]⟩

/-- Coefficient duality for `ℓ_4`, in fourth powers. -/
theorem norm_sum_mul_pow_four_le {ι : Type*} (s : Finset ι) (α z : ι → 𝕜)
    (hα : ∑ i ∈ s, ‖α i‖ ^ (4 / 3 : ℝ) ≤ 1) :
    ‖∑ i ∈ s, α i * z i‖ ^ 4 ≤ ∑ i ∈ s, ‖z i‖ ^ 4 := by
  have h := norm_sum_mul_le_of_sum_rpow_le_one s α z holderConjugate_four hα
  have hs0 : 0 ≤ ∑ i ∈ s, ‖z i‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have e4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x => by
    rw [← Real.rpow_natCast]; norm_num
  calc ‖∑ i ∈ s, α i * z i‖ ^ 4 ≤ ((∑ i ∈ s, ‖z i‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) h 4
    _ = ∑ i ∈ s, ‖z i‖ ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
    _ = ∑ i ∈ s, ‖z i‖ ^ 4 := by simp only [e4]

/-! ### Fourth powers -/

/-- `∑ z_i^4 ≤ (∑ z_i)^4` for `z ≥ 0` (`ℓ_4 ≤ ℓ_1`). -/
theorem sum_pow_four_le_pow_four_sum {ι : Type*} (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) : ∑ i ∈ s, z i ^ 4 ≤ (∑ i ∈ s, z i) ^ 4 := by
  have h1 : ∑ i ∈ s, (z i ^ 2) ^ 2 ≤ (∑ i ∈ s, z i ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg _
  have h2 : ∑ i ∈ s, z i ^ 2 ≤ (∑ i ∈ s, z i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg hz
  calc ∑ i ∈ s, z i ^ 4 = ∑ i ∈ s, (z i ^ 2) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ (∑ i ∈ s, z i ^ 2) ^ 2 := h1
    _ ≤ ((∑ i ∈ s, z i) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) h2 2
    _ = (∑ i ∈ s, z i) ^ 4 := by ring

/-- `a^4 + b^4 ≤ (a + b)^4` for `a, b ≥ 0`. -/
theorem pow_four_add_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤ (a + b) ^ 4 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (mul_nonneg ha hb),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg a), mul_nonneg (mul_nonneg ha hb) (sq_nonneg b)]

/-- **The squared-row estimate**: if `∑_i c_{ni}^2 ≤ C^2` for every `n` and `∑_n P_{ni}^4 ≤ B_i^4`,
then `∑_n (∑_i c_{ni} P_{ni})^4 ≤ C^4 (∑_i B_i^2)^2`. -/
theorem sum_pow_four_sum_mul_le {ι κ : Type*} (s : Finset ι) (N : Finset κ) (c P : κ → ι → ℝ)
    {C : ℝ} (hcs : ∀ n ∈ N, ∑ i ∈ s, c n i ^ 2 ≤ C ^ 2) (B : ι → ℝ)
    (hB : ∀ i ∈ s, ∑ n ∈ N, P n i ^ 4 ≤ B i ^ 4) :
    ∑ n ∈ N, (∑ i ∈ s, c n i * P n i) ^ 4 ≤ C ^ 4 * (∑ i ∈ s, B i ^ 2) ^ 2 := by
  -- Cauchy–Schwarz in `i`
  have hrow : ∀ n ∈ N, (∑ i ∈ s, c n i * P n i) ^ 4 ≤ C ^ 4 * (∑ i ∈ s, P n i ^ 2) ^ 2 := by
    intro n hn
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (c n) (P n)
    have h2 : (∑ i ∈ s, c n i * P n i) ^ 2 ≤ C ^ 2 * ∑ i ∈ s, P n i ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right (hcs n hn)
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
    calc (∑ i ∈ s, c n i * P n i) ^ 4 = ((∑ i ∈ s, c n i * P n i) ^ 2) ^ 2 := by ring
      _ ≤ (C ^ 2 * ∑ i ∈ s, P n i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = C ^ 4 * (∑ i ∈ s, P n i ^ 2) ^ 2 := by ring
  -- the triangle inequality in `ℓ_2(n)` for the squared rows
  have hcol : ∑ n ∈ N, (∑ i ∈ s, P n i ^ 2) ^ 2 ≤ (∑ i ∈ s, B i ^ 2) ^ 2 := by
    have expand : ∀ n ∈ N, (∑ i ∈ s, P n i ^ 2) ^ 2 =
        ∑ i ∈ s, ∑ i' ∈ s, P n i ^ 2 * P n i' ^ 2 := by
      intro n _
      rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl expand, Finset.sum_comm]
    have hpair : ∀ i ∈ s, ∀ i' ∈ s, ∑ n ∈ N, P n i ^ 2 * P n i' ^ 2 ≤ B i ^ 2 * B i' ^ 2 := by
      intro i hi i' hi'
      have hcs' := Real.sum_mul_le_sqrt_mul_sqrt N (fun n => P n i ^ 2) (fun n => P n i' ^ 2)
      have hsq : ∀ j ∈ s, √(∑ n ∈ N, (P n j ^ 2) ^ 2) ≤ B j ^ 2 := by
        intro j hj
        rw [Real.sqrt_le_left (sq_nonneg _)]
        calc ∑ n ∈ N, (P n j ^ 2) ^ 2 = ∑ n ∈ N, P n j ^ 4 := by
              refine Finset.sum_congr rfl fun n _ => ?_; ring
          _ ≤ B j ^ 4 := hB j hj
          _ = (B j ^ 2) ^ 2 := by ring
      exact hcs'.trans (mul_le_mul (hsq i hi) (hsq i' hi') (Real.sqrt_nonneg _)
        (sq_nonneg _))
    calc ∑ i ∈ s, ∑ n ∈ N, ∑ i' ∈ s, P n i ^ 2 * P n i' ^ 2
        = ∑ i ∈ s, ∑ i' ∈ s, ∑ n ∈ N, P n i ^ 2 * P n i' ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ i ∈ s, ∑ i' ∈ s, B i ^ 2 * B i' ^ 2 :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => hpair i hi i' hi'
      _ = (∑ i ∈ s, B i ^ 2) ^ 2 := by rw [sq, Finset.sum_mul_sum]
  calc ∑ n ∈ N, (∑ i ∈ s, c n i * P n i) ^ 4 ≤ ∑ n ∈ N, C ^ 4 * (∑ i ∈ s, P n i ^ 2) ^ 2 :=
        Finset.sum_le_sum hrow
    _ = C ^ 4 * ∑ n ∈ N, (∑ i ∈ s, P n i ^ 2) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C ^ 4 * (∑ i ∈ s, B i ^ 2) ^ 2 := by
        have : 0 ≤ C ^ 4 := by positivity
        exact mul_le_mul_of_nonneg_left hcol this

/-- **Rows with disjoint supports**: if `0 ≤ c ≤ 1` and for each `n` at most one `e_{ni}` is
nonzero, then `∑_n (∑_i c_{ni} e_{ni})^4 ≤ ∑_i ∑_n e_{ni}^4`. -/
theorem sum_pow_four_sum_mul_le_of_disjoint {ι κ : Type*} (s : Finset ι) (N : Finset κ)
    (c e : κ → ι → ℝ) (hc0 : ∀ n ∈ N, ∀ i ∈ s, 0 ≤ c n i) (hc1 : ∀ n ∈ N, ∀ i ∈ s, c n i ≤ 1)
    (he : ∀ n ∈ N, ∀ i ∈ s, 0 ≤ e n i)
    (hdisj : ∀ n ∈ N, ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → e n i = 0 ∨ e n i' = 0) :
    ∑ n ∈ N, (∑ i ∈ s, c n i * e n i) ^ 4 ≤ ∑ i ∈ s, ∑ n ∈ N, e n i ^ 4 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases h : ∃ i₀ ∈ s, e n i₀ ≠ 0
  · obtain ⟨i₀, hi₀, hne⟩ := h
    have hsum : ∑ i ∈ s, c n i * e n i = c n i₀ * e n i₀ := by
      refine Finset.sum_eq_single i₀ (fun i hi hii => ?_) (fun h => absurd hi₀ h)
      rcases hdisj n hn i hi i₀ hi₀ hii with h0 | h0
      · rw [h0, mul_zero]
      · exact absurd h0 hne
    rw [hsum]
    calc (c n i₀ * e n i₀) ^ 4 ≤ e n i₀ ^ 4 := by
          apply pow_le_pow_left₀ (mul_nonneg (hc0 n hn i₀ hi₀) (he n hn i₀ hi₀))
          exact mul_le_of_le_one_left (he n hn i₀ hi₀) (hc1 n hn i₀ hi₀)
      _ ≤ ∑ i ∈ s, e n i ^ 4 :=
          Finset.single_le_sum (f := fun i => e n i ^ 4) (fun i _ => by positivity) hi₀
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => by rw [h i hi, mul_zero]]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficient duality for nonnegative reals and `ℓ_4`: `∑ a_n z_n ≤ X` if `‖a‖_{4/3} ≤ 1` and
`∑ z_n^4 ≤ X^4`. -/
theorem sum_mul_le_of_sum_pow_four_le {ι : Type*} (s : Finset ι) {a z : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha' : ∑ i ∈ s, a i ^ (4 / 3 : ℝ) ≤ 1) (hz : ∀ i ∈ s, 0 ≤ z i)
    {X : ℝ} (hX : 0 ≤ X) (h : ∑ i ∈ s, z i ^ 4 ≤ X ^ 4) : ∑ i ∈ s, a i * z i ≤ X := by
  have hα : ∑ i ∈ s, ‖a i‖ ^ (4 / 3 : ℝ) ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) ha'
    rw [Real.norm_of_nonneg (ha i hi)]
  have h1 := norm_sum_mul_pow_four_le s a z hα
  have h2 : ∑ i ∈ s, ‖z i‖ ^ 4 = ∑ i ∈ s, z i ^ 4 :=
    Finset.sum_congr rfl fun i hi => by rw [Real.norm_of_nonneg (hz i hi)]
  rw [h2] at h1
  have h3 : ‖∑ i ∈ s, a i * z i‖ ≤ X :=
    le_of_pow_le_pow_left₀ (by norm_num) hX (h1.trans h)
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

/-- Double counting of incidences. -/
theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter fun b => r a b).card = ∑ b ∈ t, (s.filter fun a => r a b).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- **Interval counting**, the other order of summation. -/
theorem LevelInterval.sum_card_filter_meets_le' {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} {I : α → LevelInterval} {K : β → LevelInterval}
    (hI : ∀ a ∈ s, ∀ a' ∈ s, a < a' → (I a).Precedes (I a'))
    (hK : ∀ b ∈ t, ∀ b' ∈ t, b < b' → (K b).Precedes (K b')) :
    ∑ b ∈ t, (s.filter fun a => (I a).Meets (K b)).card ≤ s.card + t.card := by
  classical
  rw [← sum_card_filter_comm s t (fun a b => (I a).Meets (K b))]
  exact LevelInterval.sum_card_filter_meets_le hI hK

end NormAttainment.Construction
