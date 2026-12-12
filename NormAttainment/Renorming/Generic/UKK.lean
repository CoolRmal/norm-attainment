module

public import NormAttainment.Renorming.Norms.Dual

/-!
# Uniform Kadec–Klee drops: persistence and density

Subsection "Generic preliminary properties" of the draft, the uniform Kadec–Klee part.

* `IsSeqConv 𝕜 conv`: a sequential convergence notion stable under subsequences and scalar
  multiples (`isSeqConv_weakTendsto`, `isSeqConv_weakStarTendsto`).
* `IsLSCAlong ν conv`: lower semicontinuity of `ν` along `conv` (equivalent norms along weak
  convergence, dual norms along weak-star convergence, and on duals of reflexive spaces every
  equivalent norm along weak-star convergence).
* `UKKAt ν conv s`: the drop at separation `s`; `IsUKK ν conv ↔ ∀ s > 0, UKKAt ν conv s`.
* `EquivNorm.UKKAt.nhds`: a drop at `s / 2` for `N` gives a drop at `s` for all norms in a
  `d`-neighbourhood of `N` (by scaling).
* `EquivNorm.addSq N q`: the norm `√(N² + q²)` for a continuous seminorm `q`, with
  `d(N.addSq q, N) ≤ K` when `q ≤ K N` (`dist_addSq_le`).
* `EquivNorm.isUKK_addSq`: if `ν` is uniformly Kadec–Klee then so is `√(N² + (η ν)²)` for every
  `η > 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A sequential convergence notion stable under subsequences and scalar multiples. -/
structure IsSeqConv (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop where
  comp_strictMono : ∀ {u : ℕ → E} {x : E} {φ : ℕ → ℕ}, StrictMono φ → conv u x → conv (u ∘ φ) x
  smul : ∀ {u : ℕ → E} {x : E} (c : 𝕜), conv u x → conv (fun n => c • u n) (c • x)

/-- Lower semicontinuity of `ν` along the sequential convergence `conv`. -/
def IsLSCAlong {E : Type*} (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ (u : ℕ → E) (x : E) (a : ℝ), conv u x → Tendsto (fun n => ν (u n)) atTop (𝓝 a) → ν x ≤ a

/-- The uniform Kadec–Klee drop of `ν` at separation `s`. -/
def UKKAt {E : Type*} [Sub E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) (s : ℝ) : Prop :=
  ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ

section General

variable {E : Type*} [AddCommGroup E] {ν : E → ℝ} {conv : (ℕ → E) → E → Prop}

theorem UKKAt.mono {s t : ℝ} (h : UKKAt ν conv s) (hst : s ≤ t) : UKKAt ν conv t := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, hρ, fun u u₀ hu h1 h2 => h u u₀ hu h1 fun n => hst.trans (h2 n)⟩

theorem isUKK_iff_forall_ukkAt : IsUKK ν conv ↔ ∀ s > 0, UKKAt ν conv s := Iff.rfl

theorem isUKK_of_forall_nat (h : ∀ n : ℕ, UKKAt ν conv (1 / (n + 1))) : IsUKK ν conv := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (h n).mono hn.le

end General

section Instances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem isSeqConv_weakTendsto : IsSeqConv 𝕜 (WeakTendsto 𝕜 : (ℕ → E) → E → Prop) where
  comp_strictMono hφ h := h.comp_strictMono hφ
  smul c h := h.const_smul c

theorem isSeqConv_weakStarTendsto :
    IsSeqConv 𝕜 (WeakStarTendsto : (ℕ → StrongDual 𝕜 E) → StrongDual 𝕜 E → Prop) where
  comp_strictMono hφ h := h.comp_strictMono hφ
  smul c h := h.const_smul c

theorem EquivNorm.isLSCAlong_weakTendsto (N : EquivNorm 𝕜 E) : IsLSCAlong N (WeakTendsto 𝕜) :=
  fun _ _ _ h ha => N.le_of_weakTendsto_of_tendsto h ha

theorem EquivNorm.isLSCAlong_dual (N : EquivNorm 𝕜 E) : IsLSCAlong N.dual WeakStarTendsto :=
  fun _ _ _ h ha => N.dual_le_of_weakStarTendsto_of_tendsto h ha

theorem EquivNorm.isLSCAlong_weakStarTendsto (hE : IsReflexive 𝕜 E)
    (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) : IsLSCAlong Q WeakStarTendsto := by
  have h := Q.predual.isLSCAlong_dual
  rwa [EquivNorm.predual_dual hE] at h

end Instances

theorem exists_pos_exp_le {K : ℝ} (hK : 1 < K) : ∃ t > 0, exp t ≤ K :=
  ⟨log K, log_pos hK, (exp_log (by linarith)).le⟩

namespace EquivNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Persistence of drops.** A uniform Kadec–Klee drop at `s / 2` for `N` gives a drop at `s`
for every norm in a neighbourhood of `N`. -/
theorem UKKAt.nhds {N : EquivNorm 𝕜 E} {conv : (ℕ → E) → E → Prop} (hconv : IsSeqConv 𝕜 conv)
    {s : ℝ} (h : UKKAt N conv (s / 2)) :
    ∃ t > 0, ∀ M : EquivNorm 𝕜 E, dist M N < t → UKKAt M conv s := by
  obtain ⟨ρ, hρ, hN⟩ := h
  set ρ' := min ρ (1 / 2) with hρ'def
  have hρ'0 : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ'1 : ρ' ≤ 1 / 2 := min_le_right _ _
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hK : 1 < min 2 ((1 - ρ' / 2) / (1 - ρ')) := by
    refine lt_min (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hexp⟩ := exists_pos_exp_le hK
  refine ⟨t₀ / 2, by positivity, fun M hM => ⟨ρ' / 2, by positivity, fun u u₀ hu hu1 hus => ?_⟩⟩
  set t := t₀ / 2 with htdef
  have h2t : exp t * exp t = exp t₀ := by rw [← exp_add]; congr 1; ring
  have hNM : ∀ x, N x ≤ exp t * M x := fun x => le_exp_mul_of_dist_lt' hM x
  have hMN : ∀ x, M x ≤ exp t * N x := fun x => le_exp_mul_of_dist_lt hM x
  have het : 0 < exp (-t) := exp_pos _
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  set c : 𝕜 := ((exp (-t) : ℝ) : 𝕜)
  have key := hN (fun n => c • u n) (c • u₀) (hconv.smul c hu) (fun n => ?_) (fun n => ?_)
  · rw [N.apply_ofReal_smul het.le] at key
    have h1 : M u₀ ≤ exp t₀ * (1 - ρ) := by
      calc M u₀ ≤ exp t * N u₀ := hMN u₀
        _ = exp t * exp t * (exp (-t) * N u₀) := by
          rw [← mul_assoc, mul_assoc (exp t) (exp t) (exp (-t)), mul_comm (exp t) (exp (-t)),
            hinv, mul_one]
        _ ≤ exp t * exp t * (1 - ρ) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = exp t₀ * (1 - ρ) := by rw [h2t]
    have h2 : exp t₀ * (1 - ρ) ≤ exp t₀ * (1 - ρ') :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h3 : exp t₀ * (1 - ρ') ≤ (1 - ρ' / 2) / (1 - ρ') * (1 - ρ') :=
      mul_le_mul_of_nonneg_right (hexp.trans (min_le_right _ _)) (by linarith)
    rw [div_mul_cancel₀ _ (by linarith)] at h3
    linarith
  · rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N (u n) ≤ exp (-t) * (exp t * M (u n)) :=
          mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M (u n) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hu1 n
  · rw [← smul_sub, N.apply_ofReal_smul het.le]
    have h1 : M (u n - u₀) ≤ exp t * N (u n - u₀) := hMN _
    have h2 : s ≤ exp t * N (u n - u₀) := (hus n).trans h1
    have h3 : exp t₀ ≤ 2 := hexp.trans (min_le_left _ _)
    have h4 : s ≤ exp t * exp t * (exp (-t) * N (u n - u₀)) := by
      calc s ≤ exp t * N (u n - u₀) := h2
        _ = exp t * (exp (-t) * exp t) * N (u n - u₀) := by rw [hinv, mul_one]
        _ = exp t * exp t * (exp (-t) * N (u n - u₀)) := by ring
    rw [h2t] at h4
    have h5 : 0 ≤ exp (-t) * N (u n - u₀) := mul_nonneg het.le (N.nonneg _)
    nlinarith

/-! ### The norms `√(N² + q²)` -/

/-- `Real` Minkowski inequality in the plane. -/
theorem sqrt_add_sq_add_sq_le (a b c d : ℝ) :
    √((a + b) ^ 2 + (c + d) ^ 2) ≤ √(a ^ 2 + c ^ 2) + √(b ^ 2 + d ^ 2) := by
  rw [sqrt_le_left (by positivity)]
  have h1 := sq_sqrt (show 0 ≤ a ^ 2 + c ^ 2 by positivity)
  have h2 := sq_sqrt (show 0 ≤ b ^ 2 + d ^ 2 by positivity)
  have h3 : a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
    rw [← sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) (abs_le_sqrt ?_)
    nlinarith [sq_nonneg (a * d - b * c)]
  nlinarith

/-- `x ↦ η * p x` as a seminorm (`η ≥ 0`). -/
def smulSeminorm (η : ℝ) (hη : 0 ≤ η) (p : Seminorm 𝕜 E) : Seminorm 𝕜 E :=
  Seminorm.of (fun x => η * p x)
    (fun x y => by
      have := map_add_le_add p x y
      nlinarith)
    (fun a x => by
      simp only [map_smul_eq_mul]
      ring)

@[simp] theorem smulSeminorm_apply (η : ℝ) (hη : 0 ≤ η) (p : Seminorm 𝕜 E) (x : E) :
    smulSeminorm η hη p x = η * p x := rfl

variable (N : EquivNorm 𝕜 E)

/-- The norm `x ↦ √(N x ^ 2 + q x ^ 2)` for a seminorm `q ≤ C ‖·‖`. -/
def addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) : EquivNorm 𝕜 E :=
  ofBounds
    (Seminorm.of (fun x => √(N x ^ 2 + q x ^ 2))
      (fun x y => by
        refine le_trans (sqrt_le_sqrt ?_) (sqrt_add_sq_add_sq_le _ _ _ _)
        have h1 := map_add_le_add N x y
        have h2 := map_add_le_add q x y
        have h3 := N.nonneg (x + y)
        have h4 := apply_nonneg q (x + y)
        nlinarith)
      (fun a x => by
        simp only [map_smul_eq_mul]
        rw [show (‖a‖ * N x) ^ 2 + (‖a‖ * q x) ^ 2 = ‖a‖ ^ 2 * (N x ^ 2 + q x ^ 2) by ring,
          sqrt_mul (by positivity), sqrt_sq (norm_nonneg a)]))
    N.lower (√(N.upper ^ 2 + C ^ 2)) N.lower_pos
    (fun x => by
      show N.lower * ‖x‖ ≤ √(N x ^ 2 + q x ^ 2)
      refine (N.lower_mul_le x).trans ?_
      rw [le_sqrt (N.nonneg x) (by positivity)]
      nlinarith [sq_nonneg (q x)])
    (fun x => by
      show √(N x ^ 2 + q x ^ 2) ≤ √(N.upper ^ 2 + C ^ 2) * ‖x‖
      have hqx := apply_nonneg q x
      have h1 := N.le_upper_mul x
      have h2 := hq x
      have h3 := N.nonneg x
      have hx := norm_nonneg x
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
      have h4 : N x ^ 2 ≤ (N.upper * ‖x‖) ^ 2 := pow_le_pow_left₀ h3 h1 2
      have h5 : q x ^ 2 ≤ (C * ‖x‖) ^ 2 := pow_le_pow_left₀ hqx h2 2
      nlinarith)

theorem addSq_apply (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x = √(N x ^ 2 + q x ^ 2) := rfl

theorem addSq_sq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x ^ 2 = N x ^ 2 + q x ^ 2 := by
  rw [addSq_apply, sq_sqrt (by positivity)]

theorem le_addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N x ≤ N.addSq q C hq x := by
  rw [addSq_apply, le_sqrt (N.nonneg x) (by positivity)]
  nlinarith [sq_nonneg (q x)]

theorem apply_le_addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    q x ≤ N.addSq q C hq x := by
  rw [addSq_apply, le_sqrt (apply_nonneg q x) (by positivity)]
  nlinarith [sq_nonneg (N x)]

theorem addSq_le_add (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x ≤ N x + q x := by
  rw [addSq_apply, sqrt_le_left (add_nonneg (N.nonneg x) (apply_nonneg q x))]
  nlinarith [N.nonneg x, apply_nonneg q x]

theorem dist_addSq_le (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x, q x ≤ K * N x) : dist (N.addSq q C hq) N ≤ K := by
  refine (dist_le_log_of_le (K := 1 + K) (by linarith) (N.le_addSq q C hq) fun x => ?_).trans ?_
  · calc N.addSq q C hq x ≤ N x + q x := N.addSq_le_add q C hq x
      _ ≤ N x + K * N x := by linarith [h x]
      _ = (1 + K) * N x := by ring
  · have := log_le_sub_one_of_pos (show 0 < 1 + K by linarith)
    linarith

/-- **Adding a uniformly Kadec–Klee norm** (subsection "Generic preliminary properties"). If `ν`
is uniformly Kadec–Klee for `conv` and `N`, `ν` are lower semicontinuous along `conv`, then
`√(N² + (η ν)²)` is uniformly Kadec–Klee for `conv`, for every `η > 0`. -/
theorem isUKK_addSq {conv : (ℕ → E) → E → Prop} (hconv : IsSeqConv 𝕜 conv) (ν : EquivNorm 𝕜 E)
    (hN : IsLSCAlong N conv) (hν : IsLSCAlong ν conv) (hνU : IsUKK ν conv) {η : ℝ} (hη : 0 < η)
    (C : ℝ) (hq : ∀ x, smulSeminorm η hη.le ν.toSeminorm x ≤ C * ‖x‖) :
    IsUKK (N.addSq (smulSeminorm η hη.le ν.toSeminorm) C hq) conv := by
  intro s hs
  set q := smulSeminorm η hη.le ν.toSeminorm with hqdef
  set N' := N.addSq q C hq with hN'def
  have hqx : ∀ x, q x = η * ν x := fun x => rfl
  -- comparison constants
  set C₀ := N.upper * ν.lower⁻¹ with hC₀
  have hC₀pos : 0 < C₀ := mul_pos N.upper_pos (inv_pos.2 ν.lower_pos)
  have hNν : ∀ x, N x ≤ C₀ * ν x := fun x => by
    calc N x ≤ N.upper * ‖x‖ := N.le_upper_mul x
      _ ≤ N.upper * (ν.lower⁻¹ * ν x) :=
        mul_le_mul_of_nonneg_left (ν.norm_le_mul x) N.upper_pos.le
      _ = C₀ * ν x := by ring
  set K := C₀ + η with hK
  have hKpos : 0 < K := by positivity
  have hN'ν : ∀ x, N' x ≤ K * ν x := fun x => by
    calc N' x ≤ N x + q x := N.addSq_le_add q C hq x
      _ ≤ C₀ * ν x + η * ν x := by rw [hqx]; linarith [hNν x]
      _ = K * ν x := by ring
  set s' := s / K with hs'
  have hs'pos : 0 < s' := div_pos hs hKpos
  set B := η⁻¹ with hB
  have hBpos : 0 < B := inv_pos.2 hη
  obtain ⟨ρ₀, hρ₀, hν0⟩ := hνU (s' / (B + 1)) (by positivity)
  set r := min ρ₀ 1 with hr
  have hr0 : 0 < r := lt_min hρ₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrρ : r ≤ ρ₀ := min_le_left _ _
  set g := η ^ 2 * (s' / 2) ^ 2 * r with hg
  have hgpos : 0 < g := by positivity
  refine ⟨min g 1 / 2, by positivity, fun u u₀ hu hu1 hus => ?_⟩
  have hνu : ∀ n, ν (u n) ≤ B := fun n => by
    have h1 : q (u n) ≤ 1 := (N.apply_le_addSq q C hq (u n)).trans (hu1 n)
    rw [hqx] at h1
    rw [hB, ← one_div, le_div_iff₀ hη]
    linarith
  have hNu : ∀ n, N (u n) ≤ 1 := fun n => (N.le_addSq q C hq (u n)).trans (hu1 n)
  have hsep : ∀ n, s' ≤ ν (u n - u₀) := fun n => by
    rw [hs', div_le_iff₀ hKpos, mul_comm]
    exact (hus n).trans (hN'ν _)
  -- Bolzano–Weierstrass for the pair of norms
  obtain ⟨p, -, φ, hφ, hp⟩ := tendsto_subseq_of_bounded
    (x := fun n => (N (u n), ν (u n)))
    ((Metric.isBounded_Icc (0 : ℝ) 1).prod (Metric.isBounded_Icc (0 : ℝ) B))
    (fun n => ⟨⟨N.nonneg _, hNu n⟩, ⟨ν.nonneg _, hνu n⟩⟩)
  set α := p.1 with hαdef
  set β := p.2 with hβdef
  have hα : Tendsto (fun n => N (u (φ n))) atTop (𝓝 α) :=
    (continuous_fst.tendsto p).comp hp
  have hβ : Tendsto (fun n => ν (u (φ n))) atTop (𝓝 β) :=
    (continuous_snd.tendsto p).comp hp
  have hconvφ : conv (u ∘ φ) u₀ := hconv.comp_strictMono hφ hu
  have hNu₀ : N u₀ ≤ α := hN _ _ _ hconvφ hα
  have hνu₀ : ν u₀ ≤ β := hν _ _ _ hconvφ hβ
  have hβB : β ≤ B := le_of_tendsto' hβ fun n => hνu _
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun n => N.nonneg _
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun n => ν.nonneg _
  have hαβ : α ^ 2 + η ^ 2 * β ^ 2 ≤ 1 := by
    have : Tendsto (fun n => N (u (φ n)) ^ 2 + η ^ 2 * ν (u (φ n)) ^ 2) atTop
        (𝓝 (α ^ 2 + η ^ 2 * β ^ 2)) := (hα.pow 2).add ((hβ.pow 2).const_mul _)
    refine le_of_tendsto' this fun n => ?_
    have h1 := N.addSq_sq q C hq (u (φ n))
    rw [hqx] at h1
    have h2 := hu1 (φ n)
    have h3 : N' (u (φ n)) ^ 2 ≤ 1 := by
      have := N'.nonneg (u (φ n))
      nlinarith
    have h4 : (η * ν (u (φ n))) ^ 2 = η ^ 2 * ν (u (φ n)) ^ 2 := by ring
    linarith
  have hβs : s' ≤ 2 * β := by
    have : Tendsto (fun n => ν (u (φ n)) + β) atTop (𝓝 (β + β)) := hβ.add_const β
    have h := ge_of_tendsto' this fun n =>
      (hsep (φ n)).trans ((map_sub_le_add ν _ _).trans (by linarith [hνu₀]))
    linarith
  have hdrop : ν u₀ ≤ β * (1 - r) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min ε 1 with hδ
    have hδ0 : 0 < δ := lt_min hε one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      (hβ.eventually (ge_mem_nhds (show β < β + δ by linarith)))
    set ψ : ℕ → ℕ := fun n => φ (n + n₀) with hψdef
    have hψ : StrictMono ψ := hφ.comp fun a b hab => Nat.add_lt_add_right hab n₀
    have hβδ : 0 < β + δ := by linarith
    set c : 𝕜 := (((β + δ)⁻¹ : ℝ) : 𝕜) with hc
    have hconvw := hconv.smul c (hconv.comp_strictMono hψ hu)
    have key := hν0 (fun n => c • (u ∘ ψ) n) (c • u₀) hconvw (fun n => ?_) (fun n => ?_)
    · rw [ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), inv_mul_le_iff₀ hβδ] at key
      have h1 : ν u₀ ≤ (β + δ) * (1 - r) := by
        refine key.trans (mul_le_mul_of_nonneg_left (by linarith) hβδ.le)
      nlinarith
    · rw [ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), inv_mul_le_iff₀ hβδ, mul_one]
      exact hn₀ _ (Nat.le_add_left _ _)
    · rw [← smul_sub, ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), div_le_iff₀ (by positivity)]
      have h2 : β + δ ≤ B + 1 := by linarith
      have h3 : s' ≤ ν (u (ψ n) - u₀) := hsep (ψ n)
      have h4 : 0 ≤ ν (u (ψ n) - u₀) := ν.nonneg _
      calc s' ≤ ν (u (ψ n) - u₀) := h3
        _ = (β + δ)⁻¹ * ν (u (ψ n) - u₀) * (β + δ) := by field_simp
        _ ≤ (β + δ)⁻¹ * ν (u (ψ n) - u₀) * (B + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  -- conclusion
  have hfinal : N' u₀ ^ 2 ≤ 1 - g := by
    have h1 := N.addSq_sq q C hq u₀
    rw [hqx] at h1
    have hνu₀0 := ν.nonneg u₀
    have h2 : ν u₀ ^ 2 ≤ (β * (1 - r)) ^ 2 := pow_le_pow_left₀ hνu₀0 hdrop 2
    have h3 : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
    have h4 : (s' / 2) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : N u₀ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (N.nonneg u₀) hNu₀ 2
    have h6 : η ^ 2 * ν u₀ ^ 2 ≤ η ^ 2 * (β ^ 2 * (1 - r)) := by
      have : (β * (1 - r)) ^ 2 = β ^ 2 * (1 - r) ^ 2 := by ring
      rw [this] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg β)))
        (sq_nonneg η)
    have h7 : η ^ 2 * ((s' / 2) ^ 2 * r) ≤ η ^ 2 * (β ^ 2 * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hr0.le) (sq_nonneg η)
    rw [h1, hg]
    nlinarith
  have hN'0 := N'.nonneg u₀
  by_cases hg1 : g ≤ 1
  · rw [min_eq_left hg1]
    nlinarith [sq_nonneg (g / 2)]
  · rw [not_le] at hg1
    nlinarith

end EquivNorm

end NormAttainment
