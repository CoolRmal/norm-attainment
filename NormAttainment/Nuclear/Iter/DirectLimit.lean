module

public import NormAttainment.Nuclear.Defs

/-!
# Direct limits of sequences of isometric embeddings

Used for the limit pair of Section 5 of the draft (blueprint `blueprint/Nuclear.md`, §5.3).
Given real normed spaces `E k` and linear isometries `ι k : E k → E (k + 1)`, we build a Banach
space `Lim ι` containing every `E k` isometrically (`emb ι k`), compatibly with the maps `ι`,
such that the union of the stages is dense.

## Representation of the direct limit

* `trans ι h : E k → E j` (for `h : k ≤ j`) is the composite of the maps `ι`, defined with
  `Nat.leRecOn`.
* `Seq ι` is the space of sequences `x k ∈ E k` that *eventually follow the maps*,
  `x (k + 1) = ι k (x k)` for all large `k`. It is a submodule of `∀ k, E k`. Along such a
  sequence `‖x k‖` is eventually constant (the maps are isometric), and its eventual value is a
  seminorm on `Seq ι`. It vanishes exactly on the sequences that are eventually zero, so the
  associated separated space is the algebraic direct limit of the `E k`.
* `Lim ι` is `UniformSpace.Completion (Seq ι)`. The completion of a seminormed space is a
  (Hausdorff) Banach space, so `Lim ι` is the completed direct limit; no quotient has to be
  formed by hand.
* `emb ι k x` is the class of the sequence that is `0` before `k` and `trans ι h x` from `k` on.

Every element of `Seq ι` has the same class as `emb ι N (x N)` once `x` follows the maps from
`N` on, which gives density of `⋃ k, range (emb ι k)` (`dense_iUnion_range_emb`) and separability
when the stages are separable.

## Pairings

For a second sequence `F k, ι'` and contractive pairings `β k : E k × F k → ℝ` compatible with the
maps, `pairVal` is the eventual value of `β k (x k) (y k)` on `Seq ι × Seq ι'`. It is bilinear with
norm at most `1`, and extends (first in the second variable, then in the first one) to a pairing
`limPair` on `Lim ι × Lim ι'` with `limPair (emb k x) (emb k y) = β k x y` and `‖limPair‖ ≤ 1`.

## Norming

`norms_of_stages`: if every `z ∈ E j` is `(1 - 2⁻ʲ)`-normed by some vector of norm `≤ 1` of the
other space, then the pairing norms `Lim ι` (move `z` to late stages to make `2⁻ʲ` small, then
approximate by density).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.DirectLimit

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]
  (ι : ∀ k, E k →ₗᵢ[ℝ] E (k + 1))

/-! ### Composite maps -/

/-- The composite `E k → E j` of the maps `ι`, for `k ≤ j`. -/
def trans {k j : ℕ} (h : k ≤ j) : E k →ₗᵢ[ℝ] E j :=
  Nat.leRecOn (motive := fun j => E k →ₗᵢ[ℝ] E j) h (fun {j} T => (ι j).comp T)
    LinearIsometry.id

theorem trans_self (k : ℕ) (h : k ≤ k) : trans ι h = LinearIsometry.id :=
  Nat.leRecOn_self _

theorem trans_succ {k j : ℕ} (h : k ≤ j) (h' : k ≤ j + 1) :
    trans ι h' = (ι j).comp (trans ι h) :=
  Nat.leRecOn_succ h _

theorem trans_apply_succ {k j : ℕ} (h : k ≤ j) (h' : k ≤ j + 1) (x : E k) :
    trans ι h' x = ι j (trans ι h x) := by
  rw [trans_succ ι h h']
  rfl

theorem trans_apply_self (k : ℕ) (h : k ≤ k) (x : E k) : trans ι h x = x := by
  rw [trans_self]
  rfl

theorem trans_trans {k m j : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ j) (x : E k) :
    trans ι h₂ (trans ι h₁ x) = trans ι (h₁.trans h₂) x := by
  induction j, h₂ using Nat.le_induction with
  | base => rw [trans_apply_self]
  | succ j hmj ih => rw [trans_apply_succ ι hmj, trans_apply_succ ι (h₁.trans hmj), ih]

theorem trans_apply_succ_left {k j : ℕ} (h : k + 1 ≤ j) (h' : k ≤ j) (x : E k) :
    trans ι h (ι k x) = trans ι h' x := by
  have h1 : ι k x = trans ι (Nat.le_succ k) x := by
    rw [trans_apply_succ ι le_rfl, trans_apply_self]
  rw [h1, trans_trans]

/-! ### Eventually coherent sequences -/

/-- Sequences that eventually follow the maps `ι`. -/
def cohSeq : Submodule ℝ (∀ k, E k) where
  carrier := {x | ∀ᶠ k in atTop, x (k + 1) = ι k (x k)}
  add_mem' {x y} hx hy := by
    filter_upwards [hx, hy] with k h1 h2
    simp [h1, h2]
  zero_mem' := Eventually.of_forall fun k => by simp
  smul_mem' c x hx := by
    filter_upwards [hx] with k h
    simp [h]

/-- The space of eventually coherent sequences. It carries the eventual norm (a seminorm); see
`Lim` for the completed direct limit. -/
def Seq : Type _ := ↥(cohSeq ι)

namespace Seq

instance : AddCommGroup (Seq ι) := inferInstanceAs (AddCommGroup ↥(cohSeq ι))

instance : Module ℝ (Seq ι) := inferInstanceAs (Module ℝ ↥(cohSeq ι))

variable {ι}

/-- The underlying sequence. -/
def val (x : Seq ι) : ∀ k, E k := (x : ↥(cohSeq ι)).1

/-- Build an element of `Seq ι` from an eventually coherent sequence. -/
def mk (x : ∀ k, E k) (hx : ∀ᶠ k in atTop, x (k + 1) = ι k (x k)) : Seq ι :=
  (⟨x, hx⟩ : ↥(cohSeq ι))

@[simp] theorem val_mk (x : ∀ k, E k) (hx : ∀ᶠ k in atTop, x (k + 1) = ι k (x k)) :
    (mk x hx).val = x := rfl

theorem eventually_coh (x : Seq ι) : ∀ᶠ k in atTop, x.val (k + 1) = ι k (x.val k) :=
  (x : ↥(cohSeq ι)).2

theorem ext {x y : Seq ι} (h : x.val = y.val) : x = y :=
  Subtype.ext (p := fun z => z ∈ cohSeq ι) h

@[simp] theorem val_add (x y : Seq ι) (k : ℕ) : (x + y).val k = x.val k + y.val k := rfl

@[simp] theorem val_smul (c : ℝ) (x : Seq ι) (k : ℕ) : (c • x).val k = c • x.val k := rfl

@[simp] theorem val_zero (k : ℕ) : (0 : Seq ι).val k = 0 := rfl

@[simp] theorem val_neg (x : Seq ι) (k : ℕ) : (-x).val k = -x.val k := rfl

@[simp] theorem val_sub (x y : Seq ι) (k : ℕ) : (x - y).val k = x.val k - y.val k := rfl

end Seq

/-- If `a (k + 1) = a k` for all large `k`, then `a k` is eventually equal to its limit. -/
theorem eventually_limUnder_eq {a : ℕ → ℝ} (h : ∀ᶠ k in atTop, a (k + 1) = a k) :
    ∀ᶠ k in atTop, limUnder atTop a = a k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hc : ∀ k, N ≤ k → a k = a N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hN k hk, ih]
  have hl : limUnder atTop a = a N :=
    (tendsto_atTop_of_eventually_const fun k hk => hc k hk).limUnder_eq
  exact eventually_atTop.2 ⟨N, fun k hk => by rw [hl, hc k hk]⟩

namespace Seq

/-- The eventual norm. -/
instance : Norm (Seq ι) := ⟨fun x => limUnder atTop (fun k => ‖x.val k‖)⟩

variable {ι}

theorem eventually_norm_eq (x : Seq ι) : ∀ᶠ k in atTop, ‖x‖ = ‖x.val k‖ :=
  eventually_limUnder_eq (by
    filter_upwards [x.eventually_coh] with k hk
    rw [hk, LinearIsometry.norm_map])

variable (ι) in
theorem seminormedSpaceCore : SeminormedSpace.Core ℝ (Seq ι) where
  norm_nonneg x := by
    obtain ⟨k, hk⟩ := (eventually_norm_eq x).exists
    rw [hk]
    exact norm_nonneg _
  norm_smul c x := by
    obtain ⟨k, h1, h2⟩ := ((eventually_norm_eq (c • x)).and (eventually_norm_eq x)).exists
    rw [h1, h2, val_smul, norm_smul]
  norm_triangle x y := by
    obtain ⟨k, h1, h2, h3⟩ :=
      ((eventually_norm_eq (x + y)).and ((eventually_norm_eq x).and (eventually_norm_eq y))).exists
    rw [h1, h2, h3, val_add]
    exact norm_add_le _ _

instance : SeminormedAddCommGroup (Seq ι) := SeminormedAddCommGroup.ofCore (seminormedSpaceCore ι)

instance : NormedSpace ℝ (Seq ι) where
  norm_smul_le c x := ((seminormedSpaceCore ι).norm_smul c x).le

end Seq

/-! ### The completed direct limit and the stage embeddings -/

/-- The sequence of `x ∈ E k`: zero before `k`, then the images of `x`. -/
def canonVal (k : ℕ) (x : E k) (j : ℕ) : E j := if h : k ≤ j then trans ι h x else 0

theorem canonVal_of_le {k j : ℕ} (h : k ≤ j) (x : E k) : canonVal ι k x j = trans ι h x :=
  dite_eq_left h

/-- The element of `Seq ι` given by `x ∈ E k`. -/
def canonSeq (k : ℕ) (x : E k) : Seq ι :=
  Seq.mk (canonVal ι k x) (eventually_atTop.2 ⟨k, fun j hj => by
    rw [canonVal_of_le ι hj, canonVal_of_le ι (hj.trans j.le_succ), trans_apply_succ ι hj]⟩)

theorem canonSeq_val {k j : ℕ} (h : k ≤ j) (x : E k) : (canonSeq ι k x).val j = trans ι h x :=
  canonVal_of_le ι h x

/-- The stage `E k` inside `Seq ι`. -/
def canon (k : ℕ) : E k →ₗᵢ[ℝ] Seq ι where
  toFun := canonSeq ι k
  map_add' x y := by
    apply Seq.ext
    funext j
    simp only [canonSeq, Seq.val_mk, Seq.val_add, canonVal]
    split_ifs <;> simp
  map_smul' c x := by
    apply Seq.ext
    funext j
    simp only [canonSeq, Seq.val_mk, Seq.val_smul, canonVal, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' x := by
    obtain ⟨j, h1, h2⟩ := ((Seq.eventually_norm_eq (canonSeq ι k x)).and
      (eventually_ge_atTop k)).exists
    change ‖canonSeq ι k x‖ = ‖x‖
    rw [h1, canonSeq_val ι h2, LinearIsometry.norm_map]

theorem canon_apply (k : ℕ) (x : E k) : canon ι k x = canonSeq ι k x := rfl

/-- The completed direct limit. -/
abbrev Lim : Type _ := UniformSpace.Completion (Seq ι)

/-- The isometric embedding of the stage `E k` into the limit. -/
def emb (k : ℕ) : E k →ₗᵢ[ℝ] Lim ι := UniformSpace.Completion.toComplₗᵢ.comp (canon ι k)

theorem emb_apply (k : ℕ) (x : E k) : emb ι k x = ((canonSeq ι k x : Seq ι) : Lim ι) := rfl

variable {ι} in
/-- Sequences that eventually agree have the same class in the limit. -/
theorem coe_eq_of_eventually {x y : Seq ι} (h : ∀ᶠ k in atTop, x.val k = y.val k) :
    (x : Lim ι) = y := by
  have h0 : ‖x - y‖ = 0 := by
    obtain ⟨k, h1, h2⟩ := ((Seq.eventually_norm_eq (x - y)).and h).exists
    rw [h1, Seq.val_sub, h2, sub_self, norm_zero]
  rw [← sub_eq_zero, ← UniformSpace.Completion.coe_sub, ← norm_eq_zero,
    UniformSpace.Completion.norm_coe, h0]

theorem emb_succ (k : ℕ) (x : E k) : emb ι (k + 1) (ι k x) = emb ι k x := by
  rw [emb_apply, emb_apply]
  apply coe_eq_of_eventually
  filter_upwards [eventually_ge_atTop (k + 1)] with j hj
  rw [canonSeq_val ι hj, canonSeq_val ι (k.le_succ.trans hj), trans_apply_succ_left]

theorem emb_trans {k j : ℕ} (h : k ≤ j) (x : E k) : emb ι j (trans ι h x) = emb ι k x := by
  induction j, h using Nat.le_induction with
  | base => rw [trans_apply_self]
  | succ j hkj ih => rw [trans_apply_succ ι hkj, emb_succ, ih]

variable {ι} in
/-- Every element of `Seq ι` is, in the limit, the image of one of its entries. -/
theorem exists_coe_eq_emb (x : Seq ι) : ∃ k, (x : Lim ι) = emb ι k (x.val k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 x.eventually_coh
  refine ⟨N, ?_⟩
  rw [emb_apply]
  refine coe_eq_of_eventually ?_
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [canonSeq_val ι hj]
  induction j, hj using Nat.le_induction with
  | base => rw [trans_apply_self]
  | succ j hj ih => rw [hN j hj, ih, trans_apply_succ ι hj]

/-- The union of the stages is dense in the limit. -/
theorem dense_iUnion_range_emb : Dense (⋃ k, Set.range (emb ι k)) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_coe_eq_emb x
  exact Set.mem_iUnion.2 ⟨k, x.val k, hk.symm⟩

instance [∀ k, TopologicalSpace.SeparableSpace (E k)] :
    TopologicalSpace.SeparableSpace (Lim ι) := by
  have hs : TopologicalSpace.IsSeparable (⋃ k, Set.range (emb ι k)) :=
    TopologicalSpace.IsSeparable.iUnion fun k =>
      TopologicalSpace.isSeparable_range (emb ι k).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff, ← (dense_iUnion_range_emb ι).closure_eq]
  exact hs.closure

/-! ### Norming from the stages -/

/-- If every vector of every stage `E j` is `(1 - 2⁻ʲ)`-normed by a vector of norm `≤ 1`, then the
pairing norms the limit. -/
theorem norms_of_stages {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Lim ι →L[ℝ] Y →L[ℝ] ℝ) (hb : ‖b‖ ≤ 1)
    (hr : ∀ j (z : E j), ∃ y : Y, ‖y‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ j) * ‖z‖ ≤ b (emb ι j z) y) :
    Norms b := by
  -- norming on the stages
  have h1 : ∀ k (z : E k), ∀ c < ‖z‖, ∃ y : Y, ‖y‖ ≤ 1 ∧ c < b (emb ι k z) y := by
    intro k z c hc
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact ⟨0, by simp, by simpa using hc0⟩
    have hz : 0 < ‖z‖ := hc0.trans_lt hc
    obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ((div_lt_one hz).2 hc))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hj : (2 : ℝ)⁻¹ ^ max j₀ k < 1 - c / ‖z‖ :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)) hj₀
    obtain ⟨y, hy, hby⟩ := hr (max j₀ k) (trans ι (le_max_right j₀ k) z)
    rw [emb_trans, LinearIsometry.norm_map] at hby
    refine ⟨y, hy, lt_of_lt_of_le ?_ hby⟩
    have h2 : c / ‖z‖ < 1 - (2 : ℝ)⁻¹ ^ max j₀ k := by linarith
    rwa [div_lt_iff₀ hz] at h2
  -- density
  intro x c hc
  set δ := (‖x‖ - c) / 3 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  obtain ⟨x', hx'D, hxx'⟩ := (dense_iUnion_range_emb ι).exists_dist_lt x hδ
  obtain ⟨k, z, rfl⟩ := Set.mem_iUnion.1 hx'D
  have hn : c + δ < ‖z‖ := by
    have h3 : ‖x‖ ≤ ‖emb ι k z‖ + dist x (emb ι k z) := by
      rw [dist_eq_norm]
      calc ‖x‖ = ‖emb ι k z + (x - emb ι k z)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [LinearIsometry.norm_map] at h3
    linarith
  obtain ⟨y, hy, hby⟩ := h1 k z (c + δ) hn
  refine ⟨y, hy, ?_⟩
  have h4 : |b x y - b (emb ι k z) y| ≤ δ := by
    rw [← sub_apply, ← map_sub, ← Real.norm_eq_abs]
    calc ‖b (x - emb ι k z) y‖ ≤ ‖b‖ * ‖x - emb ι k z‖ * ‖y‖ := b.le_opNorm₂ _ _
      _ ≤ 1 * δ * 1 := by
        gcongr
        rw [← dist_eq_norm]
        exact hxx'.le
      _ = δ := by ring
  linarith [(abs_le.1 h4).1]

/-! ### Pairings -/

/-- The extension of a functional to the completion has no larger norm. -/
theorem norm_fromCompletion_le {α β : Type*} [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β] (f : α →L[ℝ] β) :
    ‖f.fromCompletion‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact f.le_opNorm a

section Pair

variable {ι} {F : ℕ → Type*} [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {ι' : ∀ k, F k →ₗᵢ[ℝ] F (k + 1)} (β : ∀ k, E k →L[ℝ] F k →L[ℝ] ℝ)

/-- The pairing of two eventually coherent sequences: the eventual value of `β k (x k) (y k)`. -/
def pairVal (x : Seq ι) (y : Seq ι') : ℝ := limUnder atTop (fun k => β k (x.val k) (y.val k))

variable {β}
variable (hβ : ∀ k, ‖β k‖ ≤ 1) (hc : ∀ k x y, β (k + 1) (ι k x) (ι' k y) = β k x y)
include hc

theorem eventually_pairVal_eq (x : Seq ι) (y : Seq ι') :
    ∀ᶠ k in atTop, pairVal β x y = β k (x.val k) (y.val k) :=
  eventually_limUnder_eq (by
    filter_upwards [x.eventually_coh, y.eventually_coh] with k h1 h2
    rw [h1, h2, hc])

theorem pairVal_add_left (x x' : Seq ι) (y : Seq ι') :
    pairVal β (x + x') y = pairVal β x y + pairVal β x' y := by
  obtain ⟨k, h1, h2, h3⟩ := ((eventually_pairVal_eq hc (x + x') y).and
    ((eventually_pairVal_eq hc x y).and (eventually_pairVal_eq hc x' y))).exists
  rw [h1, h2, h3, Seq.val_add, map_add, add_apply]

theorem pairVal_smul_left (c : ℝ) (x : Seq ι) (y : Seq ι') :
    pairVal β (c • x) y = c • pairVal β x y := by
  obtain ⟨k, h1, h2⟩ := ((eventually_pairVal_eq hc (c • x) y).and
    (eventually_pairVal_eq hc x y)).exists
  rw [h1, h2, Seq.val_smul, map_smul, smul_apply]

theorem pairVal_add_right (x : Seq ι) (y y' : Seq ι') :
    pairVal β x (y + y') = pairVal β x y + pairVal β x y' := by
  obtain ⟨k, h1, h2, h3⟩ := ((eventually_pairVal_eq hc x (y + y')).and
    ((eventually_pairVal_eq hc x y).and (eventually_pairVal_eq hc x y'))).exists
  rw [h1, h2, h3, Seq.val_add, map_add]

theorem pairVal_smul_right (c : ℝ) (x : Seq ι) (y : Seq ι') :
    pairVal β x (c • y) = c • pairVal β x y := by
  obtain ⟨k, h1, h2⟩ := ((eventually_pairVal_eq hc x (c • y)).and
    (eventually_pairVal_eq hc x y)).exists
  rw [h1, h2, Seq.val_smul, map_smul]

include hβ in
theorem norm_pairVal_le (x : Seq ι) (y : Seq ι') : ‖pairVal β x y‖ ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨k, h1, h2, h3⟩ := ((eventually_pairVal_eq hc x y).and
    ((Seq.eventually_norm_eq x).and (Seq.eventually_norm_eq y))).exists
  rw [h1, h2, h3]
  calc ‖β k (x.val k) (y.val k)‖ ≤ ‖β k‖ * ‖x.val k‖ * ‖y.val k‖ := (β k).le_opNorm₂ _ _
    _ ≤ 1 * ‖x.val k‖ * ‖y.val k‖ := by gcongr; exact hβ k
    _ = ‖x.val k‖ * ‖y.val k‖ := by ring

/-- The pairing on `Seq ι × Seq ι'`, as a bounded bilinear map. -/
def pairL : Seq ι →L[ℝ] Seq ι' →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (pairVal β) (pairVal_add_left hc) (pairVal_smul_left hc)
    (pairVal_add_right hc) (pairVal_smul_right hc)).mkContinuous₂ 1
    (fun x y => by rw [one_mul]; exact norm_pairVal_le hβ hc x y)

theorem pairL_apply (x : Seq ι) (y : Seq ι') : pairL hβ hc x y = pairVal β x y := rfl

theorem norm_pairL_le : ‖pairL hβ hc‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The pairing extended in the second variable. -/
def pairInner : Seq ι →L[ℝ] (Lim ι' →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => (pairL hβ hc x).fromCompletion
      map_add' := fun x x' => by
        apply ContinuousLinearMap.fromCompletion_unique
        intro e
        simp [ContinuousLinearMap.fromCompletion_apply_coe]
      map_smul' := fun c x => by
        apply ContinuousLinearMap.fromCompletion_unique
        intro e
        simp [ContinuousLinearMap.fromCompletion_apply_coe] }
    1 (fun x => by
      rw [one_mul]
      refine (norm_fromCompletion_le _).trans ?_
      calc ‖pairL hβ hc x‖ ≤ ‖pairL hβ hc‖ * ‖x‖ := (pairL hβ hc).le_opNorm x
        _ ≤ 1 * ‖x‖ := by gcongr; exact norm_pairL_le hβ hc
        _ = ‖x‖ := one_mul _)

theorem norm_pairInner_le : ‖pairInner hβ hc‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The pairing of the two limits. -/
def limPair : Lim ι →L[ℝ] Lim ι' →L[ℝ] ℝ := (pairInner hβ hc).fromCompletion

theorem limPair_coe (x : Seq ι) (y : Seq ι') :
    limPair hβ hc (x : Lim ι) (y : Lim ι') = pairVal β x y := by
  rw [limPair, ContinuousLinearMap.fromCompletion_apply_coe]
  exact ContinuousLinearMap.fromCompletion_apply_coe _ _

theorem norm_limPair_le : ‖limPair hβ hc‖ ≤ 1 :=
  (norm_fromCompletion_le _).trans (norm_pairInner_le hβ hc)

theorem abs_limPair_le (x : Lim ι) (y : Lim ι') : |limPair hβ hc x y| ≤ ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖limPair hβ hc x y‖ ≤ ‖limPair hβ hc‖ * ‖x‖ * ‖y‖ := (limPair hβ hc).le_opNorm₂ x y
    _ ≤ 1 * ‖x‖ * ‖y‖ := by gcongr; exact norm_limPair_le hβ hc
    _ = ‖x‖ * ‖y‖ := by ring

theorem pair_trans {k j : ℕ} (h : k ≤ j) (x : E k) (y : F k) :
    β j (trans ι h x) (trans ι' h y) = β k x y := by
  induction j, h using Nat.le_induction with
  | base => rw [trans_apply_self, trans_apply_self]
  | succ j hkj ih => rw [trans_apply_succ ι hkj, trans_apply_succ ι' hkj, hc, ih]

theorem limPair_emb (k : ℕ) (x : E k) (y : F k) :
    limPair hβ hc (emb ι k x) (emb ι' k y) = β k x y := by
  rw [emb_apply, emb_apply, limPair_coe]
  obtain ⟨j, h1, hj⟩ := ((eventually_pairVal_eq hc (canonSeq ι k x) (canonSeq ι' k y)).and
    (eventually_ge_atTop k)).exists
  rw [h1, canonSeq_val ι hj, canonSeq_val ι' hj, pair_trans hc hj]

end Pair

end NormAttainment.Nuclear.DirectLimit
