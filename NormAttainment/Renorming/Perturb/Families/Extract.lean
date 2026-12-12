module

public import NormAttainment.Defs

/-!
# Extraction and recursion tools for the finite families

Combinatorial helpers for blueprint `blueprint/Perturb.md`, §7.

* `exists_strictMono_pairwise`: inductive thinning (§7.2, §7.4). If a predicate `S` holds
  eventually and, for each fixed index `j`, a relation `Q j k ∧ Q k j` holds for all large `k`,
  then some subsequence satisfies `S` at every term and `Q` between any two distinct terms.
* `accum step n`: the finite sets of objects produced by the stages `< n` of a recursion whose
  stage `n` produces the finite sets `step n s` from the sets `s` accumulated so far (§7.5);
  `accum_mono`, `step_subset_accum`; `exists_accum_choice`: the resulting recursive choice.
* `exists_forall_norm_le_of_denseRange`: a uniformly Lipschitz family of functions that is
  `1 / (n + 1)`-small at stage `n` on the first `n + 1` terms of a dense sequence is uniformly
  small at every point for late stages (uniform weak nullity (R4), (C5)).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

/-- **Inductive thinning.** If `S` holds eventually and for each `j` the relations `Q j k` and
`Q k j` hold for all large `k`, then some strictly increasing `φ` has `S (φ i)` for all `i` and
`Q (φ i) (φ j)` for all `i ≠ j`. -/
theorem exists_strictMono_pairwise {S : ℕ → Prop} (hS : ∀ᶠ k in atTop, S k)
    {Q : ℕ → ℕ → Prop} (hQ : ∀ j, ∀ᶠ k in atTop, Q j k ∧ Q k j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, S (φ i)) ∧ ∀ i j, i ≠ j → Q (φ i) (φ j) := by
  classical
  have h : ∀ F : Finset ℕ, ∃ k, S k ∧ ∀ j ∈ F, j < k ∧ Q j k ∧ Q k j := fun F =>
    (hS.and ((eventually_all_finset F).2 fun j _ =>
      (eventually_gt_atTop j).and (hQ j))).exists
  choose next hnext using h
  -- the finite sets of the indices chosen before stage `n`
  let F : ℕ → Finset ℕ := fun n =>
    Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F => insert (next F) F) n
  have hF : ∀ n, F (n + 1) = insert (next (F n)) (F n) := fun n => rfl
  have hmem : ∀ i j, i < j → next (F i) ∈ F j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hF]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact Finset.mem_insert_of_mem (ih h)
      · subst h
        exact Finset.mem_insert_self _ _
  have key : ∀ i j, i < j → next (F i) < next (F j) ∧ Q (next (F i)) (next (F j)) ∧
      Q (next (F j)) (next (F i)) := fun i j hij => (hnext (F j)).2 _ (hmem i j hij)
  refine ⟨fun n => next (F n), fun i j hij => (key i j hij).1, fun i => (hnext (F i)).1,
    fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (key i j h).2.1
  · exact (key j i h).2.2

section Accum

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The finite sets of objects produced by the stages `< n` of a recursion whose stage `n`
produces the finite sets `step n s` from the accumulated sets `s`. -/
def accum (step : ℕ → Finset α × Finset β → Finset α × Finset β) : ℕ → Finset α × Finset β
  | 0 => (∅, ∅)
  | n + 1 => ((accum step n).1 ∪ (step n (accum step n)).1,
      (accum step n).2 ∪ (step n (accum step n)).2)

theorem accum_mono (step : ℕ → Finset α × Finset β → Finset α × Finset β) {m n : ℕ}
    (h : m ≤ n) : (accum step m).1 ⊆ (accum step n).1 ∧ (accum step m).2 ⊆ (accum step n).2 := by
  induction h with
  | refl => exact ⟨subset_rfl, subset_rfl⟩
  | step _ ih => exact ⟨ih.1.trans Finset.subset_union_left, ih.2.trans Finset.subset_union_left⟩

/-- The objects produced at stage `m` are accumulated at every later stage. -/
theorem step_subset_accum (step : ℕ → Finset α × Finset β → Finset α × Finset β) {m n : ℕ}
    (h : m < n) : (step m (accum step m)).1 ⊆ (accum step n).1 ∧
      (step m (accum step m)).2 ⊆ (accum step n).2 := by
  have h1 := accum_mono step (Nat.succ_le_of_lt h)
  exact ⟨Finset.subset_union_right.trans h1.1, Finset.subset_union_right.trans h1.2⟩

end Accum

/-- **Recursion with accumulated finite sets.** If for every stage `n` and all finite sets `s` of
objects produced so far the type `Fam n s` of the possible stage-`n` choices is nonempty, then
there are choices `G n : Fam n (st n)` such that the finite sets `out m (st m) (G m)` produced at
a stage `m` are contained in the accumulated sets `st n` of every later stage `n`. -/
theorem exists_accum_choice {α β : Type*} {Fam : ℕ → Finset α × Finset β → Type*}
    (hne : ∀ n s, Nonempty (Fam n s)) (out : ∀ n s, Fam n s → Finset α × Finset β) :
    ∃ (st : ℕ → Finset α × Finset β) (G : ∀ n, Fam n (st n)), ∀ m n, m < n →
      (out m (st m) (G m)).1 ⊆ (st n).1 ∧ (out m (st m) (G m)).2 ⊆ (st n).2 := by
  classical
  let step : ℕ → Finset α × Finset β → Finset α × Finset β := fun n s =>
    out n s (Classical.choice (hne n s))
  exact ⟨accum step, fun n => Classical.choice (hne n (accum step n)),
    fun m n h => step_subset_accum step h⟩

/-- **Uniform smallness from a dense sequence.** Let `L n i` (for the indices `i` with `I n i`) be
`C`-Lipschitz functions with `‖L n i (d j)‖ ≤ 1 / (n + 1)` for `j ≤ n`, where `d` has dense
range. Then for every point `x` and `ε > 0`, eventually in `n` all `‖L n i x‖ ≤ ε`. -/
theorem exists_forall_norm_le_of_denseRange {E G ι : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup G] {I : ℕ → ι → Prop} {L : ℕ → ι → E → G} {C : ℝ}
    (hL : ∀ n i, I n i → ∀ x y, ‖L n i x - L n i y‖ ≤ C * dist x y) {d : ℕ → E}
    (hd : DenseRange d) (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖L n i (d j)‖ ≤ 1 / ((n : ℝ) + 1))
    (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖L n i x‖ ≤ ε := by
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨j, hj⟩ := hd.exists_dist_lt x (show 0 < ε / (2 * (|C| + 1)) by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine ⟨max j n₁, fun n hn i hi => ?_⟩
  have h1 := hsmall n i hi j (le_of_max_le_left hn)
  have h2 := hL n i hi x (d j)
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
    gcongr
    exact_mod_cast le_of_max_le_right hn
  have h4 : C * dist x (d j) ≤ ε / 2 := by
    calc C * dist x (d j) ≤ (|C| + 1) * dist x (d j) :=
          mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) dist_nonneg
      _ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖L n i x‖ ≤ ‖L n i x - L n i (d j)‖ + ‖L n i (d j)‖ := norm_le_norm_sub_add _ _
    _ ≤ ε := by linarith

end NormAttainment
