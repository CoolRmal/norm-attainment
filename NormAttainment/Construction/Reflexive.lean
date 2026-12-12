module

public import NormAttainment.Construction.Tests

/-!
# Compactness and escape; reflexivity (Section 2.3 of the draft)

Statements of Lemma (low:escape):

* every escaping sequence of atoms is weakly null in the closed span `Y` of the atoms
  (`weakTendsto_atomEval_of_escaping`; stated in `X*`, which is equivalent by Hahn–Banach since
  every functional on `Y` extends to `X*`);
* every sequence of atoms has a subsequence which, up to `η` in limit superior, is an element of
  `Y` plus a fixed finite combination of escaping sequences (`exists_escape_decomposition`);
* hence `X` is reflexive (`isReflexive_space`): `V` is relatively weakly compact in `Y`
  (Eberlein–Šmulian), its closed absolutely convex hull is weakly compact, hence weak-star
  compact in `X*`, and equals `B_{X*}` by the bipolar theorem since `V` norms `X`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **(low:escape)**, first part: every escaping sequence of atoms is weakly null (in `Y`,
equivalently in `X*`). -/
theorem weakTendsto_atomEval_of_escaping {v : ℕ → ↥(V 𝕜 S)} (hv : Escaping S v) :
    WeakTendsto 𝕜 (fun i => atomEval 𝕜 S (v i)) 0 := by
  sorry

/-- **(low:escape)**, second part: every sequence of atoms has a subsequence `v_i` such that for
each `η > 0` there are `y ∈ Y`, finitely many fixed scalars `a_k` and escaping sequences `v_{ki}`
with `limsup_i ‖v_i - y - ∑_k a_k v_{ki}‖ ≤ η`. -/
theorem exists_escape_decomposition (v : ℕ → ↥(V 𝕜 S)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η > 0, ∃ y ∈ atomSpan S, ∃ (K : ℕ) (a : Fin K → 𝕜)
      (w : Fin K → ℕ → ↥(V 𝕜 S)), (∀ k, Escaping S (w k)) ∧
      ∀ᶠ i in atTop, ‖atomEval 𝕜 S (v (φ i)) - y - ∑ k, a k • atomEval 𝕜 S (w k i)‖ ≤ η := by
  sorry

/-- **(low:escape)**: `X` is reflexive. -/
theorem isReflexive_space : IsReflexive 𝕜 (Space 𝕜 S) := by
  sorry

end NormAttainment.Construction
