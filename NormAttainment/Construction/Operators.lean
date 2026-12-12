module

public import NormAttainment.Construction.Reflexive
public import NormAttainment.Construction.Legal
public import NormAttainment.Construction.EscapeOp
public import NormAttainment.Construction.Compact

/-!
# The operators (Section 2.6 of the draft)

The three results of Section 2.6; their proofs are in `Construction/Legal.lean`,
`Construction/EscapeOp.lean` and `Construction/Compact.lean`:

* (low:legal): `d_i(T x_i) → 0` for legal entries with `‖x_i‖ ≤ 1` and entry intervals going
  to infinity (`tendsto_legal`); otherwise the signed sums of (low:ind) and the full-record atoms
  of (low:full), with the same independent signs, give `‖T‖ ≥ ρ b_L^2 L = ρ D_L^{1/4}`;
* (low:escapeop): the diagonal entries `e_j^*(T e_j)` converge to some `λ`, and
  `v_i((T - λ I) x_i) → 0` for finite vectors `x_i` over `F₀` in the unit ball supported after
  levels tending to infinity and escaping atoms `v_i` (`exists_escapeop`);
* every operator is a scalar plus a compact operator (`isScalarPlusCompact_space`), from
  (low:escapeop), Lemma (low:escape) and reflexivity: `T - λ I` maps weakly null sequences to
  norm null sequences, hence is compact on the separable reflexive space `X`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **(low:legal)**: for every operator `T` and every sequence of legal entries `(x_i, d_i)`
(entries valid over `V`) with `‖x_i‖ ≤ 1` and entry intervals going to infinity,
`d_i(T x_i) → 0`. -/
theorem tendsto_legal (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) (e : ℕ → Entry 𝕜)
    (he : ∀ i, (e i).Valid S (V 𝕜 S)) (hx : ∀ i, ‖ι 𝕜 S (e i).x‖ ≤ 1)
    (hI : Tendsto (fun i => (e i).I.lo) atTop atTop) :
    Tendsto (fun i => toDual 𝕜 S (e i).d (T (ι 𝕜 S (e i).x))) atTop (𝓝 0) :=
  tendsto_entry_apply_of_valid S T e he hx hI

/-- **(low:escapeop)**: for every operator `T` the diagonal entries `e_j^*(T e_j)` converge to
some `λ`, and `v_i((T - λ I) x_i) → 0` whenever the `x_i` are finite vectors over `F₀` in the
unit ball supported after levels `l_i → ∞` and the `v_i` form an escaping sequence of atoms. -/
theorem exists_escapeop (T : Space 𝕜 S →L[𝕜] Space 𝕜 S) :
    ∃ c : 𝕜, Tendsto (fun j => coordFun 𝕜 S j (T (ι 𝕜 S (Finsupp.single j 1)))) atTop (𝓝 c) ∧
      ∀ (x : ℕ → ℕ →₀ 𝕜) (l : ℕ → ℕ) (v : ℕ → ↥(V 𝕜 S)), Tendsto l atTop atTop →
        (∀ i j, x i j ∈ F₀ 𝕜 S) → (∀ i, ∀ j ∈ (x i).support, l i < lev S.t₀ j) →
        (∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1) → Escaping S v →
        Tendsto (fun i => atomEval 𝕜 S (v i)
          ((T - c • ContinuousLinearMap.id 𝕜 (Space 𝕜 S)) (ι 𝕜 S (x i)))) atTop (𝓝 0) :=
  exists_tendsto_diag_and_escape S T

/-- **Every operator on `X` is a scalar plus a compact operator.** -/
theorem isScalarPlusCompact_space : IsScalarPlusCompact 𝕜 (Space 𝕜 S) := by
  intro T
  obtain ⟨c, -, hc⟩ := exists_escapeop S T
  exact ⟨c, T - c • ContinuousLinearMap.id 𝕜 (Space 𝕜 S),
    isCompactOperator_of_escapeNull S (K := T - c • ContinuousLinearMap.id 𝕜 (Space 𝕜 S)) hc,
    by abel⟩

end NormAttainment.Construction
