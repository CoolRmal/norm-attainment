# Plan of the formalization

This file is the working blueprint. It lists the parts of the development, their interfaces and
their state. Section and equation names refer to the draft *An infinite-dimensional Banach space
on which every bounded operator attains its norm* (12 December 2026): Section 2 ("A
construction with both Szlenk indices equal to omega", Theorem `low:main`), Section 3
("Renorming and attainment", Theorem `renorm:th`). Section 4 (scalar-plus-nuclear) is not
needed.

Status marks: `[ ]` open, `[~]` in progress, `[x]` proved without `sorry` and with only the
standard axioms.

## Architecture

`NormAttainment/Main.lean` proves the target from three interface theorems (proved, given them):

| Interface | File | Content |
| --- | --- | --- |
| `exists_concrete_space` | `Construction/Main.lean` | the space of Section 2: complete, separable, infinite-dimensional, reflexive, scalar plus compact, the tensor `z`, and equivalent uniformly Kadec–Klee norms on `X` (weak) and `X*` (weak-star) |
| `isReflexive_opSpace` | `OperatorSpace/Reflexive.lean` | `X` separable reflexive, scalar plus compact, with `z` ⟹ `𝓛(X)` reflexive |
| `exists_renorming_attaining` | `Renorming/Main.lean` | under the hypotheses of Section 3, an equivalent norm making every operator attain its norm |

and three transfer lemmas in `Basic/Transfer.lean`.

`Defs.lean` fixes the shared notions: `IsReflexive`, `WeakTendsto`, `WeakStarTendsto`, `ev`
(the elementary tensor `x ⊗ f` as the functional `T ↦ f (T x)` on `𝓛(X)`), `projTensor` (their
closed span in `𝓛(X)*`, a copy of `X ⊗̂_π X*`), `HasScalarTrace`, `IsScalarPlusCompact`,
`IsUKK`, `HasEquivUKKNorm`.

## Part B: basic functional analysis (`Basic/`)

* [x] `Basic/Transfer.lean`: reflexivity and scalar-plus-compact along `X ≃L[𝕜] Y`; uniqueness of
  `T = c I + K` in infinite dimension (the identity is not compact, `FiniteDimensional` from a
  compact closed ball).
* [x] `Basic/Weak.lean`: the shared statements on weak convergence (uniqueness, lower
  semicontinuity of the norm, compact operators send weakly convergent sequences to norm
  convergent ones, weak-star = weak on duals of reflexive spaces, subsequence extraction in
  separable reflexive spaces and in duals of separable spaces, separability of the dual, duals of
  reflexive spaces, normalized weakly null sequences, Mazur's lemma, weak compactness of the
  ball).

## Part A: reflexivity of `𝓛(X)` (`OperatorSpace/`)

Deviation from the draft: the draft shows that `X ⊗̂_π X*` is reflexive with Eberlein–Šmulian and
Krein's theorem. Here we prove that **every functional on `𝓛(X)` lies in `projTensor 𝕜 X`**,
which gives reflexivity of `𝓛(X)` directly:

1. (Dual pairing) For reflexive `X`, every `Ψ ∈ 𝓛(X)**` agrees on all `ev x f` with `J(T)` for
   one operator `T` (the bounded bilinear form `(x, f) ↦ Ψ (ev x f)` and reflexivity of `X`).
   Hence `projTensor 𝕜 X = ⊤` implies `IsReflexive 𝕜 (X →L[𝕜] X)`.
2. (Splitting) With `z` from `HasScalarTrace`, every `φ ∈ 𝓛(X)*` is `φ(I) z + χ`, where
   `χ T = φ (T - z(T) I)` only depends on the compact part of `T`.
3. (Riesz) Let `Ω = B_X × B_{X*} × {±1}` with the weak, weak-star and discrete topologies: a
   compact Hausdorff space. For compact `K`, `(x, f, s) ↦ s · Re f (K x)` is continuous on `Ω` and
   its sup norm is `‖K‖`. A Hahn–Banach extension of `φ ∘ (K ↦ that function)` with norm `‖φ‖`
   and the value `‖φ‖` on the constant `1` is a positive functional on `C(Ω, ℝ)`; the
   Riesz–Markov–Kakutani theorem (`RealRMK`) gives a finite measure `ν` with
   `φ K = ∫ s · f (K x) dν` for compact `K` (complex case: recover `φ` from its real part).
4. (Integral of tensors) For every finite Borel measure `ν` on `Ω` the functional
   `w T = ∫ s · f (T x) dν` is bounded and lies in `projTensor 𝕜 X`: closed balls are weakly
   closed, so `B_X` and `B_{X*}` have countable Borel partitions into pieces of norm diameter
   `≤ ε` (separability of `X` and `X*`), and replacing `(x, f)` by fixed points of the pieces
   changes `w` by at most `2 ε ν(Ω)` in norm; the replaced functional is an absolutely
   convergent series of `ev`'s. Then `χ = w - w(I) z ∈ projTensor`.

The C(K) representation of step 3 is also needed in Part R (bounded pointwise-null sequences in
`C(K)` are weakly null); it lives in `Basic/RieszC.lean`.

## Part R: the renorming (`Renorming/`, Section 3)

* [x] R1 `Renorming/MeanErgodic.lean`: mean ergodic theorem for contractions of a reflexive
  space (Cesàro means converge strongly to a projection onto the fixed vectors); consequence: if
  `T = λ I + K` and `‖T‖ = |λ|` for some equivalent norm, then `T` has an eigenvector for `λ`
  (`z(A_n) = 1`, `z(P) = 1`), so `T` attains its norm. Also `|λ| ≤ ‖T‖` (normalized weakly null
  sequence).
* [x] R2 `Renorming/Norms.lean`: the complete metric space of equivalent norms with
  `d(N, M) = sup |log (N x / M x)|`, dual norms, Baire.
* [x] R3 `Renorming/Generic.lean`: norms `N` with `N` and `N*` uniformly Kadec–Klee and with the
  rotundity condition (renorm:rot) contain a dense `G_δ`.
* [x] R4 `Renorming/Bad.lean`: the bad sets (renorm:class)–(renorm:bad); a norm outside the
  closures of all bad sets for `b = 1/j`, `a₀ = 1/k`, with `N*` uniformly Kadec–Klee, makes every
  operator attain its norm (with R1 for `|λ| = ‖T‖`).
* [x] R5 `Renorming/Perturb/*.lean`: every bad set is nowhere dense (local test, the drop
  (renorm:drop), regions and cells, the finite families via Mazur's lemma, the new unit ball,
  the gain (renorm:gain), and the exclusion of large evaluations). This is the heart of
  Section 3. All leaves proved; `exists_renorming_attaining` uses only the standard axioms.
* [x] R6 `Renorming/Main.lean`: Baire category and the renormed type.

## Part C: the space of Section 2 (`Construction/`)

* [x] C1 parameters: labels, `ε_n, p_n, D_n, τ_n, d_n`, root and block label sets with
  (low:grow), `b_L, s_L, t_L`, the countable subfield `F₀`.
* [x] C2 initial data (`Construction/Walsh*.lean`): levels `J_t` of size `4^t`; Sylvester
  Hadamard matrices, a column permutation with small row correlations on both column sets
  (counting with the central binomial coefficient and a Rademacher tail bound), column signs for
  the cross-level correlations; the vectors `u_{ti}`, functionals `v_{ti}`, `|v(u)| ≤ 1` on the
  initial data and the identity (low:walsh).
* [x] C3 atoms: the record operation (codes on formal prefixes, defined before atoms), the
  additional operation (low:group) with (low:left), assigned intervals and footprints, deletions.
* [x] C4 the norm `‖x‖ = sup_{v ∈ V} |v x|` on finitely supported vectors and the completion `X`;
  initial families in the unit balls, coordinate projections bounded, separability, infinite
  dimension.
* [x] C5 basic estimates: (low:q), (low:C), (low:full), (low:four).
* [x] C6 Lemma `low:escape` and reflexivity of `X`.
* [x] C7 the selection (low:select) and Lemma `low:one`.
* [x] C8 the signed sums (low:ind).
* [x] C9 operators: (low:legal), the scalar `λ`, (low:escapeop), `T - λ I` compact (from C6, C8).
* [x] C10 the tensor `z = lim z_t`.
* [x] C11 the upper estimate (low:upper) and the two uniformly Kadec–Klee norms.
* [x] C12 `Construction/Main.lean`: assembly.

## Part N: the scalar-plus-nuclear space (`Nuclear/`, second draft)

Source: `~/Documents/ChatGPT/BanachSpaceGeometry/ScalarPlusNuclear.tex` (*A proposed construction
of a Banach space with the scalar-plus-nuclear property*, research draft, 12 December 2026; not
part of the repository). Target: `exists_scalar_plus_nuclear` (any `RCLike 𝕜`: Schur property,
`T = c I + S` with `S` nuclear and `|c| + ν(S) ≤ C ‖T‖`, uniqueness, compact = approximable =
nuclear, failure of the approximation property, isometric copy of `ℓ₁`; over `ℂ` the copy of
`ℓ₁` after an equivalent renorming), stated in `ChallengeNuclear.lean` (Comparator configuration
`comparator-nuclear.json`, entry point `SolutionNuclear.lean`) and, word for word, in
`Nuclear/Main.lean`. Draft structure: §2 a quantity preserved by small pushouts (Pisier), §3 two
estimates on the sign cube, §4 a simultaneous extension of two arrays (Proposition `sim`), §5 the
norming pair `(X, Y)` by iteration (Schur property), §6 extracting a single scalar
(Proposition `scalar`), §7 nuclearity and complexification (`X_ℂ` with
`‖x + i y‖ = sup_θ ‖x cos θ + y sin θ‖`), §8 three checks (free copies of `ℓ₁`, failure of the
approximation property). Blueprint: `blueprint/Nuclear.md` (verdict, deviations in §0).

* [x] N0 general facts (`General.lean`): finite rank and approximable ⇒ compact, nuclear ⇒
  approximable, Grothendieck's trace lemma under AP, bad projections ⇒ infinite dimension;
  `Free.lean`: bad projections and the isometric `ℓ₁` from the free summands. The assembly
  `Main.lean` and `Real.lean` are proved from the leaves.
* [x] N1 Proposition `sim`: `exists_simProperty` (`Simultaneous.lean`) is assembled from
  sub-leaves in `Sim/` (45 `sorry` in 21 files): Khintchine, the noise operators and Kahane on the
  sign cube (`wt/s-cube`), Lemma `lift` (`wt/s-lift`), pushouts, Lemma `stable`, the descent and
  the trace (`wt/s-push`), Lemma `dom` (`wt/s-dom`), Lemma `reg` and the representation
  (`wt/s-reg`), the Gaussian matrix, nets and its operator norm (`wt/s-gauss`), and the range and
  kernel bounds of Lemma `split` (`wt/s-kashin`).
* [x] N2 one round (`Round.lean`, `Round/`); N3 the limit of rounds (`Iteration.lean`, `Iter/`);
  N4 (target), (rep), `g(X)` and Lemma `schur` (`Limit.lean`, `Schur.lean`, `Lim/`).
* [x] N5 Lemma `distance` and Proposition `scalar` (`Distance.lean`, `Scalar.lean`, `Scal/`).
* [x] N6 (repdual), Lemma `mixed`, Pietsch factorization and nuclearity (`Mixed.lean`,
  `Pietsch.lean`, `Nuclearity.lean`, `Nuc/`).
* [x] N7 complexification in `ℓ∞(ℕ; 𝕜)` and the inf-convolution renorming (`Complexify.lean`,
  `Renorm.lean`, `Cx/`).

## Log

* 2026-12-12: repository created; statement fixed in `Challenge.lean`; assembly of the main
  theorem from the three interfaces proved in `NormAttainment/Main.lean`; `𝕜` and `X` made
  universe polymorphic; interface `WalshData` for the initial data (C2) fixed. First wave of
  workers (branches `wt/basic`, `wt/opspace`, `wt/renorm`, `wt/cdefs`, `wt/walsh`).
* 2026-12-12: Part B merged (`wt/basic`): all of `Basic/Weak.lean` and `Basic/Transfer.lean`
  proved, with extra helpers `WeakTendsto.comp_tendsto`, `norm_inclusionInDoubleDual`,
  `WeakTendsto.exists_norm_le`, `exists_dual_forall_mem_eq_zero`,
  `separableSpace_of_separableSpace_dual`.
* 2026-12-12: C2 merged (`wt/walsh`): `exists_walshData` proved with `T = 16`. Deviation from the
  draft: instead of a uniformly random column permutation of Sylvester's matrix (balanced
  arrangements, central binomial coefficient), rows and columns are labelled by
  `(ZMod 2)^{2t} × (ZMod 2)^3`, the `M` columns of `p` are the graph `(x, v x)` of a random
  `v : (ZMod 2)^{2t} → (ZMod 2)^3` and the `4 M` columns of `q` are `(x, v x + (1, d))`,
  `d ∈ (ZMod 2)^2`; products of distinct rows are then `∑ x, (-1)^{b·x + c·v x}` (times a sum of
  four signs for `q`), zero for `c = 0` and a Rademacher sum in `v` for `c ≠ 0`. Chernoff
  counting bound and union bounds as planned; the column signs of `p (t + 1)` give `cross`.
  Helpers live in `NormAttainment.Walsh` (short names `P`, `Q`, `Row`, `chi`, `sgn`, `T₀`: do not
  open that namespace elsewhere).
* 2026-12-12: Part A merged (`wt/opspace`): `isReflexive_opSpace` proved through
  `projTensor_eq_top` (every functional on `𝓛(X)` lies in the closed span of the `ev x f`), via
  `OperatorSpace/Tensor`, `WeakBall` (the compact space `Omega`), `Riesz` (step 3, positive
  extension and Riesz–Markov–Kakutani, imaginary part from `-iK`), `Approx` (step 4, countable
  Borel partitions) and `Reflexive`. `Basic/RieszC.lean`: functionals on `C(K, ℝ)` as differences
  of finite measures, and `weakTendsto_zero_of_tendsto_pointwise`. Standard axioms only.
* 2026-12-12: Part R merged (`wt/renorm`): `EquivNorm` API (metric, completeness, Baire, dual
  and operator norms, predual for reflexive spaces), mean ergodic theorem and the case
  `‖T‖_N = |λ|`, generic preliminary properties (`exists_generic`), bad norms (`IsBadFor`,
  `IsBad`) and `isAttaining_of_forall_not_isBad`, a compact injective `J : X → ℓ²`, and the
  Baire argument; `exists_renorming_attaining` is proved from the single interface
  `exists_near_not_isBad` (R5, `Renorming/Perturb/Statement.lean`). Notes: weak-star convergence
  in (renorm:bad); the preliminary norm is taken at distance `< log 2` from the given norm, which
  gives the factor 2 used with the thresholds `4` and `b` of (renorm:sep). R5 in progress on
  `wt/perturb` (blueprint and skeleton), gauge toolbox on `wt/gauge`.
* 2026-12-12: gauge toolbox merged (`wt/gauge`, `Renorming/Norms/Gauge.lean`): `EquivNorm.ofSet`
  (gauge of `closedAbsConvexHull 𝕜 S`), its unit ball, bipolar and dual-norm formulas, distance
  bounds, and the draft's perturbed norm `N.perturb V U` with unit ball the closed absolutely
  convex hull of `(B ∩ V°) ∪ U`.
* 2026-12-12: Section 2 audit (independent agent, `scratch/audit-section2.md`, not committed):
  correct, only presentation gaps (iteration invariant of low:escape is a convex combination of
  lists; "one entry per record"; implicit size conditions such as `L > 10^22`).
* 2026-12-12: Part C foundation merged (`wt/cdefs`): parameters and labels, levels, records with
  injective prefix codes, atoms (`V`, `V_induction`), the space `X` (closure in `ℓ_∞(V)`), the
  tensor `z` (`hasScalarTrace_space`), (low:q), (low:full), the three `ℓ_4` bounds of
  (low:four), the pruning lemma of Section 2.7, `weakTendsto_atomEval_of_escaping`. Eleven
  `sorry`s remain in `Construction/` (select, one block, signed sums, escape decomposition,
  reflexivity, legal entries, escapeop, scalar plus compact, upper estimate, two UKK norms).
  Reflexivity goes through the new criterion `isReflexive_of_norming_of_weakSeqCompact`
  (`Basic/ReflexiveCriterion.lean`, measures instead of Eberlein–Šmulian/Krein–Šmulian).
  Workers: `wt/reflcrit` (criterion), `wt/blocks` (select, one block, low:ind), `wt/escape`
  (escape decomposition, reflexivity), `wt/operators` (legal, escapeop, scalar plus compact),
  `wt/perturb` (R5).
* 2026-12-12: reflexivity of `X` reduced (`wt/cdefs`, 7e83e14): `countable_V`,
  `exists_atomEval_norming`, `exists_weakTendsto_of_approx`, `exists_weakTendsto_subseq_atomEval`;
  `isReflexive_space` now rests only on the criterion and `exists_escape_decomposition`.
* 2026-12-12: reflexivity criterion merged (`wt/reflcrit`): `isReflexive_of_norming_of_weakSeqCompact`
  proved (standard axioms) via `Basic/ReflexiveCriterion/{Closure,Measure}.lean`: `V ∪ I • V`,
  Fréchet–Urysohn on the dual ball (`WeakDual.metrizable_of_isCompact`), continuity of `Φ ∈ X**`
  on the weak-star closure `K`, Bochner integrals `∫ ± k dν` in `X*` commuting with `Φ`,
  Hahn–Banach in `C(K, ℝ)`.
* 2026-12-12: R5 blueprint (`blueprint/Perturb.md`, `wt/perturb`): the draft's argument is
  correct in its architecture; reconstructions recorded in its §0 (no projective norm: (gain) as
  an inequality on operators; quantitative local test from the uniform rotundity; primal
  inequality instead of the bipolar theorem; refined case analysis; uniform weak nullity of codes
  along region numbers; explicit constants collected in `Choice`). Skeleton: 27 leaves in
  `Renorming/Perturb/{LocalTest,Drop,Scheme,Gain,Families,Exclude}.lean`, assembled into
  `exists_near_not_isBad`. Owners: `wt/perturb` (LocalTest, Drop, Scheme, Gain), `wt/families`
  (Families), `wt/exclude` (Exclude). Partial merges: (low:select) and counting (`wt/blocks`),
  (low:legal) and (low:escapeop) (`wt/operators`).
* 2026-12-12: second target added at the user's request: Theorems 2 and 3 (scalar plus nuclear,
  Pisier's ICM 1983 Problem 2) in `Challenge.lean`, `Nuclear/Main.lean` and `comparator.json`.
  Operators of Section 2 merged (`wt/operators`): every operator on the space of Theorem 1 is a
  scalar plus a compact operator, modulo (low:ind) and the escape decomposition.
* 2026-12-12: merged `wt/ukk` ((low:upper) in `Construction/Upper.lean` via Hölder over pairs
  with exponents 4/3 and 4; the equivalent UKK norm with `‖x‖ ≤ |x|₁ ≤ 10 ‖x‖`; the weak-star UKK
  dual norm with constant 22 in place of `20 (∑ k⁻²)^{1/8}`), `wt/perturb` (LocalTest, Drop with
  `κ = (r/480) min(ρ_N(r/24), ρ_{N*}(r/24))`, Scheme, Gain; compactness and injectivity of `J`
  and `b < 1/10` turn out to be unused in R5) and `wt/families` (absolute Mazur lemma in
  `C(B_{X*})`, region and cell recursion). Open for Theorem 1: (low:one) and (low:ind)
  (`wt/blocks`), the escape decomposition (`wt/escape`), `Exclude.lean` (`wt/exclude`).
* 2026-12-12: merged `wt/escape`: the escape decomposition (Lemma (low:escape), second part) in
  `Construction/Escape*.lean`, with a deterministic choice (the child with the largest `|g(y)|`,
  footprints pairwise disjoint at each level) in place of the draft's random choice of one
  constituent per entry. `isReflexive_space`, `exists_escape_decomposition` and both UKK norms now
  use only the standard axioms. Open for Theorem 1: (low:one), (low:ind) (`wt/blocks`) and
  `Exclude.lean` (`wt/exclude`).
* 2026-12-12: independent statement audit (`scratch/audit-statements.md`): all statements
  faithful. Following it, Theorem 2 now also asserts an isometric copy of `ℓ₁` over both fields
  (over `ℂ` via an equivalent renorming of the complexification, which is isomorphic to complex
  `ℓ₁` on the copy), and the real-only Theorem 3 is removed; the failure of the approximation
  property over `ℂ` must be derived from the real case.
* 2026-12-12: merged `wt/exclude`: the 9 exclusion leaves (cases (a), (b), (b'), (c), the
  selection and the old large evaluations), with the hidden fact `b > 0` derived from the local
  test (`Standing.b_pos`). Section 3 is complete: `exists_near_not_isBad` and
  `exists_renorming_attaining` use only `propext`, `Classical.choice`, `Quot.sound`. Theorem 1
  now depends on `sorryAx` only through (low:ind) in `Construction/Blocks.lean` (`wt/blocks`).
* 2026-12-12: merged `wt/blocks` ((low:one), (low:ind)): **Theorem 1 is proved** with the
  standard axioms only; the local preliminary Comparator accepts it with the Lean, NanoDa and
  con-ron kernels (`comparator-theorem1.json`); the sandboxed run is the manual workflow with
  `comparator_config = comparator-theorem1.json`.
* 2026-12-12: merged `wt/nuclear` (blueprint N and skeleton): the draft checked with its
  constants; Lemma `mixed` holds only in series/weak form (enough for both uses); Lemma `split`
  (random orthogonal splitting) is the crux. 26 leaves, 7 proved; 19 open, assigned to
  `wt/n-sim`, `wt/n-round`, `wt/n-iter`, `wt/n-limit`, `wt/n-scalar`, `wt/n-nuc`, `wt/n-cx`.
* 2026-12-12: the sandboxed Comparator (GitHub Actions run 49012570454, Linux bubblewrap sandbox,
  `comparator_config = comparator-theorem1.json`, commit 0425623) accepts Theorem 1 with the
  Lean, NanoDa and con-ron kernels (52078 declarations).
* 2026-12-12: merged `wt/n-cx`, `wt/n-limit`, `wt/n-iter`, `wt/n-scalar`, `wt/n-round` and
  `wt/n-nuc`: 25 of the 26 leaves of Theorem 2 are proved; only Proposition `sim`
  (`Simultaneous.lean`, `wt/n-sim`) is open. No statement had to change.
* 2026-12-12: the two statements are split into separate Challenge/Solution pairs, because
  Palomar records one entry per Comparator configuration and audits the whole Challenge module
  of that entry: the main theorem keeps `Challenge`, `Solution` and `comparator.json`, and
  `Solution` no longer imports the scalar-plus-nuclear development; Theorem 2 moves to
  `ChallengeNuclear`, `SolutionNuclear` and `comparator-nuclear.json`
  (`comparator-theorem1.json` removed). The workflow pins the Palomar submission pipeline
  e54accd. `formalization.yaml` describes the main theorem only.
* 2026-12-12: merged `wt/n-sim` (4d4ce1d). Proposition `sim` is proved from 45 sorry-marked
  sub-leaves under `NormAttainment/Nuclear/Sim/`; its statement did not change. Lemma `split` takes
  a route without Haar measure: a Gaussian matrix and union bounds over nets with outer measure
  (see `Sim/Kashin.lean`). Seven workers prove the sub-leaves in parallel.
* 2026-12-12: literature account of Theorem 1 for the Palomar registration (README, "Relation to
  the literature"). Property 2 (reflexivity of `𝓛(X)`) contradicts the claim in the abstract of
  J. M. Baker (Proc. AMS 85 (1982)) that `E` is finite-dimensional whenever `E ⊗̂π E*` is
  reflexive, which later papers cite as "`𝓛(X)` is never reflexive". The concurrency group of
  `verify.yml` now includes the event name, so a push no longer cancels a running dispatch.
* 2026-12-12: merged `wt/s-lift`: Lemma `lift` (`exists_isLiftConst`), its `PiLp` corollary and
  `hasG_quotient` are proved, with `Cl = 15` instead of the draft's `21 D^{1/4}` constant 21 (same
  operator `Q = (4 O_t - O_{2t})/3`, a shorter estimate `‖P₁ f‖ ≤ 5 D^{1/4} ‖f‖`; the statement
  only asks for some `Cl ≥ 1`). They depend on the Noise and Kahane sub-leaves of `wt/s-cube`.
* 2026-12-12: merged `wt/s-dom`: Lemma `dom` (`sum_norm_le_of_hasG` with `8G²`, `exists_dom` with
  `32G²`). Deviations from the draft, recorded in `Dom.lean`: the minimax step is one separation
  in `ℝ^{D₀}` (the open negative orthant against the convex hull of the constraint vectors) instead
  of separation on finite lists plus compactness of the simplex; `8G²` comes from the pointwise
  bound `|s| ≤ L + s²/L`; the rational weights are `⌈K p_k⌉ / N` with `N ≤ 2K`. They depend on the
  Khintchine sub-leaf `avg_sum_mul_rad_pow_four_le` of `wt/s-cube`.
* 2026-12-12: merged `wt/s-cube`: the 13 sign-cube sub-leaves of `Sim/Khintchine.lean` (Khintchine
  with `√3`, `g(ℓ₁ⁿ) ≤ √3`), `Sim/Noise.lean` (Walsh expansion, noise averaging, positivity, `L₂`
  contraction, Parseval) and `Sim/Kahane.lean` (Bonami's (2,4) inequality, Kahane with constant 3)
  are proved; `Khintchine.lean` reuses `Round/Khintchine.lean` through `Round.Sums`. With this
  merge Lemmas `lift` and `dom` are sorry-free.
* 2026-12-12: merged `wt/s-kashin` (Lemma `split` without Haar measure: `range_bad_le`,
  `kernel_bad_le`, `exists_kashin` with `L = (ran Γ + W) ∩ W^⊥`, `L' = W^⊥ ∩ (ran Γ)^⊥`, and
  `exists_split` with `C₂ = 1 + 2/c`; the kernel count bounds the index sets by `2^N`),
  `wt/s-gauss` (nets, the laws of `Γy`, `Γᵀu`, `⟨x, Γy⟩`, the ℓ₁ and ℓ₂ small-ball bounds, and
  `exists_opNormLe` with `R = 12`) and `wt/s-push` (pushouts, Lemma `stable`, the descent, the
  trace identity and the assembly `simConclusion_of_simData`). **Statement correction** (internal
  sub-leaf, used nowhere): `gaussianReal_abs_ge_le` was false for negative `t` (the event is all of
  `ℝ`); it now assumes `0 ≤ t` and drops the unneeded `0 < s`. The hypothesis `hUV` of
  `simConclusion_of_simData` is redundant (carried by `SimData`) but kept.
* 2026-12-12: merged `wt/s-data`: `exists_simData` (`Cd = C₂ Cm`, `La` from `exists_moments`). The
  proof replicates first (`Ω₁ = Ω₀ × Fin (N₀ + 1)`, `N₀` from `exists_split` at
  `k = n + dim F + dim E`) and projects away from the sign span afterwards, so `Orth` need not be
  transported along the replication. Proposition `sim` now waits only for `exists_moments`.
* 2026-12-12: merged `wt/s-reg`: Lemma `reg` (`exists_reg`, `C₁ = 2^10`), the representation
  `exists_represent`, and the glue `exists_moments` (`C_m = 2 C₁ C_l²`, `G₀ = C_l √(√4) G`,
  `L_a = 2 (G₀ + √(2 (4 G₀³ + G₀² + 1)))`; Lemma `reg` for `d₀` is applied over the base
  `(Ω_m × Bool) × Ω₂`). With this merge every sub-leaf of Proposition `sim` is proved and the
  scalar-plus-nuclear development has no `sorry`; no statement of Theorem 2 changed.
* 2026-12-12: the sandboxed Comparator (GitHub Actions run 49052208093, commit 1fe474b,
  `comparator_config = comparator-nuclear.json`) accepts Theorem 2 with the Lean, NanoDa and
  con-ron kernels (69063 declarations). README and `formalization.yaml` updated for the
  registration of Theorem 1 (the repository has no `sorry` outside the two Challenge holes).
