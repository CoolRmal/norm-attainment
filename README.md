# A reflexive Banach space on which every bounded operator attains its norm

A Lean 4 and Mathlib formalization of the theorem below, which is completely proved: Lean's
kernel and the independent kernel con-ron accept the proof through
[Comparator](https://github.com/leanprover/comparator), with only the axioms `propext`,
`Classical.choice` and `Quot.sound`. The theorem and its informal proof come from an
unpublished, unrefereed research draft written with ChatGPT; the Lean proof was written by AI
agents and has not been checked by a human expert (see [Provenance](#provenance-and-production)).

The theorem answers Problem 12.1 of M. I. Ostrovskii (2005). It also answers the question of S. A.
Argyros and R. G. Haydon (2011) whether a reflexive space with the scalar-plus-compact property
exists. Property 2 below contradicts a claim in the abstract of J. M. Baker (1982), which later
papers cite as showing that the operator space $\mathcal L(X)$ is never reflexive for
infinite-dimensional $X$; see [Relation to the literature](#relation-to-the-literature).

The repository also contains a formalization of a second statement, on the scalar-plus-nuclear
property, with its own specification and Comparator configuration. It is also completely proved,
but it is not part of the main theorem; it is described [at the end](#the-second-statement).

## The theorem

[`Challenge.lean`](Challenge.lean) (Comparator configuration [`comparator.json`](comparator.json))
states `NormAttainment.exists_reflexive_space_every_operator_attains_norm`: for $\mathbb K=\mathbb R$
and for $\mathbb K=\mathbb C$ there is a separable, infinite-dimensional, reflexive Banach space
$X$ over $\mathbb K$ such that

1. every bounded linear operator $T$ on $X$ is, in exactly one way, $T=\lambda I+K$ with
   $\lambda\in\mathbb K$ and $K$ compact, i.e. $\mathcal L(X)=\mathbb K I\oplus\mathcal K(X)$
   (the *scalar-plus-compact property*);
2. the Banach space $\mathcal L(X)$ of all bounded linear operators on $X$, with the operator
   norm, is reflexive;
3. every bounded linear operator $T$ on $X$ attains its norm: $\lVert Tx\rVert=\lVert T\rVert$
   for some $x\in X$ with $\lVert x\rVert=1$.

How the Lean statement encodes this:

* the scalar field is any `RCLike` field `𝕜`, that is, $\mathbb R$ or $\mathbb C$; the space
  `X` lives in the same universe as `𝕜`;
* a Banach space is a type with `NormedAddCommGroup`, `NormedSpace 𝕜` and `CompleteSpace`
  instances; separability is `TopologicalSpace.SeparableSpace X` and infinite dimension is
  `¬ FiniteDimensional 𝕜 X`;
* reflexivity of a normed space `E` is the surjectivity of Mathlib's canonical isometric
  embedding `NormedSpace.inclusionInDoubleDual 𝕜 E` of `E` into its double dual; it is asserted
  for `E = X` and for `E = X →L[𝕜] X`, the space of bounded operators with the operator norm;
* property 1 is `∃!` of a pair `(λ, K)` with `IsCompactOperator K` and `T = λ • id + K`;
* property 3 is `∃ x, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖`.

There are no other definitions, hypotheses or degenerate cases: the Challenge imports only
Mathlib and uses only Mathlib's notions.

## Relation to the literature

We checked the literature on 12 December 2026: arXiv, journal pages, the citation lists of the
papers below, and recent surveys. Section and remark numbers refer to the versions we read.

**Ostrovskii's problem.** Problem 12.1 of M. I. Ostrovskii, in *Some open problems on functional
analysis and function theory* (V. K. Maslyuchenko and A. M. Plichko, eds., Extracta Math. 20
(2005), no. 1, 51–70, p. 65), asks whether there is an infinite-dimensional Banach space on which
every bounded linear operator attains its norm. Property 3 answers it affirmatively, for real and
for complex scalars. Ostrovskii's remarks there say what such a space must look like:

* by James's theorem, $X$ and $\mathcal L(X)=(X\hat\otimes_\pi X^*)^*$ must be reflexive (the
  identification holds for every reflexive $X$, with no approximation property);
* by J. R. Holub (Proc. Amer. Math. Soc. 39 (1973) 175–177), $X$ must then fail the approximation
  property;
* by N. J. Kalton (Math. Ann. 208 (1974) 267–278, Theorem 2), $X$ must be separable.

S. Dantas, M. Jung and G. Martínez-Cervantes (J. Inst. Math. Jussieu 22 (2023) 1023–1035,
arXiv:2102.06452) strengthen Holub's restriction: on a reflexive space with the bounded compact
approximation property, every operator attains its norm only if every operator is compact.

The space of the theorem meets these restrictions. It is separable. The functional $z$ of
`exists_concrete_space` is an element of $X\hat\otimes_\pi X^*$ with $z(I)=1$ that vanishes on
every compact operator, which has two consequences:

* by Grothendieck's trace criterion, $X$ fails the approximation property;
* $I$ is not a weak-operator limit of a bounded net of compact operators, so $X$ also fails the
  bounded compact approximation property.

The question is also Problem 8 of V. A. Khatskevich, M. I. Ostrovskii and V. S. Shulman (Integral
Equations Operator Theory 51 (2005) 109–119) and Problem 217 of A. J. Guirao, V. Montesinos and
V. Zizler (*Open problems in the geometry and analysis of Banach spaces*, Springer, 2016). S.
Dantas, M. Jung and M. Martín (arXiv:2609.00794, 1 September 2026) still call it a long-standing
open problem. We found no earlier claim of a solution. (arXiv:1907.11939 constructs a space over
the two-element field on which every operator attains its norm; that is a different question.)

**Reflexive spaces with the scalar-plus-compact property.** S. A. Argyros and R. G. Haydon (*A
hereditarily indecomposable $\mathcal L_\infty$-space that solves the scalar-plus-compact
problem*, Acta Math. 206 (2011) 1–54) constructed the first infinite-dimensional space on which
every operator is a scalar multiple of the identity plus a compact operator. Their space is an
$\mathcal L_\infty$-space, so it is not reflexive. In §9.4 they remark that their constructions
give no clue whether a reflexive such space exists. A. Zsák (Eur. Math. Soc. Newsl. 110 (2018)
8–15, §6) lists the question as an important open problem.

Property 1, together with the reflexivity of $X$, gives such a space. The only other claim we
found is the single-author arXiv manuscript arXiv:2604.10285 (April 2026). Its abstract asserts,
for every compact metric space $K$, a reflexive space whose Calkin algebra is isomorphic to
$C(K)$; for a one-point $K$ that would be a reflexive space with the scalar-plus-compact property.
We have not checked that manuscript.

**Reflexivity of $\mathcal L(X)$: a conflict with the literature.** For reflexive $E$ and $F$:

* W. H. Ruckle (Proc. Amer. Math. Soc. 34 (1972) 171–174), when both spaces have the approximation
  property, and Holub, when one of them has it, showed that $\mathcal L(E,F)$ is reflexive exactly
  when $\mathcal L(E,F)=\mathcal K(E,F)$;
* Kalton (1974, Corollary 2) proved the "if" direction with no approximation property.

Hence $\mathcal L(X)$ is not reflexive for an infinite-dimensional $X$ with the approximation
property. Property 2 shows that this fails without the approximation property.

J. M. Baker (*Reflexivity of operator spaces*, Proc. Amer. Math. Soc. 85 (1982) 366–368) proves a
version of the Ruckle–Holub equivalence. The last sentence of his abstract states that a Banach
space $E$ must be finite-dimensional if $E\hat\otimes_\pi E^*$ is reflexive; the approximation
property is assumed only in the analogous statement for the injective tensor product. Since
$(E\hat\otimes_\pi E^*)^*=\mathcal L(E,E^{**})$, this claim says that $\mathcal L(E)$ is never
reflexive for an infinite-dimensional reflexive $E$, and property 2 contradicts it.

The claim is cited in that form, as Corollary 2 of Baker's paper, by:

* P. Motakis, D. Puglisi and A. Tolias (Michigan Math. J. 69 (2020); arXiv:1711.01340,
  Remark 8.5);
* P. Motakis and A. Pelczar-Barwacz (*Reflexive Calkin algebras*, J. Eur. Math. Soc., 2025;
  arXiv:2401.18037, §1).

R. Faal and H. R. Ebrahimi Vishki (arXiv:2112.00099, 2021) attribute to Holub the conjecture that
a reflexive $\mathcal L(E,F)$ always equals $\mathcal K(E,F)$. Their Theorem 3.2 claims that a
reflexive $\mathcal L(E,F)$ always equals the closure of the finite-rank operators, and their
Corollary 3.3 that $\mathcal L(E)$ is reflexive only for finite-dimensional $E$. For $E=F=X$,
property 2 contradicts all three, since $I$ is not compact.

We have read only Baker's abstract, not his paper, so we cannot say where his argument for the
projective case fails. The natural argument shows less. Suppose $x_n\to0$ weakly, $f_n(x_n)=1$
and $(f_n)$ is bounded. A weak cluster point of $x_n\otimes f_n$ in a reflexive
$E\hat\otimes_\pi E^*$ has trace $1$ and is annihilated by every finite-rank operator. This is a
contradiction only when the finite-rank operators separate the points of $E\hat\otimes_\pi E^*$,
which is a form of the approximation property. The functional $z$ above is a point that they do
not separate.

The proof of Theorem 3.2 of Faal and Ebrahimi Vishki has a gap at the same place. Their map
$\theta$ is defined on a quotient by the elements of an ultrapower that annihilate the
finite-rank operators. So it is well defined at $T$ only if every such element also annihilates
$T$. For $T=I$ this fails when $E$ lacks the approximation property, already for constant
sequences, by Grothendieck's trace criterion.

The two strands of the literature also disagree with each other. If $\mathcal L(X)$ were never
reflexive for infinite-dimensional $X$, Ostrovskii's first remark would settle Problem 12.1
negatively. Yet the problem was posed in 2005 and is still listed as open in 2026. We have not
contacted any of these authors.

## How the Lean proof goes

[`NormAttainment/Main.lean`](NormAttainment/Main.lean) proves the theorem from three interface
theorems and three transfer lemmas (`Basic/Transfer.lean`), following the two halves of the draft.

* `exists_concrete_space` ([`Construction/`](NormAttainment/Construction), Section 2 of the
  draft): a separable, infinite-dimensional, reflexive Banach space $X_0$ with the
  scalar-plus-compact property, a functional $z$ on $\mathcal L(X_0)$ in the closed span of the
  elementary tensors $T\mapsto f(Tx)$ with $z(I)=1$ and $z(K)=0$ for compact $K$, and equivalent
  uniformly Kadec–Klee norms on $X_0$ (weak convergence) and on $X_0^*$ (weak-star
  convergence). $X_0$ is the completion of a space of finitely supported vectors under a norm
  $\sup_{v\in V}\lvert v(x)\rvert$ over a countable family $V$ of functionals (atoms) built
  recursively from Walsh–Hadamard data. Reflexivity comes from an escape decomposition of the
  atoms; the analysis of operators on the atoms gives the scalar-plus-compact property.
* `isReflexive_opSpace` ([`OperatorSpace/`](NormAttainment/OperatorSpace)): if $X$ is separable,
  reflexive and scalar-plus-compact with such a $z$, then every functional on $\mathcal L(X)$ lies
  in the closed span of the elementary tensors (a Riesz–Markov–Kakutani representation on the
  compact space $B_X\times B_{X^*}\times\lbrace\pm1\rbrace$ with the weak and weak-star
  topologies, and countable Borel partitions into small pieces), which gives reflexivity of
  $\mathcal L(X)$.
* `exists_renorming_attaining` ([`Renorming/`](NormAttainment/Renorming), Section 3 of the
  draft): under these hypotheses some equivalent norm makes every operator attain its norm. The
  equivalent norms form a complete metric space; norms that are uniformly Kadec–Klee, have a
  uniformly Kadec–Klee dual norm and satisfy a rotundity condition form a dense $G_\delta$, and
  countably many "bad" sets of norms are nowhere dense (the perturbation argument of
  [`blueprint/Perturb.md`](blueprint/Perturb.md)). By the Baire category theorem some norm
  avoids all bad sets; for it, every $T=\lambda I+K$ with $\lVert T\rVert>\lvert\lambda\rvert$
  attains its norm, and when $\lVert T\rVert=\lvert\lambda\rvert$ the mean ergodic theorem gives
  an eigenvector for $\lambda$.

The transfer lemmas move reflexivity of $X$ and of $\mathcal L(X)$ and the scalar-plus-compact
property along the linear homeomorphism to the renormed space. [`PLAN.md`](PLAN.md) records the
decomposition, its state and every deviation from the draft.

## Provenance and production

* **The mathematics.** The theorem and its informal proof were first written down in the
  research draft *An infinite-dimensional Banach space on which every bounded operator attains
  its norm* (19 pages, 12 December 2026), produced with ChatGPT (OpenAI) at the direction of
  Yongxi Lin. The draft is not refereed, not public and not part of this repository, so it cannot
  be independently confirmed; this formalization is the first public presentation of the result.
* **The formalization.** The Lean code was written on 12 December 2026 by AI agents (Claude Code
  with the model `claude-opus-5-5`): an orchestrating session wrote `Challenge.lean` from the
  draft and designed the interfaces, architect agents wrote blueprints and Lean skeletons, and
  parallel sub-agents in separate git worktrees proved the leaves. The human authors set the
  goals and the constraints.
* **Deviations from the draft.** The Lean proof follows the draft's construction with these
  changes: the Walsh data use columns given by the graph of a random map
  $(\mathbb Z/2)^{2t}\to(\mathbb Z/2)^3$ instead of a random column permutation of Sylvester's
  Hadamard matrix; the escape decomposition makes a deterministic choice instead of a random one;
  reflexivity of $X_0$ goes through a criterion with a norming countable set and measures instead
  of the Eberlein–Šmulian and Krein–Šmulian theorems; reflexivity of $\mathcal L(X)$ is proved as
  above instead of through the projective tensor product; the perturbation step of Section 3 is
  reconstructed as recorded in [`blueprint/Perturb.md`](blueprint/Perturb.md), §0; one good
  norm is produced instead of a residual set of them; the dual uniformly Kadec–Klee constant is
  $22$. The draft's computation of Szlenk indices is not needed and not formalized.
* **Review.** Yongxi Lin checked the formal statement in `Challenge.lean` against the draft. An
  independent agent also compared the statement with the draft and found it faithful, and another
  audited Section 2 of the draft. No human expert outside the authors has checked the draft or the
  formal proof: the evidence for the theorem is the machine check of the statement in
  `Challenge.lean`, which is short and imports only Mathlib. The literature account above was
  assembled by agents from the primary sources (for Baker's paper, from its abstract only) and
  checked by the orchestrating session.
* **Previous formalizations.** We know of none of these results; the development builds only on
  Mathlib.

## Checking

```bash
lake exe cache get
lake build NormAttainment Challenge Solution ChallengeNuclear SolutionNuclear
python3 scripts/check-proof-status.py
```

`Solution.lean` imports only the development of the main theorem and never imports
`Challenge.lean`. The sandboxed Comparator (Lean's kernel, con-ron and NanoDa) runs on Linux with
`./scripts/verify-comparator.sh`, and in GitHub Actions through the manual `workflow_dispatch`
trigger of [`verify.yml`](.github/workflows/verify.yml), which can also run Palomar's full
mechanical preflight. On hosts without the Linux sandbox, `./scripts/verify-comparator.sh
--preliminary` gives an unsandboxed local check.

## The second statement

At the authors' request the repository also formalizes the main theorem of a second unrefereed
draft produced with ChatGPT, *A proposed construction of a Banach space with
the scalar-plus-nuclear property* (12 December 2026). It is stated separately in
[`ChallengeNuclear.lean`](ChallengeNuclear.lean) (`exists_scalar_plus_nuclear`, Comparator
configuration [`comparator-nuclear.json`](comparator-nuclear.json)): over $\mathbb R$ and over
$\mathbb C$, a separable infinite-dimensional Banach space with the Schur property on which every
bounded operator is $\lambda I+S$ with $S$ nuclear and $\lvert\lambda\rvert+\nu(S)\le
C\lVert T\rVert$, compact, approximable and nuclear operators coincide, the approximation
property fails and $\ell_1$ embeds isometrically.

Its development ([`blueprint/Nuclear.md`](blueprint/Nuclear.md), `NormAttainment/Nuclear/`, entry
point `SolutionNuclear.lean`) is complete. The sandboxed Comparator (Lean's kernel, con-ron and
NanoDa; GitHub Actions run 49052208093, commit 1fe474b) accepts it with only the axioms `propext`,
`Classical.choice` and `Quot.sound`. As for the main theorem, the Lean proof was written by AI
agents on 12 December 2026 and has not been checked by a human expert. One internal sub-lemma (a
Gaussian tail bound) had been stated without a necessary hypothesis and was corrected; the
statement in `ChallengeNuclear.lean` never changed ([`PLAN.md`](PLAN.md) records this).

The draft addresses Problem 2 of G. Pisier (*Finite rank projections on Banach spaces and a
conjecture of Grothendieck*, Proc. ICM Warsaw 1983, §5, p. 1037). We have not yet compared the
formal statement with Pisier's formulation or written a literature account for it, so this
README makes no claim about that problem.

## Authors

Yongxi Lin, Yuhao Lei and Jiayuan Sheng.

## License

Apache-2.0; see [`LICENSE`](LICENSE).
