# A Banach space on which every operator attains its norm

A Lean 4 and Mathlib formalization of Theorem 1 of the research draft
*An infinite-dimensional Banach space on which every bounded operator attains its norm*
(unpublished, 12 December 2026), and, **in progress**, of the main theorem of a second draft on
the scalar-plus-nuclear property (Theorem 2 below). The drafts were produced with ChatGPT and
have not been peer reviewed; this repository is meant to check their main claims by machine.
Theorem 1 is proved with the standard axioms only, and the sandboxed Comparator accepts it with
the Lean, NanoDa and con-ron kernels (configuration `comparator-theorem1.json`). Theorem 2 should
not be read as a verified result until the sandboxed Comparator accepts it.

## The statement

[`Challenge.lean`](Challenge.lean) states, over $\mathbb R$ and over $\mathbb C$ (any `RCLike`
field `𝕜`), that there is a separable, infinite-dimensional, reflexive Banach space $X$ such that

* every bounded operator $T$ on $X$ is, in exactly one way, $T=\lambda I+K$ with $\lambda$ a
  scalar and $K$ compact, i.e. $\mathcal L(X)=\mathbb F I\oplus\mathcal K(X)$;
* the operator space $\mathcal L(X)$ with the operator norm is reflexive;
* every bounded operator $T$ on $X$ attains its norm: $\lVert Tx\rVert=\lVert T\rVert$ for some
  unit vector $x$.

The existence of an infinite-dimensional Banach space with the last property is Problem 12.1 of
M. I. Ostrovskii in *Some open problems on functional analysis and function theory*
(V. K. Maslyuchenko and A. M. Plichko, eds., Extracta Math. 20 (2005) 51–70). Whether a
reflexive space with the scalar-plus-compact property exists, and whether $\mathcal L(X)$ can be
reflexive for an infinite-dimensional $X$, are also open questions in the literature.

## The second statement (scalar plus nuclear)

At the maintainers' request the repository also formalizes the main theorem and two of the three
supplementary checks of a second unrefereed draft produced with ChatGPT, *A proposed
construction of a Banach space with the scalar-plus-nuclear property* (12 December 2026).
[`Challenge.lean`](Challenge.lean) states (`exists_scalar_plus_nuclear`), over $\mathbb R$ and
over $\mathbb C$, that there is a separable, infinite-dimensional Banach space $X$ with the Schur
property and a constant $C$ such that

* every bounded operator $T$ on $X$ is, in exactly one way, $T=\lambda I+S$ with $S$ nuclear,
  and $\lvert\lambda\rvert+\nu(S)\le C\lVert T\rVert$ ($\nu$ the nuclear norm);
* the compact, the approximable and the nuclear operators on $X$ coincide;
* $X$ fails the approximation property;
* $X$ contains $\ell_1$ isometrically.

The draft checks the last two properties for the real space; over $\mathbb C$ they are obtained
from the real case (the copy of $\ell_1$ after an equivalent renorming). The existence of an infinite-dimensional space with the first property is
Problem 2 of G. Pisier, *Finite rank projections on Banach spaces and a conjecture of
Grothendieck*, Proceedings of the ICM (Warsaw 1983), §5; it is described as open in A. Zsák's
feature on the Argyros–Haydon space (EMS Newsletter, December 2018).

## Status

Theorem 1 is proved (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`). The proof
of Theorem 2 is being developed from [`blueprint/Nuclear.md`](blueprint/Nuclear.md);
[`PLAN.md`](PLAN.md) lists the modules and their state, and
`python3 scripts/check-proof-status.py` reports which targets are proved with only the standard
axioms.

## Layout

* [`Challenge.lean`](Challenge.lean): the independent specification. It imports only Mathlib and
  contains the statement with a deliberate proof hole.
* [`Solution.lean`](Solution.lean): the entry point of the development. It never imports
  `Challenge`.
* `NormAttainment/`: the development. [`NormAttainment/Main.lean`](NormAttainment/Main.lean)
  proves the statement from three parts: the space of Section 2 of the draft
  (`Construction/`), reflexivity of the operator space (`OperatorSpace/`) and the renorming
  theorem of Section 3 (`Renorming/`).
* [`comparator.json`](comparator.json): the Comparator configuration (two targets,
  `NormAttainment.exists_reflexive_space_every_operator_attains_norm` and
  `NormAttainment.exists_scalar_plus_nuclear`, standard axioms only).
* [`comparator-theorem1.json`](comparator-theorem1.json): the same configuration restricted to
  Theorem 1, which is proved; the manual workflow takes either file as its `comparator_config`.

## Checking

```bash
lake exe cache get
lake build NormAttainment Challenge Solution
python3 scripts/check-proof-status.py
```

The sandboxed Comparator (Lean kernel, NanoDa and con-ron) runs on Linux with
`./scripts/verify-comparator.sh`, and in GitHub Actions through the manual `workflow_dispatch`
trigger of [`verify.yml`](.github/workflows/verify.yml). On hosts without the Linux sandbox,
`./scripts/verify-comparator.sh --preliminary` gives an unsandboxed local check, which is not a
Palomar verification.

## Authors

Yongxi Lin, Yuhao Lei and Jiayuan Sheng.

## License

Apache-2.0; see [`LICENSE`](LICENSE).
