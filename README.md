# A Banach space on which every operator attains its norm

A Lean 4 and Mathlib formalization, **in progress**, of Theorem 1 of the research draft
*An infinite-dimensional Banach space on which every bounded operator attains its norm*
(unpublished, 12 December 2026). The draft was produced with ChatGPT and has not been peer
reviewed; this repository is meant to check its main claim by machine. Nothing here should be
read as a verified result until the sandboxed Comparator accepts the solution.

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

## Status

The statement is fixed. The proof is being developed; [`PLAN.md`](PLAN.md) lists the modules and
their state, and `python3 scripts/check-proof-status.py` reports whether the target is proved
with only the standard axioms.

## Layout

* [`Challenge.lean`](Challenge.lean): the independent specification. It imports only Mathlib and
  contains the statement with a deliberate proof hole.
* [`Solution.lean`](Solution.lean): the entry point of the development. It never imports
  `Challenge`.
* `NormAttainment/`: the development. [`NormAttainment/Main.lean`](NormAttainment/Main.lean)
  proves the statement from three parts: the space of Section 2 of the draft
  (`Construction/`), reflexivity of the operator space (`OperatorSpace/`) and the renorming
  theorem of Section 3 (`Renorming/`).
* [`comparator.json`](comparator.json): the Comparator configuration (one target,
  `NormAttainment.exists_reflexive_space_every_operator_attains_norm`, standard axioms only).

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
