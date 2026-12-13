# Rules for working in this repository

* Every `.lean` file starts with `module` (after an optional comment) and stays under 10,000
  lines; split files well before that (aim for at most about 1,500 lines per file).
* There are two independent specifications, one per Comparator configuration: `Challenge.lean`
  (`comparator.json`, the main theorem) and `ChallengeNuclear.lean` (`comparator-nuclear.json`,
  the scalar-plus-nuclear statement). Each imports only Mathlib, stays under 1000 lines and
  100 KiB, and changes only when its statement is wrong. `NormAttainment/Main.lean` and
  `NormAttainment/Nuclear/Main.lean` repeat their statements verbatim; `Solution` imports only
  the former and `SolutionNuclear` only the latter.
* `Solution.lean`, `SolutionNuclear.lean` and the development never import a Challenge module.
* No `sorry` in finished modules, no new `axiom`, no `native_decide`, no `implemented_by`,
  no `extern`, no `unsafe`. Only `propext`, `Quot.sound` and `Classical.choice` may appear in
  `#print axioms` of the target.
* Interfaces between modules are the `sorry`-free statements listed in `PLAN.md`. Do not change
  the statement of an interface theorem owned by another module without recording it in
  `PLAN.md`; if a statement turns out to be false or unusable, say so in `PLAN.md` and fix it
  together with all its uses.
* Before a commit: `lake build NormAttainment Challenge Solution ChallengeNuclear SolutionNuclear` and
  `python3 scripts/check-lean-sources.py`.
* Stage only the files of the task at hand. Never commit tokens, credentials or files from
  `references/`, `scratch/` or `logs/`. The research draft itself is not part of the repository.
* Keep `PLAN.md` current: mark modules when they are finished and log deviations from the draft.
