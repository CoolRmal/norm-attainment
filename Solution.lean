module

public import NormAttainment.Main

/-!
# Proof-development entry point for the main theorem

`Solution` imports the part of the development that proves the target of `comparator.json`,
`NormAttainment.exists_reflexive_space_every_operator_attains_norm`, under the name and statement
of `Challenge`. It never imports the independent specification `Challenge`, and it does not import
the scalar-plus-nuclear development, which has its own entry point `SolutionNuclear`.
-/
