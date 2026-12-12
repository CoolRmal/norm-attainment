module

public import NormAttainment.Construction.Estimates
public import NormAttainment.Construction.UKKPrimal
public import NormAttainment.Construction.UKKDual

/-!
# Two uniformly Kadec–Klee norms (Section 2.8 of the draft)

On `X` the norm `|x|_1 = sup (∑_j |v_j(x)|^{32})^{1/32}` over finite lists of atoms with
successive footprints satisfies `‖x‖ ≤ |x|_1 ≤ 10 ‖x‖` by (low:q), and is uniformly Kadec–Klee
for weak convergence by the pruning lemma (`exists_atom_footprint_after`).

On `X*` the norm `|f|_2 = sup (∑_j |f(y_j)|^8)^{1/8}` over successive finite vectors of the unit
ball satisfies `‖f‖ ≤ |f|_2 ≤ 22 ‖f‖` by (low:upper) (as `20 (∑_k k^{-2})^{1/8} ≤ 22`), and is
uniformly Kadec–Klee for weak-star convergence; the proof uses that `X` is reflexive, so that
vectors norming `f_n - f₀` have a weakly convergent subsequence
(`Construction/UKKDual.lean`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **`X` has an equivalent uniformly Kadec–Klee norm** (for weak convergence). -/
theorem hasEquivUKKNorm_space : HasEquivUKKNorm 𝕜 (Space 𝕜 S) (WeakTendsto 𝕜) :=
  UKKPrimal.hasEquivUKKNorm (S := S)

/-- **`X*` has an equivalent uniformly Kadec–Klee norm** (for weak-star convergence). -/
theorem hasEquivUKKNorm_dual :
    HasEquivUKKNorm 𝕜 (StrongDual 𝕜 (Space 𝕜 S)) WeakStarTendsto :=
  UKKDual.hasEquivUKKNorm S

end NormAttainment.Construction
