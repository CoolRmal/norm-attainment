module

public import NormAttainment.Construction.Estimates
public import NormAttainment.Construction.UKKPrimal

/-!
# Two uniformly Kadec–Klee norms (Section 2.8 of the draft)

On `X` the norm `|x|_1 = sup (∑_j |v_j(x)|^{32})^{1/32}` over finite lists of atoms with
successive footprints satisfies `‖x‖ ≤ |x|_1 ≤ 10 ‖x‖` by (low:q), and is uniformly Kadec–Klee
for weak convergence by the pruning lemma (`exists_atom_footprint_after`).

On `X*` the norm `|f|_2 = sup (∑_j |f(y_j)|^8)^{1/8}` over successive finite vectors of the unit
ball satisfies `‖f‖ ≤ |f|_2 ≤ C ‖f‖` with `C = 20 (∑_k k^{-2})^{1/8}` by (low:upper), and is
uniformly Kadec–Klee for weak convergence; as `X` is reflexive, weak and weak-star convergence
of sequences in `X*` agree.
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
    HasEquivUKKNorm 𝕜 (StrongDual 𝕜 (Space 𝕜 S)) WeakStarTendsto := by
  sorry

end NormAttainment.Construction
