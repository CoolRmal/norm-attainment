module

public import NormAttainment.Basic.Weak

/-!
# Elementary facts on weak and weak-star convergence of sequences

Small closure properties of `WeakTendsto` and `WeakStarTendsto` used in the renorming part:

* `WeakTendsto.const`, `.add`, `.neg`, `.sub`, `.const_smul`, `.smul` (scalar sequences converging
  in `𝕜`), `.smul_zero_of_bounded` (bounded scalars times a weakly null sequence),
  `.map` (images under bounded operators), `.of_shift` / `.shift`;
* the same for `WeakStarTendsto`, plus `WeakStarTendsto.comp_strictMono`;
* `Submodule.mem_of_weakTendsto`: a norm-closed subspace is weakly sequentially closed
  (Hahn–Banach on the quotient).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Weak

variable {u v : ℕ → E} {x y : E}

theorem WeakTendsto.const (x : E) : WeakTendsto 𝕜 (fun _ : ℕ => x) x :=
  fun _ => tendsto_const_nhds

theorem WeakTendsto.add (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n + v n) (x + y) := fun f => by
  simpa only [map_add] using (hu f).add (hv f)

theorem WeakTendsto.neg (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => -u n) (-x) :=
  fun f => by simpa only [map_neg] using (hu f).neg

theorem WeakTendsto.sub (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n - v n) (x - y) := fun f => by
  simpa only [map_sub] using (hu f).sub (hv f)

theorem WeakTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => c n • u n) (c₀ • x) := fun f => by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hu f)

theorem WeakTendsto.const_smul (hu : WeakTendsto 𝕜 u x) (c : 𝕜) :
    WeakTendsto 𝕜 (fun n => c • u n) (c • x) :=
  hu.smul tendsto_const_nhds

/-- Bounded scalars times a weakly null sequence give a weakly null sequence. -/
theorem WeakTendsto.smul_zero_of_bounded {c : ℕ → 𝕜} {A : ℝ} (hc : ∀ n, ‖c n‖ ≤ A)
    (hu : WeakTendsto 𝕜 u 0) : WeakTendsto 𝕜 (fun n => c n • u n) 0 := fun f => by
  have h := hu f
  rw [map_zero] at h ⊢
  simp only [map_smul, smul_eq_mul]
  exact isBoundedUnder_le_mul_tendsto_zero ⟨A, eventually_map.2 (Eventually.of_forall hc)⟩ h

theorem WeakTendsto.map {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => T (u n)) (T x) :=
  fun f => hu (f.comp T)

theorem weakTendsto_sub_iff : WeakTendsto 𝕜 u x ↔ WeakTendsto 𝕜 (fun n => u n - x) 0 := by
  constructor
  · intro h
    simpa using h.sub (WeakTendsto.const x)
  · intro h
    simpa using h.add (WeakTendsto.const x)

theorem WeakTendsto.shift (hu : WeakTendsto 𝕜 u x) (k : ℕ) :
    WeakTendsto 𝕜 (fun n => u (n + k)) x :=
  fun f => (tendsto_add_atTop_iff_nat (f := fun n => f (u n)) k).2 (hu f)

theorem WeakTendsto.of_tendsto_of_eq {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  weakTendsto_of_tendsto h

end Weak

section WeakStar

variable {u v : ℕ → StrongDual 𝕜 E} {f g : StrongDual 𝕜 E}

theorem WeakStarTendsto.const (f : StrongDual 𝕜 E) : WeakStarTendsto (fun _ : ℕ => f) f :=
  fun _ => tendsto_const_nhds

theorem WeakStarTendsto.add (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n + v n) (f + g) := fun x => by
  simpa using (hu x).add (hv x)

theorem WeakStarTendsto.sub (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n - v n) (f - g) := fun x => by
  simpa using (hu x).sub (hv x)

theorem WeakStarTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakStarTendsto u f) : WeakStarTendsto (fun n => c n • u n) (c₀ • f) := fun x => by
  simpa using hc.mul (hu x)

theorem WeakStarTendsto.const_smul (hu : WeakStarTendsto u f) (c : 𝕜) :
    WeakStarTendsto (fun n => c • u n) (c • f) :=
  hu.smul tendsto_const_nhds

theorem WeakStarTendsto.comp_strictMono (hu : WeakStarTendsto u f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakStarTendsto (u ∘ φ) f :=
  fun x => (hu x).comp hφ.tendsto_atTop

theorem WeakStarTendsto.shift (hu : WeakStarTendsto u f) (k : ℕ) :
    WeakStarTendsto (fun n => u (n + k)) f :=
  fun x => (tendsto_add_atTop_iff_nat (f := fun n => u n x) k).2 (hu x)

theorem WeakStarTendsto.comp_right (hu : WeakStarTendsto u f) (T : E →L[𝕜] E) :
    WeakStarTendsto (fun n => (u n).comp T) (f.comp T) :=
  fun x => hu (T x)

end WeakStar

/-- A norm-closed subspace is weakly sequentially closed (Hahn–Banach on the quotient). -/
theorem Submodule.mem_of_weakTendsto (F : Submodule 𝕜 E) (hF : IsClosed (F : Set E))
    {u : ℕ → E} {x : E} (hu : ∀ n, u n ∈ F) (h : WeakTendsto 𝕜 u x) : x ∈ F := by
  by_contra hx
  have : IsClosed (F : Set E) := hF
  have hne : (F.mkQL x : E ⧸ F) ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  have hlim := h (g.comp F.mkQL)
  have h0 : ∀ n, (g.comp F.mkQL) (u n) = 0 := fun n => by
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero F).2 (hu n), map_zero]
  simp only [h0] at hlim
  exact hg (tendsto_nhds_unique hlim tendsto_const_nhds)

end NormAttainment
