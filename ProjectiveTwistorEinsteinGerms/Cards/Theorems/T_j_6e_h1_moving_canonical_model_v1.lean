module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H1: Global Germ-Invariant Moving Canonical Model Assignment
`Can : (Λ, g) ↦ Can(g)` (`T_j_6e_h1_moving_canonical_model_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY `D_j_6e_shared_beta_v1`;
single public proposition; `set_option autoImplicit false`) proving Clauses (0a) and (0b) of
`T_j_6e_shared_beta_naturality_v1`:
constructs ONE global germ-invariant canonical model assignment `Can : J6eCanonicalModelAssignment`
satisfying `IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)` (including canonical germ
representative `g_can =ᶠ[𝓝 0] gE`, `J6CanonicalModel`, `T_5_7` Clause 1a inclusions, S2 Clause 0
`j6eCalPullbackAdm` on `g_can`, analytic normalized cone flat `f_can`, and moving endpoint original
root atlases `oldQ_can x` on open `W_can ∋ 0` with `J6SkyCoveringRootAtlas` at `x = 0`) and exact
germ-invariance `g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂` across all `Λ : ℂ`
(including `Λ = 0`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H1: existence of ONE global germ-invariant canonical model assignment
`Can : J6eCanonicalModelAssignment` satisfying `IsValidJ6eCanonicalModelData` for all `Λ : ℂ`
and all marked Einstein germs `gE`. -/
def T_j_6e_h1_moving_canonical_model_v1 : Prop :=
  ∃ Can : J6eCanonicalModelAssignment,
    (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) ∧
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂)

end ProjectiveTwistorEinsteinGerms.Cards

end
