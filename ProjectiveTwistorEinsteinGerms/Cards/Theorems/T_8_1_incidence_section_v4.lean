module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



/-- Submersion of the actual chart of the varying incidence has a local
holomorphic section preserving the parameter, based at any marked sky
point. In particular the lift respects every germ condition in the source. -/
def T_8_1_incidence_section_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι),
    IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω, ∀ a b z i, r4Sees (S p) 0 a b z i →
    let y := r4Coord (S p) 0 a b z i
    ∃ s : GenerationParam k × R4Y → MPt × R4Z,
      AnalyticAt ℂ s (p,y) ∧ s (p,y) = (0,z) ∧
      (∀ᶠ q in 𝓝 p, s (q,r4Coord (S q) 0 a b z i) = (0,z)) ∧
      ∀ᶠ w in 𝓝 (p,y), r4Sees (S w.1) (s w).1 a b (s w).2 i ∧
        r4Coord (S w.1) (s w).1 a b (s w).2 i = w.2

end ProjectiveTwistorEinsteinGerms.Cards
