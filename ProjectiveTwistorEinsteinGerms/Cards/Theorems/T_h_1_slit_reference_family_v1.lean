module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- The reference-normalized slit gauge is holomorphic for the original
relative local system even if its fibre trivializations are chosen
pointwise. A moving cone section only has to stay in the indicated slit. -/
def T_h_1_slit_reference_family_v1 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Set B) (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    (flat : B → F1ConeCoverIdx → F1QuadricPt → ℂ),
    g4IsRelConeLocalSystem P (fun s => (O s).coneLocSys (x s)) →
    (∀ s ∈ P, f1IsConeLocalSystemIso ((O s).coneLocSys (x s)) f1TrivialConeLocalSystem (flat s)) →
    ∀ (I : F1ConeCoverIdx) (z : B → F1QuadricPt),
      (∀ s ∈ P, z s ∈ f1SkyConeSlitDom I) →
      AnalyticOnNhd ℂ (fun s => h1ProjectiveFlatReadV1 (flat s) I (z s)) P ∧
      ∀ s ∈ P, h1ProjectiveFlatReadV1 (flat s) I (z s) ≠ 0 ∧
        h1ProjectiveFlatReadV1 (flat s) I (z s) =
          (O s).coneLocSys (x s) I ((false,false),false) (g4ConeBridgePt I)

end ProjectiveTwistorEinsteinGerms.Cards

end
