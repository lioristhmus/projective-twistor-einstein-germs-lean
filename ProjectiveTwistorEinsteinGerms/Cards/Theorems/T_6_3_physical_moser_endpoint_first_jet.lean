module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology
local notation "moserInterval" => Set.Icc (0 : ℝ) 1

/-- The actual marked physical endpoint has the same central first jet as the
fixed flat chart whenever the model flow preserves its initial first jet. -/
def T_6_3_physical_moser_endpoint_first_jet : Prop :=
  ∀ {P : GenerationPresentation}, (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (z : P9Pt), (CompactModelSky z) → ∀ (flow : P9Pt → P9Pt), (flow z = z) → (HasFDerivAt flow (ContinuousLinearMap.id ℂ P9Pt) z) → P.toPhysical i (flow z) = generationFlatToPhysical z ∧
    fderiv ℂ (fun w => P.toPhysical i (flow w)) z = fderiv ℂ generationFlatToPhysical z

end ProjectiveTwistorEinsteinGerms.Cards
