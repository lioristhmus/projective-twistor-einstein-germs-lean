module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- At amplitude one the actual pre-normalization tuple of the analytic
Cartan witness is jointly holomorphic along incidence, including the moving
tractor transition and the section recording the numerical parameter. -/
def T_6_2_physical_ray_family_v5 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {Tb Tin : ℝ} {W : CartanGenerationWitness k},
    IsOpen a.base → AnalyticOnNhd ℂ a.label a.base →
    IsProp61AnalyticWitness P a Tb Tin W →
    IsIndependentRayFamilyV4 a.base a.label (fun p => W.ray p 1)

end ProjectiveTwistorEinsteinGerms.Cards
