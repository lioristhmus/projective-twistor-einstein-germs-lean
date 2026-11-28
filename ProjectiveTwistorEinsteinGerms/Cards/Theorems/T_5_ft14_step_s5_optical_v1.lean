module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_s5_defs_v1

/-!
# S-5 Optical Defect Cancellation Core (Section 5, v1)

Statement card discharging `FT14StepS5OpticalSpec` unconditionally.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft14_step_s5_optical_v1 : Prop :=
  FT14StepS5OpticalSpec

end ProjectiveTwistorEinsteinGerms.Cards
