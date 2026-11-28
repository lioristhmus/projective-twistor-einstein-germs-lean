module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_faces

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (moser-field, Checks.ContactRepairNativeFaces.contactRepairNativeFaces): the native edge cochain of a closed (1,1) 2-cocycle reproduces its four faces at the sample point. -/
def T_5_contact_repair_native_faces : Prop :=
  ∀ (r R : ℝ),
    (1 < r) →
    (r < R) →
    ∀ (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
    (IsP1P1Cocycle2 1 1 R c) →
    ∀ (x y : ℂ),
    (R⁻¹ < ‖x‖ ∧ ‖x‖ < R) →
    (r⁻¹ < ‖y‖ ∧ ‖y‖ < r) →
    (DifferentiableOn ℂ (fun w => c contactRepairNN contactRepairNS contactRepairSS (x,w) - c contactRepairNN contactRepairSN contactRepairSS (x,w))
      {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) →
    (let a := contactRepairNativeEdges r c
    p1p1CechDelta1 1 1 a contactRepairNN contactRepairSN contactRepairNS (x,y) = c contactRepairNN contactRepairSN contactRepairNS (x,y) ∧
    p1p1CechDelta1 1 1 a contactRepairNN contactRepairSN contactRepairSS (x,y) = c contactRepairNN contactRepairSN contactRepairSS (x,y) ∧
    p1p1CechDelta1 1 1 a contactRepairNN contactRepairNS contactRepairSS (x,y) = c contactRepairNN contactRepairNS contactRepairSS (x,y) ∧
    p1p1CechDelta1 1 1 a contactRepairSN contactRepairNS contactRepairSS (x⁻¹,y) = c contactRepairSN contactRepairNS contactRepairSS (x⁻¹,y))

end ProjectiveTwistorEinsteinGerms.Cards
