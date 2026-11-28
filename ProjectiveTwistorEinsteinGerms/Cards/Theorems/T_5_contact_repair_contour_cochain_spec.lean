module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_contour_cochain

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- Internal auxiliary card (moser-field, Checks.ContactRepairContourCochain.contactRepairContourCochain_spec): the first contour contraction of a holomorphic weight-(1,1) Čech 2-cocycle on the wider annuli is a holomorphic 1-cochain on the narrower ones whose coboundary is the cocycle. -/
def T_5_contact_repair_contour_cochain_spec : Prop :=
  ∀ (r R : ℝ),
    (1 < r) →
    (r < R) →
    ∀ (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
    (IsP1P1Cochain2 R e) →
    (IsP1P1Cocycle2 1 1 R e) →
    (IsP1P1Cochain1 r (contactRepairContourCochain r e) ∧
    ∀ i j k p, p ∈ p1p1Overlap3 r i j k →
      e i j k p = p1p1CechDelta1 1 1 (contactRepairContourCochain r e) i j k p)

end ProjectiveTwistorEinsteinGerms.Cards
