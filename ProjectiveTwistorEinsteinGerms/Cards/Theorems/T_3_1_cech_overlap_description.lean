module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The overlap is the annular fiber neighborhood
`1/ρ < |ζ| < ρ`, `‖w‖ < δ`, `‖w‖ < δ |ζ|` (sup norm on `w`). -/
def T_3_1_cech_overlap_description : Prop :=
  ∀ (δ ρ : ℝ) (p : CechPt),
    p ∈ cechOverlapDomain δ ρ ↔
      (p.2 ≠ 0 ∧ ‖p.2‖ < ρ ∧ ‖p.2‖⁻¹ < ρ ∧ ‖p.1‖ < δ ∧ ‖p.1‖ < δ * ‖p.2‖)

end ProjectiveTwistorEinsteinGerms.Cards
