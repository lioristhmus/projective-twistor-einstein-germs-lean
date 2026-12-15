module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Lemma 7.2, first sentence: if every negative free record of a marked Einstein germ `g` is zero,
its negative Weyl spinor is identically zero on the germ. Stated in a marked normal chart: there is
a marked normal Einstein metric `h` on a ball of radius `ρ`, fixed-mark isometric to `g` both
ways, with a radially parallel orthonormal frame `E`, whose negative Weyl spinor read in `E`
vanishes at every point of the ball. -/
def T_7_2_negative_record_zero_negative_weyl_vanishes : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → (∀ r, germMinusRecord Λ g r = 0) →
    ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor Λ h E x A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
