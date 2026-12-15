module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Lemma 7.2, the first sentence with the spin factors interchanged: if every positive free
record of a marked Einstein germ `g` is zero, its positive Weyl spinor is identically zero on the
germ (in a marked normal chart fixed-mark isometric to `g`, read in a radially parallel frame, on
the whole normal ball). -/
def T_7_2_positive_record_zero_positive_weyl_vanishes : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → (∀ r, germPlusRecord Λ g r = 0) →
    ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        positiveWeylSpinor Λ h E x A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
