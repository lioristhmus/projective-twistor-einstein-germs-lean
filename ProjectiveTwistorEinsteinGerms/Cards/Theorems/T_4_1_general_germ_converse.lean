module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The converse after Proposition 4.1 (manuscript 532): the free records of every marked
holomorphic Einstein germ satisfy the original factorial bound of Theorem 3.1. -/
def T_4_1_general_germ_converse : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ResidueFactorialPlus (germPlusRecord Λ g) ∧ ResidueFactorialMinus (germMinusRecord Λ g)

end ProjectiveTwistorEinsteinGerms.Cards
