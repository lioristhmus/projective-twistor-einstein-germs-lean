module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For every weight `m`, equality in the direct limit under common restriction is an
equivalence relation on representatives, so the analytic quotient is well defined. -/
def T_3_1_cech_cohomologous_equivalence : Prop :=
  ∀ m : ℤ,
    Equivalence (fun x y : {q : ℝ × ℝ × (CechPt → ℂ) // IsCechRep q.1 q.2.1 q.2.2} =>
      CechCohomologous m x.1.1 x.1.2.1 x.1.2.2 y.1.1 y.1.2.1 y.1.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
