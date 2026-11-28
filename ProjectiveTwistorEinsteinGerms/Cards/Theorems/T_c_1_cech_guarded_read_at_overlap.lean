module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_cech_class_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Metric

/-- Internal auxiliary card (Appendix C.1): on retained tube points the guarded fixed-lift read
equals the same weighted difference at the source cut. -/
def T_c_1_cech_guarded_read_at_overlap : Prop :=
  ∀ (P : GenerationPresentation) (R r δ : ℝ), r ≤ R → ∀ (a : WChart0)
    (i j : K5Chart) (z : P9Pt), z ∈ k5Tube δ r → z ∈ k5Overlap i j →
      (let w := k5Transition i j z
       let cut := appendixCCechCut P i z
       w ∈ k5Tube δ r → appendixCGuardedReadFixedLift P R a i j w =
         k5Multiplier i j z * eval cut (a i.swap (z 2, z 4)) - eval cut (a j.swap (w 2, w 4)))

end ProjectiveTwistorEinsteinGerms.Cards
