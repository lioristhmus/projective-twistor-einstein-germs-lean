module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_cech_class_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Metric

/-- Internal auxiliary card (Appendix C.1): local primitives with ray derivative given by one
tensor, read at the source cut, give a scalar Čech cocycle on the tube. -/
def T_c_1_scalar_lift_cocycle_of_cut_read : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P → ∀ (δ r : ℝ)
    (a : WChart0) (H : D5Tensor),
    (∀ i, ∀ z ∈ k5Tube δ r,
      let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2, z 4)) = (1 / 2 : ℂ) • wTensorValue H k) →
    ∀ (L : K5Chart → K5Chart → P9Pt → ℂ),
    (∀ i j, ∀ z ∈ k5Tube δ r, z ∈ k5Overlap i j →
      let w := k5Transition i j z
      let cut := appendixCCechCut P i z
      w ∈ k5Tube δ r →
      L i j w = k5Multiplier i j z * eval cut (a i.swap (z 2, z 4)) - eval cut (a j.swap (w 2, w 4))) →
    IsC1ScalarLiftCocycleOnTube δ r L

end ProjectiveTwistorEinsteinGerms.Cards
