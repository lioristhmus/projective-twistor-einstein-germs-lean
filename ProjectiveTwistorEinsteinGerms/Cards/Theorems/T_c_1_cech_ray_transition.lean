module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_cech_class_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (Appendix C.1): on a flat chart overlap the target null frame is the
contact multiplier times the source null frame. -/
def T_c_1_cech_ray_transition : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j →
      generationFlatNull P j (k5Transition i j z) =
        k5Multiplier i j z • generationFlatNull P i z

end ProjectiveTwistorEinsteinGerms.Cards
