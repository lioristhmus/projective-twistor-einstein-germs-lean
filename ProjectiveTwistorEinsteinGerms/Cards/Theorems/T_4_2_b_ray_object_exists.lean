module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- SKETCH of Proposition 4.2 (manuscript 555–601), global part: every marked Einstein germ
has a canonical ray geometry (`IsCanonicalRayOf`: hit charts of short null geodesics, Hilbert
contact form, skies of null directions, canonical tractor bundle with `I` and the affine line
of `X`), built in its own marked coordinates, which is an object of `𝔖_Λ` recovering the germ
itself. No chirality or algebraic-type restriction. The chart index type is finite
(`Bool × Bool` in the construction). -/
def T_4_2_b_ray_object_exists : Prop :=
  ∀ (Λ : ℂ) (g : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
    IsMarkedEinsteinGerm Λ g →
      ∃ (ι : Type) (_ : Fintype ι) (S : RayTuple ι),
        IsRayObjectT Λ S ∧ RayRecoversT S g ∧ IsCanonicalRayOf Λ g S

end ProjectiveTwistorEinsteinGerms.Cards
