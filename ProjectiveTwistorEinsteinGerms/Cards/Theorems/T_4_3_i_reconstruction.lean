module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 4.3 (i), reconstruction (manuscript 609–640): for every object `S` of `𝔖_Λ`
(finite chart index type), some metric germ recovered from `S` by a reconstruction frame is a
marked Einstein germ with constant `Λ` (analytic, symmetric, `η` at the mark, `Ric = Λ g` near
the mark), and any two metric germs recovered from `S` (by possibly different frames, which need
not be regular-normal) agree as germs at the mark. This is literally the first conjunct of the
milestone `T_4_3_ray_recognition` under the same quantifiers. It does not contain the
identification with the canonical ray geometry (4.3 (ii)) or full faithfulness (4.3 (iii)). -/
def T_4_3_i_reconstruction : Prop :=
  ∀ Λ : ℂ, ∀ (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
    ((∃ g, RayRecoversT S g ∧ IsMarkedEinsteinGerm Λ g) ∧
      (∀ g g', RayRecoversT S g → RayRecoversT S g' → g =ᶠ[nhds 0] g'))

end ProjectiveTwistorEinsteinGerms.Cards
