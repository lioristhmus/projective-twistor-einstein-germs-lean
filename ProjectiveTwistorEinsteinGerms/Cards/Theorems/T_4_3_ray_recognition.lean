module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- SKETCH of Proposition 4.3 (manuscript 605–644), for every object `S` of `𝔖_Λ` (finite
chart index type):
(i) reconstruction (609–640): some recovered metric germ is a marked Einstein germ with
constant `Λ`, and the recovered germ does not depend on the reconstruction frame;
(ii) recognition (642): `S` is identified with the canonical ray geometry of its recovered
metric (`IsCanonicalRayOf`, Proposition 4.2) by a comparison over the identity germ of `M`
(the identification retains `I` and the full spin mark, 607);
(iii) full faithfulness at the fixed mark (644): every comparison induces the fixed-mark
isometry given by its own map germ `ψ`; every fixed-mark isometry is the `ψ` of a comparison;
two comparisons with the same `ψ` agree as germs. -/
def T_4_3_ray_recognition : Prop :=
  ∀ Λ : ℂ, ∀ (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
    ((∃ g, RayRecoversT S g ∧ IsMarkedEinsteinGerm Λ g) ∧
      (∀ g g', RayRecoversT S g → RayRecoversT S g' → g =ᶠ[nhds 0] g')) ∧
    (∀ g, RayRecoversT S g → ∀ (κ : Type), Fintype κ → ∀ S' : RayTuple κ,
      IsRayObjectT Λ S' → IsCanonicalRayOf Λ g S' →
        ∃ h : RayHom ι κ, IsRayComparisonT S S' h ∧ (RayHom.base h) =ᶠ[nhds 0] id) ∧
    (∀ (κ : Type), Fintype κ → ∀ S' : RayTuple κ, IsRayObjectT Λ S' →
      ∀ g g', RayRecoversT S g → RayRecoversT S' g' →
        (∀ h : RayHom ι κ, IsRayComparisonT S S' h → IsFixedMarkIsometryVia (RayHom.base h) g g') ∧
        (∀ F : MPt → MPt, IsFixedMarkIsometryVia F g g' →
          ∃ h : RayHom ι κ, IsRayComparisonT S S' h ∧ (RayHom.base h) =ᶠ[nhds 0] F) ∧
        (∀ h h₂ : RayHom ι κ, IsRayComparisonT S S' h → IsRayComparisonT S S' h₂ →
          (RayHom.base h) =ᶠ[nhds 0] (RayHom.base h₂) → RayComparisonGermEqT S S' h h₂))

end ProjectiveTwistorEinsteinGerms.Cards
