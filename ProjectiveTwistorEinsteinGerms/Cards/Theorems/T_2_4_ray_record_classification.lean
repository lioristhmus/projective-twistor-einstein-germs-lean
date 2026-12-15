module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Object-level classification by the two original free records. Realization uses a
ray object recovering the realized metric. The construction and convergence of the
prescribed section 5 generator with the section 6 normalizer are separate claims. -/
def T_2_4_ray_record_classification : Prop :=
  ∀ Λ : ℂ,
    (∀ a : OriginalInputRep, IsOriginalInput a →
      ∃ (ι : Type) (_ : Fintype ι) (S : RayTuple ι)
        (g : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
        IsRayObjectT Λ S ∧ RayRecoversT S g ∧
        ∃ δ ρ : ℝ, IsOriginalInput (germInput Λ g δ ρ) ∧ OriginalInputEquiv (germInput Λ g δ ρ) a) ∧
    (∀ (ι κ : Type), Fintype ι → Fintype κ → ∀ (S : RayTuple ι) (S' : RayTuple κ)
      (g g' : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
      IsRayObjectT Λ S → IsRayObjectT Λ S' → RayRecoversT S g → RayRecoversT S' g' →
      ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, IsOriginalInput (germInput Λ g δ₁ ρ₁) →
        IsOriginalInput (germInput Λ g' δ₂ ρ₂) →
        OriginalInputEquiv (germInput Λ g δ₁ ρ₁) (germInput Λ g' δ₂ ρ₂) →
          RayComparableT S S') ∧
    (∀ (ι κ : Type), Fintype ι → Fintype κ → ∀ (S : RayTuple ι) (S' : RayTuple κ)
      (g g' : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
      IsRayObjectT Λ S → IsRayObjectT Λ S' → RayRecoversT S g → RayRecoversT S' g' →
      RayComparableT S S' →
        germPlusRecord Λ g = germPlusRecord Λ g' ∧ germMinusRecord Λ g = germMinusRecord Λ g') ∧
    (∀ (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
      ∃ g, RayRecoversT S g ∧ IsMarkedEinsteinGerm Λ g) ∧
    (∀ g, IsMarkedEinsteinGerm Λ g → ∃ (ι : Type) (_ : Fintype ι) (S : RayTuple ι)
      (g' : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
      IsRayObjectT Λ S ∧ RayRecoversT S g' ∧ FixedMarkIsometric g' g)

end ProjectiveTwistorEinsteinGerms.Cards
