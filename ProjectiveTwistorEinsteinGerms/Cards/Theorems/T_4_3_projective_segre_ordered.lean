module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- The actual map of the Segre sky induced by one linear comparison
preserves the ordered rulings as soon as the first factor distinguishes
one pair of images in a source ruling with constant second factor. -/
def T_4_3_projective_segre_ordered : Prop :=
  ∀ (B : MPt ≃ₗ[ℂ] MPt) (f : ((Bool × ℂ) × (Bool × ℂ)) → ((Bool × ℂ) × (Bool × ℂ))),
    let D := fun q : (Bool × ℂ) × (Bool × ℂ) => nullDir (q.1.1,q.2.1) (q.1.2,q.2.2)
    let Same := fun s t : Bool × ℂ => P1Same s.1 s.2 t.1 t.2
    (∀ p, ∃ c : ℂ, c ≠ 0 ∧ B (D p) = c • D (f p)) →
    ∀ a₀ a₁ b₀ : Bool × ℂ, ¬ Same a₀ a₁ → ¬ Same (f (a₀,b₀)).1 (f (a₁,b₀)).1 →
      ∃ r₁ r₂ : Bool × ℂ → Bool × ℂ,
        ∀ a b, Same (f (a,b)).1 (r₁ a) ∧ Same (f (a,b)).2 (r₂ b)

end ProjectiveTwistorEinsteinGerms.Cards
