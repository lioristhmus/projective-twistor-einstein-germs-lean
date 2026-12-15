module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A pointwise nonzero multiplier relating two holomorphic contact
forms under a holomorphic coordinate map is one holomorphic function
on their common chart domain. Its restriction there is unique. -/
def T_4_3_contact_multiplier_holomorphic : Prop :=
  ∀ (D : Set (Fin 5 → ℂ)) (f : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α β : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)),
    IsOpen D → DifferentiableOn ℂ f D →
    (∀ x ∈ D, DifferentiableAt ℂ α x ∧ DifferentiableAt ℂ β (f x) ∧ α x ≠ 0 ∧
      ∃ t : ℂ, t ≠ 0 ∧ ∀ v, β (f x) (fderiv ℂ f x v) = t * α x v) →
    ∃ m : (Fin 5 → ℂ) → ℂ, DifferentiableOn ℂ m D ∧
      (∀ x ∈ D, m x ≠ 0 ∧ ∀ v, β (f x) (fderiv ℂ f x v) = m x * α x v) ∧
      ∀ m' : (Fin 5 → ℂ) → ℂ,
        (∀ x ∈ D, ∀ v, β (f x) (fderiv ℂ f x v) = m' x * α x v) → Set.EqOn m' m D

end ProjectiveTwistorEinsteinGerms.Cards
