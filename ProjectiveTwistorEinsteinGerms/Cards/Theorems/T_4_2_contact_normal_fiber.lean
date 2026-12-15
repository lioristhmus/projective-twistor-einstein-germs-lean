module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normal quotient of a Legendrian tangent plane in a contact fivefold.
The quotient to the contact line is induced by the actual contact form; the
identification of its kernel with covectors uses contraction with its Levi form. -/
def T_4_2_contact_normal_fiber : Prop :=
  ∀ (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (p : Fin 5 → ℂ)
    (d : (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ)), Function.Injective d → α p ≠ 0 →
    (∀ v, α p v = 0 → (∀ w, α p w = 0 → formDeriv α p v w = 0) → v = 0) →
    (∀ t, α p (d t) = 0) → (∀ t u, formDeriv α p (d t) (d u) = 0) →
    let N := (Fin 5 → ℂ) ⧸ LinearMap.range d
    ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧
      (∀ v, out ((LinearMap.range d).mkQ v) = α p v) ∧
      ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ),
        ∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t,
          identify ⟨_,h⟩ t = formDeriv α p v (d t)
end ProjectiveTwistorEinsteinGerms.Cards
