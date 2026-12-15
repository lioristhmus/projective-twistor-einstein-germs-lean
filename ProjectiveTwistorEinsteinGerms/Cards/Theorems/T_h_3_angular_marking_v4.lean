module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Fix the reparametrization gauge on a marked product at three
diagonal points. This evaluates the six global tangent directions. -/
def T_h_3_angular_marking_v4 : Prop :=
  let T := fun (t : Bool → Bool → ℂ × ℂ → ℂ × ℂ) =>
    (∀ a b, Differentiable ℂ (t a b)) ∧
    ∀ a b z a' b' z', P1P1Same a b z a' b' z' →
      fderiv ℂ (skyAngularChange a b a' b') z (t a b z) = t a' b' z'
  let q : Fin 3 → ℂ := ![1,-1,2]
  (∀ v : Fin 3 → ℂ × ℂ, ∃ t, T t ∧ ∀ i : Fin 3, t false false (q i,q i) = v i) ∧
  ∀ t, T t → (∀ i : Fin 3, t false false (q i,q i) = 0) → t = 0

end ProjectiveTwistorEinsteinGerms.Cards
end
