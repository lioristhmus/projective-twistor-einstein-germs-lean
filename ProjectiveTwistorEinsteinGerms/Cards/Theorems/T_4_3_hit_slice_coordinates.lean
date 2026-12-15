module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- The actual canonical five hit coordinates parameterize the marked
coordinate hyperplane times its two spin coordinates. -/
def T_4_3_hit_slice_coordinates : Prop :=
  ∀ c : Bool × Bool, ∃ P : MPt × (ℂ × ℂ) → (Fin 5 → ℂ),
    Differentiable ℂ P ∧ Differentiable ℂ (fun w => (hitBase c w,hitDir w)) ∧
    (∀ w, P (hitBase c w,hitDir w) = w ∧ hitBase c w (p1Hat c.1,p1Hat c.2) = 0) ∧
    (∀ u : MPt × (ℂ × ℂ), u.1 (p1Hat c.1,p1Hat c.2) = 0 →
      (hitBase c (P u),hitDir (P u)) = u)

end ProjectiveTwistorEinsteinGerms.Cards
