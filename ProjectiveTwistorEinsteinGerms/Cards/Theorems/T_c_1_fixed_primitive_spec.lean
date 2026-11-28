module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

def T_c_1_fixed_primitive_spec : Prop :=
  (C1HomogeneousPartial) →
    ∀ (n : ℕ) (a : Index) (k : Index → ℂ),
    (k a = 1) →
    ∀ (L q : D5Poly),
    (L ∈ d5Hom 1) →
    (wRayD k L = 1) →
    (q ∈ d5Hom n) →
    (c1FixedPrimitive n a k L q ∈ d5Hom (n + 1) ∧
    wRayD k (c1FixedPrimitive n a k L q) = ((n : ℂ) + 1) • q ∧
    ∀ x : Index → ℂ, eval x L = 0 → eval x (c1FixedPrimitive n a k L q) = 0)

end ProjectiveTwistorEinsteinGerms.Cards
