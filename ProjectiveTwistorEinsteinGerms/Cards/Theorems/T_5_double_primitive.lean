module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_resolution

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- On a direction chart with k_a=1, the polynomial double primitive raises
weight by two and is a right inverse of D_k². The kernel in weight n+2 consists
of a ray-constant value plus x_a times a ray-constant slope, of the indicated weights. -/
def T_5_double_primitive : Prop :=
  ∀ (n : ℕ) (a : Index) (k : Index → ℂ), k a = 1 →
    (∀ q ∈ d5Hom n, wRayI2 a k q ∈ d5Hom (n + 2) ∧
      wRayD k (wRayD k (wRayI2 a k q)) = q) ∧
    (∀ p ∈ d5Hom (n + 2), wRayD k (wRayD k p) = 0 ↔
      ∃ A ∈ d5Hom (n + 2), ∃ B ∈ d5Hom (n + 1),
        wRayD k A = 0 ∧ wRayD k B = 0 ∧ p = A + X a * B)

end ProjectiveTwistorEinsteinGerms.Cards
