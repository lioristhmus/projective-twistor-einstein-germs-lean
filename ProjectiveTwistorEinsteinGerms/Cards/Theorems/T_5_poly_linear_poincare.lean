module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Polynomial linearized Poincaré lemma (manuscript C.3, 2926–2930: "two polynomial Poincaré
integrations"): a symmetric two-tensor `k` with homogeneous coefficients of degree `m ≥ 1` and
vanishing linearized curvature is a symmetric gradient `k_ab = ∂_a ξ_b + ∂_b ξ_a` with `ξ`
homogeneous of degree `m + 1`. -/
def T_5_poly_linear_poincare : Prop :=
  ∀ (m : ℕ) (k : D5Tensor), 1 ≤ m → (∀ a b, k a b ∈ d5Hom m) → (∀ a b, k a b = k b a) →
    d5LinRiemann k = 0 →
      ∃ ξ ∈ d5HomVec (m + 1), ∀ a b, k a b = d5PD a (ξ b) + d5PD b (ξ a)

end ProjectiveTwistorEinsteinGerms.Cards
