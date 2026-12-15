module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

/-- Inverse transport, Proposition 4.3 (v1.1 lines 615–617).
For any jointly holomorphic evaluation frame of the given ray bundle,
the partial derivative of each column along the actual incidence kernels
on an entire nearby sky is read by linear functions of the projected
tangent in that same frame. The coefficients here are pointwise in x. -/
def T_4_3_raw_ray_coeff_v6 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (S : RayTuple ι),
    IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) →
    ∀ E : MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V,
      (∀ᶠ x in 𝓝 (0 : MPt),
        (∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E x k)) ∧
        ∀ a b z i, r4Sees S x a b z i →
          LinearIndependent ℂ (fun k => E x k a b z i) ∧
          (∀ k, DifferentiableAt ℂ (fun y : MPt × R4Z => E y.1 k a b y.2 i) (x,z))) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ k, ∃ C : FixedTangent.Index × Fin 6 → ℂ,
        ∀ a b z i, r4Sees S x a b z i → ∀ w : MPt × R4Z,
          fderiv ℂ (fun y : MPt × R4Z => r4Coord S y.1 a b y.2 i) (x,z) w = 0 →
          ∑ m, (∑ j, w.1 j * C (j,m)) • E x m a b z i =
            fderiv ℂ (fun y : MPt × R4Z => E y.1 k a b y.2 i) (x,z) w

end ProjectiveTwistorEinsteinGerms.Cards
