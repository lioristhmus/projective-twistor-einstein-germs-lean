module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- Sky-wise affine splitting and holomorphic dependence of the actual
section on the point. The only affine data are the line subbundle and
its nonvanishing translation of bidegree (1,1) in section notation.
The coefficients are read in any one jointly holomorphic evaluation
frame. No connection or regular-normal assumption is used. -/
def T_4_3_raw_affine_section_v6 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (S : RayTuple ι),
    IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) →
    ∀ E : MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V,
      (∀ᶠ x in 𝓝 (0 : MPt),
        (∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E x k)) ∧
        ∀ a b z i, r4Sees S x a b z i →
          LinearIndependent ℂ (fun k => E x k a b z i) ∧
          ∀ k, DifferentiableAt ℂ (fun y : MPt × R4Z => E y.1 k a b y.2 i) (x,z)) →
      ∃ ξ : MPt → R4V, AnalyticAt ℂ ξ 0 ∧ ∀ᶠ x in 𝓝 (0 : MPt),
        DifferentiableAt ℂ ξ x ∧
        ∀ c : R4V, c = ξ x ↔ (∀ a b z i, r4Sees S x a b z i →
          ∃ t : ℂ, ∑ l, c l • E x l a b z i =
            r4Y S i (r4Coord S x a b z i) + t • r4T S i (r4Coord S x a b z i))

end ProjectiveTwistorEinsteinGerms.Cards

end
