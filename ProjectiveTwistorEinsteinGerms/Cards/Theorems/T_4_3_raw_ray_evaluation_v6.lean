module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

/-- Definition 2.2 and Proposition 4.3 (v1.1, lines 178–180, 611–617).
From the initial ray data alone, six holomorphic evaluation sections
trivialize the original bundle over every sky on one neighborhood of
the mark. In each visible chart they are jointly holomorphic in the
base and sky coordinates. The same frame reads the original section
and quadratic form by sky-independent coefficients. This is the
evaluation step, before choosing the affine section or connection. -/
def T_4_3_raw_ray_evaluation_v6 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (S : RayTuple ι),
    IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) →
    ∃ (E : MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V)
      (u : MPt → R4V) (Hm : MPt → R4Mat),
      ∀ᶠ x in 𝓝 (0 : MPt),
        (∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E x k)) ∧
        ∀ a b z i, r4Sees S x a b z i →
          LinearIndependent ℂ (fun k => E x k a b z i) ∧
          (∀ k, DifferentiableAt ℂ (fun y : MPt × R4Z => E y.1 k a b y.2 i) (x,z)) ∧
          r4I S i (r4Coord S x a b z i) = ∑ k, u x k • E x k a b z i ∧
          (∀ k l, Hm x k l = bundleForm (r4H S i (r4Coord S x a b z i))
            (E x k a b z i) (E x l a b z i))

end ProjectiveTwistorEinsteinGerms.Cards
