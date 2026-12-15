module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

/-- Definition 2.2 and Proposition 4.3 (v1.1 lines 178–180, 615–617).
On the original incidence, each holomorphic evaluation frame determines
holomorphic connection forms near the mark. The convention is D = d + A.
The null transport identity uses all visible charts and every tangent
killed by the incidence differential. It determines the forms uniquely
at each nearby point for this same frame. No affine section is required. -/
def T_4_3_raw_ray_connection_v6 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (S : RayTuple ι),
    IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) →
    ∀ E : MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V,
      (∀ᶠ x in 𝓝 (0 : MPt),
        (∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E x k)) ∧
        ∀ a b z i, r4Sees S x a b z i →
          LinearIndependent ℂ (fun k => E x k a b z i) ∧
          (∀ k, DifferentiableAt ℂ (fun y : MPt × R4Z => E y.1 k a b y.2 i) (x,z))) →
      ∃ A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ), ∀ᶠ x in 𝓝 (0 : MPt),
        let transport := fun D : Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) =>
          ∀ a b z i, r4Sees S x a b z i →
            ∀ (v : MPt) (w : R4Z),
              fderiv ℂ (fun y : MPt × R4Z => r4Coord S y.1 a b y.2 i) (x,z) (v,w) = 0 →
              ∀ k, fderiv ℂ (fun y : MPt × R4Z => E y.1 k a b y.2 i) (x,z) (v,w) =
                ∑ l, D l k v • E x l a b z i
        (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) ∧
        transport (A x) ∧ ∀ D, transport D → D = A x

end ProjectiveTwistorEinsteinGerms.Cards
