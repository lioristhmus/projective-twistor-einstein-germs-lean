module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_bundle_map
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The inverse and composition of the fiber identifications used in
Proposition 4.3(ii) preserve all the enriched ray data. -/
def T_4_3_ray_fiber_map_algebra : Prop :=
  (∀ (A H H' : Matrix (Fin 6) (Fin 6) ℂ) (I Y T I' Y' T' : Fin 6 → ℂ),
    IsRayFiberMap A H H' I Y T I' Y' T' →
    IsRayFiberMap A⁻¹ H' H I' Y' T' I Y T) ∧
  (∀ (A B H H' H'' : Matrix (Fin 6) (Fin 6) ℂ) (I Y T I' Y' T' I'' Y'' T'' : Fin 6 → ℂ),
    IsRayFiberMap A H H' I Y T I' Y' T' → IsRayFiberMap B H' H'' I' Y' T' I'' Y'' T'' →
    IsRayFiberMap (B * A) H H'' I Y T I'' Y'' T'')

end ProjectiveTwistorEinsteinGerms.Cards
