module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The full original moving compact quadric image equals the images of the
four old projective unit bidisks; keep each retained parameter unchanged.
Continuity only on those bidisks suffices, and the ambient need not be T2. -/
def T_h_4c2d_compact_retained_quadric_image_v1 : Prop :=
  ∀ {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (K : Set P) (Q : Bool → Bool → ↥K × (ℂ × ℂ) → X),
    IsCompact K →
    (∀ a b, ContinuousOn (Q a b)
      ((Set.univ : Set ↥K) ×ˢ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1))) →
    (∀ (p : ↥K) a b c d z w, P1P1Same a b z c d w → Q a b (p,z) = Q c d (p,w)) →
    IsCompact {x | ∃ (p : ↥K) (a b : Bool) (z : ℂ × ℂ), Q a b (p,z) = x}

end ProjectiveTwistorEinsteinGerms.Cards

end
