module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- The whole central sky is covered by the compact model cores in the same
stored coordinates, and genuine overlaps of two such cores lie in the
compact model overlap used by the analytic transport. -/
def T_9_7_stored_central_sky_core_v1 : Prop :=
  ∀ (Lam : ℂ) (C : CalibratedAffineTuple K5Chart), IsCalibratedAffineObject Lam C →
    (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
      AtlasInChart C.O (C.Q 0 i.2 i.1 q) i ∧
      atlasCoord C.phi (C.Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2]) →
    IsCompact {z : P9Pt | CompactModelSky z} ∧
    (∀ (i : K5Chart) (z : P9Pt), CompactModelSky z → z ∈ C.U i) ∧
    (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i, AtlasInChart C.O (C.Q 0 a b q) i ∧
      CompactModelSky (atlasCoord C.phi (C.Q 0 a b q) i)) ∧
    ∀ (i j : K5Chart) (z : P9Pt), CompactModelSky z → z ∈ C.O i j →
      CompactModelSky (C.phi i j z) → CompactModelSkyOverlap i j z

end ProjectiveTwistorEinsteinGerms.Cards

end
