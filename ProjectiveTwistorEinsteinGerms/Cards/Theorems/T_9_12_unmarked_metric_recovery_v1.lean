module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- In the original coordinates at a moving point, the lifted incidence
determines an analytic, symmetric, nondegenerate metric germ. At the centre
the pairing alone determines the matrix, even among arbitrary matrices.
No isometric marking or initial metric is required. -/
def T_9_12_unmarked_metric_recovery_v1 : Prop :=
  ∀ (ι : Type) (C : CalibratedAffineTuple ι),
    IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
    IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
    IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
    (∃ g : MetricField, CalibratedAffineRecovers C g) ∧
    ∀ A B : Matrix Index Index ℂ,
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
          ∀ u : MPt, metricPair A v u = affineVerticalPairing C 0 ab1 ab2 z i v w u) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
          ∀ u : MPt, metricPair B v u = affineVerticalPairing C 0 ab1 ab2 z i v w u) →
      A = B

end ProjectiveTwistorEinsteinGerms.Cards
end
