module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_extension_on_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The lift and vertical metric equations of the original contact-affine
presentation at a point, with both changes of angular chart. -/
def Thm912LiftAndPairingAtV1 {ι : Type} (C : CalibratedAffineTuple ι)
    (g : MetricField) (x : MPt) : Prop :=
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z)) ∧
    (∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
      AtlasInChart C.O (C.Q x false b z) i → AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i →
      C.tau x false b z i = C.tau x true b (z.1⁻¹, z.2) i) ∧
    (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
      AtlasInChart C.O (C.Q x ab1 false z) i → AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i →
      C.tau x ab1 false z i = C.tau x ab1 true (z.1, z.2⁻¹) i) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
      AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
      let y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
      C.tau x ab1 ab2 z j = (C.c i j y)⁻¹ * C.tau x ab1 ab2 z i + C.a i j y) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
        (v, w) ≠ 0 →
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) ≠ 0) ∧
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
        ∀ u : MPt, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u

/-- Ordered rulings in a specified frame of the original point coordinates.
There is no choice of spin displacement or new sky in this test. -/
def Thm912RulingsAtV1 {ι : Type} (C : CalibratedAffineTuple ι) (x : MPt)
    (J : Matrix Index Index ℂ) : Prop :=
  (∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
    ∀ (a : Bool) (z1 : ℂ) (i : ι), AtlasInChart C.O (C.Q x a b (z1,z2)) i →
      ∃ lam : Fin 2 → ℂ, ∀ v : MPt,
        skyKod C.phi C.alpha C.Q x (J.mulVec v) a b (z1,z2) i = rayKodModel lam pi v) ∧
  (∀ (a : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
    ∀ (b : Bool) (z2 : ℂ) (i : ι), AtlasInChart C.O (C.Q x a b (z1,z2)) i →
      ∃ pi : Fin 2 → ℂ, ∀ v : MPt,
        skyKod C.phi C.alpha C.Q x (J.mulVec v) a b (z1,z2) i = rayKodModel lam pi v)

/-- The original short normal chart in the given H.1 presentation.
The original incidence, lift and extension laws hold on U, containing
the entire displayed normal ball in the old coordinates. The physical
metric is read by the vertical pairing there. Rulings are measured in
the initialized radial frame on the ball. No reindexed object, recovered
pullback, comparison, or comparison radius is supplied. -/
structure Thm912ShortChartV1 {ι : Type} (Λ : ℂ) (O : IndependentOperatorTuple ι) where
  g : MetricField
  hN : MetricField
  r : ℝ
  E : Point → Matrix Index Index ℂ
  phi : Point → Point
  psi : Point → Point
  normal : IsCanonicalNormalChartOf Λ g hN r E phi psi
  U : Set MPt
  isOpen : IsOpen U
  covers : Set.MapsTo phi (Metric.ball (0 : MPt) r) U
  hol : ∀ a b, IsAtlasHolOn O.OY O.phiY (U ×ˢ Set.univ)
    (fun p : MPt × (ℂ × ℂ) => O.Q p.1 a b p.2)
  sky : ∀ x ∈ U, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x
  lift : ∀ x ∈ U, Thm912LiftAndPairingAtV1 (opToCalibratedAffine O) g x
  ext : h1ProjectiveExtensionOn (opToCalibratedAffine O) U
  rulings : ∀ b ∈ Metric.ball (0 : MPt) r,
    Thm912RulingsAtV1 (opToCalibratedAffine O) (phi b)
      (ActualNonlinearMetricPullback.jacobian phi b * E b)

end ProjectiveTwistorEinsteinGerms.Cards
end
