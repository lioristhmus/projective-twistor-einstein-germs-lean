module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_diagram_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- The lift laws at an original point, including both angular changes
and the vertical nonvanishing condition. -/
def Thm912LiftAtV1 {ι : Type} (C : CalibratedAffineTuple ι) (x : MPt) : Prop :=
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
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) ≠ 0)

/-- The original vertical pairing evaluated on the base vectors Jv and Ju
has matrix A in this frame. For J = 1 this tests the original coordinates. -/
def Thm912PairingInFrameV1 {ι : Type} (C : CalibratedAffineTuple ι) (x : MPt)
    (J A : Matrix Index Index ℂ) : Prop :=
  ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
    ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q p.1 a b p.2) i)
        (x, z) (J.mulVec v, w) = 0 →
      ∀ u : MPt, affineVerticalPairing C x a b z i (J.mulVec v) w (J.mulVec u) = metricPair A v u

/-- On a connected original point parent the incidence, lift and projective
extension hold. At the reached point the prescribed frame reads the ordered
rulings and the marked vertical pairing. No metric field is supplied. -/
structure Thm912RawParentV1 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (Z : Set MPt) (e : MPt ≃L[ℂ] MPt) : Prop where
  isOpen : IsOpen Z
  zero : 0 ∈ Z
  point : x ∈ Z
  connected : IsPreconnected Z
  hol : ∀ a b, IsAtlasHolOn O.OY O.phiY (Z ×ˢ Set.univ)
    (fun q : MPt × (ℂ × ℂ) => O.Q q.1 a b q.2)
  sky : ∀ y ∈ Z, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q y
  lift : ∀ y ∈ Z, Thm912LiftAtV1 (opToCalibratedAffine O) y
  extension : h1ProjectiveExtensionOn (opToCalibratedAffine O) Z
  rulings : Thm912RulingsAtV1 (opToCalibratedAffine O) x
    (LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap)
  pairing : Thm912PairingInFrameV1 (opToCalibratedAffine O) x
    (LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap) FixedTangent.metric

end ProjectiveTwistorEinsteinGerms.Cards
end
