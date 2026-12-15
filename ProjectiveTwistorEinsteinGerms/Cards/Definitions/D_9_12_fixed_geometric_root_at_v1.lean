module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_geometric_root_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- View the specified finite endpoint atlas as local charts on the
constant base, with all its original standardizations and gluing. -/
def thm912FixedRootLocalV1 {ι α : Type} [Fintype α] {Q : IndependentOperatorTuple ι}
    (K : H4OriginalRootAtEndpointV1 (α := α) Q 0) :
    H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt)) :=
  { index := K.atlas.index
    X := K.atlas.X
    V := K.atlas.V
    open_base := K.atlas.open_base
    open_angle := K.atlas.open_angle
    standard := K.atlas.standard
    line := K.atlas.line
    lift := K.atlas.lift
    flat := K.atlas.flat
    flat_iso := K.atlas.flat_iso
    square := K.atlas.square
    angular := K.atlas.angular }

/-- On a fixed independent object with the given geometric calibration,
retain the actual inverse images of its frames, the square, the passive
frame and the prescribed cone value. A finite restriction of these same
charts covers the whole marked sky. Its endpoint on the original operator
works for every marked recovery, with the same source and beta choices. -/
def Thm912FixedGeometricRootAtV1
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι} (G : H1FixedGeometricRootV1 Λ Q),
    ∃ (A : H1FixedAngularSymbolCalibrationV1 Λ Q)
      (anchor : ∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 →
        H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1,1))
      (α : Type)
      (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt))),
      (∀ i q (h : (q,(1 : ℂ)) ∈ Q.modDom 0 i), A.read i q (G.basis i q h) = 1) ∧
      (∀ i w, A.squareCoord i w = G.relativeSquare i w 1) ∧
      (∀ i, A.baseFrame i = Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ)) ∧
      (∀ i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 Q 0 i p),
        ∃ h : (p.1,(1 : ℂ)) ∈ v.W,
          anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,v.lift,h,v.rep⟩) ∧
      SameSourceOldStraightening R ∧ SameSourceOldAngularCover R ∧
      R.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0 ∧
      (∀ c (s : MPt) (hs : s ∈ R.X c) p (hp : p ∈ h1SymbolCone (R.V c)),
        (R.line c).frame.relativeSquare (s,h1ProjectiveAngleV1 p) =
          G.relativeSquare (R.index c) (h1ProjectiveAngleV1 p) 1 ∧
        (R.line c).frame.baseFrame s = A.baseFrame (R.index c) ∧
        ∀ v : H1RootGermV1 Q 0 (R.index c) p,
          h1GermAngularReadV1 (R.line c) s hs p hp v =
            A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v)) ∧
      (∀ c (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = Q.modPatch (R.index c) →
        z ∈ f1SkyConeSlitDom I → ∀ hs : (0 : MPt) ∈ R.X c,
        let p := h1RootOpMarkV1 I z
        ∀ (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
          h1GermSlitReadV1 (R.line c) 0 hs (R.flat 0) I z hp v =
            A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v) *
              h1ProjectiveFlatReadV1 (R.flat 0) I z) ∧
      HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) R ∧
      ∃ (F : Finset α) (K : H4OriginalRootAtEndpointV1 (α := ↥F) Q 0),
        (∃ hk : K.keep = (fun s i q => ∃ a : ↥F, R.index a = i ∧ s ∈ R.X a ∧ q ∈ R.V a),
          hk ▸ K.atlas = h1LocalSlitFiniteRestrictionV1 R F) ∧
        SameSourceOldStraightening (thm912FixedRootLocalV1 K) ∧
        SameSourceOldAngularCover (thm912FixedRootLocalV1 K) ∧
        HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) (thm912FixedRootLocalV1 K) ∧
        IsValidJ6eObjectBetaEntry Λ Q K Can (β Λ Q K G.original) ∧
        ∀ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine Q) g →
        ∀ hg : IsMarkedEinsteinGerm Λ g,
          thm912RetainedAtV2 P pick Can β Λ Q K G.original g hg

end ProjectiveTwistorEinsteinGerms.Cards
end
