module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_angular_symbol_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- A local analytic lift of the inverse-calibrated relative root frame.
The lift lives on the same operator/module parent as the straightening. -/
structure H1FixedRootFramePatchV1 {ι : Type} (Q : IndependentOperatorTuple ι)
    (i : ι) (q : ℂ × ℂ) where
  V : Set H3ModQ
  rZ : ℝ
  rTheta : ℝ
  phase : F1PhasePt → F1PhasePt
  straight : F1ZSym → F1ZSym
  standard : OpModSec → OpModSec
  inverse : OpModSec → OpModSec
  chosen : H1ChosenStraighteningV1 Q 0 i q V rZ rTheta phase straight standard inverse
  phasePair : H1ChosenStraighteningPhaseInverseV1 V rZ rTheta phase
  operatorPair : H1ChosenStraighteningOperatorInverseV1 phasePair straight
  lift : OpModDomLiftsInto Q 0 i phasePair.U (h1SymbolCone V)
  liftSection : H1SymbolSection (h1SymbolCone V)
  section_unit : ∀ w ∈ V, opModPrincipal 0 (standard liftSection.val) (w 0,w 1) 1 ≠ 0

/-- Coordinates of the actual projective root data of the fixed H.1 object.
In the local R-frames with transition Q.rootTrans, the inverse symbol
calibration is specified by the image of each frame, with local analytic
section lifts. Effective descent of the calibrated frames is tested on their
lifts under the original module edges. The relative square and passive base
frame are additional retained data of the object. -/
structure H1FixedGeometricRootV1 {ι : Type} (Λ : ℂ) (Q : IndependentOperatorTuple ι) where
  original : IsIndependentOperatorObjectV2 Λ Q
  basis : ∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ Q.modDom 0 i → H1RootGermV1 Q 0 i (q,1)
  locally_lifted : ∀ i q, (q,(1 : ℂ)) ∈ Q.modDom 0 i →
    ∃ C : H1FixedRootFramePatchV1 Q i q, ∀ (w : ℂ × ℂ) (hw : (![w.1,w.2] : H3ModQ) ∈ C.V),
      h1FixedAnchorGermV1 C.lift w hw C.liftSection =
        basis i w (C.lift.2.2.2.2.2.1 ⟨hw,one_ne_zero⟩)
  edge_on_frame : ∀ i j (q : ℂ × ℂ),
    let w := p1p1Coord (Q.modPatch i) (Q.modPatch j) q
    ∀ (v : H1RootGermRepV1 Q 0 j (w,1)) (g : H1RootGermRepV1 Q 0 i (q,1))
      (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (L : OpModDomLiftsInto Q 0 i U W)
      (hp : (q,(1 : ℂ)) ∈ W),
      OpModOvPair Q 0 i j v.W W →
      Quot.mk _ v = basis j w (v.lift.2.2.2.2.2.1 v.at_point) →
      Quot.mk _ g = basis i q (g.lift.2.2.2.2.2.1 g.at_point) →
      ∀ (ht : opModIsAnalytic 0 W (Q.tauMod 0 i j v.rep.val))
        (hs : opModIsAnalytic 0 g.W
          (opModSmul (Q.rootTrans i j 0 (Q.modPatch i).1 (Q.modPatch i).2 q) g.rep.val)),
      (Quot.mk _ ⟨U,W,L,hp,⟨Q.tauMod 0 i j v.rep.val,ht⟩⟩ : H1RootGermV1 Q 0 i (q,1)) =
        Quot.mk _ ⟨g.U,g.W,g.lift,g.at_point,⟨_,hs⟩⟩
  relativeSquare : ι → H3ModQ → ℂ ≃ₗ[ℂ] ℂ
  relativeSquare_analytic : ∀ i p, p ∈ Q.modDom 0 i →
    AnalyticAt ℂ (fun u => relativeSquare i u 1) (h1ProjectiveAngleV1 p)
  relativeSquare_map : ∀ i j p, p ∈ opModDomOv Q 0 i j →
    let σ := Q.modPatch i
    let τ := Q.modPatch j
    let q := p1p1Coord σ τ p.1
    ∀ z : ℂ, relativeSquare i (h1ProjectiveAngleV1 p)
        ((Q.rootTrans i j 0 σ.1 σ.2 p.1 * z) ^ 2) =
      h1RootRelJacV1 σ τ p.1 * relativeSquare j ![q.1,q.2] (z ^ 2)
  baseChart : ι
  baseCoordinate : ℂˣ

end ProjectiveTwistorEinsteinGerms.Cards

end
