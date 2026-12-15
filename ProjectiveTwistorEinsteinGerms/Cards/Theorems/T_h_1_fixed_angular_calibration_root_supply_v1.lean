module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_angular_symbol_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_local_slit_projective_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- The fixed original H.1 calibration provides the old-root input of the 9.10
counit over the identical operator and entire sky. The angular, slit, and relative
square readouts are all obtained from the retained angular line identification
on the representative-preserving radial transport of the actual old germs. -/
def T_h_1_fixed_angular_calibration_root_supply_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    (A : H1FixedAngularSymbolCalibrationV1 Λ Q),
    ∃ (anchor : ∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 →
        H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1,1)),
      (∀ i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 Q 0 i p),
        ∃ h : (p.1,(1 : ℂ)) ∈ v.W,
          anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,v.lift,h,v.rep⟩) ∧
      ∃ (α : Type)
        (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt))),
        (∀ c, 0 ∈ R.X c →
          ∃ (q : ℂ × ℂ) (V : Set H3ModQ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
            (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
            R.V c ⊆ V ∧ H1ChosenStraighteningV1 Q 0 (R.index c) q V rZ rTheta phase
              straight (R.standard c 0) inv) ∧
        (∀ a b (q : ℂ × ℂ), ∃ c, 0 ∈ R.X c ∧
          let τ := Q.modPatch (R.index c)
          (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
          let w := p1p1Coord (a,b) τ q
          (![w.1,w.2] : H3ModQ) ∈ R.V c) ∧
        R.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0 ∧
        (∀ c (s : MPt) (hs : s ∈ R.X c) p (hp : p ∈ h1SymbolCone (R.V c))
          (v : H1RootGermV1 Q 0 (R.index c) p),
          let read := h1GermAngularReadV1 (R.line c) s hs p hp v
          let v₁ := anchor (R.index c) p hp.2 v
          read = A.read (R.index c) p.1 v₁ ∧
          (R.line c).frame.relativeSquare (s,h1ProjectiveAngleV1 p) * read ^ 2 =
            h1FixedSymbolRelativeSquareV1 A (R.index c) p.1 v₁ ∧
          (R.line c).frame.baseFrame s = A.baseFrame (R.index c)) ∧
        (∀ c (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = Q.modPatch (R.index c) →
          z ∈ f1SkyConeSlitDom I → ∀ hs : (0 : MPt) ∈ R.X c,
          let p := h1RootOpMarkV1 I z
          ∀ (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
            h1GermSlitReadV1 (R.line c) 0 hs (R.flat 0) I z hp v =
              A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v) *
                h1ProjectiveFlatReadV1 (R.flat 0) I z)

end ProjectiveTwistorEinsteinGerms.Cards

end
