module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Lift a family-parameterized H.1 prescribed relative-root sheaf calibration
over an open passive-site parent `P ⊆ B` and compact retained core `K` to a
finite `H1SlitProjectiveCalibrationAtlasV1` with compact `rootCore`, actual
chosen straightenings, jointly analytic inverse-calibrated unit local
generators, uniform positive margins on `rootCore`, a holomorphically framed
relative cone local-system trivialization, and exact angular, square,
base-frame, and slit readback against the prescribed sheaf coordinates. -/
def T_h_1_family_prescribed_root_sheaf_lift_v1 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {K : ι → Set (B × H3ModQ)}
    (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K),
    ∃ (anchor : ∀ (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 →
        H1RootGermV1 (O s) (x s) i p ≃ H1RootGermV1 (O s) (x s) i (p.1, 1))
      (α : Type) (finite : Fintype α),
      letI := finite
      ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i))
        (rootCore : α → Set (B × H3ModQ))
        (localGenerator : α → B → OpModSec),
        (∀ s i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 (O s) (x s) i p),
          ∃ h : (p.1, (1 : ℂ)) ∈ v.W,
            anchor s i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
        (∀ c, A.X c ⊆ P) ∧
        (∀ c, IsCompact (rootCore c)) ∧
        (∀ c, rootCore c ⊆ K (A.index c) ∩ (A.X c ×ˢ A.V c)) ∧
        (∀ i p, p ∈ K i → ∃ c, A.index c = i ∧ p ∈ rootCore c) ∧
        (∀ c s, s ∈ A.X c →
          ∃ (q : ℂ × ℂ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
            (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
            H1ChosenStraighteningV1 (O s) (x s) (A.index c) q (A.V c) rZ rTheta
              phase straight (A.standard c s) inv) ∧
        (∀ c s, s ∈ A.X c → opModIsAnalytic 0 (h1SymbolCone (A.V c)) (localGenerator c s)) ∧
        (∀ c, h4JointModuleFamilyV1 (A.X c) (A.V c) 0
          (fun s => A.standard c s (localGenerator c s))) ∧
        (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c,
          opModPrincipal 0 (A.standard c s (localGenerator c s)) (q 0, q 1) 1 ≠ 0) ∧
        (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c,
          χ.symbol s (A.index c) (q 0, q 1) (localGenerator c s) = 1) ∧
        (∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
          ∀ c p, p ∈ rootCore c →
            let C := (A.line c).frame
            lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧
            lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧
            lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi) ∧
        g4IsRelConeLocalSystemIso P (fun s => (O s).coneLocSys (x s))
          g4TrivialRelConeLocalSystem A.flat ∧
        (∀ s ∈ P, A.flat s ((false, false), false) f1CalibratedConePt = (O s).coneFrame (x s)) ∧
        (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c))
          (v : H1RootGermV1 (O s) (x s) (A.index c) p),
          h1GermAngularReadV1 (A.line c) s hs p hp v =
            h1GermAngularReadV1 (A.line c) s hs (p.1, 1) ⟨hp.1, one_ne_zero⟩
              (anchor s (A.index c) p hp.2 v)) ∧
        (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c))
          (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
          h1GermAngularReadV1 (A.line c) s hs p hp (Quot.mk _ v) =
            χ.symbol s (A.index c) p.1 v.rep.val ∧
          (A.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) =
            (χ.square s (A.index c) (h1ProjectiveAngleV1 p) : ℂ) ∧
          (A.line c).frame.baseFrame s =
            (O s).baseCanonFactor χ.baseChart (A.index c) (x s) * (χ.baseCoordinate s : ℂ)) ∧
        (∀ c s (hs : s ∈ A.X c) (I : F1ConeCoverIdx) (z : F1QuadricPt),
          I.1 = (O s).modPatch (A.index c) → z ∈ f1SkyConeSlitDom I →
          let p := h1RootOpMarkV1 I z
          ∀ (hp : p ∈ h1SymbolCone (A.V c))
            (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
            h1GermSlitReadV1 (A.line c) s hs (A.flat s) I z hp (Quot.mk _ v) =
              χ.symbol s (A.index c) p.1 v.rep.val *
                h1ProjectiveFlatReadV1 (A.flat s) I z)

end ProjectiveTwistorEinsteinGerms.Cards

end
