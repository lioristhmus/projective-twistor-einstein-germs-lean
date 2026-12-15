module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Lift the relative principal-symbol calibration to finite slit charts
with compact root cores, actual joint generators and the flat calibration.
On each of these same parents, the action of a pure contact coordinate,
read on the chosen generator, is that coordinate divided by the chosen
line frame. Thus joint analyticity follows from the geometric chart. -/
def T_h_1_generated_family_slit_action_v1 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {K : ι → Set (B × H3ModQ)}
    (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K),
    χ.symbol = (fun _ _ q v => opModPrincipal 0 v q 1) →
    (∀ s ∈ P, h4HasOrder0SymbolLawAt (O s) (x s)) →
    let y := fun (i : ι) (p : B × H3ModQ) =>
      let R := O p.1
      let σ := R.modPatch i
      atlasCoord R.phiY (R.Q (x p.1) σ.1 σ.2 (p.2 0,p.2 1)) i
    (∀ i (p : B × H3ModQ), p.1 ∈ P →
      ((p.2 0,p.2 1),(1 : ℂ)) ∈ (O p.1).modDom (x p.1) i →
      AnalyticAt ℂ (y i) p) →
    ∃ (α : Type) (finite : Fintype α),
      letI := finite
      ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i))
        (rootCore : α → Set (B × H3ModQ))
        (localGenerator : α → B → OpModSec),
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
          (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
          h1GermAngularReadV1 (A.line c) s hs p hp (Quot.mk _ v) =
            χ.symbol s (A.index c) p.1 v.rep.val ∧
          (A.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) =
            (χ.square s (A.index c) (h1ProjectiveAngleV1 p) : ℂ) ∧
          (A.line c).frame.baseFrame s =
            (O s).baseCanonFactor χ.baseChart (A.index c) (x s) * (χ.baseCoordinate s : ℂ)) ∧
        ∀ (c : α) (j : Fin 5),
          let f := fun p : B × H3ModQ =>
            opModPrincipal 0
              (A.standard c p.1
                ((O p.1).modAct (x p.1) (A.index c)
                  (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j))
                  (localGenerator c p.1)))
              (p.2 0,p.2 1) 1
          AnalyticOnNhd ℂ f (A.X c ×ˢ A.V c) ∧
          ∀ p ∈ A.X c ×ˢ A.V c, f p = y (A.index c) p j / (A.line c).frame.line p 1

end ProjectiveTwistorEinsteinGerms.Cards

end
