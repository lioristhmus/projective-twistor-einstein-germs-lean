module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Original H.1 projective root charts with their actual gluing. The label type
can be infinite before the marked sky and the retained root chart labels are chosen. -/
structure H1LocalSlitProjectiveCalibrationV1 {B ι α : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (O : B → IndependentOperatorTuple ι) (x : B → MPt) where
  index : α → ι
  X : α → Set B
  V : α → Set H3ModQ
  open_base : ∀ a, IsOpen (X a)
  open_angle : ∀ a, IsOpen (V a)
  standard : α → B → OpModSec → OpModSec
  line : ∀ a, H1SlitProjectiveGermLineV1 O x (index a) (X a) (V a) (standard a)
  lift : ∀ a s, s ∈ X a → ∃ U, OpModDomLiftsInto (O s) (x s) (index a) U (h1SymbolCone (V a))
  flat : B → F1ConeCoverIdx → F1QuadricPt → ℂ
  flat_iso : ∀ s, (∃ a, s ∈ X a) →
    f1IsConeLocalSystemIso ((O s).coneLocSys (x s)) f1TrivialConeLocalSystem (flat s)
  square : ∀ a b, h1HasActualRootSquareTransitionV1 (line a) (line b)
  angular : ∀ a b s (hsₐ : s ∈ X a) (hsᵦ : s ∈ X b)
    (Uₐ Uᵦ : Set F1PhasePt) (Wₐ Wᵦ : Set ((ℂ × ℂ) × ℂ)),
    OpModOvPair (O s) (x s) (index a) (index b) Wᵦ Wₐ →
    ∀ (Lₐ : OpModDomLiftsInto (O s) (x s) (index a) Uₐ Wₐ)
      (Lᵦ : OpModDomLiftsInto (O s) (x s) (index b) Uᵦ Wᵦ),
      Wₐ ⊆ h1SymbolCone (V a) → Wᵦ ⊆ h1SymbolCone (V b) →
      ∀ (pₐ pᵦ : (ℂ × ℂ) × ℂ),
        p1p1Coord ((O s).modPatch (index a)) ((O s).modPatch (index b)) pₐ.1 = pᵦ.1 →
        ∀ (hₐ : pₐ ∈ Wₐ) (hᵦ : pᵦ ∈ Wᵦ)
          (rₐ : pₐ ∈ h1SymbolCone (V a)) (rᵦ : pᵦ ∈ h1SymbolCone (V b))
          (v : H1SymbolSection Wᵦ)
          (hv : opModIsAnalytic 0 Wₐ ((O s).tauMod (x s) (index a) (index b) v.val)),
          h1GermAngularReadV1 (line a) s hsₐ pₐ rₐ
            (Quot.mk _ ⟨Uₐ,Wₐ,Lₐ,hₐ,⟨(O s).tauMod (x s) (index a) (index b) v.val,hv⟩⟩) =
          (O s).rootTrans (index a) (index b) (x s)
            ((O s).modPatch (index a)).1 ((O s).modPatch (index a)).2 pₐ.1 *
            h1GermAngularReadV1 (line b) s hsᵦ pᵦ rᵦ
              (Quot.mk _ ⟨Uᵦ,Wᵦ,Lᵦ,hᵦ,v⟩)

/-- Restrict the original family by reindexing the chosen charts. The
representative, the model of its point germ, and both frame coordinates
are literally those of the selected original member. -/
def h1LocalSlitFiniteRestrictionV1 {B ι α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    (C : H1LocalSlitProjectiveCalibrationV1 (α := α) O x) (F : Finset α) :
    H1SlitProjectiveCalibrationAtlasV1 (α := ↥F) O x
      (fun s i q => ∃ a : ↥F, C.index a = i ∧ s ∈ C.X a ∧ q ∈ C.V a) :=
  { index := fun a => C.index a
    X := fun a => C.X a
    V := fun a => C.V a
    open_base := fun a => C.open_base a
    open_angle := fun a => C.open_angle a
    standard := fun a => C.standard a
    line := fun a => C.line a
    lift := fun a => C.lift a
    cover := fun _ _ _ h => h
    flat := C.flat
    flat_iso := fun s hs => C.flat_iso s (let ⟨a,ha⟩ := hs; ⟨a,ha⟩)
    square := fun a b => C.square a b
    angular := fun a b => C.angular a b }

end ProjectiveTwistorEinsteinGerms.Cards

end
