module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The square of the retained relative root and the passive canonical
factor refer to the original overlap of the same operator object. -/
def h1HasActualRootSquareTransitionV1 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {i j : ι}
    {Xₐ Xᵦ : Set B} {Vₐ Vᵦ : Set H3ModQ} {isoₐ isoᵦ : B → OpModSec → OpModSec}
    (A : H1SlitProjectiveGermLineV1 O x i Xₐ Vₐ isoₐ)
    (C : H1SlitProjectiveGermLineV1 O x j Xᵦ Vᵦ isoᵦ) : Prop :=
  ∀ s ∈ Xₐ ∩ Xᵦ, ∀ p ∈ opModDomOv (O s) (x s) i j,
    let α := (O s).modPatch i
    let β := (O s).modPatch j
    let qₐ := (![p.1.1,p.1.2] : H3ModQ)
    let qᵦ := p1p1Coord α β p.1
    let qᵦ' := (![qᵦ.1,qᵦ.2] : H3ModQ)
    qₐ ∈ Vₐ → qᵦ' ∈ Vᵦ →
    let r := (O s).rootTrans i j (x s) α.1 α.2 p.1
    let r₂ := (O s).rootSquareId i j (x s) α.1 α.2 p.1
    let b := (O s).baseCanonFactor i j (x s)
    r ^ 2 = r₂ ∧
    r₂ * A.frame.relativeSquare (s,qₐ) =
      h1RootRelJacV1 α β p.1 * C.frame.relativeSquare (s,qᵦ') ∧
    b * A.frame.baseFrame s = C.frame.baseFrame s ∧
    (O s).totalCanonCocycle i j (x s) α.1 α.2 p.1 = r₂ * b

/-- The finite collection of genuine angular calibrations of one object on
the stated retained set. Each member has its own open parameter parent.
The flat coordinates are an isomorphism of the original local system.
Overlap compatibility belongs to the object and its own descent maps. -/
structure H1SlitProjectiveCalibrationAtlasV1 {B ι α : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    (retained : B → ι → H3ModQ → Prop) where
  index : α → ι
  X : α → Set B
  V : α → Set H3ModQ
  open_base : ∀ a, IsOpen (X a)
  open_angle : ∀ a, IsOpen (V a)
  standard : α → B → OpModSec → OpModSec
  line : ∀ a, H1SlitProjectiveGermLineV1 O x (index a) (X a) (V a) (standard a)
  lift : ∀ a s, s ∈ X a → ∃ U, OpModDomLiftsInto (O s) (x s) (index a) U (h1SymbolCone (V a))
  cover : ∀ s i q, retained s i q → ∃ a, index a = i ∧ s ∈ X a ∧ q ∈ V a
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

end ProjectiveTwistorEinsteinGerms.Cards

end
