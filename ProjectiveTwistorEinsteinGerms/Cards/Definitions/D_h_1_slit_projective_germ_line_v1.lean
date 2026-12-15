module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- A local expression of the projective simple-symbol calibration of a
single object. The model coordinate is on the actual degree-zero germ; the
relative-line map with its square and base frame is defined on angles. -/
structure H1SlitProjectiveGermLineV1 {B ι : Type} [NormedAddCommGroup B]
    [NormedSpace ℂ B] (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    (i : ι) (X : Set B) (V : Set H3ModQ) (iso : B → OpModSec → OpModSec) where
  frame : H1RelativeProjectiveFrameV1 X V
  model : ∀ s ∈ X, ∀ p ∈ h1SymbolCone V, H1RootGermV1 (O s) (x s) i p ≃ ℂ
  model_reads : ∀ s (hs : s ∈ X) p (hp : p ∈ h1SymbolCone V)
    (v : H1RootGermRepV1 (O s) (x s) i p), v.W ⊆ h1SymbolCone V →
    model s hs p hp (Quot.mk _ v) = opModPrincipal 0 (iso s v.rep.val) p.1 p.2

/-- Evaluation in the relative root, using the retained angular frame. -/
def h1GermAngularReadV1 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {i : ι}
    {X : Set B} {V : Set H3ModQ} {iso : B → OpModSec → OpModSec}
    (C : H1SlitProjectiveGermLineV1 O x i X V iso)
    (s : B) (hs : s ∈ X) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    (v : H1RootGermV1 (O s) (x s) i p) : ℂ :=
  C.frame.line (s, h1ProjectiveAngleV1 p) (C.model s hs p hp v)

/-- Evaluation in a specified slit of the original local system; the
relative root coordinate is pulled back and multiplied by the reference
flat factor of that very slit. -/
def h1GermSlitReadV1 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {i : ι}
    {X : Set B} {V : Set H3ModQ} {iso : B → OpModSec → OpModSec}
    (C : H1SlitProjectiveGermLineV1 O x i X V iso)
    (s : B) (hs : s ∈ X) (flat : F1ConeCoverIdx → F1QuadricPt → ℂ)
    (I : F1ConeCoverIdx) (z : F1QuadricPt) (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone V)
    (v : H1RootGermV1 (O s) (x s) i (h1RootOpMarkV1 I z)) : ℂ :=
  h1GermAngularReadV1 C s hs (h1RootOpMarkV1 I z) hp v * h1ProjectiveFlatReadV1 flat I z

/-- In a single original object the relative-line changes of frame are
computed with the actual module transition on each common pair. This is the
angular gluing law of the calibration, before multiplying by flat factors. -/
def h1IsAngularGermLineTransitionV1 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {i j : ι}
    {X : Set B} {Vₐ Vᵦ : Set H3ModQ} {isoₐ isoᵦ : B → OpModSec → OpModSec}
    (A : H1SlitProjectiveGermLineV1 O x i X Vₐ isoₐ)
    (B₀ : H1SlitProjectiveGermLineV1 O x j X Vᵦ isoᵦ) : Prop :=
  ∀ (s : B) (hs : s ∈ X) (Uₐ Uᵦ : Set F1PhasePt)
    (Wₐ Wᵦ : Set ((ℂ × ℂ) × ℂ)),
    OpModOvPair (O s) (x s) i j Wᵦ Wₐ →
    ∀ (Lₐ : OpModDomLiftsInto (O s) (x s) i Uₐ Wₐ)
      (Lᵦ : OpModDomLiftsInto (O s) (x s) j Uᵦ Wᵦ),
      Wₐ ⊆ h1SymbolCone Vₐ → Wᵦ ⊆ h1SymbolCone Vᵦ →
      ∀ (pₐ pᵦ : (ℂ × ℂ) × ℂ),
        p1p1Coord ((O s).modPatch i) ((O s).modPatch j) pₐ.1 = pᵦ.1 →
        ∀ (hₐ : pₐ ∈ Wₐ) (hᵦ : pᵦ ∈ Wᵦ)
          (rₐ : pₐ ∈ h1SymbolCone Vₐ) (rᵦ : pᵦ ∈ h1SymbolCone Vᵦ)
          (v : H1SymbolSection Wᵦ) (hv : opModIsAnalytic 0 Wₐ ((O s).tauMod (x s) i j v.val)),
          h1GermAngularReadV1 A s hs pₐ rₐ
            (Quot.mk _ ⟨Uₐ,Wₐ,Lₐ,hₐ,⟨(O s).tauMod (x s) i j v.val,hv⟩⟩) =
          (O s).rootTrans i j (x s) ((O s).modPatch i).1 ((O s).modPatch i).2 pₐ.1 *
            h1GermAngularReadV1 B₀ s hs pᵦ rᵦ (Quot.mk _ ⟨Uᵦ,Wᵦ,Lᵦ,hᵦ,v⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
