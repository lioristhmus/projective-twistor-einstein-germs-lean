module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_retained_physical_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- Analyticity and compact Gevrey bounds on one product parent in a
specified actual module presentation. -/
def h4JointModuleFamilyV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (V : Set H3ModQ) (d : ℤ) (v : E → OpModSec) : Prop :=
  (∀ μ ∈ Ω, opModIsAnalytic d (h1SymbolCone V) (v μ)) ∧
  (∀ r : ℕ, AnalyticOnNhd ℂ
    (fun x : E × H3ModPt => opModToH3Form d (v x.1) r x.2.1 x.2.2)
    (Ω ×ˢ h3ConeDom V)) ∧
  (∀ (K : Set E) (W : Set H3ModPt), IsCompact K → K ⊆ Ω → IsCompact W → W ⊆ h3ConeDom V →
    ∃ M A : ℝ, h3ModHasUniformGevrey K W (fun μ => opModToH3Form d (v μ)) M A)

/-- The physical map has the specified image in the original target
slit coordinate, for every analytic order-zero input. -/
def h4OriginalSlitImageOnV1 {E ι α : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype α] {O : E → IndependentOperatorTuple ι}
    {x : E → MPt} {retained : E → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x retained)
    (a : α) (μ : E) (hμ : μ ∈ C.X a)
    (V_s V_t : Set H3ModQ) (hV : V_t ⊆ C.V a)
    (F read : OpModSec → OpModSec) : Prop :=
  ∃ (U : Set F1PhasePt) (L : OpModDomLiftsInto (O μ) (x μ) (C.index a) U (h1SymbolCone V_t)),
    ∀ I z, z ∈ f1SkyConeSlitDom I →
      let p := h1RootOpMarkV1 I z
      ∀ (hp : p ∈ h1SymbolCone V_t) (v : H1SymbolSection (h1SymbolCone V_s)),
      ∃ hv : opModIsAnalytic 0 (h1SymbolCone V_t) (F v.val),
        let hp' : p ∈ h1SymbolCone (C.V a) := ⟨hV hp.1,hp.2⟩
        h1GermSlitReadV1 (C.line a) μ hμ (C.flat μ) I z hp'
          (Quot.mk _ ⟨U,_,L,hp,⟨F v.val,hv⟩⟩) =
        (C.line a).frame.line (μ,h1ProjectiveAngleV1 p) (opModPrincipal 0 (read v.val) p.1 p.2) *
          h1ProjectiveFlatReadV1 (C.flat μ) I z

end ProjectiveTwistorEinsteinGerms.Cards

end
