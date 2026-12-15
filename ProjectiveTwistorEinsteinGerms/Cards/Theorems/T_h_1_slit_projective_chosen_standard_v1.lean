module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The already chosen relative-line calibration can be evaluated in a
second actual standardization of the same module. The coefficient is
obtained from that second standardization's own degree-zero generator. -/
def T_h_1_slit_projective_chosen_standard_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {X : Set MPt} {V₀ : Set H3ModQ} {iso₀ : MPt → OpModSec → OpModSec}
    (C : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V₀ iso₀) (hx : x ∈ X)
    (q₀ : ℂ × ℂ) (V : Set H3ModQ) (rZ rθ : ℝ) (φ : F1PhasePt → F1PhasePt)
    (st : F1ZSym → F1ZSym) (iso inv : OpModSec → OpModSec),
    IsOpen V₀ → OpIsLocallyStandardModuleAtV2 O x →
    (∀ W, IsOpen W → W ⊆ V₀ →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (iso₀ x v)) ∧
      (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (iso₀ x (opModSmul a v)) (opModSmul a (iso₀ x v)))) →
    H1ChosenStraighteningV1 O x i q₀ V rZ rθ φ st iso inv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 V rZ rθ φ)
      (_ : H1ChosenStraighteningOperatorInverseV1 S st),
    OpModDomLiftsInto O x i S.U (h1SymbolCone V) →
    let Q := V ∩ V₀
    let g := inv opModGen0
    let a := fun q : H3ModQ => C.frame.line (x,q) 1 * opModPrincipal 0 (iso₀ x g) (q 0,q 1) 1
    AnalyticOnNhd ℂ a Q ∧ (∀ q ∈ Q, a q ≠ 0) ∧
    ∀ (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone Q)
      (v : H1RootGermRepV1 O x i p),
      h1GermAngularReadV1 C x hx p ⟨hp.1.2,hp.2⟩ (Quot.mk _ v) =
        a (h1ProjectiveAngleV1 p) * opModPrincipal 0 (iso v.rep.val) p.1 p.2

end ProjectiveTwistorEinsteinGerms.Cards

end
