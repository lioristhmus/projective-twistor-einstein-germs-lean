module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- H.4, native-coordinate comparison on any two moving sky patches.
All three action laws below refer to the extension of the original simple.
The first unit acts on sections in both directions. On each overlap the
transition for the second quantization is constructed and is semilinear.
The test also compares the two choices of chart identifications P and Q.
The last clause uses both associators and applies to arbitrary sections
coming along a third edge, on its actual smaller common window. -/
def T_h_4_origin_change_v6 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b : H3JointVertexV5 E) (p : E) (V W : Set H3ModQ)
    (z t u w : ℝ) (Z S : Set F1PhasePt) (U : F1ZSym),
    let Zi := h1SymbolCone V
    let Zj := h1SymbolCone W
    let act := h3OriginActionV6 a p
    let actJ := h3OriginActionV6 b p
    let mul := f1ZProd 0 0
    let adj := f1ZAdjoint 0
    H3OriginActionLawsV6 a → H3OriginActionLawsV6 b →
    p ∈ a.W → p ∈ b.W →
    IsOpen V → 0 < z → 0 < t → h3Tube V z t ⊆ h3Tube a.V a.z a.θ →
    IsOpen W → 0 < u → 0 < w → h3Tube W u w ⊆ h3Tube b.V b.z b.θ →
    IsOpen Z → f1IsConic Z → Z ⊆ a.old → MapsTo (a.f p) (h3Tube V z t) Z →
    IsOpen S → f1IsConic S → S ⊆ b.old → MapsTo (b.f p) (h3Tube W u w) S →
    g5IsNormalizedUnitary Z U →
    (∀ P, g5IsNormalizedUnitary Z P →
      (∀ d v, opModIsAnalytic d Zi v →
        opModIsAnalytic d Zi (act P v) ∧
        opModIsAnalytic d Zi (act (adj P) v) ∧
        opModEqOn Zi (act (adj P) (act P v)) v ∧
        opModEqOn Zi (act P (act (adj P) v)) v ∧
        ∀ m B, f1ZIsAnalytic m Z B →
          opModEqOn Zi (act P (act B v)) (act (g5Ad P m B) (act P v))) ∧
      (∀ v, opModIsAnalytic 0 Zi v → ∀ y ∈ Zi,
        opModPrincipal 0 (act P v) y.1 y.2 = opModPrincipal 0 v y.1 y.2)) ∧
    ∀ (K A : F1ZSym → F1ZSym) (tr : OpModSec → OpModSec),
      let τ := fun v => act (adj U) (tr v)
      (∀ m B, f1ZIsAnalytic m S B →
        f1ZIsAnalytic m Z (A B) ∧ f1ZIsAnalytic m Z (K B) ∧
        f1ZEqOn Z (K B) (g5Ad U m (A B))) →
      h4IsOpModSemiOn S Zj Zi actJ act K tr →
      h4IsOpModSemiOn S Zj Zi actJ act A τ ∧
      (∀ d v, opModIsAnalytic d Zj v →
        opModEqOn Zi (tr v) (act U (τ v)) ∧
        (∀ r, opModIsAnalytic d Zi r → opModEqOn Zi (tr v) (act U r) →
          opModEqOn Zi (τ v) r) ∧
        ∀ P Q U', g5IsNormalizedUnitary Z P → g5IsNormalizedUnitary S Q →
          g5IsNormalizedUnitary Z U' →
          f1ZEqOn Z (mul U' (A Q)) (mul P U) →
          opModEqOn Zi (act P (tr v)) (act U' (τ (actJ Q v)))) ∧
      (∀ v, opModIsAnalytic 0 Zj v → ∀ y ∈ Zi,
        opModPrincipal 0 (τ v) y.1 y.2 = opModPrincipal 0 (tr v) y.1 y.2) ∧
      ∀ T₂ U₂ T₃ U₃ Cs Ct : F1ZSym,
        let R := mul U (A U₂)
        let X := mul R Ct
        let Y := mul Cs U₃
        g5IsNormalizedUnitary S T₂ → g5IsNormalizedUnitary S U₂ → f1ZEqOn S T₂ U₂ →
        g5IsNormalizedUnitary Z T₃ → g5IsNormalizedUnitary Z U₃ → f1ZEqOn Z T₃ U₃ →
        f1ZIsAnalytic 0 Z Cs → g5IsNormalizedUnitary Z Ct →
        g5IsNormalizedUnitary Z (A U₂) → f1ZEqOn Z X Y →
        ∀ d v r, opModIsAnalytic d Zj v → opModIsAnalytic d Zi r →
        opModEqOn Zi (tr v) (act Cs r) →
        let τ' := fun y => act (adj U) (tr y)
        let h := actJ (adj T₂) v
        let c := act (adj T₃) r
        let l := τ' h
        let k := act Ct c
        opModIsAnalytic d Zj h ∧ opModIsAnalytic d Zi c ∧
        opModIsAnalytic d Zi l ∧ opModIsAnalytic d Zi k ∧
        opModEqOn Zi (tr v) (act R l) ∧ opModEqOn Zi (tr v) (act Y c) ∧
        opModEqOn Zi (tr v) (act X c) ∧ opModEqOn Zi l k

end ProjectiveTwistorEinsteinGerms.Cards

end
