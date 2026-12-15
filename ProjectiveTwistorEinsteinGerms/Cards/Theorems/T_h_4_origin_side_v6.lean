module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- Passing to the original phase coordinates and changing quantization
preserve the actual module descent and its finite Taylor restrictions.
The last part carries both associators along the same maps, without
requiring the input section to be defined beyond the common tube. -/
def T_h_4_origin_side_v6 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (i j : H3JointVertexV5 (D × MPt)) (N : Set (D × MPt))
    (V L : Set H3ModQ) (r t : ℝ) (Ω : Set D) (W I : Set F1PhasePt)
    (f : D → F1PhasePt → F1PhasePt) (A a : D → F1ZSym → F1ZSym) (U : D → F1ZSym)
    (T : D × MPt → OpModSec → OpModSec),
    H3OriginActionLawsV6 i → H3OriginActionLawsV6 j →
    H4OriginGaugeV6 Ω I W f A a U →
    IsOpen i.old → f1IsConic i.old → IsOpen j.old → f1IsConic j.old →
    IsOpen N → (∀ p ∈ N, p.1 ∈ Ω) → N ⊆ i.W → N ⊆ j.W →
    IsOpen V → 0 < r → h3Tube V r r ⊆ h3Tube i.V i.z i.θ →
    IsOpen L → 0 < t → h3Tube L t t ⊆ h3Tube j.V j.z j.θ →
    (∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) W) →
    (∀ p ∈ N, MapsTo (j.f p) (h3Tube L t t) I) →
    (∀ p ∈ N, H3OriginSemilinearV6 i p j p V L r r t t (f p.1) (A p.1) (T p)) →
    (∀ d w, h4JointModuleFamilyV1 N L d w →
      h4JointModuleFamilyV1 N V d (fun p => T p (w p))) →
    H4OriginSideV6 i j N V L r t f A a U T ∧
    ∀ (V₂ R K C : D → F1ZSym),
      let mul := f1ZProd 0 0
      let adj := f1ZAdjoint 0
      let act := h3OriginActionV6 i
      let actJ := h3OriginActionV6 j
      let τ := h4OriginTwistV6 i U T
      (∀ p ∈ Ω, g5IsNormalizedUnitary I (V₂ p) ∧ g5IsNormalizedUnitary W (R p) ∧
        g5IsNormalizedUnitary W (K p) ∧ g5IsNormalizedUnitary W (C p) ∧
        g5IsNormalizedUnitary W (a p (V₂ p)) ∧
        f1ZEqOn W (mul (mul (U p) (a p (V₂ p))) (C p)) (mul (K p) (R p))) →
      f4FamilyIsAnalytic 0 Ω W C →
      (∀ p ∈ N, ∀ d v w, opModIsAnalytic d (h1SymbolCone L) v →
        opModIsAnalytic d (h1SymbolCone V) w →
        opModEqOn (h1SymbolCone V) (T p v) (act p (K p.1) w) →
        opModEqOn (h1SymbolCone V) (τ p (actJ p (adj (V₂ p.1)) v))
          (act p (C p.1) (act p (adj (R p.1)) w))) ∧
      ∀ d v w, h4JointModuleFamilyV1 N L d v → h4JointModuleFamilyV1 N V d w →
        (∀ p ∈ N, opModEqOn (h1SymbolCone V) (T p (v p)) (act p (K p.1) (w p))) →
        f4FamilyIsAnalytic 0 Ω I (fun p => adj (V₂ p)) →
        f4FamilyIsAnalytic 0 Ω W (fun p => adj (R p)) →
        H4OriginModuleEquationV6 N V d (fun p => τ p (actJ p (adj (V₂ p.1)) (v p)))
          (fun p => act p (C p.1) (act p (adj (R p.1)) (w p)))

end ProjectiveTwistorEinsteinGerms.Cards

end
