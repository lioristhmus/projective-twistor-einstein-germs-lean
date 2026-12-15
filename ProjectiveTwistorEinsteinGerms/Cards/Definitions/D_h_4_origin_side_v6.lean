module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_gauge_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- On the same physical chart the new lift acts via the original
algebra. The change of horizontal descent is the inverse edge unit,
not a change in the specified simple-symbol calibration. -/
def h4OriginTwistV6 {D : Type} (i : H3JointVertexV5 (D × MPt))
    (U : D → F1ZSym) (T : D × MPt → OpModSec → OpModSec)
    (p : D × MPt) (v : OpModSec) : OpModSec :=
  h3OriginActionV6 i p (f1ZAdjoint 0 (U p.1)) (T p v)

/-- Equality on the entire slit cone, Gevrey bounds and all mixed jets
in the specified moving presentation. -/
def H4OriginModuleEquationV6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : Set E) (V : Set H3ModQ) (d : ℤ) (f g : E → OpModSec) : Prop :=
  h4JointModuleFamilyV1 N V d f ∧ h4JointModuleFamilyV1 N V d g ∧
  (∀ p ∈ N, opModEqOn (h1SymbolCone V) (f p) (g p)) ∧
  ∀ (l : ℤ) (m : ℕ) (x : E × H3ModPt), x ∈ N ×ˢ h3ConeDom V →
    h5JetEq m x (fun y => f y.1 l (y.2.1 0,y.2.1 1) y.2.2)
      (fun y => g y.1 l (y.2.1 0,y.2.1 1) y.2.2)

/-- A single comparison of two presentations. In the common coordinates
the vertical comparison is the identity in each direction. Arbitrary
normalized changes P, Q of the identifications act by the actual
module actions, including their two-sided inverses. -/
def H4OriginSideV6 {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (i j : H3JointVertexV5 (D × MPt)) (N : Set (D × MPt))
    (V L : Set H3ModQ) (r t : ℝ) (f : D → F1PhasePt → F1PhasePt)
    (A a : D → F1ZSym → F1ZSym) (U : D → F1ZSym) (T : D × MPt → OpModSec → OpModSec) : Prop :=
  let τ := h4OriginTwistV6 i U T
  let X := h1SymbolCone V
  let Y := h1SymbolCone L
  (∀ p ∈ N,
    let Z := i.f p '' h3Tube V r r
    let S := j.f p '' h3Tube L t t
    let act := h3OriginActionV6 i p
    let actJ := h3OriginActionV6 j p
    let mul := f1ZProd 0 0
    let adj := f1ZAdjoint 0
    H3OriginSemilinearV6 i p j p V L r r t t (f p.1) (A p.1) (T p) ∧
    H3OriginSemilinearV6 i p j p V L r r t t (f p.1) (a p.1) (τ p) ∧
    (∀ P, g5IsNormalizedUnitary Z P →
      (∀ d v, opModIsAnalytic d X v →
        opModIsAnalytic d X (act P v) ∧ opModIsAnalytic d X (act (adj P) v) ∧
        opModEqOn X (act (adj P) (act P v)) v ∧ opModEqOn X (act P (act (adj P) v)) v ∧
        ∀ m B, f1ZIsAnalytic m Z B →
          opModEqOn X (act P (act B v)) (act (g5Ad P m B) (act P v))) ∧
      (∀ v, opModIsAnalytic 0 X v → ∀ y ∈ X,
        opModPrincipal 0 (act P v) y.1 y.2 = opModPrincipal 0 v y.1 y.2)) ∧
    (∀ d v, opModIsAnalytic d Y v →
      opModEqOn X (T p v) (act (U p.1) (τ p v)) ∧
      (∀ h, opModIsAnalytic d X h → opModEqOn X (T p v) (act (U p.1) h) →
        opModEqOn X (τ p v) h) ∧
      ∀ P Q U', g5IsNormalizedUnitary Z P → g5IsNormalizedUnitary S Q →
        g5IsNormalizedUnitary Z U' → f1ZEqOn Z (mul U' (a p.1 Q)) (mul P (U p.1)) →
        opModEqOn X (act P (T p v)) (act U' (τ p (actJ Q v)))) ∧
    (∀ v, opModIsAnalytic 0 Y v → ∀ y ∈ X,
      opModPrincipal 0 (τ p v) y.1 y.2 = opModPrincipal 0 (T p v) y.1 y.2)) ∧
    ∀ d v, h4JointModuleFamilyV1 N L d v →
      h4JointModuleFamilyV1 N V d (fun p => τ p (v p)) ∧
      H4OriginModuleEquationV6 N V d (fun p => T p (v p))
        (fun p => h3OriginActionV6 i p (U p.1) (τ p (v p)))

end ProjectiveTwistorEinsteinGerms.Cards

end
