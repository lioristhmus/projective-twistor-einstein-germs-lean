module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- H.4 on every matched conic triple. Choose the three new local
quantizers from the contact atlas first. For any old algebroid admitting
normalized double comparisons, recover the associator of the new charts.
The formula gives descent in every order, and includes joint estimates
and jets for both products. F.8 uniqueness on the direct overlap shows
that every other normalized implementation for the new operators gives
this very associator. No target associator or module comparison is input. -/
def T_h_4_origin_associator_v6 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {W I L : Set F1PhasePt}
    {f g h : E → F1PhasePt → F1PhasePt}
    {a b c : E → F1ZSym → F1ZSym},
    h912ForwardEdgeV1 Ω I W f a → h912ForwardEdgeV1 Ω L I g b →
    h912ForwardEdgeV1 Ω L W h c →
    (∀ p ∈ Ω, ∀ z ∈ W, g p (f p z) = h p z) →
    ∀ (A B C : E → F1ZSym → F1ZSym) (U V R K : E → F1ZSym),
    let prod := f1ZProd 0 0
    let M := fun p => prod (U p) (a p (V p))
    let Y := fun p => prod (K p) (R p)
    let Ct := fun p => prod (f1ZAdjoint 0 (M p)) (Y p)
    let X := fun p => prod (M p) (Ct p)
    let triangle := fun p (A B C : F1ZSym → F1ZSym) (D : F1ZSym) =>
      ∀ Z F, IsOpen Z → f1IsConic Z → Z ⊆ L →
        IsOpen F → f1IsConic F → F ⊆ W → MapsTo (h p) F Z →
        ∀ m P, f1ZIsAnalytic m Z P → f1ZEqOn F (A (B P)) (g5Ad D m (C P))
    h912GaugeLawV1 Ω I W f A a U → h912GaugeLawV1 Ω L I g B b V →
    h912GaugeLawV1 Ω L W h C c R →
    f4FamilyIsAnalytic 0 Ω W U → f4FamilyIsAnalytic 0 Ω I V →
    f4FamilyIsAnalytic 0 Ω W R → f4FamilyIsAnalytic 0 Ω W K →
    (∀ p ∈ Ω, g5IsNormalizedUnitary W (U p) ∧ g5IsNormalizedUnitary I (V p) ∧
      g5IsNormalizedUnitary W (R p) ∧ g5IsNormalizedUnitary W (K p) ∧
      triangle p (A p) (B p) (C p) (K p)) →
    (∀ p ∈ Ω, g5IsNormalizedUnitary W (M p) ∧ g5IsNormalizedUnitary W (Ct p) ∧
      g5IsNormalizedUnitary W (X p) ∧ g5IsNormalizedUnitary W (Y p) ∧
      triangle p (a p) (b p) (c p) (Ct p)) ∧
    f4FamilyIsAnalytic 0 Ω W Ct ∧
    f4FamilyIsAnalytic 0 Ω W (fun p => f1ZAdjoint 0 (Ct p)) ∧
    h912SymbolEquationV1 0 Ω W X Y ∧
    h912SymbolEquationV1 0 Ω W (fun p => f1ZAdjoint 0 (X p)) (fun p => f1ZAdjoint 0 (Y p)) ∧
    ∀ p ∈ Ω,
      (∀ Q, g5IsNormalizedUnitary W Q →
        (∀ Z, IsOpen Z → f1IsConic Z → Z ⊆ L → MapsTo (h p) W Z →
          ∀ P, f1ZIsAnalytic 0 Z P → f1ZEqOn W (C p P) (g5Ad Q 0 (c p P))) →
        f1ZEqOn W Q (R p)) →
      ∀ J, g5IsNormalizedUnitary W J → triangle p (a p) (b p) (c p) J →
        f1ZEqOn W (prod (M p) J) (Y p) ∧ f1ZEqOn W J (Ct p)

end ProjectiveTwistorEinsteinGerms.Cards

end
