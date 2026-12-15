module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.4, lines 4727–4758. Two choices of quantization on different
parents over the same original arrow and phase. On every common product
the unique change from b to a is U* V. Its products agree for three
choices, and the first-unit logarithm for all three arrows is the
original classical pullback. The two twists of the same moving section
agree through this change on every common tube, including all mixed jets.
No new choice of the old transition or of the cochain is made. -/
def T_h_4_origin_refinement_v6 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {Ω Δ : Set D} {S W S' W' : Set F1PhasePt} {f : D → F1PhasePt → F1PhasePt}
    {A a b : D → F1ZSym → F1ZSym} {U V : D → F1ZSym},
    H4OriginGaugeV6 Ω S W f A a U → H4OriginGaugeV6 Δ S' W' f A b V →
    ∀ (L : Set D) (X Y : Set F1PhasePt),
    IsOpen L → L ⊆ Ω ∩ Δ →
    IsOpen X → f1IsConic X → X ⊆ S ∩ S' →
    IsOpen Y → f1IsConic Y → Y ⊆ W ∩ W' → (∀ p ∈ L, MapsTo (f p) Y X) →
    let mul := f1ZProd 0 0
    let adj := f1ZAdjoint 0
    let R := fun p => mul (adj (U p)) (V p)
    H4OriginGaugeV6 L X Y f a b R ∧
    h912SymbolEquationV1 0 L Y (fun p => mul (U p) (R p)) V ∧
    (∀ H : D → F1ZSym, f4FamilyIsAnalytic 0 L Y H →
      h912SymbolEquationV1 0 L Y (fun p => mul (R p) (mul (adj (V p)) (H p)))
        (fun p => mul (adj (U p)) (H p))) ∧
    (∀ p ∈ L, ∀ Z, IsOpen Z → f1IsConic Z → Z ⊆ Y →
      (∀ Q, f1FirstUnitClass Z Q →
        f1ModFNeg2 Z (g5Ad (U p) 0 Q) Q ∧ f1ModFNeg2 Z (g5Ad (V p) 0 Q) Q ∧
        f1ModFNeg2 Z (g5Ad (R p) 0 Q) Q) ∧
      ∀ I, IsOpen I → f1IsConic I → I ⊆ X → MapsTo (f p) Z I →
      ∀ P, f1ZIsAnalytic 0 I P → f1FirstUnitClass I P →
        f1FirstUnitClass Z (A p P) ∧ f1FirstUnitClass Z (a p P) ∧
        f1FirstUnitClass Z (b p P) ∧
        ∀ q ∈ Z, f1UnitLog (A p P) q = f1UnitLog P (f p q) ∧
          f1UnitLog (a p P) q = f1UnitLog (A p P) q ∧
          f1UnitLog (b p P) q = f1UnitLog (A p P) q) ∧
    ∀ (i : H3JointVertexV5 (D × MPt)) (N : Set (D × MPt)) (B : Set H3ModQ)
      (r : ℝ) (T : D × MPt → OpModSec → OpModSec),
      H3OriginActionLawsV6 i → IsOpen i.old → f1IsConic i.old →
      IsOpen N → (∀ p ∈ N, p.1 ∈ L) → N ⊆ i.W →
      IsOpen B → 0 < r → h3Tube B r r ⊆ h3Tube i.V i.z i.θ →
      (∀ p ∈ N, MapsTo (i.f p) (h3Tube B r r) (Y ∩ i.old)) →
      ∀ (d : ℤ) (v : D × MPt → OpModSec),
        h4JointModuleFamilyV1 N B d (fun p => T p (v p)) →
        H4OriginModuleEquationV6 N B d (fun p => h4OriginTwistV6 i U T p (v p))
          (fun p => h3OriginActionV6 i p (R p.1) (h4OriginTwistV6 i V T p (v p)))

end ProjectiveTwistorEinsteinGerms.Cards
end
