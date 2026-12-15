module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology BigOperators Classical Nat
/-- The exact two coherent products from one actual relative four-letter operator word. -/
def T_h_4c2d_actual_relative_quad_coherence_v1 : Prop :=
  ∀ (E κ : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set E) (U Vb Vc Vd : Set F1PhasePt) (a b c d : κ)
    (opWordMap : κ → κ → E → F1ZSym → F1ZSym)
    (phaseWordMap : κ → κ → E → F1PhasePt → F1PhasePt)
    (COp : κ → κ → κ → E → F1ZSym),
    let word := fun p X => opWordMap a b p (opWordMap b c p (opWordMap c d p (opWordMap d a p X)))
    IsOpen Ω → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    (∀ p ∈ Ω, f1IsSheafLocalOpMap U U (word p) id) →
    (∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω U (fun p => word p (f1ZCoordY i))) →
    (∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i)) →
    (∀ p ∈ Ω,
      let h := fun i j => opWordMap i j p
      let C := fun i j k => COp i j k p
      let N := fun W (Q : F1ZSym) =>
        f1ZIsAnalytic 0 W Q ∧ f1FirstUnitClass W Q ∧
          f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 Q) Q) f1ZOne
      Set.MapsTo (phaseWordMap a b p) U Vb ∧
      f1IsLocalOpMap U Vd (h d a) (fun A q => A (phaseWordMap d a p q)) ∧
      f1IsLocalOpMap Vd Vc (h c d) (fun A q => A (phaseWordMap c d p q)) ∧
      f1IsLocalOpMap Vd Vb (h b d) (fun A q => A (phaseWordMap b d p q)) ∧
      f1IsLocalOpMap Vb U (h a b) (fun A q => A (phaseWordMap a b p q)) ∧
      (∀ X, f1ZIsAnalytic 0 U X → f1ZEqOn U (h a d (h d a X)) X) ∧
      N U (C a b c) ∧ N U (C a c d) ∧ N U (C a b d) ∧ N Vb (C b c d) ∧
      (∀ A, f1ZIsAnalytic 0 Vc A →
        f1ZEqOn U (h a b (h b c A)) (f1ZProd 0 0 (f1ZProd 0 0 (C a b c) (h a c A)) (f1ZAdjoint 0 (C a b c)))) ∧
      (∀ A, f1ZIsAnalytic 0 Vd A →
        f1ZEqOn U (h a c (h c d A)) (f1ZProd 0 0 (f1ZProd 0 0 (C a c d) (h a d A)) (f1ZAdjoint 0 (C a c d)))) ∧
      (∀ A, f1ZIsAnalytic 0 Vd A →
        f1ZEqOn Vb (h b c (h c d A)) (f1ZProd 0 0 (f1ZProd 0 0 (C b c d) (h b d A)) (f1ZAdjoint 0 (C b c d)))) ∧
      (∀ A, f1ZIsAnalytic 0 Vd A →
        f1ZEqOn U (h a b (h b d A)) (f1ZProd 0 0 (f1ZProd 0 0 (C a b d) (h a d A)) (f1ZAdjoint 0 (C a b d))))) →
    ∀ p ∈ Ω, f1ZEqOn U
      (f1ZProd 0 0 (COp a b c p) (COp a c d p))
      (f1ZProd 0 0 (opWordMap a b p (COp b c d p)) (COp a b d p))

end ProjectiveTwistorEinsteinGerms.Cards
end
