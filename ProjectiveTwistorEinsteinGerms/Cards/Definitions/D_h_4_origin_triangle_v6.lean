module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_gauge_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- One common triangle after fixing three comparisons. None of the
units on the edges is changed in passing to this smaller triangle. -/
structure H4OriginTriangleV6 {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (i j k : ι)
    (Ω : Set D) (W I L : Set F1PhasePt)
    (a b c : D → F1ZSym → F1ZSym) (U V R Ct : D → F1ZSym) : Prop where
  ij : H4OriginGaugeV6 Ω I W
    (fun p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j))
    (fun p => (O p).phiOp i j) a U
  jk : H4OriginGaugeV6 Ω L I
    (fun p => f1ContactSymplect ((O p).phiY j k) ((O p).cY j k))
    (fun p => (O p).phiOp j k) b V
  ik : H4OriginGaugeV6 Ω L W
    (fun p => f1ContactSymplect ((O p).phiY i k) ((O p).cY i k))
    (fun p => (O p).phiOp i k) c R
  source : ∀ p ∈ Ω, W ⊆ (O p).O3Op i j k ∧ L ⊆ (O p).UOp k
  old : f4FamilyIsAnalytic 0 Ω W (fun p => (O p).COp i j k)
  new : f4FamilyIsAnalytic 0 Ω W Ct
  adjoint : f4FamilyIsAnalytic 0 Ω W (fun p => f1ZAdjoint 0 (Ct p))
  units : ∀ p ∈ Ω, g5IsNormalizedUnitary W ((O p).COp i j k) ∧
    g5IsNormalizedUnitary W (Ct p) ∧ g5IsNormalizedUnitary W (a p (V p))
  descent : h912SymbolEquationV1 0 Ω W
    (fun p => f1ZProd 0 0 (f1ZProd 0 0 (U p) (a p (V p))) (Ct p))
    (fun p => f1ZProd 0 0 ((O p).COp i j k) (R p))
  adjointDescent : h912SymbolEquationV1 0 Ω W
    (fun p => f1ZAdjoint 0 (f1ZProd 0 0 (f1ZProd 0 0 (U p) (a p (V p))) (Ct p)))
    (fun p => f1ZAdjoint 0 (f1ZProd 0 0 ((O p).COp i j k) (R p)))
  law : ∀ p ∈ Ω,
    let h := f1ContactSymplect ((O p).phiY i k) ((O p).cY i k)
    let triangle := fun (A B C : F1ZSym → F1ZSym) (T : F1ZSym) =>
      ∀ Z F, IsOpen Z → f1IsConic Z → Z ⊆ L →
        IsOpen F → f1IsConic F → F ⊆ W → MapsTo h F Z →
        ∀ m P, f1ZIsAnalytic m Z P → f1ZEqOn F (A (B P)) (g5Ad T m (C P))
    triangle ((O p).phiOp i j) ((O p).phiOp j k) ((O p).phiOp i k) ((O p).COp i j k) ∧
    triangle (a p) (b p) (c p) (Ct p) ∧
    ∀ J, g5IsNormalizedUnitary W J → triangle (a p) (b p) (c p) J →
      f1ZEqOn W J (Ct p)

end ProjectiveTwistorEinsteinGerms.Cards

end
