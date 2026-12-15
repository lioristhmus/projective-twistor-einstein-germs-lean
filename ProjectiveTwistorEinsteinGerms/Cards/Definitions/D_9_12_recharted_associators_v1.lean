module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The original symplectic phase. It points from chart i to chart j. -/
def h912OldPhaseV1 (Q : E → IndependentOperatorTuple ι) (i j : ι) (p : E) :=
  f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)

/-- The operator of the very same original transition, from j to i. -/
def h912OldOpV1 (Q : E → IndependentOperatorTuple ι) (i j : ι) (p : E) :=
  (Q p).phiOp i j

/-- A known original associator and adjoint on a literal triple. -/
structure h912OriginalAssociatorV1 (B : Set E) (W : Set F1PhasePt)
    (Q : E → IndependentOperatorTuple ι) (i j l : ι) : Prop where
  triple : ∀ p ∈ B, W ⊆ (Q p).O3Op i j l
  symbol : f4FamilyIsAnalytic 0 B W (fun p => (Q p).COp i j l)
  adjoint : f4FamilyIsAnalytic 0 B W (fun p => f1ZAdjoint 0 ((Q p).COp i j l))

/-- Transport of an associator by the indicated quantizer, including
the actual adjoint and both inverse laws in every mixed finite jet. -/
structure h912RechartedAssociatorV1 (Ω : Set E) (Z : Set F1PhasePt)
    (k : E → F1ZSym → F1ZSym) (C : E → F1ZSym) : Prop where
  symbol : f4FamilyIsAnalytic 0 Ω Z (fun p => k p (C p))
  normalized : ∀ p ∈ Ω, g5IsNormalizedUnitary Z (k p (C p))
  adjoint : h912SymbolEquationV1 0 Ω Z
    (fun p => k p (f1ZAdjoint 0 (C p))) (fun p => f1ZAdjoint 0 (k p (C p)))
  left : h912SymbolEquationV1 0 Ω Z
    (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (k p (C p))) (k p (C p))) (fun _ => f1ZOne)
  right : h912SymbolEquationV1 0 Ω Z
    (fun p => f1ZProd 0 0 (k p (C p)) (f1ZAdjoint 0 (k p (C p)))) (fun _ => f1ZOne)

/-- In transported coordinates the comparison units are one. Keep both
associators in the second equation of J.6. The triangle action applies
even to a symbol given only on a smaller conic source. -/
structure h912RechartedTriangleLawsV1 (Ω : Set E) (T Z : Set F1PhasePt)
    (Ψ : E → F1PhasePt → F1PhasePt)
    (a b c k : E → F1ZSym → F1ZSym) (C : E → F1ZSym) : Prop where
  associator : h912RechartedAssociatorV1 Ω Z k C
  comparison : h912SymbolEquationV1 0 Ω Z
    (fun p => f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (a p f1ZOne)) (k p (C p)))
    (fun p => f1ZProd 0 0 (k p (C p)) f1ZOne)
  sections : ∀ p ∈ Ω, ∀ V U, IsOpen V → f1IsConic V → V ⊆ T →
    IsOpen U → f1IsConic U → U ⊆ Z → MapsTo (Ψ p) U V →
    ∀ m P, f1ZIsAnalytic m V P →
      f1ZEqOn U (a p (b p P))
        (f1ZProd m 0 (f1ZProd 0 m (k p (C p)) (c p P)) (f1ZAdjoint 0 (k p (C p))))
  families : ∀ Δ V U, IsOpen Δ → Δ ⊆ Ω → IsOpen V → f1IsConic V → V ⊆ T →
    IsOpen U → f1IsConic U → U ⊆ Z → (∀ p ∈ Δ, MapsTo (Ψ p) U V) →
    ∀ m P, f4FamilyIsAnalytic m Δ V P →
      h912SymbolEquationV1 m Δ U (fun p => a p (b p (P p)))
        (fun p => f1ZProd m 0 (f1ZProd 0 m (k p (C p)) (c p (P p)))
          (f1ZAdjoint 0 (k p (C p))))

end ProjectiveTwistorEinsteinGerms.Cards
end
