module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_h1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The positive connecting isomorphism for every fixed four-chart cover of
radius R > 1 and weight m = n+2. Its inverse takes the actual difference of
the double primitives in the four marked null directions. -/
def T_5_weighted_h1_equiv : Prop :=
  ∀ (R : ℝ) (n : ℕ), 1 < R →
    ∃ E : WWeightedH1 R (n+2) ≃ₗ[ℂ] D5Q (n+2),
      (∀ (r : wKernelCocycles R (n+2)) (A : d5SymTF n) (u : WChart0),
        WConnects R (n+2) r A u → E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
      ∀ A : d5SymTF n,
        let u : WChart0 := fun s z =>
          wRayI2 (wPivot s) (wNullFrame s z) (wTensorValue A (wNullFrame s z))
        ∃ hr : WKernelZ1 R (n+2) (wDelta u),
          E.symm (Submodule.Quotient.mk A) =
            Submodule.Quotient.mk (⟨wDelta u,hr⟩ : wKernelCocycles R (n+2))

end ProjectiveTwistorEinsteinGerms.Cards
