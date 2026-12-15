module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_mixed_chain_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Actual mixed derivative chain rule for the π reference cotangent lift.
The order d is before the pullback and its multiplication by ζ^j. -/
def T_h_5_pi_adjoint_mixed_chain_v1 : Prop :=
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U →
  ∀ (d : ℤ) (f : F1PhasePt → ℂ),
    AnalyticOnNhd ℂ f U → f1IsHomog d U f →
    (∀ i : Fin 3, AnalyticOnNhd ℂ (f1DP i f) U ∧ f1IsHomog (d-1) U (f1DP i f)) ∧
    (AnalyticOnNhd ℂ (h5AdjMix f) U ∧ f1IsHomog (d-1) U (h5AdjMix f)) ∧
    (Set.EqOn (h5AdjMix (f1DP 2 f)) (f1DP 2 (h5AdjMix f)) U) ∧
    ∀ j : ℕ, Set.EqOn (h5AdjMix (h5PiAdjPull j f))
      (fun q => h5PiAdjPull j (h5AdjMix f) q -
        (2*((d : ℂ)+1)+(j : ℂ)) * h5PiAdjPull (j+1) (f1DP 2 f) q) (h5PiAdjDom U)

end ProjectiveTwistorEinsteinGerms.Cards
end
