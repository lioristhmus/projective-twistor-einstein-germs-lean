module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_covariant_right_symbols_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On the distinguished momentum sector, every single homogeneous component
has a finite jet representative whose pure normal symbol is right covariant. -/
def T_h_5_pi_covariant_jet_representatives_v1 : Prop :=
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
  ∀ (q : F1PhasePt), q ∈ U → ∀ (e : ℤ) (k : ℕ) (f : F1PhasePt → ℂ),
    AnalyticOnNhd ℂ f U → f1IsHomog e U f →
      ∃ g : F1PhasePt → ℂ, h5PiCovariantRight U e (f1DropQ0 g) ∧ h5JetEq k q f g

end ProjectiveTwistorEinsteinGerms.Cards
end
