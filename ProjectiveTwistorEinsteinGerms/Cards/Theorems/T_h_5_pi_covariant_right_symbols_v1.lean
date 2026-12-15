module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_covariant_right_symbols_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_base_functions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_laurent_kernel_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Right covariance for the original base functions, momentum and inverse
momentum generators, with closure under F.1 composition and addition. -/
def T_h_5_pi_covariant_right_symbols_v1 : Prop :=
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
  (∀ b : F1Coord → ℂ, AnalyticOnNhd ℂ (fun q : F1PhasePt => b q.1) U →
    h5PiCovariantRight U 0 (h5BaseSymbol b)) ∧
  (∀ i : Fin 3, h5PiCovariantRight U 1 (h5MomentumSymbol i)) ∧
  h5PiCovariantRight U (-1) (h5LaurentSymbol false (-1)) ∧
  (∀ a b P Q, h5PiCovariantRight U a P → h5PiCovariantRight U b Q →
    h5PiCovariantRight U (a+b) (f1DropProd P Q)) ∧
  (∀ n P Q, h5PiCovariantRight U n P → h5PiCovariantRight U n Q →
    h5PiCovariantRight U n (P+Q))

end ProjectiveTwistorEinsteinGerms.Cards
end
