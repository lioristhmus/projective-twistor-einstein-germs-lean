module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_reference_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The mixed derivative whose divided powers occur in the F.1 normal adjoint. -/
def h5AdjMix (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, f1DY i (f1DP i f) q

/-- The conic domain where the π reference takes values in a given source domain. -/
def h5PiAdjDom (U : Set F1PhasePt) : Set F1PhasePt :=
  {q | q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U}

/-- A power of the target angle multiplying the pullback of one homogeneous symbol. -/
def h5PiAdjPull (j : ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => q.1 2 ^ j * f (h5PiRefPhase q)

end ProjectiveTwistorEinsteinGerms.Cards
end
