module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_shared_ray_clock_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped BigOperators

/-- Potential along the polynomialized ray of the original trial readout. -/
def h5TrialRayPolynomialPotential (N : ℕ) (R : SourceStageReadout) (i : K5Chart)
    (ε : ℂ) (z : P9Pt) (t : ℂ) : ℂ :=
  (1/2 : ℂ) * ∑ a : Index, ∑ b : Index,
    generationRicci (R.lift.auxMetric ε) (h5TrialRayPolynomial N R i ε z t) a b *
      deriv (h5TrialRayPolynomial N R i ε z) t a *
      deriv (h5TrialRayPolynomial N R i ε z) t b

/-- The actual fundamental matrix's retained amplitude coefficients, with
the ray label and optical time both allowed to vary. -/
def h5TrialFundamentalPolynomial (N : ℕ) (R : SourceStageReadout) (i : K5Chart)
    (ε : ℂ) (t : ℂ) (z : P9Pt) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => ∑ n ∈ Finset.range (N+2),
    ampTaylorCoeff (fun e => R.lift.fundamental e i t z a b) n * ε^n

end ProjectiveTwistorEinsteinGerms.Cards

end
