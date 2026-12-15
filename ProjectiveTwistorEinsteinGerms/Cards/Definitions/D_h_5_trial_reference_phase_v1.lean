module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cotangent lift of the unprimed normalization change, in source coordinates. -/
def h5KappaRefPhase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 1, q.1 0, q.1 2], ![q.2 1, q.2 0, q.2 2])

/-- Cotangent lift of the primed normalization change on the open set ζ ≠ 0. -/
def h5PiRefPhase (q : F1PhasePt) : F1PhasePt :=
  let ζ := q.1 2
  (![q.1 0 / ζ, q.1 1 / ζ, ζ⁻¹],
    ![ζ * q.2 0, ζ * q.2 1, -ζ * (q.1 0 * q.2 0 + q.1 1 * q.2 1 + ζ * q.2 2)])

/-- Source-to-target point map underlying the reference symbol pullback.
For the comparison of operators from j to i, precompose the symbol by this map
from phase chart i to phase chart j. -/
def h5TrialRefPhase (i j : K5Chart) (q : F1PhasePt) : F1PhasePt :=
  let q' := if i.2 = j.2 then q else h5KappaRefPhase q
  if i.1 = j.1 then q' else h5PiRefPhase q'

end ProjectiveTwistorEinsteinGerms.Cards
end
