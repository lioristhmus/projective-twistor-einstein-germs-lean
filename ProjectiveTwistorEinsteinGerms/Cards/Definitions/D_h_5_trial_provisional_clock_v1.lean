module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_d9_executed_finite_trial_v1

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The genuine pair of adapted Cauchy columns on the same trial ray used
by D.9, with the companion zero at the source cut. -/
def h5TrialClockColumns (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart)
    (z : P9Pt) (t : ℂ) : P57Matrix ℂ :=
  L.fundamental ε i t z * p57Frame (h5TrialState L ε i z)

/-- The relative time read from the pair on the locus with nonzero first
entry. Overlap compatibility is measured with the original D.9 columns. -/
def h5TrialProvisionalClock (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart)
    (z : P9Pt) (t : ℂ) : ℂ :=
  h5TrialClockColumns L ε i z t 0 1 / h5TrialClockColumns L ε i z t 0 0

end ProjectiveTwistorEinsteinGerms.Cards
end
