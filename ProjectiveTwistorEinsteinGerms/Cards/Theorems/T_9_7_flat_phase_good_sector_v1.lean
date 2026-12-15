module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- A conic reference lift with nonzero input and output scales lies on
the actual flat chart overlap, so its changing direction denominators
are nonzero. It is continuous there and respects momentum scaling. -/
def T_9_7_flat_phase_good_sector_v1 : Prop :=
  let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
  (∀ U : Set P9Pt, IsOpen U → IsOpen (tube U) ∧ f1IsConic (tube U)) ∧
  (∀ i j q (c : ℂ), c ≠ 0 →
    A₀ i j (q.1, c • q.2) = ((A₀ i j q).1, c • (A₀ i j q).2)) ∧
  ∀ i j q, q ∈ f1ConicSector → A₀ i j q ∈ f1ConicSector →
    f1PhaseToContact q ∈ k5Overlap i j ∧ ContinuousAt (A₀ i j) q

end ProjectiveTwistorEinsteinGerms.Cards

end
