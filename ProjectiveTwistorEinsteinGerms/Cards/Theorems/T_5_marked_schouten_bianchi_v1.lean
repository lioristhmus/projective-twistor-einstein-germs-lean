module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- The contracted Schouten Bianchi identity `MarkedTrial.SchoutenBianchi g` holds off-shell
for every symmetric invertible finite trial metric `g` over `A_{N+1}`. -/
def T_5_marked_schouten_bianchi_v1 : Prop :=
  ∀ {N : ℕ} (g : MarkedTrial.Metric N),
    (∀ i j, g i j = g j i) → IsUnit g.det → MarkedTrial.SchoutenBianchi g

end ProjectiveTwistorEinsteinGerms.Cards
