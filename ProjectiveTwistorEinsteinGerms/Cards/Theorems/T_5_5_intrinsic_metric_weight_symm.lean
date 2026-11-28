module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_geometry

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (Theorems 5.5, 6.3): for a jointly holomorphic, invertible and nearby-symmetric
metric family, the stored Schouten weight of its finite stage is symmetric. -/
def T_5_5_intrinsic_metric_weight_symm : Prop :=
  ∀ (N d : ℕ) (M : MarkedTrial.MetricFamily), MarkedTrial.JointMetric M →
    (M (0,0)).det ≠ 0 → (∀ᶠ p in 𝓝 (0,0), ∀ i j, M p i j = M p j i) → ∀ (a b : Index),
    (let g : MarkedTrial.Metric N := Matrix.of fun i j => MarkedTrial.finiteTaylor N (fun p => M p i j)
     MarkedTrial.trialWeight d g a b = MarkedTrial.trialWeight d g b a)

end ProjectiveTwistorEinsteinGerms.Cards
