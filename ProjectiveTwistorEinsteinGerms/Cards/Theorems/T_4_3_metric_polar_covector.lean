module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent
/-- Bundle the actual symmetric metric as a continuous bilinear form
and retain the nonzero polar of each nonzero vector. -/
def T_4_3_metric_polar_covector : Prop :=
  ∀ m : Matrix Index Index ℂ, (∀ i j, m i j = m j i) → m.det ≠ 0 →
    ∃ M : MPt →L[ℂ] (MPt →L[ℂ] ℂ), (∀ v w, M v w = metricPair m v w) ∧
      (∀ v w, M v w = M w v) ∧ ∀ v, v ≠ 0 → M v ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
