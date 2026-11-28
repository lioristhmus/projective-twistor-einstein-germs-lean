module

public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

def T_3_2_formal_metric_polynomial_truncation : Prop :=
  ∀ g : FormalNormalMetric.Metric ℂ, FormalNormalMetric.IsMarkedMetric g → ∀ N : ℕ,
    ∃ P : ActualMarkedMetricTaylor.MetricField,
    ∃ hP : ∀ i j, AnalyticAt ℂ (fun x => P x i j) 0,
      (∀ x i j, P x i j = P x j i) ∧ P 0 = metric ∧
      FormalFiniteMetricPrefix.MetricAgree N g (ActualMarkedMetricTaylor.matrixTaylor P hP)

end ProjectiveTwistorEinsteinGerms.Cards
