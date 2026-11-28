module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators

/-- (Universe `Type`, i.e. level 0, version of the card `T_6_3_analytic_at_actual_hilbert_form_joint`.) The Hilbert form is jointly holomorphic in the original parameters and
the hit coordinates provided the actual metric and radial frame are jointly
holomorphic at the corresponding point. -/
def T_6_3_analytic_at_actual_hilbert_form_joint_type0 : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ {ι : Type}, ∀ (e : ι ≃ Bool × Bool), ∀ (i : ι), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (v : U × P9Pt), (∀ p q, AnalyticAt ℂ (fun w : U × Point => g w.1 w.2 p q)
      (v.1, hitBase (e i) v.2)) → (∀ p q, AnalyticAt ℂ (fun w : U × Point => F w.1 w.2 p q)
      (v.1, hitBase (e i) v.2)) → AnalyticAt ℂ (fun w : U × P9Pt => hilbertForm (g w.1) (F w.1) e i w.2) v

end ProjectiveTwistorEinsteinGerms.Cards
