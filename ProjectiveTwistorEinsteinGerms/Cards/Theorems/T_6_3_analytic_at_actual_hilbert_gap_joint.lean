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

/-- Joint analyticity of the actual, signed Hilbert gap in the fixed model
chart, with exactly the parameterized metric and frame supplied as inputs. -/
def T_6_3_analytic_at_actual_hilbert_gap_joint : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (P : GenerationPresentation), ∀ (i : K5Chart), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (v : U × P9Pt), (AnalyticAt ℂ (P.toPhysical i) v.2) → (∀ p q, AnalyticAt ℂ (fun w : U × Point => g w.1 w.2 p q)
      (v.1, hitBase (P.physicalChart i) (P.toPhysical i v.2))) → (∀ p q, AnalyticAt ℂ (fun w : U × Point => F w.1 w.2 p q)
      (v.1, hitBase (P.physicalChart i) (P.toPhysical i v.2))) → AnalyticAt ℂ (fun w : U × P9Pt => actualHilbertGap P (g w.1) (F w.1) i w.2) v

end ProjectiveTwistorEinsteinGerms.Cards
