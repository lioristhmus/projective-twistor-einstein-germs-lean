module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Set Filter
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)

/-- Recover the real trajectory and its chart equations from the same
local path and multiplier already constructed at the physical endpoint. -/
def T_6_3_actual_moser_patch_from_marked_metric : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ [CompleteSpace U], ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (p : U), ∀ (z : P9Pt), (CompactModelSky z) → ∀ {Λ : ℂ}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, (IsMarkedNormalEinsteinOn Λ (g p) ρ) → (0 < R) → (IsRadialFrameOn (g p) R (F p)) → (∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0)) → (∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) → ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q moserFinalTime)
      AnalyticAt ℂ Φ (p,z) ∧ AnalyticAt ℂ M (p,z) ∧ AnalyticAt ℂ m (p,z) ∧
      Φ (p,z) = ContinuousMap.const Segment z ∧ M (p,z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p,w)) z = fderiv ℂ generationFlatToPhysical z ∧
      ∀ᶠ q in 𝓝 (p,z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
        actualMoserPullback P i g F M m q

end ProjectiveTwistorEinsteinGerms.Cards
