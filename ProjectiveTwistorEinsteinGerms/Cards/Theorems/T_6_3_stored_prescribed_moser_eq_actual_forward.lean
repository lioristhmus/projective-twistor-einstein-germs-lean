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
open scoped Topology

/-- The stored forward Moser map is the physical endpoint of the actual
initialized flow whenever the stored prescription uses the same Hilbert
form. The stored trajectories need only the real equations in their
prescription. -/
def T_6_3_stored_prescribed_moser_eq_actual_forward : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (P : GenerationPresentation), ∀ (i : K5Chart), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (q : U × P9Pt), ∀ (Φ : C(Segment, P9Pt)), ∀ (m : ℂ), (ActualMoserPathData P i g F q Φ m) → ∀ (α : K5Chart → P9Pt → P9Pt →L[ℂ] ℂ), ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), (IsPrescribedMoser P α D Y) → (q.2 ∈ D.chart i) → (α i = hilbertForm (g q.1) (F q.1) P.physicalChart i) → storedMoser Y i false q.2 = P.toPhysical i (Φ moserFinalTime)

end ProjectiveTwistorEinsteinGerms.Cards
