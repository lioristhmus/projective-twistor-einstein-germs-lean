module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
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
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter
open scoped Topology

/-- The two stored tuples need only obey the prescribed equation. Their
unrecorded flows need no amplitude regularity. Uniqueness identifies their
physical endpoints with the actual trajectories before taking any jet. -/
def T_6_3_stored_moser_forward_jets_of_constructed_endpoints : Prop :=
  ∀ (N : ℕ), ∀ (P : GenerationPresentation), ∀ (i : K5Chart), ∀ (z : P9Pt), (CompactModelSky z) → ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (G : ℂ → Point → Matrix Index Index ℂ), ∀ (D : GenerationDomains), ∀ (E : GenerationDomains), (HasCommonSkyBuffer D) → (HasCommonSkyBuffer E) → ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (Z : ℂ → StoredRayTuple ℂ), (∀ᶠ ε in 𝓝 (0:ℂ),
      IsPrescribedMoser P (hilbertForm (g ε) (F ε) P.physicalChart) D (Y ε) ∧
      IsPrescribedMoser P (hilbertForm (h ε) (G ε) P.physicalChart) E (Z ε)) → ∀ (Φ : ℂ × P9Pt → C(Segment,P9Pt)), ∀ (Ψ : ℂ × P9Pt → C(Segment,P9Pt)), ∀ (m : ℂ × P9Pt → ℂ), ∀ (n : ℂ × P9Pt → ℂ), (∀ᶠ q in 𝓝 ((0:ℂ),z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
      ActualMoserPathData P i h G q (Ψ q) (n q)) → (∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => P.toPhysical i (Φ (ε,x) moserFinalTime)) =
      jetTruncVec N (fun ε => P.toPhysical i (Ψ (ε,x) moserFinalTime))) → ∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => storedMoser (Y ε) i false x) =
      jetTruncVec N (fun ε => storedMoser (Z ε) i false x)

end ProjectiveTwistorEinsteinGerms.Cards
