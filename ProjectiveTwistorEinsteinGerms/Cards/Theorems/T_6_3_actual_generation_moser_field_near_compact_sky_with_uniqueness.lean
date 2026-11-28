module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter PrescribedMoserField
open scoped Topology BigOperators
local notation "ChartCovector" => (P9Pt →L[ℂ] ℂ)

/-- Actual Hilbert data give the prescribed field, jointly holomorphic with
the input parameters, complexified homotopy time and chart point. Its spatial
first jet vanishes at the compact central sky for every path time. -/
def T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (p : U), ∀ (t : ℂ), ∀ (z : P9Pt), (CompactModelSky z) → ∀ {Λ : ℂ}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, (IsMarkedNormalEinsteinOn Λ (g p) ρ) → (0 < R) → (IsRadialFrameOn (g p) R (F p)) → (∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0)) → (∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) → (AnalyticAt ℂ (actualGenerationMoserField P i g F) (p,t,z) ∧
      (∀ᶠ v in 𝓝 (p,t,z), let gap := actualHilbertGap P (g v.1) (F v.1) i
        let form := generationMoserPathForm gap v.2.1
        let y := actualGenerationMoserField P i g F v
        form v.2.2 y = 0 ∧ ∀ w, form v.2.2 w = 0 →
          formDeriv form v.2.2 y w = -gap v.2.2 w) ∧
      actualGenerationMoserField P i g F (p,t,z) = 0 ∧
      HasFDerivAt (fun w => actualGenerationMoserField P i g F (p,t,w)) (0 : P9Pt →L[ℂ] P9Pt) z) ∧
      ∀ᶠ v in 𝓝 (p,t,z), ∀ y,
        y = actualGenerationMoserField P i g F v ↔ actualMoserHorizontal P i g F v y

end ProjectiveTwistorEinsteinGerms.Cards
