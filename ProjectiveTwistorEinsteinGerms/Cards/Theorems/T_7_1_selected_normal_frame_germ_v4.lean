module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Joint representatives of the actual marked exponential and radial frame
germs, for arbitrary pointwise normalizations of a joint metric germ. -/
def T_7_1_selected_normal_frame_germ_v4 : Prop :=
  ∀ {k : ℕ} (p : GenerationParam k) (g h : GenerationParam k → MetricField)
    (l : GenerationParam k → ℂ) (ρ : GenerationParam k → ℝ)
    (E : GenerationParam k → Point → Matrix Index Index ℂ)
    (χ : GenerationParam k → Point → Point),
    (∀ i j, AnalyticAt ℂ (fun t : GenerationParam k × MPt => g t.1 t.2 i j) (p,0)) →
    (∀ᶠ t : GenerationParam k × MPt in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) →
    (∀ᶠ q in 𝓝 p, g q 0 = FixedTangent.metric ∧ IsMarkedNormalEinsteinOn (l q) (h q) (ρ q) ∧
      IsRadialFrameOn (h q) (ρ q) (E q) ∧ IsFixedMarkIsometryVia (χ q) (h q) (g q)) →
    ∃ (X : GenerationParam k × MPt → MPt)
      (M : GenerationParam k × MPt → Matrix Index Index ℂ),
      AnalyticAt ℂ X (p,0) ∧ (∀ i j, AnalyticAt ℂ (fun y => M y i j) (p,0)) ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), X (q,x) = χ q x ∧ M (q,x) =
        ActualNonlinearMetricPullback.jacobian (χ q) x * E q x

end ProjectiveTwistorEinsteinGerms.Cards
