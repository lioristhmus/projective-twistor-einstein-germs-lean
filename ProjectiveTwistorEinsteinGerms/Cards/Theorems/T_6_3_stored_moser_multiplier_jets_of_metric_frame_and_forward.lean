module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology BigOperators

/-- Equal amplitude jets of the actual metric, radial frame, and stored
forward maps determine both stored contact multipliers through the same
order. The pulled-back Hilbert form is evaluated at the moving physical
endpoint using the spatial derivative of that very same forward map. -/
def T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward : Prop :=
  ∀ (N : ℕ), ∀ (P : GenerationPresentation), ∀ (i : K5Chart), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (F : ℂ → MetricField), ∀ (G : ℂ → MetricField), ∀ (D : GenerationDomains), ∀ (E : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (Z : ℂ → StoredRayTuple ℂ), ∀ (z : P9Pt), (z ∈ D.chart i) → (z ∈ E.chart i) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (g ε) (F ε) P.physicalChart) D (Y ε)) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (h ε) (G ε) P.physicalChart) E (Z ε)) → (let M := fun q : ℂ × P9Pt => storedMoser (Y q.1) i false q.2
    let H := fun q : ℂ × P9Pt => storedMoser (Z q.1) i false q.2
    let x := hitBase (P.physicalChart i) (M (0,z))
    AnalyticAt ℂ M (0,z) → AnalyticAt ℂ H (0,z) →
    (∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => M (ε,w)) = jetTruncVec N (fun ε => H (ε,w))) →
    (∀ a b, AnalyticAt ℂ (fun t : ℂ × Point => g t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => h t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => F t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => G t.1 t.2 a b) (0,x)) →
    (∀ᶠ x' in 𝓝 x, ∀ a b, jetTrunc N (fun t => g t x' a b) = jetTrunc N (fun t => h t x' a b) ∧
      jetTrunc N (fun t => F t x' a b) = jetTrunc N (fun t => G t x' a b)) →
    ∀ inv : Bool, jetTrunc N (fun ε => Y ε (.moserMultiplier i inv) z) =
      jetTrunc N (fun ε => Z ε (.moserMultiplier i inv) z))

end ProjectiveTwistorEinsteinGerms.Cards
