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

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter
open scoped Topology Interval

/-- The actual §6.2 endpoint and contact multiplier on a joint germ of
parameters and initial points. Both arise from the same initialized
trajectory in the fixed signed Hilbert frame. -/
def T_6_3_actual_moser_contact_multiplier_from_marked_metric : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ [CompleteSpace U], ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (p : U), ∀ (z : P9Pt), (CompactModelSky z) → ∀ {Λ : ℂ}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, (IsMarkedNormalEinsteinOn Λ (g p) ρ) → (0 < R) → (IsRadialFrameOn (g p) R (F p)) → (∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0)) → (∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) → (let initial : Segment := ⟨(1 : ℝ) / 3, by norm_num, by norm_num⟩
    let endpoint : Segment := ⟨(2 : ℝ) / 3, by norm_num, by norm_num⟩
    ∃ (Φ : U × P9Pt → C(Segment, P9Pt)) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q endpoint)
      AnalyticAt ℂ Φ (p,z) ∧ AnalyticAt ℂ M (p,z) ∧ AnalyticAt ℂ m (p,z) ∧
      Φ (p,z) = ContinuousMap.const Segment z ∧
      HasFDerivAt (fun w => Φ (p,w) endpoint) (ContinuousLinearMap.id ℂ P9Pt) z ∧
      M (p,z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p,w)) z = fderiv ℂ generationFlatToPhysical z ∧
      (∀ᶠ q in 𝓝 (p,z), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (initial : ℝ)..(t : ℝ),
          let u := Set.projIcc (0 : ℝ) 1 zero_le_one s
          (3 : ℂ) • actualGenerationMoserField P i g F (q.1, 3 * ((u : ℝ) : ℂ) - 1, Φ q u))) ∧
      ∀ᶠ q in 𝓝 (p,z),
        m q = contactMoserMultiplier (initial : ℝ)
          (fun t => contactMoserRate (actualHilbertGap P (g q.1) (F q.1) i) (3 * (t : ℂ) - 1) 3
            (fun w => (3 : ℂ) • actualGenerationMoserField P i g F (q.1,3 * (t : ℂ) - 1,w))
            (Φ q (Set.projIcc 0 1 zero_le_one t))) (endpoint : ℝ) ∧ m q ≠ 0 ∧
        ∀ v : P9Pt, generationHilbertFrameSign i *
          hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)
            (fderiv ℂ (fun w => M (q.1,w)) q.2 v) = m q * k5AlphaCLM q.2 v)

end ProjectiveTwistorEinsteinGerms.Cards
