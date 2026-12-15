module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Theorem 9.12 and J.6, finite classical sky charts over complex
parameters. Start with the original separated H.1 family and any one
choice of analytic recovery and canonical normal coordinates. Use the
same fields in all the charts, with no reality conditions. -/
def T_9_12_complex_sky_charts_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites)
    (Ω : Set (H1PassiveParameterV1 k)) (r d s w : ℝ)
    (G N E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ ψ : H1PassiveParameterV1 k × Point → Point),
    HasH1FaithfulSeparatedGermAtV3Projective F →
    IsOpen Ω → a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ⊆ Ω → Ω ⊆ F.param → 0 < r →
    (∀ i j, AnalyticOnNhd ℂ (fun q => G q i j) (Ω ×ˢ Metric.ball (0 : Point) r)) →
    (∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) r, (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i) →
    (∀ p ∈ Ω, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p,x))) →
    Thm912ComplexNormalWindowV1 Ω (fun p => L p.1 p.2) r d s w G N E₀ φ ψ →
    Thm912ComplexSkyChartsOnV1Projective F Ω r d s w G N E₀ φ ψ

end ProjectiveTwistorEinsteinGerms.Cards
end
