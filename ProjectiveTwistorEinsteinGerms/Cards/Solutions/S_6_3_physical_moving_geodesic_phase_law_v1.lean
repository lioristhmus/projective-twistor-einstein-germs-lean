module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moving_geodesic_phase_law
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open GenericAnalyticGeodesic (State inverseField vectorField acceleration)

open scoped Topology

private theorem hitPath_analytic {g : MetricField} {B : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (h : IsHitFlowData g B γ ρ R K T) {x v : Point}
    (hx : ‖x‖ < R) (hv : ‖v‖ < K) {t : ℂ} (ht : ‖t‖ < T) :
    AnalyticAt ℂ (γ x v) t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hγ, _⟩ := h
  have line : AnalyticAt ℂ (fun u : ℂ => (x, v, u)) t :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact AnalyticAt.comp_of_eq (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
    (f := fun u => (x, v, u)) (hγ _ ⟨hx, hv, ht⟩) line rfl

/-- The position and velocity equations of the actual hit flow constitute
its first-order phase equation in the same affine time. -/
private theorem physicalMovingGeodesicPhase_law
    {g : ℂ → MetricField} {B : ℂ → Point → Matrix Index Index ℂ}
    {γ : ℂ → Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (hData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T)
    {x : Point} {v : ℂ → Point} (hx : ‖x‖ < R) (hv : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => physicalMovingGeodesicPhase γ x v (p.1, t))
        (vectorField g (p.1, physicalMovingGeodesicPhase γ x v p)) p.2 := by
  have hproj : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 (0, 0)) (𝓝 (0 : ℂ)) :=
    continuous_fst.continuousAt
  have timeProj : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝 (0, 0)) (𝓝 (0 : ℂ)) :=
    continuous_snd.continuousAt
  obtain ⟨hR, hT, _⟩ := hData.self_of_nhds
  have ht : 0 < T := (show 0 < 3 * R by positivity).trans_le hT
  filter_upwards [hproj.eventually hData, hproj.eventually hv,
    timeProj.eventually (Metric.ball_mem_nhds (0 : ℂ) ht)] with p data hvε time
  obtain ⟨_, _, _, _, _, _, geo, _⟩ :=
    (show IsHitFlowData (g p.1) (B p.1) (γ p.1) ρ R K T from data)
  have normT := mem_ball_zero_iff.mp time
  have dx := (hitPath_analytic data hx hvε normT).differentiableAt.hasDerivAt
  have dv := (geo.2 x (v p.1) hx hvε).2.2 p.2 normT
  have h := dx.hasFDerivAt.prodMk dv.hasFDerivAt
  simpa only [physicalMovingGeodesicPhase, physicalGeodesicPhase, vectorField, acceleration,
    inverseField, christoffelAction,
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! h.hasDerivAt

/-- The card `T_6_3_physical_moving_geodesic_phase_law`. -/
theorem S_6_3_physical_moving_geodesic_phase_law_v1 :
    T_6_3_physical_moving_geodesic_phase_law := by
  unfold T_6_3_physical_moving_geodesic_phase_law
  intro g B γ ρ R K T hData x v hx hv
  exact @physicalMovingGeodesicPhase_law g B γ ρ R K T hData x v hx hv

end ProjectiveTwistorEinsteinGerms.Cards
