module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moving_geodesic_phase_initial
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

/-- The actual hit flow supplies the initialized phase for the moving direction. -/
private theorem physicalMovingGeodesicPhase_initial
    {g : ℂ → MetricField} {B : ℂ → Point → Matrix Index Index ℂ}
    {γ : ℂ → Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (hData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T)
    {x : Point} {v : ℂ → Point} (hx : ‖x‖ < R) (hv : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), physicalMovingGeodesicPhase γ x v (ε, 0) = (x, v ε) := by
  filter_upwards [hData, hv] with ε data hvε
  obtain ⟨_, _, _, _, _, _, geo, _⟩ := data
  exact Prod.ext (geo.2 x (v ε) hx hvε).1 (geo.2 x (v ε) hx hvε).2.1

/-- The card `T_6_3_physical_moving_geodesic_phase_initial`. -/
theorem S_6_3_physical_moving_geodesic_phase_initial_v1 :
    T_6_3_physical_moving_geodesic_phase_initial := by
  unfold T_6_3_physical_moving_geodesic_phase_initial
  intro g B γ ρ R K T hData x v hx hv
  exact @physicalMovingGeodesicPhase_initial g B γ ρ R K T hData x v hx hv

end ProjectiveTwistorEinsteinGerms.Cards
