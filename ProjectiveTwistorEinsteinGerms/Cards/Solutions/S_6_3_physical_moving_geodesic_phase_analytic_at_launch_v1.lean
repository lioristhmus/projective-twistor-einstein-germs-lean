module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moving_geodesic_phase_analytic_at_launch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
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

/-- At the launch, joint analyticity of the actual physical phase follows
from that of the given metric. Unique actual geodesics identify a jointly
analytic solution with the already chosen hit-flow slices. -/
private theorem physicalMovingGeodesicPhase_analyticAt_launch (unique : T_4_2_geodesic_unique)
    (g : ℂ → MetricField) (B : ℂ → Point → Matrix Index Index ℂ)
    (γ : ℂ → Point → Point → ℂ → Point) {ρ R K T : ℝ}
    (hData : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T)
    (x : Point) (v : ℂ → Point) (hx : ‖x‖ < R)
    (hv : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K) (vA : AnalyticAt ℂ v 0)
    (hg : ∀ i j, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 i j) (0, x)) :
    AnalyticAt ℂ (physicalMovingGeodesicPhase γ x v) (0, 0) := by
  have hData0 := hData.self_of_nhds
  obtain ⟨hR, hT, hρ, _, g0, _⟩ := hData0
  have Tpos : 0 < T := (show 0 < 3 * R by positivity).trans_le hT
  have xambient : ‖x‖ < ρ := hx.trans hρ
  have hdet := (g0 x xambient).2.2
  obtain ⟨_, _, X, V, r, _, hr, _, _, _, hX, hV, law⟩ :=
    GenericAnalyticGeodesic.exists_analytic_geodesic g 0 x (v 0) hg hdet
  let embed := fun z : ℂ × ℂ => ((z.1, v z.1), z.2)
  let X₀ := fun z => X (embed z)
  let V₀ := fun z => V (embed z)
  have launchV : AnalyticAt ℂ (fun z : ℂ × ℂ => v z.1) (0, 0) :=
    vA.comp_of_eq (f := fun z : ℂ × ℂ => z.1) analyticAt_fst rfl
  have embedA : AnalyticAt ℂ embed (0, 0) :=
    (analyticAt_fst.prod launchV).prod analyticAt_snd
  have origin : embed (0, 0) ∈ Metric.ball ((0, v 0), 0) r := Metric.mem_ball_self hr
  have xA : AnalyticAt ℂ X₀ (0, 0) := (hX _ origin).comp (f := embed) embedA
  have vSolution : AnalyticAt ℂ V₀ (0, 0) := (hV _ origin).comp (f := embed) embedA
  obtain ⟨_, _, _, _, _, _, _, xzero, _⟩ := law _ origin
  have atLaunch : X₀ (0, 0) = x := xzero
  have xsmall : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0), ‖X₀ z‖ < ρ :=
    xA.continuousAt.norm.eventually_lt continuousAt_const (by rw [atLaunch]; exact xambient)
  have both : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0),
      embed z ∈ Metric.ball ((0, v 0), 0) r ∧ ‖z.2‖ < T ∧ ‖X₀ z‖ < ρ := by
    have time : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0), ‖z.2‖ < T := by
      have hproj : Tendsto (fun z : ℂ × ℂ => z.2) (𝓝 (0, 0)) (𝓝 (0 : ℂ)) :=
        continuous_snd.continuousAt
      exact (hproj.eventually (Metric.ball_mem_nhds 0 Tpos)).mono
        (fun _ h => mem_ball_zero_iff.mp h)
    have hEmbed : Tendsto embed (𝓝 (0, 0)) (𝓝 ((0, v 0), 0)) :=
      embedA.continuousAt.tendsto
    filter_upwards [hEmbed.eventually (Metric.ball_mem_nhds (((0 : ℂ), v 0), (0 : ℂ)) hr), time, xsmall]
      with z hz ht hx
    exact ⟨hz, ht, hx⟩
  obtain ⟨s, hs, small⟩ := Metric.eventually_nhds_iff.mp both
  obtain ⟨e, he, valid⟩ := Metric.eventually_nhds_iff.mp (hData.and hv)
  let δ := min e s
  have δpos : 0 < δ := lt_min he hs
  have curves (ε : ℂ) (hε : ε ∈ Metric.ball (0 : ℂ) δ) :
      Set.EqOn (fun t => X₀ (ε, t)) (γ ε x (v ε)) (Metric.ball (0 : ℂ) δ) := by
    obtain ⟨data, vBound⟩ := valid ((Metric.mem_ball.mp hε).trans_le (min_le_left _ _))
    obtain ⟨_, _, _, _, hmetric, _, hγ, _, hstay, _, _⟩ :=
      (show IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T from data)
    have product (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) δ) :
        embed (ε, t) ∈ Metric.ball ((0, v 0), 0) r ∧ ‖t‖ < T ∧ ‖X₀ (ε, t)‖ < ρ := by
      apply small
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hε).trans_le (min_le_right _ _),
        (Metric.mem_ball.mp ht).trans_le (min_le_right _ _)⟩
    have constructed (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) δ) :
        X₀ (ε, 0) = x ∧ V₀ (ε, 0) = v ε ∧
        HasDerivAt (fun u => X₀ (ε, u)) (V₀ (ε, t)) t ∧
        HasDerivAt (fun u => V₀ (ε, u)) (acceleration g ε (X₀ (ε, t)) (V₀ (ε, t))) t := by
      obtain ⟨_, _, _, _, _, _, _, xi, vi, dx, dv, _⟩ :=
        law _ (product t ht).1
      exact ⟨xi, vi, dx, dv⟩
    have dEq : Set.EqOn (deriv (fun t => X₀ (ε, t))) (fun t => V₀ (ε, t))
        (Metric.ball (0 : ℂ) δ) := fun t ht => (constructed t ht).2.2.1.deriv
    have initX := constructed 0 (Metric.mem_ball_self δpos)
    have initγ := hγ.2 x (v ε) hx vBound
    refine unique (g ε) ρ _ _ _ 0 (fun y hy => ⟨(hmetric y hy).1, (hmetric y hy).2.2⟩)
      Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self δpos)
      (fun t ht => (constructed t ht).2.2.1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hitPath_analytic data hx vBound (product t ht).2.1).differentiableAt.differentiableWithinAt)
      ?_ (fun t ht => ⟨hstay x (v ε) t hx vBound (product t ht).2.1, initγ.2.2 t (product t ht).2.1⟩)
      (initX.1.trans initγ.1.symm)
      ((initX.2.2.1.deriv.trans initX.2.1).trans initγ.2.1.symm)
    intro t ht
    have he := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) dEq
    rw [dEq ht]
    exact ⟨(product t ht).2.2, (constructed t ht).2.2.2.congr_of_eventuallyEq he⟩
  apply (xA.prod vSolution).congr
  filter_upwards [Metric.ball_mem_nhds (0, 0) δpos] with z hz
  obtain ⟨ε, t⟩ := z
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
  have hp := curves ε hz.1
  refine Prod.ext (hp hz.2) ?_
  have hd := (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz.2) hp).deriv_eq
  have props := law _ (small (y := (ε, t)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hz.1.trans_le (min_le_right _ _), hz.2.trans_le (min_le_right _ _)⟩)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, dx, _, _⟩ := props
  exact dx.deriv.symm.trans hd

/-- The card `T_6_3_physical_moving_geodesic_phase_analytic_at_launch`. -/
theorem S_6_3_physical_moving_geodesic_phase_analytic_at_launch_v1
    (h1 : T_4_2_geodesic_unique) :
    T_6_3_physical_moving_geodesic_phase_analytic_at_launch := by
  unfold T_6_3_physical_moving_geodesic_phase_analytic_at_launch
  intro g B γ ρ R K T hData x v hx hv vA hg
  exact @physicalMovingGeodesicPhase_analyticAt_launch h1 g B γ ρ R K T hData x v hx hv vA hg

end ProjectiveTwistorEinsteinGerms.Cards
