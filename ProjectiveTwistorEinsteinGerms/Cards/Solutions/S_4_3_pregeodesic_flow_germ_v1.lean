module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_flow_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

private theorem quad_clock (g : MetricField) (x v : Point) (a : ℂ) :
    christoffelAction g x (a • v) (a • v) = (a * a) • christoffelAction g x v v := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem clock_flow_diff (g : MetricField) (γ : Point → Point → ℂ → Point)
    (R K T : ℝ) (hflow : IsGeodesicFlowOn g R K T γ) (x v : Point)
    (hx : ‖x‖ < R) (hv : ‖v‖ < K) (z : ℂ) (hz : ‖z‖ < T) :
    DifferentiableAt ℂ (γ x v) z := by
  have ho : IsOpen (flowDom R K T) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hm : ((x, v, z) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hv, hz⟩
  exact (((hflow.1 _ hm).differentiableAt (ho.mem_nhds hm)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z v).prodMk (hasDerivAt_id z)))).differentiableAt

theorem S_4_3_pregeodesic_flow_germ_v1 (hC : T_4_3_pregeodesic_clock)
    (hU : T_4_2_geodesic_unique) : T_4_3_pregeodesic_flow_germ := by
  intro g γ ρ R K T c s hg hf hρ hR hK hT hc hv hp
  obtain ⟨k, τ, σ, hk, hτ, hσ, hτ0, hτ1, hσ0, hleft, hright⟩ :=
    hC g c s (hg _ hρ).1 (hg _ hρ).2 hc hv hp
  let F := c ∘ σ
  let f := γ (c s) (deriv c s)
  have hF : AnalyticAt ℂ F 0 := (hσ0 ▸ hc : AnalyticAt ℂ c (σ 0)) |>.comp hσ
  have htends : Tendsto τ (𝓝 s) (𝓝 0) := hτ0 ▸ hτ.continuousAt.tendsto
  have hsends : Tendsto σ (𝓝 0) (𝓝 s) := hσ0 ▸ hσ.continuousAt.tendsto
  have hpos : c =ᶠ[𝓝 s] F ∘ τ := by
    filter_upwards [hleft] with r hr
    simp [F, hr.1]
  have hchain : deriv c =ᶠ[𝓝 s] (fun r => deriv τ r • deriv F (τ r)) := by
    filter_upwards [hpos.deriv, hτ.eventually_analyticAt,
      htends.eventually hF.eventually_analyticAt] with r he hta hFa
    exact he.trans ((hFa.differentiableAt.hasDerivAt.scomp r hta.differentiableAt.hasDerivAt).deriv)
  have hacc : ∀ᶠ r in 𝓝 s, deriv (deriv F) (τ r) =
      -christoffelAction g (F (τ r)) (deriv F (τ r)) (deriv F (τ r)) := by
    filter_upwards [hleft, hchain, hchain.deriv, hpos, hτ.eventually_analyticAt,
      htends.eventually hF.eventually_analyticAt] with r hl hc' hcc hx hta hFa
    obtain ⟨_, hn, hode, hgeom⟩ := hl
    have hcomp := hFa.deriv.differentiableAt.hasDerivAt.scomp r hta.differentiableAt.hasDerivAt
    have hacc' : deriv (deriv c) r =
        deriv τ r • (deriv τ r • deriv (deriv F) (τ r)) +
          (k r * deriv τ r) • deriv F (τ r) := hcc.trans (hode.smul hcomp).deriv
    change c r = F (τ r) at hx
    rw [hacc', hx, hc', quad_clock] at hgeom
    funext j
    have he := congrFun hgeom j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    change deriv (deriv F) (τ r) j = -(christoffelAction g (F (τ r)) (deriv F (τ r)) (deriv F (τ r)) j)
    apply (mul_left_cancel₀ (mul_ne_zero hn hn))
    linear_combination he
  have hFgeo : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (deriv F)
      (-christoffelAction g (F t) (deriv F t) (deriv F t)) t := by
    filter_upwards [hsends.eventually hacc, hright, hF.eventually_analyticAt] with t he hr ha
    rw [hr] at he
    exact he ▸ ha.deriv.differentiableAt.hasDerivAt
  have hfl := hf.2 _ _ hR hK
  have hzero : ‖(0 : ℂ)‖ < T := by simpa using hT
  have hfd : ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ f t :=
    clock_flow_diff g γ R K T hf _ _ hR hK
  have hF0 : F 0 = c s := by simp [F, hσ0]
  have hFi : deriv F 0 = deriv c s := by
    simpa [hτ1, hτ0] using hchain.self_of_nhds.symm
  have hf0 : f 0 = c s := hfl.1
  have hfnear : ∀ᶠ t in 𝓝 (0 : ℂ), ‖f t‖ < ρ :=
    (hfd 0 hzero).continuousAt.norm.eventually_lt_const (by change ‖f 0‖ < ρ; rwa [hf0])
  have hFnear : ∀ᶠ t in 𝓝 (0 : ℂ), ‖F t‖ < ρ :=
    hF.continuousAt.norm.eventually_lt_const (by change ‖F 0‖ < ρ; rwa [hF0])
  have htime : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ < T :=
    continuousAt_id.norm.eventually_lt_const hzero
  have hev := hFgeo.and (hF.eventually_analyticAt.and (hFnear.and (hfnear.and htime)))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hev
  have heq := hU g ρ (ball 0 δ) F f 0 hg isOpen_ball (convex_ball (0 : ℂ) δ).isPreconnected
    (mem_ball_self hδ) (fun t ht => (hδsub ht).2.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hfd t (hδsub ht).2.2.2.2).differentiableWithinAt)
    (fun _ ht => ⟨(hδsub ht).2.2.1, (hδsub ht).1⟩)
    (fun t ht => ⟨(hδsub ht).2.2.2.1, hfl.2.2 t (hδsub ht).2.2.2.2⟩)
    (hF0.trans hf0.symm) (hFi.trans hfl.2.1.symm)
  have hid : F =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with t ht
    exact heq ht
  refine ⟨k, τ, σ, hk, hτ, hσ, hτ0, hτ1, hσ0, ?_, ?_⟩
  · filter_upwards [hleft, htends.eventually htime, hpos, hchain,
      htends.eventually hid, htends.eventually hid.deriv] with r hl htime' he hd hp' hv'
    exact ⟨hl.1, htime', hl.2.1, hl.2.2.1, hl.2.2.2, he.trans hp', hv' ▸ hd⟩
  · exact hright.and hid.symm

end ProjectiveTwistorEinsteinGerms.Cards
