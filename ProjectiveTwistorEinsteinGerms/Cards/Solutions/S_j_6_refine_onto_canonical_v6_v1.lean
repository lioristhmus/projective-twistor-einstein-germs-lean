module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_refine_onto_canonical_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_named_canonical_hit_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_radial_frame_eq_of_same_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates

import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology BigOperators Matrix Classical

private theorem isOpen_physicalFlowDomain (R K T : ℝ) : IsOpen (flowDom R K T) := by
  have start : Continuous (fun z : Point × Point × ℂ => ‖z.1‖) := continuous_norm.comp continuous_fst
  have speed : Continuous (fun z : Point × Point × ℂ => ‖z.2.1‖) :=
    continuous_norm.comp (continuous_fst.comp continuous_snd)
  have time : Continuous (fun z : Point × Point × ℂ => ‖z.2.2‖) :=
    continuous_norm.comp (continuous_snd.comp continuous_snd)
  exact (isOpen_lt start continuous_const).inter
    ((isOpen_lt speed continuous_const).inter (isOpen_lt time continuous_const))
private theorem physicalConnectionAction_congr {g h : MetricField} {y : Point}
    (he : g =ᶠ[𝓝 y] h) (v w : Point) :
    christoffelAction g y v w = christoffelAction h y v w := by
  have hfirst : metricFirst g y = metricFirst h y := by
    funext a i j
    exact ActualCoordinateCalculus.coordPartial_congr
      (he.mono fun z hz => congrFun (congrFun hz i) j) a
  funext m
  simp only [christoffelAction, connection, hfirst,
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, he.self_of_nhds]

private theorem physicalPath_analytic {γ : Point → Point → ℂ → Point}
    {R K T : ℝ}
    (h : AnalyticOnNhd ℂ (fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2)
      (flowDom R K T)) {x v : Point} (hx : ‖x‖ < R) (hv : ‖v‖ < K) :
    AnalyticOnNhd ℂ (γ x v) (Metric.ball (0 : ℂ) T) := by
  intro t ht
  have hball : ‖t‖ < T := by
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hin : (x, v, t) ∈ flowDom R K T := ⟨hx, hv, hball⟩
  have hf : AnalyticAt ℂ (fun u : ℂ => (x, v, u)) t :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact AnalyticAt.comp_of_eq (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
    (f := fun u : ℂ => (x, v, u)) (h _ hin) hf rfl

private theorem physicalMetric_eqOn_of_metricGerm {g h : MetricField} {r : ℝ} (hr : 0 < r)
    (hg : ∀ y ∈ Metric.ball (0 : Point) r,
      ∀ i j, AnalyticAt ℂ (fun z => g z i j) y)
    (hh : ∀ y ∈ Metric.ball (0 : Point) r,
      ∀ i j, AnalyticAt ℂ (fun z => h z i j) y)
    (same : g =ᶠ[𝓝 (0 : Point)] h) :
    Set.EqOn g h (Metric.ball (0 : Point) r) := by
  intro y hy
  funext i j
  have ga : AnalyticOnNhd ℂ (fun z => g z i j) (Metric.ball (0 : Point) r) :=
    fun z hz => hg z hz i j
  have ha : AnalyticOnNhd ℂ (fun z => h z i j) (Metric.ball (0 : Point) r) :=
    fun z hz => hh z hz i j
  exact ga.eqOn_of_preconnected_of_eventuallyEq ha (convex_ball (0 : Point) r).isPreconnected
    (Metric.mem_ball_self hr) (same.mono fun z hz => congrFun (congrFun hz i) j) hy

private theorem both_charts (physicalRadialFrame_eq_of_sameMetric : T_4_2_physical_radial_frame_eq_of_same_metric) (unique : T_4_2_geodesic_unique)
    {g h : MetricField} {E F : Point → Matrix Index Index ℂ}
    {γ η : Point → Point → ℂ → Point} {ρ σ R S K L T V : ℝ}
    (hG : IsHitFlowData g E γ ρ R K T)
    (hS : 0 < S) (hV : 3 * S ≤ V) (hSσ : S < σ)
    (hh : ∀ y : Point, ‖y‖ < σ → (∀ a b, AnalyticAt ℂ (fun u => h u a b) y) ∧
      (∀ a b, h y a b = h y b a) ∧ (h y).det ≠ 0)
    (hF : IsRadialFrameOn h S F) (hη : IsGeodesicFlowOn h S L V η)
    (same : g =ᶠ[𝓝 (0 : Point)] h) :
    (∀ x : Point, ‖x‖ < min R S → E x = F x) ∧
    ∀ x v : Point, ‖x‖ < min R S → ‖v‖ < min K L →
    Set.EqOn (γ x v) (η x v) (Metric.ball (0 : ℂ) (min T V)) ∧
    Set.EqOn (deriv (γ x v)) (deriv (η x v)) (Metric.ball (0 : ℂ) (min T V)) := by
  obtain ⟨hR,hT,hRρ,_,hg,hE,hγ,_,_,hγα,_⟩ := hG
  have hηα (x v : Point) (hx : ‖x‖ < S) (hv : ‖v‖ < L) :
      AnalyticOnNhd ℂ (η x v) (Metric.ball (0 : ℂ) V) := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    intro t ht
    have u : (x,v,t) ∈ flowDom S L V := ⟨hx,hv,mem_ball_zero_iff.mp ht⟩
    have di : DifferentiableAt ℂ (fun s : ℂ => (x,v,s)) t :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    exact ((hη.1 _ u).differentiableAt ((isOpen_physicalFlowDomain S L V).mem_nhds u)
      |>.comp t di).differentiableWithinAt
  constructor
  ·
    have hr : 0 < min R S := lt_min hR hS
    have chartG : IsRadialFrameOn g (min R S) E :=
      ⟨hE.1, fun y hy => hE.2 y (Metric.ball_subset_ball (min_le_left _ _) hy)⟩
    have chartH : IsRadialFrameOn h (min R S) F :=
      ⟨hF.1, fun y hy => hF.2 y (Metric.ball_subset_ball (min_le_right _ _) hy)⟩
    have gOn (y : Point) (hy : ‖y‖ < min R S) :
        (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧ (g y).det ≠ 0 :=
      let hs := hg y ((hy.trans_le (min_le_left _ _)).trans hRρ)
      ⟨hs.1, hs.2.2⟩
    have hOn (y : Point) (hy : ‖y‖ < min R S) :
        (∀ a b, AnalyticAt ℂ (fun z => h z a b) y) ∧ (h y).det ≠ 0 :=
      let hs := hh y ((hy.trans_le (min_le_right _ _)).trans hSσ)
      ⟨hs.1, hs.2.2⟩
    have sameOn : Set.EqOn g h (Metric.ball (0 : Point) (min R S)) := by
      apply physicalMetric_eqOn_of_metricGerm hr _ _ same
      · intro y hy
        exact (gOn y (by simpa only [Metric.mem_ball, dist_zero_right] using hy)).1
      · intro y hy
        exact (hOn y (by simpa only [Metric.mem_ball, dist_zero_right] using hy)).1
    exact physicalRadialFrame_eq_of_sameMetric chartG chartH gOn hOn sameOn
  intro x v hx hv
  obtain ⟨hxR, hxS⟩ := lt_min_iff.mp hx
  obtain ⟨hvK, hvL⟩ := lt_min_iff.mp hv
  let r := min ρ σ
  let U := Metric.ball (0 : Point) r
  have hxU : x ∈ U := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_min (hxR.trans hRρ) (hxS.trans hSσ)
  have hr : 0 < r := lt_min (hR.trans hRρ) (hS.trans hSσ)
  have hgU (y : Point) (hy : y ∈ U) :=
    hg y (by
      have hy' : ‖y‖ < r := by simpa only [U, Metric.mem_ball, dist_zero_right] using hy
      exact hy'.trans_le (min_le_left _ _))
  have hhU (y : Point) (hy : y ∈ U) :=
    hh y (by
      have hy' : ‖y‖ < r := by simpa only [U, Metric.mem_ball, dist_zero_right] using hy
      exact hy'.trans_le (min_le_right _ _))
  have sameOn : Set.EqOn g h U :=
    physicalMetric_eqOn_of_metricGerm hr (fun y hy => (hgU y hy).1)
      (fun y hy => (hhU y hy).1) same
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 3 * R) hT
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity : 0 < 3 * S) hV
  let D := Metric.ball (0 : ℂ) (min T V)
  have zeroD : (0 : ℂ) ∈ D := Metric.mem_ball_self (lt_min hTpos hVpos)
  have timeγ : AnalyticOnNhd ℂ (γ x v) D :=
    (physicalPath_analytic hγα hxR hvK).mono (Metric.ball_subset_ball (min_le_left _ _))
  have timeη : AnalyticOnNhd ℂ (η x v) D :=
    (hηα x v hxS hvL).mono (Metric.ball_subset_ball (min_le_right _ _))
  have initγ := hγ.2 x v hxR hvK
  have initη := hη.2 x v hxS hvL
  have nearγ : ∀ᶠ t in 𝓝 (0 : ℂ), γ x v t ∈ U :=
    (timeγ 0 zeroD).continuousAt.tendsto.eventually_mem
      (Metric.isOpen_ball.mem_nhds (by rw [initγ.1]; exact hxU))
  have nearη : ∀ᶠ t in 𝓝 (0 : ℂ), η x v t ∈ U :=
    (timeη 0 zeroD).continuousAt.tendsto.eventually_mem
      (Metric.isOpen_ball.mem_nhds (by rw [initη.1]; exact hxU))
  have nearD : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ D := Metric.isOpen_ball.mem_nhds zeroD
  obtain ⟨δ, hδ, hSmall⟩ := Metric.eventually_nhds_iff.mp (nearD.and (nearγ.and nearη))
  have small (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) δ) :
      t ∈ D ∧ γ x v t ∈ U ∧ η x v t ∈ U := hSmall ht
  have smallEq : Set.EqOn (γ x v) (η x v) (Metric.ball (0 : ℂ) δ) := by
    apply unique g r _ _ _ 0
    · intro y hy
      have hyU : y ∈ U := by simpa only [U, Metric.mem_ball, dist_zero_right] using hy
      exact ⟨(hgU y hyU).1, (hgU y hyU).2.2⟩
    · exact Metric.isOpen_ball
    · exact (convex_ball (0 : ℂ) δ).isPreconnected
    · exact Metric.mem_ball_self hδ
    · exact fun t ht => (timeγ t (small t ht).1).differentiableAt.differentiableWithinAt
    · exact fun t ht => (timeη t (small t ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨htD, htγ, _⟩ := small t ht
      have htT : ‖t‖ < T := (by
        simpa only [D, Metric.mem_ball, dist_zero_right] using htD : ‖t‖ < min T V).trans_le
          (min_le_left _ _)
      exact ⟨by simpa only [U, Metric.mem_ball, dist_zero_right] using htγ, initγ.2.2 t htT⟩
    · intro t ht
      obtain ⟨htD, _, htη⟩ := small t ht
      have htV : ‖t‖ < V := (by
        simpa only [D, Metric.mem_ball, dist_zero_right] using htD : ‖t‖ < min T V).trans_le
          (min_le_right _ _)
      refine ⟨by simpa only [U, Metric.mem_ball, dist_zero_right] using htη, ?_⟩
      have he := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds htη) sameOn
      rw [physicalConnectionAction_congr he]
      exact initη.2.2 t htV
    · exact initγ.1.trans initη.1.symm
    · exact initγ.2.1.trans initη.2.1.symm
  have sameTime : Set.EqOn (γ x v) (η x v) D :=
    timeγ.eqOn_of_preconnected_of_eventuallyEq timeη
      (convex_ball (0 : ℂ) (min T V)).isPreconnected zeroD
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hδ) smallEq)
  refine ⟨sameTime, ?_⟩
  intro t ht
  exact (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) sameTime).deriv_eq


theorem S_j_6_refine_onto_canonical_v6_v1
    (hn : T_4_3_named_canonical_hit_data)
    (hr : T_4_2_physical_radial_frame_eq_of_same_metric)
    (hu : T_4_2_geodesic_unique)
    (he : T_4_2_hit_estimates) : T_j_6_refine_onto_canonical_v6 := by
  unfold T_j_6_refine_onto_canonical_v6
  intro Λ g ι U O φ α c Q G H I Y T hcan f E η σ R L V hHit hsame lab ψ htr
  obtain ⟨e,F,γ,ρ,r,r₁,K,Tm,hr₁,hs,ht,hρ,_,hrad,hgeo,hg,hk,hU,_,ho,hq⟩ :=
    hn Λ g ι U O φ α c Q G H I Y T hcan
  have hr' : 0 < r := by linarith
  have hr1 : r₁ ≤ r := by linarith
  let d := min R r₁
  obtain ⟨hF,hγ⟩ := both_charts hr hu hHit hr' ht hρ hg hrad hgeo hsame
  have inc (i : ι) : canonChart d (e i) ⊆ U i := by
    rw [hU i]
    exact fun _ h => ⟨(lt_min_iff.mp h.1).2.trans_le hr1,h.2⟩
  refine ⟨e,d,lt_min hHit.1 hr₁,min_le_left _ _,inc,?_,?_⟩
  · intro i w hw
    exact hq i w (inc i hw) (lt_min_iff.mp hw.1).2
  intro i j w w' hw hw' hww
  apply (ho i j w w' (inc i hw) (inc j hw')).mpr
  have hdir (i : ι) (w) (hw : w ∈ canonChart d (e i)) :
      canonDir E (e i) w = canonDir F (e i) w := by
    have hrw := lt_min_iff.mp hw.1
    unfold canonDir
    rw [hF _ (lt_min hrw.1 (hrw.2.trans_le hr1))]
  obtain ⟨b,τ,hτ,_⟩ := (htr (e i) (e j) w hww.1).2
  have hw'₀ : ψ (e i) (e j) w = w' := hww.2
  rw [hw'₀] at hτ
  have ht' := ((he f E η σ R L V hHit).2.2 d V (min_le_left _ _) le_rfl
    (e i) (e j) w w' b τ hw hw' hτ).1
  have hd : d ≤ r₁ := min_le_right _ _
  have ht'' : ‖τ‖ < Tm := by linarith
  have hx := lt_min_iff.mp hw.1
  have hL := ((he f E η σ R L V hHit).1 (e i) w hx.1 hw.2.1 hw.2.2).2.2
  have hK : ‖canonDir E (e i) w‖ < K := by
    rw [hdir i w hw]
    exact hk _ _ _ (hx.2.trans_le hr1) hw.2.1 hw.2.2
  have hq' := hγ _ _ (lt_min hx.1 (hx.2.trans_le hr1)) (lt_min hL hK)
  have htm : τ ∈ Metric.ball (0 : ℂ) (min V Tm) := mem_ball_zero_iff.mpr (lt_min hτ.1 ht'')
  refine ⟨b,τ,ht'',?_⟩
  rw [← hdir i w hw, ← hdir j w' hw', ← hq'.1 htm, ← hq'.2 htm]
  exact hτ.2

end ProjectiveTwistorEinsteinGerms.Cards

end
