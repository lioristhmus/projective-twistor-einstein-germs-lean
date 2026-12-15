module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_null_pregeodesic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_curve_covariant_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_metric_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_regularity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_connection_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

open FixedTangent PlaneWaves CoordinateFields

private theorem action_germ (g h : MetricField) (x v : MPt) (he : g =ᶠ[𝓝 x] h) :
    christoffelAction g x v v = christoffelAction h x v v := by
  have hf : metricFirst g x = metricFirst h x := by
    funext i j k
    have ht : Tendsto (shift x i) (𝓝 (0 : ℂ)) (𝓝 x) := by
      simpa only [CoordinateFields.shift_zero] using
        ((CoordinateFields.continuous_shift x i).continuousAt (x := (0 : ℂ))).tendsto
    have he' : (fun y => g y j k) =ᶠ[𝓝 x] fun y => h y j k :=
      he.mono fun y hy => congrFun (congrFun hy j) k
    exact (he'.comp_tendsto ht).deriv_eq
  have hconn (a b m : Index) :
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m =
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x a b m := by
    unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hf,he.self_of_nhds]
  funext m
  unfold christoffelAction
  simp only [hconn]

theorem S_4_3_qfiber_null_pregeodesic_v1 (hjet : T_4_3_fiber_curve_covariant_jet)
    (hun : T_4_3_frame_metric_unique) (hpt : T_4_3_frame_pointwise_data)
    (hpar : T_4_3_frame_parallel_all) (hrg : T_4_3_frame_regularity)
    (hcf : T_4_3_frame_connection_formula) (hlc : T_4_3_frame_levi_civita)
    (hm : T_4_3_metric_pair_theta) (hθ : T_4_3_ray_theta_linear) :
    T_4_3_qfiber_null_pregeodesic := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec
  obtain ⟨E,A,I₀,ξ,Hm,hboth,_⟩ := hobj.2.1
  obtain ⟨E',A',I',ξ',Hm',hE',hg'⟩ := hrec
  have hE := hboth.mono fun x hx => hx.1
  have hN := hboth.mono fun x hx => hx.2
  have hg := hg'.trans (hun _ _ _ _ _ _ _ _ _ _ _ _ _ hobj.1 E' E A' A I' ξ' I₀ ξ Hm' Hm hE' hE)
  have hp := hpt _ _ _ _ _ _ _ _ _ _ _ _ _ hobj.1 E A I₀ ξ Hm hE
  have hw := hpar _ _ _ _ _ _ _ _ _ _ _ _ _ hobj.1 E A I₀ ξ Hm hE
  have hr := hrg A ξ Hm (by
    filter_upwards [hE,hp] with x he hp'
    exact ⟨he.2.1, he.2.2.1, hp'.2.2.2.2.2.2.1⟩)
  have hj := hjet _ _ _ _ _ _ _ _ _ _ _ _ _ hobj.1 E A I₀ ξ Hm hE hN
  filter_upwards [hj,hN.eventually_nhds,hp,hw,hr.1,hE,hg.eventually_nhds]
    with x hjetx hn hp' hw' hr' he hgx
  intro a b i γ z s hγx hi hγ hz hnon hconst
  let v := deriv γ s
  let d := deriv (deriv γ) s
  have hcur : ∀ᶠ r in 𝓝 s, HasDerivAt γ (deriv γ r) r ∧ HasDerivAt z (deriv z r) r := by
    filter_upwards [hγ.eventually_analyticAt,hz.eventually_analyticAt] with r ha hb
    exact ⟨ha.differentiableAt.hasDerivAt,hb.differentiableAt.hasDerivAt⟩
  obtain ⟨hv,hnull,k,hk⟩ := hjetx a b i γ (deriv γ) z (deriv z) s d hγx hi hcur
    hγ.deriv.differentiableAt.hasDerivAt hnon hconst
  refine ⟨hv, by rw [hgx.self_of_nhds]; exact hnull, k, ?_⟩
  have horth := hn.mono fun y hy => hy.2.1
  have hDp := hcf Λ A I₀ ξ Hm x hp'.2.2.2.2.2.2.1 hp'.2.2.2.2.2.2.2 he.2.1 hr'.2.2.2
    (fun v => (hw' v).1) (fun v => (hw' v).2) horth v v
  have hpr := hlc Λ A I₀ ξ Hm x hr'.1 he.2.2.1 hp'.2.2.2.2.2.2.1 hp'.2.2.2.2.2.2.2
    (fun v => (hw' v).1) (fun v => (hw' v).2) horth hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1
    hp'.2.2.2.2.1 hp'.2.2.2.2.2.1 hn.self_of_nhds v v
  have hzero := (hm A ξ Hm x v v).symm.trans hnull
  rw [hzero,zero_smul,mul_zero,zero_smul,sub_zero,sub_zero,hpr] at hDp
  have hΓ : (fun m => ∑ a, ∑ b, v a * v b *
      connection (rayMetric A ξ Hm) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
        (rayMetric A ξ Hm)) x a b m) = christoffelAction (rayMetric A ξ Hm) x v v := by
    funext m
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  rw [hΓ] at hDp
  change d + christoffelAction g x v v = k • v
  rw [action_germ g (rayMetric A ξ Hm) x v hgx]
  apply hn.self_of_nhds.1
  rw [(hθ A ξ x d _ k).1,(hθ A ξ x v v k).2.1,← hDp]
  exact (by
    change _ + _ = _ at hk
    convert hk using 1
    abel)

end ProjectiveTwistorEinsteinGerms.Cards
