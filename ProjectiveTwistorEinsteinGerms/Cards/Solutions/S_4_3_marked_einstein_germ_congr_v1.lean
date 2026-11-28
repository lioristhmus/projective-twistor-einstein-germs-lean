module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private theorem germ_partial {f h : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] h) (i : Index) : coordPartial i f x = coordPartial i h x := by
  have ht : Tendsto (shift x i) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x i).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem germ_connection {g h : MetricField} {x : Point} (he : g =ᶠ[𝓝 x] h) :
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x =
    connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x := by
  have h1 : metricFirst g x = metricFirst h x := by
    funext i j k
    exact germ_partial (he.mono fun y hy => congrFun (congrFun hy j) k) i
  funext b c m
  unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
  rw [h1, he.self_of_nhds]

theorem S_4_3_marked_einstein_germ_congr_v1 : T_4_3_marked_einstein_germ_congr := by
  rintro Λ g h he ⟨ha,hsy,h0,hr⟩
  refine ⟨fun i j => (ha i j).congr (he.symm.mono fun y hy => congrFun (congrFun hy i) j),
    ?_, he.self_of_nhds.trans h0, ?_⟩
  · filter_upwards [he,hsy] with x hx hs
    simpa only [hx] using hs
  · have hconn := he.eventually_nhds.mono fun x hx => germ_connection hx
    filter_upwards [he,hconn.eventually_nhds,hr] with x hx hc hz
    let ig := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g
    let ih := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h
    have hi : ig x = ih x := by
      simp only [ig,ih,ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,hx]
    have hraised (a b c m : Index) : raisedCurvature g ig x a b c m = raisedCurvature h ih x a b c m := by
      have hpart (j k l n : Index) : coordPartial j (fun y => connection g ig y k l n) x =
          coordPartial j (fun y => connection h ih y k l n) x :=
        germ_partial (hc.mono fun y hy => congrFun (congrFun (congrFun hy k) l) n) j
      have hec : connection g ig x = connection h ih x := hc.self_of_nhds
      simp only [raisedCurvature,hpart,hec]
    intro b c
    change WaveMetricGeometry.ricci g ig x b c = _
    have hcur (a d : Index) : curvature g ig x a b c d = curvature h ih x a b c d := by
      simp only [curvature,hraised,hx]
    simpa only [WaveMetricGeometry.ricci,hi,hcur,hx] using hz b c

end ProjectiveTwistorEinsteinGerms.Cards
