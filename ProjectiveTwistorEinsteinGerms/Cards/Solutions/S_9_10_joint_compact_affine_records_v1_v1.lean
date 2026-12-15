module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_affine_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_schwarzian_ricci_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets
  Metric Matrix Filter Set
open scoped Topology BigOperators Matrix

private theorem affineRecords_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ
      (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem affineRecords_ricci_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → MetricField) (u : E × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : E × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : E × Point => WaveMetricGeometry.ricci (g y.1)
      (ordinaryMetricInverse (g y.1)) y.2 a b) u := by
  unfold WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact Finset.analyticAt_fun_sum Finset.univ
    (fun m _ => (reg j m).fun_mul (affineRecords_raised_joint g u reg det i a b m))

theorem S_9_10_joint_compact_affine_records_v1_v1
    (compactMetric : T_9_10_joint_compact_metric_v1)
    (records : T_9_10_joint_compact_records_v1)
    (einstein : T_5_7_d78_schwarzian_ricci_einstein_v1) : T_9_10_joint_compact_affine_records_v1 := by
  intro E ι _ _ _ B K P L A Qh hsky hK hcenter hObj
  obtain ⟨V, r, G, hV, hKV, hr, hVP, hG, hreg, hrec⟩ :=
    compactMetric B K P L A Qh hsky hK hcenter hObj
  let g : E → MetricField := fun t x => G (t, x)
  have hVB : V ⊆ B := by
    intro t ht
    have hpart : (t, (0 : MPt)) ∈ V ×ˢ ball (0 : MPt) r := ⟨ht, mem_ball_self hr⟩
    exact (hsky.parent (hVP hpart)).1
  have hEin (t : E) (ht : t ∈ V) : IsMarkedEinsteinGerm (L t) (g t) :=
    (einstein.2 (L t) ι (A t) (hObj t (hVB ht))).2 (g t) (hrec t ht).2.1
  have hlabel : AnalyticOnNhd ℂ L V := by
    intro t ht
    let a : Index := (0, 0)
    let b : Index := (1, 1)
    have hpart : (t, (0 : Point)) ∈ V ×ˢ ball (0 : Point) r := ⟨ht, mem_ball_self hr⟩
    have hRic := affineRecords_ricci_joint g (t, 0) (fun i j => hG i j (t, 0) hpart) (hreg (t, 0) hpart).1 a b
    have hslice : AnalyticAt ℂ (fun s : E => (s, (0 : Point))) t :=
      analyticAt_id.prod analyticAt_const
    have he : ∀ᶠ q in 𝓝 t,
        WaveMetricGeometry.ricci (g q) (ordinaryMetricInverse (g q)) 0 a b = L q := by
      filter_upwards [hV.mem_nhds ht] with q hq
      have hEq := (hEin q hq).2.2.2.self_of_nhds a b
      have hmark : g q 0 a b = 1 := by
        change G (q, 0) a b = 1
        rw [(hrec q hq).1]
        norm_num [a, b, FixedTangent.metric, epsilonLower]
      simpa only [hmark, mul_one] using hEq
    exact (AnalyticAt.comp (f := fun q : E => (q, (0 : Point))) hRic hslice).congr he
  obtain ⟨Ω, C, R₀, hΩ, hKΩ, hΩV, hΩc, hC, hR₀, hEv, hAna, hGerm, hEnc⟩ :=
    records V K r L G hV hK hKV hr hlabel hG (fun p hp => (hreg p hp).1)
  have hsub : Ω ⊆ V := subset_closure.trans hΩV
  have hprod : Ω ×ˢ ball (0 : Point) r ⊆ V ×ˢ ball (0 : Point) r :=
    Set.prod_mono hsub Subset.rfl
  exact ⟨Ω, r, G, C, R₀, hΩ, hKΩ, hΩc, hr, hprod.trans hVP,
    fun a b => (hG a b).mono hprod, fun p hp => hreg p (hprod hp), hlabel.mono hsub,
    fun t ht => ⟨(hrec t (hsub ht)).2.1, hEin t (hsub ht)⟩, hC, hR₀, hEv, hAna,
    fun g' hg' => hGerm g' fun t ht => (hrec t (hsub ht)).2.2 (g' t) (hg' t ht),
    hEnc⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
