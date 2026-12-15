module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_joint_compact_germ_registration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets
  Metric Matrix Filter Set
open scoped Topology BigOperators Matrix

private theorem familyRegistration_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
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

private theorem familyRegistration_ricci_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
    (fun m _ => (reg j m).fun_mul (familyRegistration_raised_joint g u reg det i a b m))

private lemma frSlice {k : ℕ} {V : Set (GenerationParam k)} {δ ρ : ℝ}
    {F : GenerationParam k → CechPt → ℂ} (h : IsCechBoundedFamily k V δ ρ F)
    {p : GenerationParam k} (hp : p ∈ V) : IsCechRep δ ρ (F p) := by
  refine ⟨h.2.1,h.2.2.1,?_⟩
  have hd : DifferentiableOn ℂ (fun x : CechPt => (p,x)) (cechOverlapDomain δ ρ) :=
    (differentiableOn_const p).prodMk differentiableOn_id
  exact h.2.2.2.1.comp hd (fun _ hx => ⟨hp,hx⟩)

theorem S_2_4_joint_compact_germ_registration_v1_v1
    (records : T_9_10_joint_compact_records_v1)
    (bridge : T_2_4_generated_ray_at_one_bridge_v1) :
    T_2_4_joint_compact_germ_registration_v1 := by
  classical
  intro k V K r L g hV hK hne hKV hr hG hEin
  let G := fun y : GenerationParam k × Point => g y.1 y.2
  have hdet (p) (hp : p ∈ V) : (g p 0).det ≠ 0 := by
    rw [(hEin p hp).2.2.1]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  have hlabel : AnalyticOnNhd ℂ L V := by
    intro t ht
    let a : Index := (0, 0)
    let b : Index := (1, 1)
    have hpart : (t, (0 : Point)) ∈ V ×ˢ ball (0 : Point) r := ⟨ht, mem_ball_self hr⟩
    have hRic := familyRegistration_ricci_joint g (t, 0) (fun i j => hG i j (t, 0) hpart) (hdet t ht) a b
    have hslice : AnalyticAt ℂ (fun s : GenerationParam k => (s, (0 : Point))) t :=
      analyticAt_id.prod analyticAt_const
    have he : ∀ᶠ q in 𝓝 t,
        WaveMetricGeometry.ricci (g q) (ordinaryMetricInverse (g q)) 0 a b = L q := by
      filter_upwards [hV.mem_nhds ht] with q hq
      have hEq := (hEin q hq).2.2.2.self_of_nhds a b
      have hmark : g q 0 a b = 1 := by
        rw [(hEin q hq).2.2.1]
        norm_num [a, b, FixedTangent.metric, epsilonLower]
      simpa only [hmark, mul_one] using hEq
    exact (AnalyticAt.comp (f := fun q : GenerationParam k => (q, (0 : Point))) hRic hslice).congr he
  refine ⟨hlabel, ?_⟩
  let D := {y : GenerationParam k × Point | y ∈ V ×ˢ ball (0 : Point) r ∧ (G y).det ≠ 0}
  have hD : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have ha := AnalyticMatrixInverse.analyticAt_det G (x := y) (fun i j => hG i j y hy.1)
    exact inter_mem ((hV.prod isOpen_ball).mem_nhds hy.1)
      (ha.continuousAt.eventually_ne hy.2)
  have hs : K ×ˢ {(0 : Point)} ⊆ D := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change x = 0 at hx
    subst x
    exact ⟨⟨hKV hp,mem_ball_self hr⟩, hdet p (hKV hp)⟩
  obtain ⟨W,B,hW,hB,hKW,hB0,hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton hD hs
  have h0 := hB0 (Set.mem_singleton _)
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds h0)
  let t := min s r
  have ht : 0 < t := lt_min hs hr
  have hWV : W ⊆ V := fun p hp =>
    (hsub (show (p,(0 : Point)) ∈ W ×ˢ B from ⟨hp,h0⟩)).1.1
  have hfit : W ×ˢ ball (0 : Point) t ⊆ D :=
    fun _ hx => hsub ⟨hx.1,hb (ball_subset_ball (min_le_left _ _) hx.2)⟩
  obtain ⟨U,C,R₀,hU,hKU,hUW,hUc,hC,hR₀,hfact,han,_,hEnc⟩ :=
    records W K t L G hW hK hKW ht (fun p hp => hlabel p (hWV hp))
      (fun i j p hp => hG i j p (hfit hp).1) (fun _ hp => (hfit hp).2)
  obtain ⟨_,_,δ,ρ,hp,hm,_⟩ := hEnc k (ContinuousLinearEquiv.refl ℂ _)
  let a : GenerationInput k :=
    ⟨U,K,L,fun p => germInput (L p) (g p) δ ρ, fun _ _ => 1, fun _ _ => 1⟩
  have hcl : closure U ⊆ V := hUW.trans hWV
  have hUV : U ⊆ V := subset_closure.trans hcl
  have hI (p : GenerationParam k) (h : p ∈ U) : IsOriginalInput (a.input p) :=
    ⟨frSlice hp (p := p) h,frSlice hm (p := p) h⟩
  obtain ⟨M,hM⟩ := hUc.exists_bound_of_continuousOn
    (show ContinuousOn L (closure U) from (hlabel.continuousOn.mono hcl))
  have hbd : IsBoundedGenerationInput a := by
    refine ⟨δ,ρ,max M 1,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,hp,hm,
      hlabel.differentiableOn.mono hUV,fun _ _ _ => ⟨differentiableOn_const _,differentiableOn_const _⟩,?_⟩
    intro p h
    refine ⟨(hM p (subset_closure h)).trans (le_max_left _ _), ?_⟩
    intro b
    refine ⟨Matrix.det_one,one_mul _,one_mul _,?_⟩
    intro i j
    change ‖(1 : P57Matrix ℂ) i j‖ ≤ max M 1 ∧ ‖(1 : P57Matrix ℂ) i j‖ ≤ max M 1
    have hb' : ‖(1 : P57Matrix ℂ) i j‖ ≤ max M 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨hb',hb'⟩
  refine ⟨U,t,δ,ρ,C,R₀,⟨hU,hK,hne,hKU,hI,Or.inr hbd⟩,hbd,hcl,hUc,ht,
    min_le_right _ _,?_,hC,hR₀,?_,han⟩
  · intro p h x hx
    have hy := hfit (show (p,x) ∈ W ×ˢ ball (0 : Point) t from ⟨hUW (subset_closure h),hx⟩)
    refine ⟨hy.2,?_⟩
    intro i j
    have f (i j) : AnalyticOnNhd ℂ (fun y => g p y i j) (ball (0 : Point) t) := by
      intro y hy'
      have ha : AnalyticAt ℂ (fun x : Point => (p,x)) y := analyticAt_const.prod analyticAt_id
      have hd := (hG i j (p,y) ⟨hUV h,ball_subset_ball (min_le_right _ _) hy'⟩).comp ha
      exact hd
    exact (f i j).eqOn_of_preconnected_of_eventuallyEq (f j i)
      (convex_ball _ _).isPreconnected (mem_ball_self ht)
      ((hEin p (hUV h)).2.1.mono fun _ h' => h' i j) hx
  · intro p h
    have e := bridge.2 (L p) (g p) (hEin p (hUV h)) δ ρ (hI p h)
    refine ⟨e.1,e.2,?_⟩
    rw [show generationPlus (a.input p) = _ from e.1,show generationMinus (a.input p) = _ from e.2]
    exact hfact p h

end ProjectiveTwistorEinsteinGerms.Cards
end
