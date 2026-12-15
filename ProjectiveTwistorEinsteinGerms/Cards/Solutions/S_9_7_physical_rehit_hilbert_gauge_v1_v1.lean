module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_physical_rehit_hilbert_gauge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_physical_rehit_base_spatial_jet_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_raw_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_aux_metric_at_rehit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_developed_raw_metric_at_rehit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cauchy_hit_base_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter Matrix
open scoped BigOperators
open scoped Topology

private theorem jointSpatialSlice (Y : ℂ → P9Pt → MPt) (w v : P9Pt) (a : Index)
    (hY : AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 p.2) (0, w)) :
    let S := fun p : ℂ × P9Pt => Y p.1 p.2 a
    AnalyticAt ℂ (fun ε => fderiv ℂ (Y ε) w v a) 0 ∧
    (fun ε => fderiv ℂ S (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (Y ε) w v a := by
  intro S
  let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj a
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, w)) 0 := analyticAt_id.prod analyticAt_const
  have hS : AnalyticAt ℂ S (0, w) := (pr.analyticAt _).comp hY
  have hD :
      AnalyticAt ℂ (fun p : ℂ × P9Pt => fderiv ℂ S p (0, v)) (0, w) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hS.fderiv
  have hEq : (fun ε => fderiv ℂ S (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (Y ε) w v a := by
    filter_upwards [hLine.continuousAt.eventually hY.eventually_analyticAt] with ε hε
    have hL : HasFDerivAt (fun z : P9Pt => (ε, z))
        ((0 : P9Pt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ P9Pt)) w :=
      (hasFDerivAt_const ε w).prodMk (hasFDerivAt_id w)
    have hYS := (hε.differentiableAt.hasFDerivAt.comp w hL).fderiv
    have hYS' := (pr.hasFDerivAt.comp (ε, w) hε.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (pr ∘ fun p : ℂ × P9Pt => Y p.1 p.2) (ε, w) (0, v) =
      fderiv ℂ (Y ε) w v a
    rw [hYS']
    exact (congrArg (fun d : P9Pt →L[ℂ] MPt => d v a) hYS).symm
  exact ⟨(hD.comp_of_eq hLine rfl).congr hEq, hEq⟩

private theorem metricPairAnalyticAtAmplitude
    (g : ℂ → Matrix Index Index ℂ) (r u : ℂ → MPt)
    (hg : ∀ a b : Index, AnalyticAt ℂ (fun ε => g ε a b) 0)
    (hr : ∀ a : Index, AnalyticAt ℂ (fun ε => r ε a) 0)
    (hu : ∀ a : Index, AnalyticAt ℂ (fun ε => u ε a) 0) :
    AnalyticAt ℂ (fun ε => metricPair (g ε) (r ε) (u ε)) 0 := by
  unfold metricPair dotProduct Matrix.mulVec
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    (hr a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hg a b).fun_mul (hu b))

private theorem metricPairJetEq (hCal : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    (g h : ℂ → Matrix Index Index ℂ) (r r' u u' : ℂ → MPt)
    (hg : ∀ a b : Index, AnalyticAt ℂ (fun ε => g ε a b) 0)
    (hh : ∀ a b : Index, AnalyticAt ℂ (fun ε => h ε a b) 0)
    (hr : ∀ a : Index, AnalyticAt ℂ (fun ε => r ε a) 0)
    (hr' : ∀ a : Index, AnalyticAt ℂ (fun ε => r' ε a) 0)
    (hu : ∀ a : Index, AnalyticAt ℂ (fun ε => u ε a) 0)
    (hu' : ∀ a : Index, AnalyticAt ℂ (fun ε => u' ε a) 0)
    (hG : ∀ a b : Index, jetTrunc N (fun ε => g ε a b) = jetTrunc N (fun ε => h ε a b))
    (hR : ∀ a : Index, jetTrunc N (fun ε => r ε a) = jetTrunc N (fun ε => r' ε a))
    (hU : ∀ a : Index, jetTrunc N (fun ε => u ε a) = jetTrunc N (fun ε => u' ε a)) :
    jetTrunc N (fun ε => metricPair (g ε) (r ε) (u ε)) =
      jetTrunc N (fun ε => metricPair (h ε) (r' ε) (u' ε)) := by
  obtain ⟨_, _, _, _, _, _, hMul, _, _, hSum, _⟩ := hCal.1
  let a₁ := fun (a b : Index) (ε : ℂ) => g ε a b * u ε b
  let a₂ := fun (a b : Index) (ε : ℂ) => h ε a b * u' ε b
  have ha₁ (a b : Index) : AnalyticAt ℂ (a₁ a b) 0 := (hg a b).fun_mul (hu b)
  have ha₂ (a b : Index) : AnalyticAt ℂ (a₂ a b) 0 := (hh a b).fun_mul (hu' b)
  let b₁ := fun (a : Index) (ε : ℂ) => ∑ b : Index, a₁ a b ε
  let b₂ := fun (a : Index) (ε : ℂ) => ∑ b : Index, a₂ a b ε
  have hb₁ (a : Index) : AnalyticAt ℂ (b₁ a) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ => ha₁ a b
  have hb₂ (a : Index) : AnalyticAt ℂ (b₂ a) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ => ha₂ a b
  change jetTrunc N (fun ε => ∑ a : Index, r ε a * b₁ a ε) =
    jetTrunc N (fun ε => ∑ a : Index, r' ε a * b₂ a ε)
  rw [hSum N Finset.univ (fun a ε => r ε a * b₁ a ε) (fun a _ => (hr a).fun_mul (hb₁ a)),
    hSum N Finset.univ (fun a ε => r' ε a * b₂ a ε) (fun a _ => (hr' a).fun_mul (hb₂ a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [hMul N (hr a) (hb₁ a), hMul N (hr' a) (hb₂ a), hR a]
  congr 1
  change jetTrunc N (fun ε => ∑ b : Index, a₁ a b ε) =
    jetTrunc N (fun ε => ∑ b : Index, a₂ a b ε)
  rw [hSum N Finset.univ (a₁ a) (fun b _ => ha₁ a b),
    hSum N Finset.univ (a₂ a) (fun b _ => ha₂ a b)]
  apply Finset.sum_congr rfl
  intro b _
  change jetTrunc N (fun ε => g ε a b * u ε b) =
    jetTrunc N (fun ε => h ε a b * u' ε b)
  rw [hMul N (hg a b) (hu b), hMul N (hh a b) (hu' b), hG a b, hU b]

private theorem metricPairDeveloped (χ : MPt → MPt) (g : MetricField) (x r u : MPt) :
    metricPair (ActualNonlinearMetricPullback.pullback χ g x) r u =
      metricPair (g (χ x)) (fderiv ℂ χ x r) (fderiv ℂ χ x u) := by
  let J := ActualNonlinearMetricPullback.jacobian χ x
  have hJ (v : MPt) : J.mulVec v = fderiv ℂ χ x v :=
    LinearMap.toMatrix'_mulVec (fderiv ℂ χ x).toLinearMap v
  have hDot (A : Matrix Index Index ℂ) (x y : MPt) :
      dotProduct (A.mulVec x) y = dotProduct x (A.transpose.mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  change dotProduct r ((J.transpose * g (χ x) * J).mulVec u) = _
  rw [metricPair, ← hJ r, ← hJ u, hDot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem jointNormalJacobianAnalytic (χ : ℂ → MPt → MPt) (p : ℂ × MPt)
    (hχ : AnalyticAt ℂ (fun q : ℂ × MPt => χ q.1 q.2) p) (a b : Index) :
    AnalyticAt ℂ (fun q : ℂ × MPt => ActualNonlinearMetricPullback.jacobian (χ q.1) q.2 a b) p := by
  let v := (Pi.single b (1 : ℂ) : MPt)
  let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj a
  let form := pr.comp (ContinuousLinearMap.apply ℂ MPt ((0 : ℂ), v))
  have hD : AnalyticAt ℂ (fun q : ℂ × MPt => form (fderiv ℂ (fun y : ℂ × MPt => χ y.1 y.2) q)) p :=
    (form.analyticAt _).comp_of_eq hχ.fderiv rfl
  refine hD.congr ?_
  filter_upwards [hχ.eventually_analyticAt] with q hq
  have hs : HasFDerivAt (fun x : MPt => (q.1, x))
      ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have h := (hq.differentiableAt.hasFDerivAt.comp q.2 hs).fderiv
  rw [ActualNonlinearMetricPullback.jacobian_apply]
  change fderiv ℂ (fun y : ℂ × MPt => χ y.1 y.2) q (0, v) a =
    fderiv ℂ (χ q.1) q.2 v a
  exact (congrArg (fun d : MPt →L[ℂ] MPt => d v a) h).symm

set_option maxHeartbeats 2400000 in
theorem S_9_7_physical_rehit_hilbert_gauge_v1_v1
    (hBase : T_9_7_physical_rehit_base_spatial_jet_v1)
    (hRaw : T_9_7_stored_rehit_raw_contact_v1)
    (hAux : T_9_7_stored_aux_metric_at_rehit_v1)
    (hDev : T_9_7_developed_raw_metric_at_rehit_v1)
    (hHilbert : T_4_2_hilbert_form_holo)
    (hHit : T_5_3_cauchy_hit_base_fderiv)
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_physical_rehit_hilbert_gauge_v1 := by
  intro N P Λ C D L A R U hC hTr hRead hAn hL hRadius hU hField i z hz X Y H Y'
    hX0 hY0 hχ hMet hH hScale hSlope v
  let τ := fun ε => L.physicalHitTime ε i z
  let ρ := fun ε => R.lift.density ε (X ε z)
  let scale := fun ε => L.projectedVelocityScale ε i z
  let g₀ := fun ε => R.lift.auxMetric ε (X ε z)
  let gR := fun ε => R.lift.rawMetric ε (X ε z)
  let gP := fun ε => ActualNonlinearMetricPullback.pullback (L.toNormal ε) (L.metric ε) (X ε z)
  let gY := fun ε => L.metric ε (Y ε z)
  let gY' := fun ε => L.metric ε (Y' ε z)
  let r := fun ε => deriv (R.lift.rayPoint ε i z) (τ ε)
  let u := fun ε => fderiv ℂ (X ε) z v
  let rY := fun ε => fderiv ℂ (L.toNormal ε) (X ε z) (r ε)
  let uY := fun ε => fderiv ℂ (Y ε) z v
  let uY' := fun ε => fderiv ℂ (Y' ε) z v
  let r₀ := fun ε => canonDir (A.frame ε) (P.physicalChart i) (H ε z)
  let rY' := fun ε => scale ε • r₀ ε
  have hzC := (hU i).2 hz
  obtain ⟨hTime, hτ0, _, hτJoint⟩ := hField i z hz
  have hτZero : τ 0 = 0 := hτ0
  have hTime0 : (0 : ℂ) ∈ R.rayDomain i z := mem_of_mem_nhds hTime
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hτ : AnalyticAt ℂ τ 0 := hτJoint.comp_of_eq hLine rfl
  have hRay := (hAn.2.2.2.2.1 i z (Or.inl (Or.inl hzC))).1
  have hXJ : AnalyticAt ℂ (fun p : ℂ × P9Pt => X p.1 p.2) (0, z) := by
    have hArg : AnalyticAt ℂ (fun p : ℂ × P9Pt => (p.1, p.2, L.physicalHitTime p.1 i p.2))
        (0, z) := analyticAt_fst.prod (analyticAt_snd.prod hτJoint)
    exact AnalyticAt.pi fun a => (hRay a).comp_of_eq hArg (by simp [hτ0])
  have hX : AnalyticAt ℂ (fun ε => X ε z) 0 := hXJ.comp_of_eq hLine rfl
  have hYJ : AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 p.2) (0, z) :=
    hχ.comp_of_eq (analyticAt_fst.prod hXJ) rfl
  let cut := ContinuousLinearMap.pi (fun a : Index => hitCoordCLM (P.physicalChart i) a)
  have hCut (w : P9Pt) : cut w = hitBase (P.physicalChart i) w := by
    funext a
    change hitCoordCLM (P.physicalChart i) a w = hitBase (P.physicalChart i) w a
    unfold hitCoordCLM hitBase
    split_ifs <;> rfl
  have hYJ' : AnalyticAt ℂ (fun p : ℂ × P9Pt => Y' p.1 p.2) (0, z) := by
    have hfun : (fun p : ℂ × P9Pt => Y' p.1 p.2) = cut ∘ (fun p => H p.1 p.2) :=
      funext fun p => (hCut (H p.1 p.2)).symm
    rw [hfun]
    exact (cut.analyticAt _).comp hH
  have hY : AnalyticAt ℂ (fun ε => Y ε z) 0 := hYJ.comp_of_eq hLine rfl
  have hY' : AnalyticAt ℂ (fun ε => Y' ε z) 0 := hYJ'.comp_of_eq hLine rfl
  have hHLine : AnalyticAt ℂ (fun ε => H ε z) 0 := hH.comp_of_eq hLine rfl
  have hXR : X 0 z ∈ ball (0 : MPt) R.pointRadius := ball_subset_ball hRadius hX0
  obtain ⟨hRayT, _, _, _, _⟩ := hAn.2.2.2.1 i z (Or.inl hzC) 0 hTime0
  have hRayV : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2) (0, 0) :=
    AnalyticAt.pi hRayT
  have hRy : AnalyticAt ℂ (fun ε => (ε, τ ε)) 0 := analyticAt_id.prod hτ
  have hRr (a : Index) : AnalyticAt ℂ (fun ε => r ε a) 0 := by
    have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z · a) p.2) (0, 0) :=
      hCal.2.1.2.1 (hRayT a)
    have hc : AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z · a) (τ ε)) 0 :=
      ha.comp_of_eq hRy (by rw [hτZero])
    refine hc.congr ?_
    have h0 : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2) (0, τ 0) := by
      rw [hτZero]; exact hRayV
    filter_upwards [hRy.continuousAt.eventually h0.eventually_analyticAt] with ε hε
    have hκ : AnalyticAt ℂ (fun t : ℂ => (ε, t)) (τ ε) := analyticAt_const.prod analyticAt_id
    exact ((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt _
      (hε.comp_of_eq hκ rfl).differentiableAt.hasDerivAt).deriv
  have hRu (a : Index) : AnalyticAt ℂ (fun ε => u ε a) 0 :=
    (jointSpatialSlice X z v a hXJ).1
  have hYu (a : Index) : AnalyticAt ℂ (fun ε => uY ε a) 0 :=
    (jointSpatialSlice Y z v a hYJ).1
  have hY'u (a : Index) : AnalyticAt ℂ (fun ε => uY' ε a) 0 :=
    (jointSpatialSlice Y' z v a hYJ').1
  have hχLine : AnalyticAt ℂ (fun ε => (ε, X ε z)) 0 := analyticAt_id.prod hX
  have hYr (a : Index) : AnalyticAt ℂ (fun ε => rY ε a) 0 := by
    let J := fun ε => ActualNonlinearMetricPullback.jacobian (L.toNormal ε) (X ε z)
    have hJ (a b : Index) : AnalyticAt ℂ (fun ε => J ε a b) 0 :=
      (jointNormalJacobianAnalytic L.toNormal (0, X 0 z) hχ a b).comp_of_eq hχLine rfl
    have hSum : AnalyticAt ℂ (fun ε => (J ε).mulVec (r ε) a) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hJ a b).fun_mul (hRr b)
    exact hSum.congr (Eventually.of_forall fun ε =>
      congrFun (LinearMap.toMatrix'_mulVec (fderiv ℂ (L.toNormal ε) (X ε z)).toLinearMap (r ε)) a)
  have hPULL : (fun ε => metricPair (gP ε) (r ε) (u ε)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => metricPair (gY ε) (rY ε) (uY ε)) := by
    filter_upwards [hχLine.continuousAt.eventually hχ.eventually_analyticAt,
      hLine.continuousAt.eventually hXJ.eventually_analyticAt] with ε hε hx
    have hZL : AnalyticAt ℂ (fun w : P9Pt => (ε, w)) z := analyticAt_const.prod analyticAt_id
    have hXL : AnalyticAt ℂ (fun w => X ε w) z := hx.comp_of_eq hZL rfl
    have hN : AnalyticAt ℂ (fun w => (ε, w)) (X ε z) := analyticAt_const.prod analyticAt_id
    have hNL : AnalyticAt ℂ (L.toNormal ε) (X ε z) := hε.comp_of_eq hN rfl
    have hChain := congrArg (fun d : P9Pt →L[ℂ] MPt => d v)
      (hNL.differentiableAt.hasFDerivAt.comp z hXL.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (Y ε) z v = fderiv ℂ (L.toNormal ε) (X ε z) (u ε) at hChain
    change metricPair (gP ε) (r ε) (u ε) = metricPair (gY ε) (rY ε) (uY ε)
    rw [show uY ε = _ from hChain]
    exact metricPairDeveloped (L.toNormal ε) (L.metric ε) (X ε z) (r ε) (u ε)
  have hρ : AnalyticAt ℂ ρ 0 := (hRead.2.2.2.1 (X 0 z) hXR).1.comp_of_eq hχLine rfl
  have hρ2 : AnalyticAt ℂ (fun ε => ρ ε ^ 2) 0 := hρ.pow 2
  have hG₀ (a b : Index) : AnalyticAt ℂ (fun ε => g₀ ε a b) 0 :=
    (hAn.2.2.1 (X 0 z) hXR a b).comp_of_eq hχLine rfl
  have hGR (a b : Index) : AnalyticAt ℂ (fun ε => gR ε a b) 0 :=
    ((hRead.2.2.2.1 (X 0 z) hXR).2 a b).comp_of_eq hχLine rfl
  have hYLine : AnalyticAt ℂ (fun ε => (ε, Y ε z)) 0 := analyticAt_id.prod hY
  have hY'Line : AnalyticAt ℂ (fun ε => (ε, Y' ε z)) 0 := analyticAt_id.prod hY'
  have hGY (a b : Index) : AnalyticAt ℂ (fun ε => gY ε a b) 0 :=
    (hMet a b).1.comp_of_eq hYLine rfl
  have hGY' (a b : Index) : AnalyticAt ℂ (fun ε => gY' ε a b) 0 :=
    ((hMet a b).1.comp_of_eq hY'Line (by rw [hY0]) :
      AnalyticAt ℂ (fun ε => gY' ε a b) 0)
  have hGP (a b : Index) : AnalyticAt ℂ (fun ε => gP ε a b) 0 := by
    let J := fun ε => ActualNonlinearMetricPullback.jacobian (L.toNormal ε) (X ε z)
    have hJ (a b : Index) : AnalyticAt ℂ (fun ε => J ε a b) 0 :=
      (jointNormalJacobianAnalytic L.toNormal (0, X 0 z) hχ a b).comp_of_eq hχLine rfl
    change AnalyticAt ℂ (fun ε => ∑ j : Index,
      (∑ k : Index, J ε k a * gY ε k j) * J ε j b) 0
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun k _ => (hJ k a).fun_mul (hGY k j)).fun_mul (hJ j b)
  have hNDir (a : Index) :
      AnalyticAt ℂ (fun ε => nullDir (P.physicalChart i) (hitDir (H ε z)) a) 0 := by
    let pr (s : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj s
    have hpr (s : Fin 5) : AnalyticAt ℂ (fun ε => H ε z s) 0 :=
      ((pr s).analyticAt _).comp_of_eq hHLine rfl
    unfold nullDir p1Spinor hitDir
    split_ifs
    · exact analyticAt_const
    · exact analyticAt_const.fun_mul (hpr 4)
    · exact (hpr 3).fun_mul analyticAt_const
    · exact (hpr 3).fun_mul (hpr 4)
  have hR₀ (a : Index) : AnalyticAt ℂ (fun ε => r₀ ε a) 0 := by
    unfold r₀ canonDir Matrix.mulVec dotProduct
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      ((hMet a b).2.comp_of_eq hY'Line rfl).fun_mul (hNDir b)
  have hY'r (a : Index) : AnalyticAt ℂ (fun ε => rY' ε a) 0 :=
    hScale.fun_mul (hR₀ a)
  have hlRay : (fun ε w => L.rayPoint ε i w (L.physicalHitTime ε i w)) = X := by
    funext ε w
    change L.toRawSourceOpticalLift.rayPoint ε i w (L.physicalHitTime ε i w) =
      R.lift.rayPoint ε i w (L.physicalHitTime ε i w)
    rw [hL]
  have hlVel : (fun ε => deriv (L.rayPoint ε i z) (τ ε)) = r := by
    unfold r
    rw [hL]
  obtain ⟨_, _, _, hslope, _, _, _, _, hBasePt, hVel, _⟩ := hTr.2.2.2.2.2 i z hzC
  have hSlopeJet :
      jetTrunc N (fun ε => L.affineSlope ε i z) = jetTrunc N (fun ε => ρ ε ^ 2 * scale ε) :=
    hslope
  have hRJet (a : Index) : jetTrunc N (fun ε => rY ε a) = jetTrunc N (fun ε => rY' ε a) := by
    have h := hVel a
    change jetTrunc N (fun ε => fderiv ℂ (L.toNormal ε)
        ((fun ε w => L.rayPoint ε i w (L.physicalHitTime ε i w)) ε z)
        ((fun ε => deriv (L.rayPoint ε i z) (τ ε)) ε) a) = _ at h
    rw [hlRay, hlVel] at h
    exact h
  have hPJet (a : Index) : jetTrunc N (fun ε => Y ε z a) = jetTrunc N (fun ε => Y' ε z a) := by
    have h := hBasePt a
    change jetTrunc N (fun ε => L.toNormal ε
      ((fun ε w => L.rayPoint ε i w (L.physicalHitTime ε i w)) ε z) a) = _ at h
    rw [hlRay] at h
    exact h
  have hUJet (a : Index) : jetTrunc N (fun ε => uY ε a) = jetTrunc N (fun ε => uY' ε a) := by
    have hAn : AnalyticAt ℂ (fun p : ℂ × P9Pt => L.toNormal p.1
      ((fun ε w => L.rayPoint ε i w (L.physicalHitTime ε i w)) p.1 p.2)) (0, z) := by
      rw [hlRay]; exact hYJ
    have h := hBase N P Λ C D L A R hC hTr i z hzC hAn hYJ' v a
    change jetTrunc N (fun ε => fderiv ℂ (fun w => L.toNormal ε
      ((fun ε w => L.rayPoint ε i w (L.physicalHitTime ε i w)) ε w)) z v a) = _ at h
    rw [hlRay] at h
    exact h
  have hMetricJet (a b : Index) : jetTrunc N (fun ε => gY ε a b) = jetTrunc N (fun ε => gY' ε a b) := by
    let G := fun p : ℂ × MPt => L.metric p.1 p.2 a b
    exact hComp Index N G G (fun ε => Y ε z) (fun ε => Y' ε z) hY hY' (hMet a b).1 (hMet a b).1
      (Eventually.of_forall fun _ => rfl) (funext hPJet)
  have hAuxJet (a b : Index) :
      jetTrunc N (fun ε => g₀ ε a b) = jetTrunc N (fun ε => ρ ε ^ 2 * gR ε a b) :=
    hAux N C R L hRead hAn i z hzC hτZero hτ hXR a b
  have hDevJet (a b : Index) : jetTrunc N (fun ε => gR ε a b) = jetTrunc N (fun ε => gP ε a b) := by
    let W := fun ε => L.rayPoint ε i z (L.physicalHitTime ε i z)
    have hW : W = fun ε => X ε z := funext fun ε => congrFun (congrFun hlRay ε) z
    have hWh : W 0 ∈ ball (0 : MPt) D.pointRadius := by rw [hW]; exact hX0
    have hWa : AnalyticAt ℂ W 0 := by rw [hW]; exact hX
    have hWhi : AnalyticAt ℂ (fun p : ℂ × MPt => L.toNormal p.1 p.2) (0, W 0) := by
      rw [hW]; exact hχ
    have hMetW (c d : Index) :
        AnalyticAt ℂ (fun p : ℂ × MPt => L.metric p.1 p.2 c d) (0, L.toNormal 0 (W 0)) := by
      rw [hW]; exact (hMet c d).1
    have hj := hDev N P Λ C D L A R hTr hRead hL hRadius i z hzC hWh hWa hWhi hMetW a b
    change jetTrunc N (fun ε => L.toRawSourceOpticalLift.rawMetric ε (W ε) a b) =
      jetTrunc N (fun ε => ActualNonlinearMetricPullback.pullback (L.toNormal ε) (L.metric ε) (W ε) a b) at hj
    rw [hL, hW] at hj
    exact hj
  obtain ⟨_, hCong, _, _, _, _, hMul, _⟩ := hCal.1
  let gPρ : ℂ → Matrix Index Index ℂ := fun ε a b => ρ ε ^ 2 * gP ε a b
  have hK (a b : Index) : AnalyticAt ℂ (fun ε => gPρ ε a b) 0 :=
    hρ2.fun_mul (hGP a b)
  have hKJet (a b : Index) : jetTrunc N (fun ε => g₀ ε a b) =
      jetTrunc N (fun ε => ρ ε ^ 2 * gP ε a b) := by
    rw [hAuxJet a b, hMul N hρ2 (hGR a b), hMul N hρ2 (hGP a b), hDevJet a b]
  have hBothMetric :
      jetTrunc N (fun ε => metricPair (g₀ ε) (r ε) (u ε)) =
      jetTrunc N (fun ε => metricPair (gPρ ε) (r ε) (u ε)) :=
    metricPairJetEq hCal N g₀ gPρ r r u u hG₀ hK hRr hRr hRu hRu hKJet
      (fun _ => rfl) (fun _ => rfl)
  have hScaled :
      (fun ε => metricPair (gPρ ε) (r ε) (u ε)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => ρ ε ^ 2 * metricPair (gY ε) (rY ε) (uY ε)) := by
    filter_upwards [hPULL] with ε hε
    have hEq : gPρ ε = ρ ε ^ 2 • gP ε := rfl
    have h : metricPair (ρ ε ^ 2 • gP ε) (r ε) (u ε) =
        ρ ε ^ 2 * metricPair (gP ε) (r ε) (u ε) := by
      simp [metricPair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change metricPair (gPρ ε) (r ε) (u ε) = ρ ε ^ 2 * metricPair (gY ε) (rY ε) (uY ε)
    rw [hEq, h, hε]
  have hBothVectors :
      jetTrunc N (fun ε => metricPair (gY ε) (rY ε) (uY ε)) =
        jetTrunc N (fun ε => metricPair (gY' ε) (rY' ε) (uY' ε)) :=
    metricPairJetEq hCal N gY gY' rY rY' uY uY' hGY hGY' hYr hY'r hYu hY'u hMetricJet hRJet hUJet
  let hil := fun ε => hilbertForm (L.metric ε) (A.frame ε) P.physicalChart i (H ε z)
    (fderiv ℂ (H ε) z v)
  have hHilEv : (fun ε => metricPair (gY' ε) (r₀ ε) (uY' ε)) =ᶠ[𝓝 (0 : ℂ)] hil := by
    filter_upwards [hTr.1, hLine.continuousAt.eventually hH.eventually_analyticAt] with ε hε hh
    have hs : AnalyticAt ℂ (fun p : P9Pt => (ε, p)) z := analyticAt_const.prod analyticAt_id
    have hd : DifferentiableAt ℂ (H ε) z := (hh.comp_of_eq hs rfl).differentiableAt
    have hCutD := (hHit (P.physicalChart i) (H ε z)).comp z hd.hasFDerivAt
    have hCutE := congrArg (fun D : P9Pt →L[ℂ] MPt => D v) hCutD.fderiv
    change uY' ε = cut (fderiv ℂ (H ε) z v) at hCutE
    have he := (hHilbert (L.metric ε) (A.frame ε) (A.geodesic ε)
      A.ambientRadius A.chartRadius A.velocityBound A.timeRadius A.chartRadius
      K5Chart P.physicalChart hε.1 le_rfl).1 i (H ε z) (fderiv ℂ (H ε) z v)
    change metricPair (gY' ε) (r₀ ε) (uY' ε) = _
    rw [hCutE, hCut]
    exact he.symm
  have hHil : AnalyticAt ℂ hil 0 :=
    (metricPairAnalyticAtAmplitude gY' r₀ uY' hGY' hR₀ hY'u).congr hHilEv
  have hEquiv :
      (fun ε => ρ ε ^ 2 * metricPair (gY' ε) (rY' ε) (uY' ε)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => (ρ ε ^ 2 * scale ε) * hil ε) := by
    filter_upwards [hHilEv] with ε he
    change ρ ε ^ 2 * metricPair (gY' ε) (scale ε • r₀ ε) (uY' ε) = _
    simp only [metricPair, smul_dotProduct, smul_eq_mul, mul_assoc]
    change ρ ε ^ 2 * (scale ε * metricPair (gY' ε) (r₀ ε) (uY' ε)) = _
    rw [he]
  have hRawJet : jetTrunc N (fun ε => metricPair (g₀ ε) (r ε) (u ε)) =
      algebraMap ℂ (JetAlgebra N) (k5Alpha z v) :=
    hRaw N C R L U hC hRead hAn hU hField i z hz v
  calc
    _ = jetTrunc N (fun ε => (ρ ε ^ 2 * scale ε) * hil ε) := by
      change jetTrunc N (fun ε => L.affineSlope ε i z * hil ε) = _
      rw [hMul N hSlope hHil, hMul N (hρ2.fun_mul hScale) hHil, hSlopeJet]
    _ = jetTrunc N (fun ε => ρ ε ^ 2 * metricPair (gY' ε) (rY' ε) (uY' ε)) :=
      hCong N hEquiv.symm
    _ = jetTrunc N (fun ε => ρ ε ^ 2 * metricPair (gY ε) (rY ε) (uY ε)) := by
      rw [hMul N hρ2 (metricPairAnalyticAtAmplitude gY' rY' uY' hGY' hY'r hY'u),
        hMul N hρ2 (metricPairAnalyticAtAmplitude gY rY uY hGY hYr hYu), hBothVectors]
    _ = jetTrunc N (fun ε => metricPair (gPρ ε) (r ε) (u ε)) :=
      hCong N hScaled.symm
    _ = jetTrunc N (fun ε => metricPair (g₀ ε) (r ε) (u ε)) := hBothMetric.symm
    _ = _ := hRawJet

end ProjectiveTwistorEinsteinGerms.Cards

end
