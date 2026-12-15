module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_raw_rehit_velocity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_moving_rehit_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_graph_spatial_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_metrics_from_restricted_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology BigOperators

private theorem rehitGraphPositionAnalytic (f : ℂ → MPt → K5Dir → ℂ)
    (p₀ : ℂ × MPt × K5Dir)
    (hf : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => f p.1 p.2.1 p.2.2) p₀) (v : MPt) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun y => f p.1 y p.2.2) p.2.1 v) p₀ := by
  refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v, (0 : K5Dir))).analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hline : HasFDerivAt (fun y : MPt => (p.1, y, p.2.2))
      ((0 : MPt →L[ℂ] ℂ).prod
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir))) p.2.1 :=
    (hasFDerivAt_const p.1 p.2.1).prodMk
      ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1))
  exact (congrArg (fun D : MPt →L[ℂ] ℂ => D v)
    (hp.differentiableAt.hasFDerivAt.comp p.2.1 hline).fderiv).symm

private theorem rehitMetricPairBasis (M : Matrix Index Index ℂ) (v : MPt) (b : Index) :
    metricPair M v (Pi.single b 1) = M.transpose.mulVec v b := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem rehitFiniteMatrixLeftInverse (hCal : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    (M : ℂ → Matrix Index Index ℂ) (hM : ∀ a b, AnalyticAt ℂ (fun ε => M ε a b) 0)
    (hDet : (M 0).det ≠ 0) :
    let J : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => M ε a b)
    let I : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => (M ε)⁻¹ a b)
    I * J = 1 := by
  intro J I
  obtain ⟨_, hCong, _, hZero, hOne, _, hMul, _, _, hSum, _⟩ := hCal.1
  have hInv := AnalyticMatrixInverse.analyticAt_inverse_component M hM hDet
  have hNear := (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hDet
  ext a b
  change (∑ c : Index, jetTrunc N (fun ε => (M ε)⁻¹ a c) * jetTrunc N (fun ε => M ε c b)) =
    (1 : Matrix Index Index (JetAlgebra N)) a b
  have hSum₁ := hSum N Finset.univ (fun c ε => (M ε)⁻¹ a c * M ε c b)
    (fun c _ => (hInv a c).fun_mul (hM c b))
  have hSum₂ := hSum₁.trans
    (Finset.sum_congr rfl fun c _ => hMul N (hInv a c) (hM c b))
  have hPt : (fun ε => ∑ c : Index, (M ε)⁻¹ a c * M ε c b) =ᶠ[𝓝 (0 : ℂ)]
      fun _ => if a = b then 1 else 0 := by
    filter_upwards [hNear] with ε he
    change ((M ε)⁻¹ * M ε) a b = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he), Matrix.one_apply]
  have hVal : jetTrunc N (fun _ => if a = b then 1 else 0) = if a = b then 1 else 0 := by
    by_cases he : a = b
    · simpa only [ite_eq_left he] using hOne N
    · simpa only [ite_eq_right he] using hZero N
  exact hSum₂.symm.trans ((hCong N hPt).trans (hVal.trans (by rw [Matrix.one_apply])))

/-- Read one actual ray at its physical clock. The angular coordinates
are recovered from slots 2 and 4 of its finite incidence point. -/
private theorem rehitRayAtItsClock (hCal : T_5_ft14_step_jet_calculus_v1)
    (hMove : T_9_7_stored_moving_rehit_incidence_v1)
    (m : ℕ) (C : GenerationStage m) (R : SourceStageReadout) (L : FiniteSourceMetricLift)
    (i : K5Chart) (z : P9Pt) (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R)
    (hAn : IsAnalyticSourceReadout C R) (hz : z ∈ C.chart i)
    (hDomain : R.rayDomain i z ∈ 𝓝 (0 : ℂ))
    (hτ : AnalyticAt ℂ (fun ε => L.physicalHitTime ε i z) 0) (hτ₀ : L.physicalHitTime 0 i z = 0) :
    let τ := fun ε => L.physicalHitTime ε i z
    let X := fun ε => R.lift.rayPoint ε i z (τ ε)
    let Q := fun ε => ![(R.lift.rayDir ε i z (τ ε)).1,(R.lift.rayDir ε i z (τ ε)).2]
    let V := fun ε => deriv (R.lift.rayPoint ε i z) (τ ε)
    let q : K5Dir := ![z 2,z 4]
    AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ V 0 ∧
    jetTruncVec m Q = jetTruncVec m (fun _ => q) ∧
    ∀ v : MPt, jetTrunc m (fun ε => metricPair (R.lift.auxMetric ε (X ε)) (V ε) v) =
      jetTrunc m (fun ε => fderiv ℂ (fun y => R.lift.graph ε i y (Q ε)) (X ε) v) := by
  intro τ X Q V q
  let x := fun u : ℂ × ℂ => R.lift.rayPoint u.1 i z u.2
  let angle := fun u : ℂ × ℂ => ![(R.lift.rayDir u.1 i z u.2).1,(R.lift.rayDir u.1 i z u.2).2]
  have h0 : (0 : ℂ) ∈ R.rayDomain i z := mem_of_mem_nhds hDomain
  obtain ⟨hX, hQ, _, _, _⟩ := hAn.2.2.2.1 i z (Or.inl hz) 0 h0
  have hx : AnalyticAt ℂ x (0,0) := AnalyticAt.pi hX
  have hq : AnalyticAt ℂ angle (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro s
    fin_cases s
    · exact analyticAt_fst.comp hQ
    · exact analyticAt_snd.comp hQ
  have hVel (a : Index) :
      AnalyticAt ℂ (fun u : ℂ × ℂ => deriv (R.lift.rayPoint u.1 i z) u.2 a) (0,0) := by
    refine (hCal.2.1.2.1 (hX a)).congr ?_
    filter_upwards [hx.eventually_analyticAt] with u hu
    have hLine : AnalyticAt ℂ (fun t : ℂ => (u.1,t)) u.2 := analyticAt_const.prod analyticAt_id
    have hA := (hu.comp_of_eq hLine rfl).differentiableAt.hasDerivAt
    exact ((ContinuousLinearMap.proj (R := ℂ) a).hasFDerivAt.comp_hasDerivAt u.2 hA).deriv
  let path := fun ε : ℂ => (ε,τ ε)
  have hPath : AnalyticAt ℂ path 0 := analyticAt_id.prod hτ
  have hPath₀ : path 0 = (0,0) := Prod.ext rfl hτ₀
  obtain ⟨hInc,hCov⟩ := hMove m C R L hC hR hAn i z hz hDomain hτ₀ hτ
  have hAngle : jetTruncVec m Q = jetTruncVec m (fun _ => q) := by
    funext s
    fin_cases s
    · exact (hInc 2).trans (hCal.1.2.2.1 m (z 2)).symm
    · exact (hInc 4).trans (hCal.1.2.2.1 m (z 4)).symm
  refine ⟨hx.comp_of_eq hPath hPath₀, hq.comp_of_eq hPath hPath₀, ?_, hAngle, hCov⟩
  apply AnalyticAt.pi
  intro a
  exact (hVel a).comp_of_eq hPath hPath₀

private theorem rehitMatrixVectorJet (hCal : T_5_ft14_step_jet_calculus_v1) (m : ℕ)
    (M : ℂ → Matrix Index Index ℂ) (v : ℂ → MPt)
    (hM : ∀ a b : Index, AnalyticAt ℂ (fun ε => M ε a b) 0)
    (hv : ∀ a : Index, AnalyticAt ℂ (fun ε => v ε a) 0) :
    jetTruncVec m (fun ε => (M ε).mulVec (v ε)) =
      Matrix.mulVec (Matrix.of (fun a b : Index => jetTrunc m (fun ε => M ε a b))) (jetTruncVec m v) := by
  obtain ⟨_, _, _, _, _, _, hMul, _, _, hSum, _⟩ := hCal.1
  funext a
  change jetTrunc m (fun ε => ∑ b : Index, M ε a b * v ε b) =
    ∑ b : Index, jetTrunc m (fun ε => M ε a b) * jetTrunc m (fun ε => v ε b)
  exact (hSum m Finset.univ (fun b ε => M ε a b * v ε b)
    (fun b _ => (hM a b).fun_mul (hv b))).trans
    (Finset.sum_congr rfl fun b _ => hMul m (hM a b) (hv b))

set_option maxHeartbeats 800000 in
theorem S_9_7_adjacent_raw_rehit_velocity_v1_v1
    (hMove : T_9_7_stored_moving_rehit_incidence_v1)
    (hSpatial : T_9_7_adjacent_source_graph_spatial_jets_v1)
    (hMetrics : T_9_7_adjacent_source_metrics_from_restricted_graph_v1)
    (hTrunc : T_6_jet_trunc_truncate)
    (hCal : T_5_ft14_step_jet_calculus_v1)
    (hComp : T_6_jet_multivariate_comp_congruent) :
    T_9_7_adjacent_raw_rehit_velocity_v1 := by
  intro k P a E N p L L' i z R R' U r x₀ q τ X Q V hFR hp hL hL'
    hRestr hDensity hz hz' hx hq hτ hτ' hτ₀ hτ₀' hBase
  let rawX := fun (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout) ε => Rₘ.lift.rayPoint ε i z (τ M ε)
  let rawQ := fun (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout) ε =>
    ![(Rₘ.lift.rayDir ε i z (τ M ε)).1,(Rₘ.lift.rayDir ε i z (τ M ε)).2]
  let rawV := fun (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout) ε =>
    deriv (Rₘ.lift.rayPoint ε i z) (τ M ε)
  have hXEq (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout)
      (he : M.toRawSourceOpticalLift = Rₘ.lift) : X M = rawX M Rₘ := by
    funext ε
    exact congrArg (fun T : RawSourceOpticalLift => T.rayPoint ε i z (τ M ε)) he
  have hQEq (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout)
      (he : M.toRawSourceOpticalLift = Rₘ.lift) : Q M = rawQ M Rₘ := by
    funext ε
    exact congrArg (fun T : RawSourceOpticalLift =>
      ![(T.rayDir ε i z (τ M ε)).1,(T.rayDir ε i z (τ M ε)).2]) he
  have hVEq (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout)
      (he : M.toRawSourceOpticalLift = Rₘ.lift) : V M = rawV M Rₘ := by
    funext ε
    exact congrArg (fun T : RawSourceOpticalLift => deriv (T.rayPoint ε i z) (τ M ε)) he
  have hC (m : ℕ) : IsFiniteContactStage (E.stage m p) :=
    (hFR.1.1.1.2.2.2 p hp).1 m
  have hR (m : ℕ) : IsSourceStageReadout (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp m).1.1.1
  have hAn (m : ℕ) : IsAnalyticSourceReadout (E.stage m p) (E.readout m p) :=
    (hFR.2.1 p hp m).1
  have hDom (m : ℕ) (hzₘ : z ∈ (E.stage m p).chart i) :
      (E.readout m p).rayDomain i z ∈ 𝓝 (0 : ℂ) := by
    have h := (hFR.1.2 p hp m).1.1.2.2.1 i z hzₘ
    exact h.1.mem_nhds h.2.2.1
  have hFlat (m : ℕ) (hzₘ : z ∈ (E.stage m p).chart i) :=
    ((hFR.2.2.2.2 p hp).2 m).2.2.2 i z hzₘ
  let X₀ := rawX L R
  let X₁ := rawX L' R'
  let Q₀ := rawQ L R
  let Q₁ := rawQ L' R'
  let V₀ := rawV L R
  let V₁ := rawV L' R'
  obtain ⟨hX₀, hQ₀, hV₀, hAngles₀, hConormal₀⟩ :=
    rehitRayAtItsClock hCal hMove N (E.stage N p) R L i z (hC N) (hR N) (hAn N) hz
      (hDom N hz) hτ hτ₀
  obtain ⟨hX₁, hQ₁, hV₁, hAngles₁, hConormal₁⟩ :=
    rehitRayAtItsClock hCal hMove (N + 1) (E.stage (N + 1) p) R' L' i z
      (hC (N + 1)) (hR (N + 1)) (hAn (N + 1)) hz'
      (hDom (N + 1) hz') hτ' hτ₀'
  have hSameX : jetTruncVec N X₀ = jetTruncVec N X₁ := by
    rwa [hXEq L R hL, hXEq L' R' hL'] at hBase
  have hCenterX₀ : X₀ 0 = x₀ := by
    change R.lift.rayPoint 0 i z (τ L 0) = x₀
    rw [hτ₀]
    exact (hFlat N hz).1
  have hCenterX₁ : X₁ 0 = x₀ := by
    change R'.lift.rayPoint 0 i z (τ L' 0) = x₀
    rw [hτ₀']
    exact (hFlat (N + 1) hz').1
  have hCenterQ₀ : Q₀ 0 = q := by
    change ![(R.lift.rayDir 0 i z (τ L 0)).1,(R.lift.rayDir 0 i z (τ L 0)).2] = _
    rw [hτ₀, (hFlat N hz).2.1]
  have hCenterQ₁ : Q₁ 0 = q := by
    change ![(R'.lift.rayDir 0 i z (τ L' 0)).1,(R'.lift.rayDir 0 i z (τ L' 0)).2] = _
    rw [hτ₀', (hFlat (N + 1) hz').2.1]
  have hNear : ∀ᶠ x in 𝓝 x₀, x ∈ U := (isOpen_ball.inter isOpen_ball).mem_nhds hx
  have hq₀ : ‖q‖ < R.directionRadius := hq.trans_le (min_le_left _ _)
  have hq₁ : ‖q‖ < R'.directionRadius := hq.trans_le (min_le_right _ _)
  have cut (f : ℂ → ℂ) := hTrunc N (N + 1) (Nat.le_succ N) f
  have hAngles₁ₙ : jetTruncVec N Q₁ = jetTruncVec N (fun _ => q) := by
    funext c
    exact (cut _).symm.trans ((congrArg (restriction N) (congrFun hAngles₁ c)).trans (cut _))
  let G := fun (Rₘ : SourceStageReadout) (v : MPt) (w : ℂ × MPt × K5Dir) =>
    fderiv ℂ (fun y => Rₘ.lift.graph w.1 i y w.2.2) w.2.1 v
  have hGradA (m : ℕ) (hxₘ : x₀ ∈ ball (0 : MPt) (E.readout m p).pointRadius)
      (hqₘ : ‖q‖ < (E.readout m p).directionRadius) (v : MPt) :
      AnalyticAt ℂ (G (E.readout m p) v) (0,x₀,q) :=
    rehitGraphPositionAnalytic (fun ε => (E.readout m p).lift.graph ε i)
      (0,x₀,q) ((hAn m).1 i x₀ hxₘ q hqₘ) v
  have hFixAngle (Rₘ : SourceStageReadout) (v : MPt) (Xₘ : ℂ → MPt) (Qₘ : ℂ → K5Dir)
      (hxₘ : AnalyticAt ℂ Xₘ 0) (hqₘ : AnalyticAt ℂ Qₘ 0)
      (hXeq : Xₘ 0 = x₀) (hQeq : Qₘ 0 = q)
      (hEq : jetTruncVec N Qₘ = jetTruncVec N (fun _ => q))
      (hA : AnalyticAt ℂ (G Rₘ v) (0,x₀,q)) :
      jetTrunc N (fun ε => G Rₘ v (ε,Xₘ ε,Qₘ ε)) =
        jetTrunc N (fun ε => G Rₘ v (ε,Xₘ ε,q)) := by
    let f := fun w : ℂ × K5Dir => G Rₘ v (w.1,Xₘ w.1,w.2)
    let e := fun w : ℂ × K5Dir => (w.1,Xₘ w.1,w.2)
    have hPr : AnalyticAt ℂ (fun w : ℂ × K5Dir => w.1) (0,Qₘ 0) := analyticAt_fst
    have hXc : AnalyticAt ℂ (fun w : ℂ × K5Dir => Xₘ w.1) (0,Qₘ 0) :=
      hxₘ.comp_of_eq hPr rfl
    have he : AnalyticAt ℂ e (0,Qₘ 0) := analyticAt_fst.prod (hXc.prod analyticAt_snd)
    have hE : e (0,Qₘ 0) = (0,x₀,q) := Prod.ext rfl (Prod.ext hXeq hQeq)
    have hf : AnalyticAt ℂ f (0,Qₘ 0) := hA.comp_of_eq he hE
    exact hComp (Fin 2) N f f Qₘ (fun _ => q) hqₘ analyticAt_const hf hf
      (Filter.Eventually.of_forall fun _ => rfl) hEq
  have hGrad (v : MPt) :
      jetTrunc N (fun ε => G R v (ε,X₀ ε,Q₀ ε)) =
        jetTrunc N (fun ε => G R' v (ε,X₁ ε,Q₁ ε)) := by
    have hFree₀ : AnalyticAt ℂ (fun w : ℂ × MPt => G R v (w.1,w.2,q)) (0,X₀ 0) := by
      rw [hCenterX₀]
      let e := fun w : ℂ × MPt => (w.1,w.2,q)
      have he : AnalyticAt ℂ e (0,x₀) :=
        analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
      exact (hGradA N hx.1 hq₀ v).comp_of_eq he rfl
    have hFree₁ : AnalyticAt ℂ (fun w : ℂ × MPt => G R' v (w.1,w.2,q)) (0,X₀ 0) := by
      rw [hCenterX₀]
      let e := fun w : ℂ × MPt => (w.1,w.2,q)
      have he : AnalyticAt ℂ e (0,x₀) :=
        analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
      exact (hGradA (N + 1) hx.2 hq₁ v).comp_of_eq he rfl
    have hFixed : ∀ᶠ x in 𝓝 (X₀ 0),
        jetTrunc N (fun ε => G R v (ε,x,q)) = jetTrunc N (fun ε => G R' v (ε,x,q)) := by
      rw [hCenterX₀]
      filter_upwards [hNear] with x hx₁
      exact ((hSpatial N (E.stage N p) (E.stage (N + 1) p) R R' (hR N) (hR (N + 1))
        (hAn N) (hAn (N + 1)) hRestr x hx₁ i q hq).2 v).symm
    exact (hFixAngle R v X₀ Q₀ hX₀ hQ₀ hCenterX₀ hCenterQ₀ hAngles₀ (hGradA N hx.1 hq₀ v)).trans
      ((hComp Index N (fun w => G R v (w.1,w.2,q)) (fun w => G R' v (w.1,w.2,q))
        X₀ X₁ hX₀ hX₁ hFree₀ hFree₁ hFixed hSameX).trans
        (hFixAngle R' v X₁ Q₁ hX₁ hQ₁ hCenterX₁ hCenterQ₁ hAngles₁ₙ
          (hGradA (N + 1) hx.2 hq₁ v)).symm)
  let M₀ := fun ε => (R.lift.auxMetric ε (X₀ ε)).transpose
  let M₁ := fun ε => (R'.lift.auxMetric ε (X₁ ε)).transpose
  have hM₀ (a b : Index) : AnalyticAt ℂ (fun ε => M₀ ε a b) 0 :=
    ((hAn N).2.2.1 x₀ hx.1 b a).comp_of_eq
      (show AnalyticAt ℂ (fun ε : ℂ => (ε,X₀ ε)) 0 from analyticAt_id.prod hX₀)
      (Prod.ext rfl hCenterX₀)
  have hM₁ (a b : Index) : AnalyticAt ℂ (fun ε => M₁ ε a b) 0 :=
    ((hAn (N + 1)).2.2.1 x₀ hx.2 b a).comp_of_eq
      (show AnalyticAt ℂ (fun ε : ℂ => (ε,X₁ ε)) 0 from analyticAt_id.prod hX₁)
      (Prod.ext rfl hCenterX₁)
  have hMDet : (M₀ 0).det ≠ 0 := by
    change (R.lift.auxMetric 0 (X₀ 0)).transpose.det ≠ 0
    rw [Matrix.det_transpose,hCenterX₀]
    exact ((hR N).2.2.1.2.1 x₀ hx.1).1
  let B₀ : Matrix Index Index (JetAlgebra N) := Matrix.of fun a b => jetTrunc N (fun ε => M₀ ε a b)
  let B₁ : Matrix Index Index (JetAlgebra N) := Matrix.of fun a b => jetTrunc N (fun ε => M₁ ε a b)
  have hAB : B₀ = B₁ := by
    ext b c
    have hField : ∀ᶠ x in 𝓝 (X₀ 0),
        jetTrunc N (fun ε => R.lift.auxMetric ε x c b) =
          jetTrunc N (fun ε => R'.lift.auxMetric ε x c b) := by
      rw [hCenterX₀]
      exact hNear.mono fun x hx' => ((hMetrics P a E N p hFR hp hRestr hDensity x hx' c b).1).symm
    exact hComp Index N (fun w => R.lift.auxMetric w.1 w.2 c b)
      (fun w => R'.lift.auxMetric w.1 w.2 c b) X₀ X₁ hX₀ hX₁
      (by rw [hCenterX₀]; exact (hAn N).2.2.1 x₀ hx.1 c b)
      (by rw [hCenterX₀]; exact (hAn (N + 1)).2.2.1 x₀ hx.2 c b) hField hSameX
  have hPair₀ (b : Index) :
      jetTrunc N (fun ε => (M₀ ε).mulVec (V₀ ε) b) =
        jetTrunc N (fun ε => G R (Pi.single b 1) (ε,X₀ ε,Q₀ ε)) := by
    simpa only [rehitMetricPairBasis] using hConormal₀ (Pi.single b 1)
  have hPair₁ (b : Index) :
      jetTrunc N (fun ε => (M₁ ε).mulVec (V₁ ε) b) =
        jetTrunc N (fun ε => G R' (Pi.single b 1) (ε,X₁ ε,Q₁ ε)) := by
    have h := hConormal₁ (Pi.single b 1)
    have h' : jetTrunc (N + 1) (fun ε => (M₁ ε).mulVec (V₁ ε) b) =
        jetTrunc (N + 1) (fun ε => G R' (Pi.single b 1) (ε,X₁ ε,Q₁ ε)) := by
      simpa only [rehitMetricPairBasis] using h
    exact (cut _).symm.trans ((congrArg (restriction N) h').trans (cut _))
  have hProd : B₀.mulVec (jetTruncVec N V₀) = B₀.mulVec (jetTruncVec N V₁) := by
    have hMV₀ := rehitMatrixVectorJet hCal N M₀ V₀ hM₀
      (fun b => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt _).comp hV₀)
    have hMV₁ := rehitMatrixVectorJet hCal N M₁ V₁ hM₁
      (fun b => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt _).comp hV₁)
    have h := funext fun b => (hPair₀ b).trans ((hGrad (Pi.single b 1)).trans (hPair₁ b).symm)
    change jetTruncVec N (fun ε => (M₁ ε).mulVec (V₁ ε)) = B₁.mulVec (jetTruncVec N V₁) at hMV₁
    rw [← hAB] at hMV₁
    exact hMV₀.symm.trans (h.trans hMV₁)
  let BInv : Matrix Index Index (JetAlgebra N) := Matrix.of fun a b => jetTrunc N (fun ε => (M₀ ε)⁻¹ a b)
  have hInv : BInv * B₀ = 1 := rehitFiniteMatrixLeftInverse hCal N M₀ hM₀ hMDet
  have hSameV : jetTruncVec N V₀ = jetTruncVec N V₁ := by
    have h := congrArg BInv.mulVec hProd
    simpa only [Matrix.mulVec_mulVec,hInv,Matrix.one_mulVec] using h
  rw [hXEq L R hL, hXEq L' R' hL', hVEq L R hL, hVEq L' R' hL', hQEq L R hL, hQEq L' R' hL']
  exact ⟨hX₀,hX₁,hV₀,hV₁,hAngles₀,hAngles₁,hSameV⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
