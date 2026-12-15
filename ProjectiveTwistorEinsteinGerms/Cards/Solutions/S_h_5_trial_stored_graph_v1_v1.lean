module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_stored_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_scalar_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_lift_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical

private theorem h5Stored_overlap_mono {s r : ℝ} (hs : 0 < s) (hr : s ≤ r)
    {σ τ : P1P1Chart} {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap s σ τ) :
    p ∈ p1p1Overlap r σ τ :=
  ⟨⟨hp.1.1.trans_le hr, fun h => (inv_anti₀ hs hr).trans_lt (hp.1.2 h)⟩,
   ⟨hp.2.1.trans_le hr, fun h => (inv_anti₀ hs hr).trans_lt (hp.2.2 h)⟩⟩

private theorem h5Stored_four {M : ℕ} (f : K5Dir → JetAlgebra M) (x : MPt)
    (h : ∀ a b : Bool,
      f ![if a then 1 else 0,if b then 1 else 0] =
        algebraMap ℂ (JetAlgebra M) (ft2FlatScalar (false,false) x
          ![if a then 1 else 0,if b then 1 else 0])) :
    finiteScalarFourEvaluation f = fun a => algebraMap ℂ (JetAlgebra M) (x a) := by
  have h00 := h false false
  have h10 := h true false
  have h01 := h false true
  have h11 := h true true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h00 h10 h01 h11
  funext a
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j <;>
    simp [finiteScalarFourEvaluation, h00,h10,h01,h11,ft2FlatScalar,p1Hat,p1Other, map_add]
  all_goals ring

set_option maxHeartbeats 700000 in
theorem S_h_5_trial_stored_graph_v1_v1
    (uniq : T_5_2_scalar_uniqueness_v1) (cal : T_5_ft14_step_jet_calculus_v1)
    (cover : T_5_moser_flat_reference_cover_v1) (scalar : T_5_moser_scalar_residue_v1)
    (trial : T_5_moser_trial_scalar_v1) (res : T_6_jet_trunc_residue)
    (liftA : T_6_jet_lift_analytic) (liftT : T_6_jet_trunc_lift)
    (comp : T_6_jet_multivariate_comp_inner) :
    T_h_5_trial_stored_graph_v1 := by
  intro k P a E N p hFixed hp h C T R x hx
  let M := N+1
  obtain ⟨rp,rd,ρ,_,_,h55,_,_,_⟩ := h
  have hG : FT14LightStageGraphHyp P C rp rd ρ := h55.2.1
  have hRead := h55.2.2.2.2.2.1
  have hxp : x ∈ Metric.ball (0 : MPt) rp := by
    rw [← hRead.1]
    exact Metric.ball_subset_ball (min_le_right R.baseRadius T.pointRadius) hx
  have hxR : x ∈ Metric.ball (0 : MPt) R.baseRadius :=
    Metric.ball_subset_ball (min_le_left R.baseRadius T.pointRadius) hx
  have hRR (y : K5Dir) : y ∈ finiteScalarDirectionDomain (min R.directionRadius T.directionRadius) ↔
      y ∈ finiteScalarDirectionDomain (min R.directionRadius rd) := by rw [hRead.2.1]
  let r := min R.directionRadius rd
  have hrd := hG.2.2.2.1
  have hr : 1 < r := lt_min R.wide hrd
  have hFlat := (cal.2.2.2.1 C h55.1 hG.1 hG.2.1 hrd hG.2.2.2.2.2.1).2
  have hBody (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) :
      stagePointJetBody M (C.point i j z) = k5Transition i j z := by
    rw [← hFlat i j z hz]
    exact funext fun d => (cal.1.1 M (C.point i j z d)).symm
  have hR := R.joint.normalized x hxR
  have hFour := ((hFixed.2.2.2.2 p hp).2 N).2.1 x
    (show x ∈ Metric.ball (0 : MPt) T.pointRadius by rw [hRead.1]; exact hxp)
  let G : FiniteScalarFamily M := fun i => C.graph i x
  let F := finiteTrialScalarOfLower G
  have hHol (i : K5Chart) : JetHolomorphicOn M (G i) (finiteScalarDirectionDomain r) := by
    intro d
    have e : Differentiable ℂ (fun q : K5Dir => (x,q)) := fun q =>
      (show AnalyticAt ℂ (fun q : K5Dir => (x,q)) q from
        analyticAt_const.prod analyticAt_id).differentiableAt
    apply (hG.2.2.2.2.2.2.1 i d).comp e.differentiableOn
    intro q hq
    refine ⟨hxp, ?_⟩
    change q ∈ Metric.ball (0 : K5Dir) rd
    rw [Metric.mem_ball, dist_zero_right]
    apply (pi_norm_lt_iff (lt_trans zero_lt_one hrd)).mpr
    intro j
    fin_cases j
    · exact hq.1.trans_le (min_le_right R.directionRadius rd)
    · exact hq.2.trans_le (min_le_right R.directionRadius rd)
  have hFa (i : K5Chart) (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain r) :
      AnalyticAt ℂ (F i) (0,q) :=
    scalar.2.2.2.2.2.2.2.1 (G i) (scalar.1 r) (hHol i) q hq
  have normG : IsNormalizedFiniteScalarFamilyOn C G x r := by
    refine ⟨hHol, ?_, h5Stored_four _ _ hFour.2⟩
    intro σ τ u hu
    let i := σ.swap
    let j := τ.swap
    let q := trialDirection u
    let S := fun e => finiteTrialScalarGraph F i (e,q)
    let Y := fun e => finiteTrialScalarImage C F i j (e,q)
    let Z := finiteScalarFamilyGraphPoint (G i) u
    let W := stagePointJetEval M (C.point i j) Z
    have hov := cover.2.2.2.2.2 C _ x R.directionRadius R.wide hBody hR σ τ u
      (h5Stored_overlap_mono (lt_trans zero_lt_one hr) (min_le_left _ _) hu)
    have eflat : (fun q => F i (0,q)) = ft2FlatScalar i x := by
      funext q
      exact (cal.1.1 M _).trans (hG.2.2.2.2.2.2.2.1 i x hxp q)
    have hc : S 0 = flatScalarReferencePoint σ x u :=
      congrArg (fun f => k5Jet1 f q) eflat
    have hsrc : S 0 ∈ C.overlap i j := by rw [hc,← hov.1]; exact hov.2.1
    have hZ : stagePointJetBody M Z = S 0 := funext fun d => res M (fun e => S e d)
    refine ⟨by rwa [hZ], ?_⟩
    have fs := hFa i q ⟨hu.1.1,hu.2.1⟩
    have hW : jetTruncVec M Y = W := trial.2.2.2.2.2.1 C hG.1 F i j (fun _ => q)
      analyticAt_const fs hsrc
    have yJoint := trial.2.1 C hG.1 F i j q fs hsrc
    have yA : AnalyticAt ℂ Y 0 := yJoint.comp (f := fun e : ℂ => (e,q))
      (analyticAt_id.prod analyticAt_const)
    let Q := fun e => k5GraphQ (Y e)
    let Qp := fun e => (![jetLift M (W 2) e,jetLift M (W 4) e] : K5Dir)
    have qA : AnalyticAt ℂ Q 0 := trial.1 yA
    have pA : AnalyticAt ℂ Qp 0 := by
      apply analyticAt_pi_iff.mpr
      intro l
      fin_cases l
      · exact liftA M (W 2) 0
      · exact liftA M (W 4) 0
    have qEq : jetTruncVec M Q = jetTruncVec M Qp := by
      funext l
      fin_cases l
      · exact (congrFun hW 2).trans (liftT M (W 2)).symm
      · exact (congrFun hW 4).trans (liftT M (W 4)).symm
    have qIn : Q 0 ∈ finiteScalarDirectionDomain r :=
      (trial.2.2.2.2.2.2.2.2.2.1 C F r hr hBody σ τ u hu hsrc).2.2
    have fQ := hFa j (Q 0) qIn
    let V := fun e => finiteTrialScalarTarget C F i j (e,q)
    have vA : AnalyticAt ℂ V 0 :=
      (trial.2.2.2.2.1 C F i j q yJoint fQ).comp (f := fun e : ℂ => (e,q))
        (analyticAt_id.prod analyticAt_const)
    have law : jetTruncVec M Y = jetTruncVec M V := by
      funext d
      exact hG.2.2.2.2.1 x hxp σ τ u
        (h5Stored_overlap_mono (lt_trans zero_lt_one hr) (min_le_right _ _) hu) d
    calc
      finiteScalarEval (G j) (W 2) (W 4) =
          jetTrunc M (fun e => F j (e,Q e)) := (comp (Fin 2) M (F j) Q Qp qA pA fQ qEq).symm
      _ = jetTrunc M (fun e => k5GraphU (V e)) := by
        congr 1
        funext e
        simp [V,finiteTrialScalarTarget,finiteTrialScalarGraph,k5Jet1,k5GraphU,Q,Y]
      _ = finitePointU (jetTruncVec M V) := trial.2.2.2.2.2.2.1 M V vA
      _ = W 0 + W 2 * W 1 := by rw [← law,hW]; rfl
  have eq (i : K5Chart) (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain r) :
      R.scalar i x q = C.graph i x q := by
    apply uniq.2.1 M C hG.1 hBody x R.directionRadius r R.wide hr _ _ hR normG i q
    rwa [min_eq_right (min_le_left R.directionRadius rd)]
  intro i q hq
  have qr : q ∈ finiteScalarDirectionDomain r := (hRR q).mp hq
  refine ⟨eq i q qr, ?_⟩
  intro ε
  have ee : (fun t => jetLift M (R.scalar i x t) ε) =ᶠ[𝓝 q] ft4GraphLift C.graph ε i x := by
    filter_upwards [(scalar.1 r).mem_nhds qr] with t ht
    exact congrArg (fun z => jetLift M z ε) (eq i t ht)
  let f : K5Dir → ℂ := fun t => jetLift M (R.scalar i x t) ε
  let g := ft4GraphLift C.graph ε i x
  have vv : f q = g q := ee.eq_of_nhds
  have dd : fderiv ℂ f q = fderiv ℂ g q := ee.fderiv_eq
  change k5Jet1 f q = k5Jet1 g q
  unfold k5Jet1
  rw [vv,dd]

end ProjectiveTwistorEinsteinGerms.Cards

end
