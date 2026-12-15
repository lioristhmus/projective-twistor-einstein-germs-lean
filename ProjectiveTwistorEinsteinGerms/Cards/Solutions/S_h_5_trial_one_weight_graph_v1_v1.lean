module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_stored_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_moser_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_lift_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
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

private theorem mg_tube_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩


private theorem mg_overlap_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨mg_tube_sub hδ hr hz.1, hz.2.1, mg_tube_sub hδ hr hz.2.2⟩


private theorem mg_ft2FlatScalar_jet (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] := by
  let a := x (p1Hat i.2, p1Hat i.1)
  let b := x (p1Other i.2, p1Hat i.1)
  let c := x (p1Hat i.2, p1Other i.1)
  let d := x (p1Other i.2, p1Other i.1)
  let π₀ := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ)
  have h := (((hasFDerivAt_const (𝕜 := ℂ) a q).add (π₀.hasFDerivAt.mul_const b)).add
    (π₁.hasFDerivAt.mul_const c)).add ((π₀.hasFDerivAt.mul π₁.hasFDerivAt).mul_const d)
  unfold k5Jet1
  have eqd : fderiv ℂ (ft2FlatScalar i x) q = _ := h.fderiv
  rw [eqd]
  funext l
  fin_cases l <;> simp [ft2FlatScalar, π₀, π₁, b, c, d] <;> ring


private theorem mg_ft2_change (i j : K5Chart) (x : MPt) (q : K5Dir)
    (valid : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x) ![if i.2 = j.2 then q 0 else (q 0)⁻¹,
        if i.1 = j.1 then q 1 else (q 1)⁻¹] := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨h₁, h₀⟩ := valid
  rw [mg_ft2FlatScalar_jet, mg_ft2FlatScalar_jet]
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp_all [k5Jet1, k5Transition, k5FlipPi, k5FlipKappa, p1Hat, p1Other]
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring


private theorem mg_flatJet_in_tubeOverlap {δ_C R_C R_hi η : ℝ}
    (hR_hi : 1 < R_hi) (hR_lt : R_hi < R_C) (_hη : 0 < η) (hbd : (1 + R_hi) * η < δ_C)
    {x : MPt} (hx : x ∈ ball (0 : MPt) η) (σ τ : P1P1Chart) {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap R_hi σ τ) :
    k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ supplementTubeOverlap δ_C R_C σ.swap τ.swap := by
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi
  have hx_entry : ∀ u : Index, ‖x u‖ < η := fun u =>
    (norm_le_pi_norm x u).trans_lt (mem_ball_zero_iff.mp hx)
  have hjet_in : ∀ (m : K5Chart) (q : K5Dir), ‖q 0‖ < R_hi → ‖q 1‖ < R_hi →
      k5Jet1 (ft2FlatScalar m x) q ∈ k5Tube δ_C R_C := by
    intro m q hq0 hq1
    rw [mg_ft2FlatScalar_jet]
    have hb0 : ‖x (p1Hat m.2, p1Hat m.1) + q 1 * x (p1Hat m.2, p1Other m.1)‖ < δ_C := by
      calc ‖x (p1Hat m.2, p1Hat m.1) + q 1 * x (p1Hat m.2, p1Other m.1)‖
          ≤ ‖x (p1Hat m.2, p1Hat m.1)‖ + ‖q 1 * x (p1Hat m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Hat m.2, p1Hat m.1)‖ + ‖q 1‖ * ‖x (p1Hat m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq1.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    have hb1 : ‖x (p1Other m.2, p1Hat m.1) + q 1 * x (p1Other m.2, p1Other m.1)‖ < δ_C := by
      calc ‖x (p1Other m.2, p1Hat m.1) + q 1 * x (p1Other m.2, p1Other m.1)‖
          ≤ ‖x (p1Other m.2, p1Hat m.1)‖ + ‖q 1 * x (p1Other m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Other m.2, p1Hat m.1)‖ + ‖q 1‖ * ‖x (p1Other m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq1.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    have hb3 : ‖-(x (p1Hat m.2, p1Other m.1) + q 0 * x (p1Other m.2, p1Other m.1))‖ < δ_C := by
      rw [norm_neg]
      calc ‖x (p1Hat m.2, p1Other m.1) + q 0 * x (p1Other m.2, p1Other m.1)‖
          ≤ ‖x (p1Hat m.2, p1Other m.1)‖ + ‖q 0 * x (p1Other m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Hat m.2, p1Other m.1)‖ + ‖q 0‖ * ‖x (p1Other m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq0.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    exact ⟨hb0, hb1, hb3, hq0.trans hR_lt, hq1.trans hR_lt⟩
  have hkov : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap := by
    have hpos : 0 < R_hi⁻¹ := inv_pos.mpr hR_hi0
    exact ⟨fun h1 => norm_pos_iff.mp (hpos.trans (hp.2.2 h1)),
      fun h2 => norm_pos_iff.mp (hpos.trans (hp.1.2 h2))⟩
  have hq0' : ‖if σ.swap.2 = τ.swap.2 then p.1 else p.1⁻¹‖ < R_hi := by
    split_ifs with h
    · exact hp.1.1
    · have hgt : R_hi⁻¹ < ‖p.1‖ := hp.1.2 h
      have hp1_pos : 0 < ‖p.1‖ := (inv_pos.mpr hR_hi0).trans hgt
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
      have := mul_lt_mul_of_pos_right hgt hR_hi0
      rw [inv_mul_cancel₀ hR_hi0.ne'] at this
      linarith
  have hq1' : ‖if σ.swap.1 = τ.swap.1 then p.2 else p.2⁻¹‖ < R_hi := by
    split_ifs with h
    · exact hp.2.1
    · have hgt : R_hi⁻¹ < ‖p.2‖ := hp.2.2 h
      have hp2_pos : 0 < ‖p.2‖ := (inv_pos.mpr hR_hi0).trans hgt
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
      have := mul_lt_mul_of_pos_right hgt hR_hi0
      rw [inv_mul_cancel₀ hR_hi0.ne'] at this
      linarith
  refine ⟨hjet_in σ.swap ![p.1, p.2] hp.1.1 hp.2.1, hkov, ?_⟩
  rw [mg_ft2_change σ.swap τ.swap x ![p.1, p.2] hkov]
  exact hjet_in τ.swap _ hq0' hq1'



private theorem weightGraph_dir {R : ℝ} (hR : 0 < R) (q : K5Dir) :
    q ∈ finiteScalarDirectionDomain R ↔ q ∈ ball (0 : K5Dir) R := by
  simp only [finiteScalarDirectionDomain, Set.mem_ofPred_eq, mem_ball_zero_iff, pi_norm_lt_iff hR,
    Fin.forall_fin_two]


private theorem weightGraph_normalized
    (cal : T_5_ft14_step_jet_calculus_v1) (scalar : T_5_moser_scalar_residue_v1)
    (trial : T_5_moser_trial_scalar_v1) (res : T_6_jet_trunc_residue)
    (liftA : T_6_jet_lift_analytic) (liftT : T_6_jet_trunc_lift)
    (comp : T_6_jet_multivariate_comp_inner)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage (N+1)}
    {rp rd ρ r : ℝ} (hG : FT14LightStageGraphHyp P C rp rd ρ)
    (hBody : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody (N+1) (C.point i j z) = k5Transition i j z)
    (hr : 1 < r) (hrs : r ≤ rd) (x : MPt) (hxp : x ∈ ball (0 : MPt) rp)
    (hFour : ∀ a b : Bool, let v : K5Dir := ![if a then 1 else 0, if b then 1 else 0]
      C.graph (false,false) x v = algebraMap ℂ _ (ft2FlatScalar (false,false) x v))
    (hSource : ∀ σ τ u, u ∈ p1p1Overlap r σ τ →
      k5Jet1 (ft2FlatScalar σ.swap x) (trialDirection u) ∈ C.overlap σ.swap τ.swap) :
    IsNormalizedFiniteScalarFamilyOn C (fun i => C.graph i x) x r := by
  let M := N+1
  have hrd := hG.2.2.2.1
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
    · exact hq.1.trans_le hrs
    · exact hq.2.trans_le hrs
  have hFa (i : K5Chart) (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain r) :
      AnalyticAt ℂ (F i) (0,q) :=
    scalar.2.2.2.2.2.2.2.1 (G i) (scalar.1 r) (hHol i) q hq
  show IsNormalizedFiniteScalarFamilyOn C G x r
  refine ⟨hHol, ?_, h5Stored_four _ _ hFour⟩
  intro σ τ u hu
  let i := σ.swap
  let j := τ.swap
  let q := trialDirection u
  let S := fun e => finiteTrialScalarGraph F i (e,q)
  let Y := fun e => finiteTrialScalarImage C F i j (e,q)
  let Z := finiteScalarFamilyGraphPoint (G i) u
  let W := stagePointJetEval M (C.point i j) Z
  have eflat : (fun q => F i (0,q)) = ft2FlatScalar i x := by
    funext q
    exact (cal.1.1 M _).trans (hG.2.2.2.2.2.2.2.1 i x hxp q)
  have hc : S 0 = k5Jet1 (ft2FlatScalar i x) q :=
    congrArg (fun f => k5Jet1 f q) eflat
  have hsrc : S 0 ∈ C.overlap i j := hc.symm ▸ hSource σ τ u hu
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
      (h5Stored_overlap_mono (lt_trans zero_lt_one hr) hrs hu) d
  calc
    finiteScalarEval (G j) (W 2) (W 4) =
        jetTrunc M (fun e => F j (e,Q e)) := (comp (Fin 2) M (F j) Q Qp qA pA fQ qEq).symm
    _ = jetTrunc M (fun e => k5GraphU (V e)) := by
      congr 1
      funext e
      simp [V,finiteTrialScalarTarget,finiteTrialScalarGraph,k5Jet1,k5GraphU,Q,Y]
    _ = finitePointU (jetTruncVec M V) := trial.2.2.2.2.2.2.1 M V vA
    _ = W 0 + W 2 * W 1 := by rw [← law,hW]; rfl

private def weightInput {k : ℕ} (a : GenerationInput k) (p : GenerationParam k) :
    GenerationInput 1 where
  base := Set.univ
  retained := {0}
  label := fun _ => a.label p
  input := fun _ => a.input p
  spin := fun b _ => a.spin b p
  spinInv := fun b _ => a.spinInv b p

/-- Constancy in the new variation parameter keeps the same previous readout and original label.
This construction only uses the family invariant of the original execution at its fixed input. -/
private theorem weight_const_prev {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V : Set (GenerationParam k)} {δ R rPt rCap rDir η : ℝ}
    {S : GenerationParam k → GenerationStage N × SourceStageReadout}
    (h : IsFamilyUniformStageData P a V δ R rPt rDir η S) (p : GenerationParam k) (hp : p ∈ V)
    (hCap : 0 < rCap) (hCaple : rCap ≤ rPt) :
    IsFamilyUniformStageData P (weightInput a p) Set.univ δ R rCap rDir η (fun _ => S p) := by
  obtain ⟨_,_,hδ,hR,hR3,_hrPt,hrDir,hη,hInv,hRadius,hTube,hEq,hDen,hFlat,hFour,
    hLog,hPoint,hGraph,hDenDiff,hMetric,hDenA⟩ := h
  refine ⟨isOpen_univ,Subset.rfl,hδ,hR,hR3,hCap,hrDir,hη,fun _ _ => hInv p hp,
    fun _ _ => ⟨hCaple.trans (hRadius p hp).1,(hRadius p hp).2⟩,
    fun _ _ => hTube p hp, fun hn _ _ => hEq hn p hp,
    fun _ _ x hx => hDen p hp x (ball_subset_ball hCaple hx),
    fun _ _ x hx => hFlat p hp x (ball_subset_ball hCaple hx),
    fun _ _ x hx => hFour p hp x (ball_subset_ball hCaple hx),?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro i j l hl
    exact (hLog i j l hl).comp ((differentiable_const p).prodMk differentiable_snd).differentiableOn
      (fun u hu => ⟨hp,hu.2⟩)
  · intro i j d l hl
    exact (hPoint i j d l hl).comp ((differentiable_const p).prodMk differentiable_snd).differentiableOn
      (fun u hu => ⟨hp,hu.2⟩)
  · intro i l hl
    exact (hGraph i l hl).comp ((differentiable_const p).prodMk differentiable_snd).differentiableOn
      (fun u hu => ⟨hp,ball_subset_ball hCaple hu.2.1,hu.2.2⟩)
  · intro l hl
    exact (hDenDiff l hl).comp ((differentiable_const p).prodMk differentiable_snd).differentiableOn
      (fun u hu => ⟨hp,ball_subset_ball hCaple hu.2⟩)
  · intro a b u hu
    exact AnalyticAt.comp
      (g := fun q : GenerationParam k × ℂ × MPt => (S q.1).2.lift.rawMetric q.2.1 q.2.2 a b)
      (f := fun q : GenerationParam 1 × ℂ × MPt => (p,q.2)) (x := u)
      (hMetric a b (p,u.2) ⟨hp,hu.2.1,ball_subset_ball hCaple hu.2.2⟩) (analyticAt_const.prod analyticAt_snd)
  · intro u hu
    exact AnalyticAt.comp (g := fun q : GenerationParam k × ℂ × MPt => (S q.1).2.lift.density q.2.1 q.2.2)
      (f := fun q : GenerationParam 1 × ℂ × MPt => (p,q.2)) (x := u)
      (hDenA (p,u.2) ⟨hp,hu.2.1,ball_subset_ball hCaple hu.2.2⟩) (analyticAt_const.prod analyticAt_snd)

set_option maxHeartbeats 700000 in
theorem S_h_5_trial_one_weight_graph_v1_v1
    (contact : T_h_5_trial_one_weight_contact_v1)
    (stored : T_h_5_trial_stored_graph_v1)
    (moser : T_5_9_family_moser_graph_v1)
    (cal : T_5_ft14_step_jet_calculus_v1) (scalar : T_5_moser_scalar_residue_v1)
    (trial : T_5_moser_trial_scalar_v1) (res : T_6_jet_trunc_residue)
    (liftA : T_6_jet_lift_analytic) (liftT : T_6_jet_trunc_lift)
    (comp : T_6_jet_multivariate_comp_inner)
    (ideal : T_5_ideal_calculus) :
    T_h_5_trial_one_weight_graph_v1 := by
  classical
  intro k P a E N p V δprev Rprev rPt rDir η hP hFixed hPrev hp onc old prev m v H W
  have hExec : HasSec5ExecutionTranscript P a E := hFixed.1.1
  have hBase : p ∈ a.base := hPrev.2.1 hp
  have hδprev : 0 < δprev := hPrev.2.2.1
  have hRprev : 1 < Rprev := hPrev.2.2.2.1
  obtain ⟨δ,r,hδ,hr,hr3,hδcap,hrcap,_ch,hov,allvar⟩ :=
    contact hP hExec hBase onc δprev Rprev hδprev hRprev
  let T := fun t : ℂ => addOpticalContactClass N P old (H t) δ r
  have hvar := allvar m v
  change (∀ t : ℂ, OpticalContactUpdateLawsIndependent N P old (T t) (H t) ∧
      (∀ i j, H t i j ∈ k5CubicGauge ((T t).overlap j i)) ∧
      ∀ i j, P.independent i j → ∀ z ∈ (T t).overlap j i,
        ∀ n ≤ N, (T t).logCoeff i j n z = prev.logCoeff i j n z) ∧
    (∀ i j z, (T 0).point i j z = old.point i j z) ∧
    (T 0).logCoeff = old.logCoeff ∧
    IsFamilyUniformContactData P (Set.univ : Set (GenerationParam 1)) δ r (fun u => T (u 0)) at hvar
  obtain ⟨hLaws,h0point,_h0log,hFamily⟩ := hvar
  let Sprev := fun q : GenerationParam k => (E.stage N q,E.readout N q)
  have onc' := onc
  obtain ⟨rpOld,rdOld,_ρOld,_Ropt,_d,h55,_⟩ := onc
  have oldRead := h55.2.2.2.2.2.1
  have oldRadii := h55.2.1
  have oldRp : 0 < rpOld := oldRadii.2.2.1
  have oldRd : 1 < rdOld := oldRadii.2.2.2.1
  have hPrevRp : 0 < rPt := hPrev.2.2.2.2.2.1
  have hpull := weight_const_prev (S := Sprev) hPrev p hp
    (lt_min hPrevRp oldRp) (min_le_left rPt rpOld)
  have hW : IsOpen W := isOpen_ball
  have hWcomp : IsCompact (closure W) :=
    (isCompact_closedBall (0 : GenerationParam 1) 1).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hLower (u : GenerationParam 1) (_ : u ∈ Set.univ) (i j : K5Chart)
      (hi : P.independent i j) (z : P9Pt) (hz : z ∈ (T (u 0)).overlap j i)
      (l : ℕ) (hl : l ≤ N) :
      (T (u 0)).logCoeff i j l z = prev.logCoeff i j l z :=
    (hLaws (u 0)).2.2 i j hi z hz l hl
  obtain ⟨δ',r',G,rb,rd,ω,hδ',hδle,hr',hrle,hrbCap,_,hG,hRestr⟩ :=
    moser (S_next := fun u => T (u 0)) (V' := W) hP hW hWcomp (subset_univ _)
      hpull hFamily hδcap hrcap hLower
  let S := fun u : GenerationParam 1 =>
    { T (u 0) with
      chart := fun _ => k5Tube δ' r'
      overlap := supplementTubeOverlap δ' r'
      graph := G u }
  have hMem : (0 : GenerationParam 1) ∈ W := mem_ball_self one_pos
  have hGraph0 : FT14LightStageGraphHyp P (S 0) rb rd ω := hG.2.2.2.2.1 0 hMem
  have hFour0 := hG.2.2.2.2.2.1 0 hMem
  have oldOv (i j : K5Chart) : supplementTubeOverlap δ' r' i j ⊆ old.overlap i j :=
    (mg_overlap_sub hδle hrle i j).trans (hov i j).2
  have samePoint : (S 0).point = old.point := by
    funext i j z
    exact h0point i j z
  have hrb : 0 < rb := hG.2.1
  have hrd : 1 < rd := hG.2.2.1
  let R := min (min rd rdOld) ((1 + r') / 2)
  have hR : 1 < R := lt_min (lt_min hrd oldRd) (by linarith)
  have hRlt : R < r' := (min_le_right _ _).trans_lt (by linarith)
  have leNew : R ≤ rd := (min_le_left _ _).trans (min_le_left _ _)
  have leOld : R ≤ rdOld := (min_le_left _ _).trans (min_le_right _ _)
  let β := min (min rb rpOld) (δ' / (2*(1+R)))
  have hRpos : 0 < 1+R := by linarith
  have hβ : 0 < β := lt_min (lt_min hrb oldRp) (div_pos hδ' (mul_pos two_pos hRpos))
  have hβa : β ≤ rb := (min_le_left _ _).trans (min_le_left _ _)
  have hβb : β ≤ rpOld := (min_le_left _ _).trans (min_le_right _ _)
  have hβfit : (1+R)*β < δ' := calc
    (1+R)*β ≤ (1+R)*(δ'/(2*(1+R))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hRpos.le
    _ = δ'/2 := by field_simp
    _ < δ' := by linarith
  have hFlat := (cal.2.2.2.1 (S 0) hP.1 hGraph0.1 hGraph0.2.1 hrd hGraph0.2.2.2.2.2.1).2
  have hBody (i j : K5Chart) (z : P9Pt) (hz : z ∈ (S 0).overlap i j) :
      stagePointJetBody (N+1) ((S 0).point i j z) = k5Transition i j z := by
    rw [← hFlat i j z hz]
    exact funext fun d => (cal.1.1 (N+1) ((S 0).point i j z d)).symm
  have hDir (q : K5Dir) : q ∈ finiteScalarDirectionDomain R ↔ q ∈ ball (0 : K5Dir) R :=
    weightGraph_dir (lt_trans zero_lt_one hR) q
  let rep : JointFiniteScalarRepresentative old :=
    { baseRadius := β
      directionRadius := R
      positive := hβ
      wide := hR
      scalar := G 0
      joint := by
        constructor
        · intro i l
          apply (hGraph0.2.2.2.2.2.2.1 i l).mono
          intro q hq
          exact ⟨ball_subset_ball hβa hq.1,ball_subset_ball leNew ((hDir q.2).1 hq.2)⟩
        · intro x hx
          have xnew := ball_subset_ball hβa hx
          have norm := weightGraph_normalized cal scalar trial res liftA liftT comp hGraph0 hBody
            hR leNew x xnew (hFour0 x xnew)
            (fun σ τ u hu => mg_flatJet_in_tubeOverlap hR hRlt hβ hβfit hx σ τ hu)
          refine ⟨norm.hol,?_ ,norm.four⟩
          intro σ τ u hu
          have e := norm.action σ τ u hu
          refine ⟨oldOv σ.swap τ.swap e.1,?_⟩
          unfold FiniteScalarFamilyActionAt at e
          rw [← samePoint]
          exact e.2
      graph := by
        intro x hx σ τ u hu
        unfold finiteTrialScalarTarget finiteTrialScalarImage
        rw [← samePoint]
        funext d
        exact hGraph0.2.2.2.2.1 x (ball_subset_ball hβa hx) σ τ u
          (h5Stored_overlap_mono (lt_trans zero_lt_one hR) leNew hu) d }
  have eq0 (x : MPt) (hx : x ∈ ball (0 : MPt) β) (i : K5Chart) (q : K5Dir)
      (hq : q ∈ ball (0 : K5Dir) R) : (S 0).graph i x q = old.graph i x q := by
    have hl : rep.baseRadius ≤ (E.trialReadout N p).pointRadius := by rw [oldRead.1]; exact hβb
    have ha : rep.directionRadius ≤ (E.trialReadout N p).directionRadius := by
      rw [oldRead.2.1]
      exact leOld
    have hx' : x ∈ ball (0 : MPt) (min rep.baseRadius (E.trialReadout N p).pointRadius) := by
      rw [min_eq_left hl]
      exact hx
    have hq' : q ∈ finiteScalarDirectionDomain (min rep.directionRadius (E.trialReadout N p).directionRadius) := by
      rw [min_eq_left ha]
      exact (hDir q).2 hq
    exact (stored hFixed hBase onc' rep x hx' i q hq').1
  have rbOld : rb ≤ (E.trialReadout N p).pointRadius := by
    rw [oldRead.1]
    exact hrbCap.trans (min_le_right _ _)
  have rOld : R ≤ (E.trialReadout N p).directionRadius := by
    rw [oldRead.2.1]
    exact leOld
  refine ⟨δ,r,δ',r',rb,rd,ω,β,R,G,hδ,hr,hr3,hδ',hδle,hr',hrle,hβ,hβa,rbOld,hR,leNew,rOld,
    hG,oldOv,hRestr,eq0,?_⟩
  intro u hu
  constructor
  · intro i j
    have op := (((hG.2.2.2.2.1 u hu).1).2.1 j i).1
    exact (ideal 5 k5NormalIdx ((T (u 0)).overlap j i)
      ((((hLaws (u 0)).1.1).2.1 j i).1)).2.2.2.2.2.2.2.2.2.2.1
      3 (H (u 0) i j) ((S u).overlap j i) op (mg_overlap_sub hδle hrle j i)
      ((hLaws (u 0)).2.1 i j)
  · intro i j z hz d
    exact (hLaws (u 0)).1.2.2.1 i j z (mg_overlap_sub hδle hrle i j hz) d

end ProjectiveTwistorEinsteinGerms.Cards

end
