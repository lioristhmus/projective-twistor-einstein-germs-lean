module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_cech_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_read_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_finite_polarized_displacement
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_scalar_graph_cech_orientation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_point_top_scalar_v1
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

private theorem moserCech_trunc_congr (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

private theorem moserCech_trunc_sub (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (a b : ℂ → ℂ) (aA : AnalyticAt ℂ a 0) (aB : AnalyticAt ℂ b 0) :
    jetTrunc N (fun ε => a ε - b ε) = jetTrunc N a - jetTrunc N b := by
  have minus := ringJet N (fun _ => (-1 : ℂ)) b analyticAt_const aB
  have neg : jetTrunc N (fun ε => -b ε) = -jetTrunc N b := by
    simpa only [minus.2.2, map_neg, map_one, neg_one_mul] using minus.2.1
  simp only [sub_eq_add_neg]
  rw [(ringJet N a (fun ε => -b ε) aA aB.fun_neg).1, neg]

private theorem moserCech_liftSum (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ k ∈ Finset.range (N + 1), jetCoeff N a k * ε ^ k := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem moserCech_scalarPoly_analytic (osgood : T_holo_osgood)
    (N : ℕ) (h : K5Dir → JetAlgebra N) {U : Set K5Dir} (op : IsOpen U)
    (hH : JetHolomorphicOn N h U) (q₀ : K5Dir) (hq : q₀ ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (h w.2) w.1) (0, q₀) := by
  have eq : (fun w : ℂ × K5Dir => jetLift N (h w.2) w.1) =
      fun w => ∑ k ∈ Finset.range (N + 1), jetCoeff N (h w.2) k * w.1 ^ k :=
    funext fun w => moserCech_liftSum N (h w.2) w.1
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro k _
  have ac : AnalyticAt ℂ (fun q => jetCoeff N (h q) k) q₀ :=
    osgood K5Dir U (fun q => jetCoeff N (h q) k) op (hH k) q₀ hq
  exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × K5Dir → K5Dir)) ac analyticAt_snd rfl).fun_mul
    (analyticAt_fst.pow k)

private theorem moserCech_highestDifference
    (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift)
    (ringJet : T_6_jet_trunc_ring_hom) (res : T_6_jet_trunc_residue)
    (polDisp : T_5_finite_polarized_displacement)
    (n : ℕ) (f g : K5Dir → JetAlgebra (n + 1)) {U : Set K5Dir} (op : IsOpen U)
    (holF : JetHolomorphicOn (n + 1) f U) (holG : JetHolomorphicOn (n + 1) g U)
    (lower : ∀ q ∈ U, restriction n (f q) = restriction n (g q))
    (Y : ℂ → K5Dir) (aY : AnalyticAt ℂ Y 0) (target : Y 0 ∈ U) :
    jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (Y ε)) ε) -
      jetTrunc (n + 1) (fun ε => jetLift (n + 1) (g (Y ε)) ε) =
        f (Y 0) - g (Y 0) := by
  let N := n + 1
  let H := highestGenerator n
  let c := fun q => jetCoeff N (f q - g q) N
  have hc : (fun q => jetCoeff N (f q - g q) N) =
      fun q => jetCoeff N (f q) N - jetCoeff N (g q) N := by
    funext q
    simp only [jetCoeff, map_sub, Polynomial.coeff_sub]
  have aC : AnalyticAt ℂ c (Y 0) := by
    apply osgood K5Dir U c op _ (Y 0) target
    change DifferentiableOn ℂ (fun q => jetCoeff N (f q - g q) N) U
    rw [hc]
    exact (holF N).sub (holG N)
  have stationary (q : K5Dir) (hq : q ∈ U) : f q - g q = c q • H := by
    simpa only [polarizedFrameSign, Bool.false_eq_true, ite_false, one_mul, c, H, N] using
      polDisp n false (f q) (g q) (lower q hq)
  let F := fun ε => jetLift N (f (Y ε)) ε
  let G := fun ε => jetLift N (g (Y ε)) ε
  let L := jetLift N H
  let insert := fun ε : ℂ => (ε, Y ε)
  have analyticInsert : AnalyticAt ℂ insert 0 := analyticAt_id.prod aY
  have aF : AnalyticAt ℂ F 0 :=
    AnalyticAt.comp_of_eq (f := insert) (moserCech_scalarPoly_analytic osgood N f op holF (Y 0) target)
      analyticInsert rfl
  have aG : AnalyticAt ℂ G 0 :=
    AnalyticAt.comp_of_eq (f := insert) (moserCech_scalarPoly_analytic osgood N g op holG (Y 0) target)
      analyticInsert rfl
  have acY : AnalyticAt ℂ (fun ε => c (Y ε)) 0 :=
    AnalyticAt.comp_of_eq (f := Y) aC aY rfl
  have aL : AnalyticAt ℂ L 0 := by
    unfold L jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have formula : (fun ε => F ε - G ε) =ᶠ[𝓝 0] (fun ε => c (Y ε) * L ε) := by
    filter_upwards [aY.continuousAt.tendsto.eventually (op.mem_nhds target)] with ε hε
    calc
      _ = jetLift N (f (Y ε) - g (Y ε)) ε := by
        simp only [F, G, jetLift, map_sub, Polynomial.eval_sub]
      _ = _ := by
        rw [stationary (Y ε) hε]
        simp only [jetLift, L, map_smul, Polynomial.eval_smul, smul_eq_mul]
  calc
    _ = jetTrunc N (fun ε => F ε - G ε) := (moserCech_trunc_sub ringJet N F G aF aG).symm
    _ = jetTrunc N (fun ε => c (Y ε) * L ε) := moserCech_trunc_congr N formula
    _ = c (Y 0) • H := by
      rw [(ringJet N _ _ acY aL).2.1, show jetTrunc N L = H from liftJet N H,
        mul_highestGenerator, res N _]
    _ = _ := (stationary (Y 0) target).symm

private theorem moserCech_ampCoeff_at
    (spatial : T_6_amp_coeff_spatial_deriv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (n : ℕ) (D : ℂ × E → ℂ) (q : E) (analyticD : AnalyticAt ℂ D (0, q)) :
    AnalyticAt ℂ (fun p => ampTaylorCoeff (fun ε => D (ε, p)) n) q := by
  obtain ⟨R, hR, nearby⟩ := analyticD.exists_ball_analyticOnNhd
  have product : AnalyticOnNhd ℂ D (Metric.ball (0 : ℂ) R ×ˢ Metric.ball q R) := by
    apply nearby.mono
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw.1) (Metric.mem_ball.mp hw.2)
  exact (spatial E (Metric.ball q R) R D Metric.isOpen_ball hR product).1 n q
    (Metric.mem_ball_self hR)

private theorem moserCech_residual_read_at_body
    (spatial : T_6_amp_coeff_spatial_deriv) (formula : T_6_jet_coeff_trunc_formula)
    (compLift : T_6_jet_multivariate_comp_lift) (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom) (polDisp : T_5_finite_polarized_displacement)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (D : ℂ × K5Dir → ℂ) (Y : ℂ → K5Dir)
    (aY : AnalyticAt ℂ Y 0) (aD : AnalyticAt ℂ D (0, Y 0))
    (lower : ∀ᶠ p in 𝓝 (Y 0), jetTrunc n (fun ε => D (ε, p)) = 0) :
    jetTrunc (n + 1) (fun ε => D (ε, Y ε)) = jetTrunc (n + 1) (fun ε => D (ε, Y 0)) := by
  let N := n + 1
  let H := highestGenerator n
  let c := fun p => ampTaylorCoeff (fun ε => D (ε, p)) N
  let W := fun (ε : ℂ) (d : Fin 2) => jetLift N (jetTruncVec N Y d) ε
  have w0 : W 0 = Y 0 := by
    funext d
    exact (movingPt.1 N (jetTruncVec N Y d)).trans (res N (fun ε => Y ε d))
  have aW : AnalyticAt ℂ W 0 := by
    apply analyticAt_pi_iff.mpr
    intro d
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have cA : AnalyticAt ℂ c (Y 0) := moserCech_ampCoeff_at spatial N D (Y 0) aD
  have cW : AnalyticAt ℂ (fun ε => c (W ε)) 0 :=
    AnalyticAt.comp_of_eq (f := W) cA aW w0
  have stationary (q : K5Dir) (h : jetTrunc n (fun ε => D (ε, q)) = 0) :
      jetTrunc N (fun ε => D (ε, q)) = c q • H := by
    have low : restriction n (jetTrunc N (fun ε => D (ε, q))) = restriction n (0 : JetAlgebra N) := by
      rw [reduce n N (Nat.le_succ n) _, h, map_zero]
    have repr := polDisp n false (jetTrunc N (fun ε => D (ε, q))) 0 low
    simpa only [sub_zero, polarizedFrameSign, Bool.false_eq_true, ite_false, one_mul, formula N, le_refl,
      ite_true, c, H, N] using repr
  have hNear : ∀ᶠ ε in 𝓝 0, jetTrunc n (fun δ => D (δ, W ε)) = 0 :=
    aW.continuousAt.tendsto.eventually (w0.symm ▸ lower)
  have eq : (fun ε => jetLift N (jetTrunc N (fun δ => D (δ, W ε))) ε) =ᶠ[𝓝 0]
      (fun ε => c (W ε) * jetLift N H ε) := by
    filter_upwards [hNear] with ε hε
    rw [stationary (W ε) hε]
    simp only [jetLift, map_smul, Polynomial.eval_smul, smul_eq_mul]
  have hA : AnalyticAt ℂ (jetLift N H) 0 := by
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  calc
    _ = jetTrunc N (fun ε => jetLift N (jetTrunc N (fun δ => D (δ, W ε))) ε) :=
      compLift (Fin 2) N D Y aY aD
    _ = jetTrunc N (fun ε => c (W ε) * jetLift N H ε) := moserCech_trunc_congr N eq
    _ = c (Y 0) • H := by
      rw [(ringJet N _ _ cW hA).2.1, liftJet N H, mul_highestGenerator, res N (fun ε => c (W ε)), w0]
    _ = _ := (stationary (Y 0) lower.self_of_nhds).symm

private theorem moserCech_pairAnalytic
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (R : ℝ) (hr : 1 < R) (S : IsFiniteTrialScalarOn n C F R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
    let q := trialDirection p
    AnalyticAt ℂ (finiteTrialScalarImage C F σ.swap τ.swap) (0, q) ∧
    AnalyticAt ℂ (F τ.swap) (0, k5GraphQ (finiteTrialScalarImage C F σ.swap τ.swap (0, q))) := by
  intro q
  have ref := trialScalar.2.2.2.2.2.2.2.2.2.1 C F R hr flat σ τ p hp (S.retained σ τ p hp)
  exact ⟨trialScalar.2.1 C stage F σ.swap τ.swap q
    (S.hol σ.swap q (scalarFam.2.2.1 hp)) (S.retained σ τ p hp), S.hol τ.swap _ ref.2.2⟩

private theorem moserCech_defectLower_near
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (R : ℝ) (hr : 1 < R) (S : IsFiniteTrialScalarOn n C F R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) {q : K5Dir} (hq : (q 0, q 1) ∈ p1p1Overlap R σ τ) :
    ∀ᶠ u in 𝓝 q, jetTrunc n (fun ε => finiteTrialScalarDefect C F σ.swap τ.swap (ε, u)) = 0 := by
  filter_upwards [(trialScalar.2.2.2.2.2.2.2.2.2.2.2.1 R σ τ).mem_nhds hq] with u hu
  let p := (u 0, u 1)
  have analyt := moserCech_pairAnalytic scalarFam trialScalar C stage F R hr S flat σ τ p hu
  have d := trialScalar.2.2.2.2.2.2.2.1 n C F σ.swap τ.swap (fun _ => trialDirection p)
    analyticAt_const analyt.1 analyt.2
  rw [S.lower σ τ p hu, sub_self] at d
  exact trialScalar.2.2.2.2.2.2.2.2.2.2.1 u ▸ d

private theorem moserCech_jetAngles_eq
    (N : ℕ) (X Y : ℂ → P9Pt)
    (q₂ : jetTruncVec N X 2 = jetTruncVec N Y 2)
    (q₄ : jetTruncVec N X 4 = jetTruncVec N Y 4) :
    jetTruncVec N (fun ε => k5GraphQ (X ε)) =
      jetTruncVec N (fun ε => k5GraphQ (Y ε)) := by
  funext d
  fin_cases d
  · exact q₂
  · exact q₄

private theorem moserCech_residual_triangle
    (spatial : T_6_amp_coeff_spatial_deriv) (formula : T_6_jet_coeff_trunc_formula)
    (compLift : T_6_jet_multivariate_comp_lift) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom) (transport : T_5_cech_overlap_transport)
    (polDisp : T_5_finite_polarized_displacement)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    (pointTop : T_5_moser_point_top_scalar_v1)
    (n : ℕ) (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (R : ℝ) (hr : 1 < R) (S : IsFiniteTrialScalarOn n C F R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (σ τ υ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap3 R σ τ υ) :
    let p' := p1p1Coord σ τ p
    let z' := finiteTrialScalarGraph F τ.swap (0, trialDirection p')
    finiteTrialScalarEdgeJet n C F σ υ p =
      algebraMap ℂ (JetAlgebra (n + 1)) (k5Multiplier τ.swap υ.swap z') *
        finiteTrialScalarEdgeJet n C F σ τ p + finiteTrialScalarEdgeJet n C F τ υ p' := by
  intro p' z'
  let N := n + 1
  let i := σ.swap
  let j := τ.swap
  let l := υ.swap
  let q := trialDirection p
  let q' := trialDirection p'
  let I := fun ε => finiteTrialScalarImage C F i j (ε, q)
  let J := fun ε => finiteTrialScalarTarget C F i j (ε, q)
  let A := fun ε => finiteTrialScalarImage C F i l (ε, q)
  let T := fun ε => finiteTrialScalarTarget C F i l (ε, q)
  let Q := fun ε => k5GraphQ (I ε)
  let K := fun ε => finiteTrialScalarImage C F j l (ε, Q ε)
  let V := fun ε => finiteTrialScalarTarget C F j l (ε, Q ε)
  have here : p ∈ p1p1Overlap R σ τ :=
    ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inl h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inl h)⟩⟩
  have across : p ∈ p1p1Overlap R σ υ :=
    ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inr h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inr h)⟩⟩
  have there : p' ∈ p1p1Overlap R τ υ := (transport R σ τ υ p hr here across).1
  have first := moserCech_pairAnalytic scalarFam trialScalar C stage F R hr S flat σ τ p here
  have second := moserCech_pairAnalytic scalarFam trialScalar C stage F R hr S flat τ υ p' there
  have direct := moserCech_pairAnalytic scalarFam trialScalar C stage F R hr S flat σ υ p across
  have q0 : Q 0 = q' :=
    (trialScalar.2.2.2.2.2.2.2.2.2.1 C F R hr flat σ τ p here (S.retained σ τ p here)).2.1
  have aI : AnalyticAt ℂ I 0 := first.1.comp (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have aA : AnalyticAt ℂ A 0 := direct.1.comp (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have aQ : AnalyticAt ℂ Q 0 := trialScalar.1 aI
  have holMiddle : AnalyticAt ℂ (F j) (0, Q 0) := q0.symm ▸ S.hol j q' (scalarFam.2.2.1 there)
  have holK : AnalyticAt ℂ (finiteTrialScalarImage C F j l) (0, Q 0) := q0.symm ▸ second.1
  have holV : AnalyticAt ℂ (F l) (0, k5GraphQ (finiteTrialScalarImage C F j l (0, Q 0))) := q0.symm ▸ second.2
  have aK : AnalyticAt ℂ K 0 := holK.comp (f := fun ε : ℂ => (ε, Q ε)) (analyticAt_id.prod aQ)
  let Z := jetTruncVec N (fun ε => finiteTrialScalarGraph F i (ε, q))
  let B := stagePointJetEval N (C.point i j) Z
  let W := jetTruncVec N J
  have readB : jetTruncVec N I = B := trialScalar.2.2.2.2.2.1 C stage F i j
    (fun _ => q) analyticAt_const (S.hol i q (scalarFam.2.2.1 here)) (S.retained σ τ p here)
  have readA : jetTruncVec N A = stagePointJetEval N (C.point i l) Z :=
    trialScalar.2.2.2.2.2.1 C stage F i l
      (fun _ => q) analyticAt_const (S.hol i q (scalarFam.2.2.1 across)) (S.retained σ υ p across)
  have middleRetained : finiteTrialScalarGraph F j (0, Q 0) ∈ C.overlap j l :=
    q0.symm ▸ S.retained τ υ p' there
  have readK : jetTruncVec N K = stagePointJetEval N (C.point j l) W :=
    trialScalar.2.2.2.2.2.1 C stage F j l Q aQ holMiddle middleRetained
  have bodyZ : stagePointJetBody N Z = finiteTrialScalarGraph F i (0, q) := funext fun d => res N _
  have bodyB : stagePointJetBody N B = I 0 :=
    (trialScalar.2.2.1 C F i j q).symm
  have low : jetTruncVec n I = jetTruncVec n J := S.lower σ τ p here
  have bodyI : I 0 = z' := by
    have same : I 0 = J 0 := funext fun d =>
      (res n (fun ε => I ε d)).symm.trans ((congrArg (residue n) (congrFun low d)).trans
        (res n (fun ε => J ε d)))
    exact same.trans (congrArg (fun u => finiteTrialScalarGraph F j (0, u)) q0)
  have mid : stagePointJetBody N B ∈ C.overlap j l := by
    rw [bodyB, bodyI]
    exact S.retained τ υ p' there
  have reg : stagePointJetBody N B ∈ k5Overlap j l := by
    rw [bodyB, bodyI]
    exact (trialScalar.2.2.2.2.2.2.2.2.2.1 C F R hr flat τ υ p' there (S.retained τ υ p' there)).1
  have agree (d : Fin 5) : restriction n (B d) = restriction n (W d) := by
    rw [← congrFun readB d]
    exact (reduce n N (Nat.le_succ n) _).trans ((congrFun low d).trans
      (reduce n N (Nat.le_succ n) _).symm)
  have telescope := pointTop.2.2.2 n C stage i j l Z W (jetTruncVec N V) (flat j l)
    (bodyZ.symm ▸ S.retained σ τ p here) mid reg agree
    ((congrFun readB 2).symm.trans rfl) ((congrFun readB 4).symm.trans rfl)
  have equal₂ : jetTruncVec N A 2 = jetTruncVec N K 2 :=
    (congrFun readA 2).trans (telescope.1.trans (congrFun readK 2).symm)
  have equal₄ : jetTruncVec N A 4 = jetTruncVec N K 4 :=
    (congrFun readA 4).trans (telescope.2.1.trans (congrFun readK 4).symm)
  have terminalAngles := moserCech_jetAngles_eq N A K equal₂ equal₄
  have targetJets : jetTruncVec N T = jetTruncVec N V := by
    funext d
    exact compInner (Fin 2) N (fun v => finiteTrialScalarGraph F l v d)
      (fun ε => k5GraphQ (A ε)) (fun ε => k5GraphQ (K ε))
      (trialScalar.1 aA) (trialScalar.1 aK)
      ((analyticAt_pi_iff.mp (adjRest.2.2.2.2.2.2.2.1 (F l) direct.2)) d) terminalAngles
  have directVal : finiteTrialScalarEdgeJet n C F σ υ p =
      finitePointU (jetTruncVec N A) - finitePointU (jetTruncVec N V) := by
    rw [← targetJets]
    exact trialScalar.2.2.2.2.2.2.2.1 N C F i l (fun _ => q) analyticAt_const direct.1 direct.2
  have firstVal : finiteTrialScalarEdgeJet n C F σ τ p =
      finitePointU (jetTruncVec N I) - finitePointU (jetTruncVec N J) :=
    trialScalar.2.2.2.2.2.2.2.1 N C F i j (fun _ => q) analyticAt_const first.1 first.2
  have pairQ : (Q 0 0, Q 0 1) ∈ p1p1Overlap R τ υ := by rw [q0]; exact there
  have smallest := moserCech_defectLower_near scalarFam trialScalar C stage F R hr S flat τ υ pairQ
  have secondVal : finiteTrialScalarEdgeJet n C F τ υ p' =
      finitePointU (jetTruncVec N K) - finitePointU (jetTruncVec N V) := by
    have h := moserCech_residual_read_at_body spatial formula compLift liftJet res reduce ringJet
      polDisp movingPt n (finiteTrialScalarDefect C F j l) Q aQ
      (trialScalar.2.2.2.1 C F j l (Q 0) holK holV) smallest
    rw [q0] at h
    exact h.symm.trans (trialScalar.2.2.2.2.2.2.2.1 N C F j l Q aQ holK holV)
  rw [directVal, firstVal, secondVal]
  have h := telescope.2.2
  change finitePointU (stagePointJetEval N (C.point i l) Z) - finitePointU (jetTruncVec N V) =
    algebraMap ℂ (JetAlgebra N) (k5Multiplier j l (stagePointJetBody N B)) *
      (finitePointU B - finitePointU W) +
      (finitePointU (stagePointJetEval N (C.point j l) W) - finitePointU (jetTruncVec N V)) at h
  rw [bodyB, bodyI, ← readA, ← readK, ← readB] at h
  exact h

private theorem moserCech_residual_hol
    (spatial : T_6_amp_coeff_spatial_deriv)
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    (n : ℕ) (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (R : ℝ) (hr : 1 < R) (S : IsFiniteTrialScalarOn n C F R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) :
    IsP1P1Cochain1 R (finiteTrialScalarResidual n C F) := by
  intro σ τ p hp
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  apply AnalyticAt.fun_mul
  · have first : AnalyticAt ℂ (fun p : ℂ × ℂ => p1FactorMult 1 σ.1 τ.1 p.1) p := by
      by_cases eq : σ.1 = τ.1
      · simp only [p1FactorMult, ite_eq_left eq]
        exact analyticAt_const
      · simp only [p1FactorMult, ite_eq_right eq, zpow_one]
        exact analyticAt_fst
    have second : AnalyticAt ℂ (fun p : ℂ × ℂ => p1FactorMult 1 σ.2 τ.2 p.2) p := by
      by_cases eq : σ.2 = τ.2
      · simp only [p1FactorMult, ite_eq_left eq]
        exact analyticAt_const
      · simp only [p1FactorMult, ite_eq_right eq, zpow_one]
        exact analyticAt_snd
    exact first.fun_mul second
  · let q := trialDirection p
    have ref := trialScalar.2.2.2.2.2.2.2.2.2.1 C F R hr flat σ τ p hp (S.retained σ τ p hp)
    have aImage := trialScalar.2.1 C stage F σ.swap τ.swap q
      (S.hol σ.swap q (scalarFam.2.2.1 hp)) (S.retained σ τ p hp)
    have aTarget := S.hol τ.swap _ ref.2.2
    have joint : AnalyticAt ℂ (finiteTrialScalarDefect C F σ.swap τ.swap) (0, q) :=
      trialScalar.2.2.2.1 C F σ.swap τ.swap q aImage aTarget
    have direction : AnalyticAt ℂ trialDirection p := by
      apply analyticAt_pi_iff.mpr
      intro d
      fin_cases d
      · exact analyticAt_fst
      · exact analyticAt_snd
    exact (moserCech_ampCoeff_at spatial (n + 1) _ q joint).comp
      (f := trialDirection) direction

private theorem moserCech_residual_cocycle
    (basic : T_5_jet_coeff_basic) (spatial : T_6_amp_coeff_spatial_deriv)
    (formula : T_6_jet_coeff_trunc_formula)
    (compLift : T_6_jet_multivariate_comp_lift) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom) (transport : T_5_cech_overlap_transport)
    (readComp : T_p1p1_cech_read_comp)
    (polDisp : T_5_finite_polarized_displacement) (cechOrient : T_5_scalar_graph_cech_orientation)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    (pointTop : T_5_moser_point_top_scalar_v1)
    (n : ℕ) (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (R : ℝ) (hr : 1 < R) (S : IsFiniteTrialScalarOn n C F R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) :
    IsP1P1Cochain1 R (finiteTrialScalarResidual n C F) ∧
    IsP1P1Cocycle1 1 1 R (finiteTrialScalarResidual n C F) := by
  refine ⟨moserCech_residual_hol spatial scalarFam trialScalar n C stage F R hr S flat, ?_⟩
  intro σ τ υ p hp
  let N := n + 1
  let p' := p1p1Coord σ τ p
  let z := finiteTrialScalarGraph F τ.swap (0, trialDirection p')
  let M := p1p1Mult 1 1 σ τ p
  let L := p1p1Mult 1 1 τ υ p'
  let P := p1p1Mult 1 1 σ υ p
  let m := k5Multiplier τ.swap υ.swap z
  let d := fun s t q => ampTaylorCoeff (fun ε =>
    finiteTrialScalarDefect C F (Prod.swap s) (Prod.swap t) (ε, trialDirection q)) N
  have here : p ∈ p1p1Overlap R σ τ :=
    ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inl h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inl h)⟩⟩
  have across : p ∈ p1p1Overlap R σ υ :=
    ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inr h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inr h)⟩⟩
  have there : p' ∈ p1p1Overlap R τ υ := (transport R σ τ υ p hr here across).1
  have valid : z ∈ k5Overlap τ.swap υ.swap :=
    (trialScalar.2.2.2.2.2.2.2.2.2.1 C F R hr flat τ υ p' there (S.retained τ υ p' there)).1
  have unit : L * m = 1 := (cechOrient τ υ z valid (fun _ _ => 0) (fun _ => 0)).1
  have mult : M * L = P := by
    simpa only [p1p1Read, mul_one, M, L, P, p'] using
      readComp 1 1 R σ τ υ (fun _ => 1) p hp
  have eq := moserCech_residual_triangle spatial formula compLift compInner liftJet res reduce ringJet
    transport polDisp movingPt adjRest scalarFam trialScalar pointTop n C stage F R hr S flat σ τ υ p hp
  have coef := congrArg (fun a => jetCoeff N a N) eq
  change jetCoeff N (finiteTrialScalarEdgeJet n C F σ υ p) N =
    jetCoeff N (algebraMap ℂ (JetAlgebra N) m * finiteTrialScalarEdgeJet n C F σ τ p +
      finiteTrialScalarEdgeJet n C F τ υ p') N at coef
  rw [← Algebra.smul_def] at coef
  have hRead (s t : P1P1Chart) (q : ℂ × ℂ) :
      jetCoeff N (finiteTrialScalarEdgeJet n C F s t q) N = d s t q := by
    simp only [finiteTrialScalarEdgeJet, d, formula N, le_refl, ite_true, N]
  rw [(basic N).1, (basic N).2.1] at coef
  simp only [hRead] at coef
  change M * (L * d τ υ p') - P * d σ υ p + M * d σ τ p = 0
  rw [← mult, coef, mul_add]
  have cancel : (M * L) * (m * d σ τ p) = M * d σ τ p := by
    calc
      _ = (M * (L * m)) * d σ τ p := by ring
      _ = _ := by rw [unit, mul_one]
  rw [cancel]
  ring

private theorem moserCech_provisional_cocycle
    (basic : T_5_jet_coeff_basic) (spatial : T_6_amp_coeff_spatial_deriv)
    (formula : T_6_jet_coeff_trunc_formula)
    (compLift : T_6_jet_multivariate_comp_lift) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom) (transport : T_5_cech_overlap_transport)
    (readComp : T_p1p1_cech_read_comp)
    (polDisp : T_5_finite_polarized_displacement) (cechOrient : T_5_scalar_graph_cech_orientation)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    (pointTop : T_5_moser_point_top_scalar_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (b : GenerationParam k) (hb : b ∈ a.base)
    (n : ℕ) (f : FiniteScalarFamily n) (R : ℝ) (hr : 1 < R) :
    let B := E.stage n b
    let C := E.stage (n + 1) b
    let F := finiteTrialScalarOfLower f
    (∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R)) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      finiteTrialScalarGraph F σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      jetTruncVec n (fun ε => finiteTrialScalarImage B F σ.swap τ.swap (ε, trialDirection p)) =
      jetTruncVec n (fun ε => finiteTrialScalarTarget B F σ.swap τ.swap (ε, trialDirection p))) →
    IsFiniteTrialScalarOn n C F R ∧
      IsP1P1Cochain1 R (finiteTrialScalarResidual n C F) ∧
      IsP1P1Cocycle1 1 1 R (finiteTrialScalarResidual n C F) := by
  intro B C F hol retained previous
  have execution := run.1.2.2.2 b hb
  have nested : ∀ i j, C.overlap i j ⊆ B.overlap i j :=
    (execution.2.2.2.2.2.2.2 n).1
  have point (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) (d : Fin 5) :
      restriction n (C.point i j z d) = B.point i j z d :=
    adjRest.2.2.2.2.1 run n b hb i j z hz d
  have flat (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) :
      stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z :=
    funext fun d => adjRest.2.2.2.2.2.2.1 run (n + 1) b hb i j z hz d
  have trial := trialScalar.2.2.2.2.2.2.2.2.2.2.2.2.2 n C B (execution.1 (n + 1)) (execution.1 n)
    nested point flat f R hr hol retained previous
  exact ⟨trial, moserCech_residual_cocycle basic spatial formula compLift compInner liftJet res reduce
    ringJet transport readComp polDisp cechOrient movingPt adjRest scalarFam trialScalar pointTop
    n C (execution.1 (n + 1)) F R hr trial flat⟩

theorem S_5_moser_trial_scalar_cech_v1_v1
    (osgood : T_holo_osgood)
    (basic : T_5_jet_coeff_basic)
    (spatial : T_6_amp_coeff_spatial_deriv)
    (formula : T_6_jet_coeff_trunc_formula)
    (compLift : T_6_jet_multivariate_comp_lift)
    (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom)
    (transport : T_5_cech_overlap_transport)
    (readComp : T_p1p1_cech_read_comp)
    (polDisp : T_5_finite_polarized_displacement)
    (cechOrient : T_5_scalar_graph_cech_orientation)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (pointTop : T_5_moser_point_top_scalar_v1) :
    T_5_moser_trial_scalar_cech_v1 :=
  ⟨moserCech_highestDifference osgood liftJet ringJet res polDisp,
   moserCech_ampCoeff_at spatial,
   moserCech_residual_read_at_body spatial formula compLift liftJet res reduce ringJet polDisp movingPt,
   moserCech_residual_cocycle basic spatial formula compLift compInner liftJet res reduce ringJet
     transport readComp polDisp cechOrient movingPt adjRest scalarFam trialScalar pointTop,
   moserCech_provisional_cocycle basic spatial formula compLift compInner liftJet res reduce ringJet
     transport readComp polDisp cechOrient movingPt adjRest scalarFam trialScalar pointTop⟩

end ProjectiveTwistorEinsteinGerms.Cards
