module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_lifted_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_finite_polarized_displacement
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_scalar_graph_cech_orientation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_point_top_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_cech_v1
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

private theorem moserLift_liftSum (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ k ∈ Finset.range (N + 1), jetCoeff N a k * ε ^ k := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem moserLift_scalarPoly_analytic (osgood : T_holo_osgood)
    (N : ℕ) (f : K5Dir → JetAlgebra N) {U : Set K5Dir} (op : IsOpen U)
    (hol : JetHolomorphicOn N f U) (q₀ : K5Dir) (hq : q₀ ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, q₀) := by
  have eq : (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) =
      fun w => ∑ k ∈ Finset.range (N + 1), jetCoeff N (f w.2) k * w.1 ^ k :=
    funext fun w => moserLift_liftSum N (f w.2) w.1
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro k _
  have ac : AnalyticAt ℂ (fun q => jetCoeff N (f q) k) q₀ :=
    osgood K5Dir U (fun q => jetCoeff N (f q) k) op (hol k) q₀ hq
  exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × K5Dir → K5Dir)) ac analyticAt_snd rfl).fun_mul
    (analyticAt_fst.pow k)

private theorem moserLift_dirDomain_open (R : ℝ) : IsOpen (finiteScalarDirectionDomain R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)

private theorem moserLift_angles_analytic {N : ℕ} (α β : JetAlgebra N) :
    AnalyticAt ℂ (fun ε => (![jetLift N α ε, jetLift N β ε] : K5Dir)) 0 := by
  have poly (u : JetAlgebra N) : AnalyticAt ℂ (jetLift N u) 0 := by
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  apply analyticAt_pi_iff.mpr
  intro d
  fin_cases d
  · exact poly α
  · exact poly β

private theorem moserLift_graphPoint_lower
    (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (n : ℕ) (f g : K5Dir → JetAlgebra (n + 1)) (p : ℂ × ℂ)
    {U : Set K5Dir} (op : IsOpen U) (mem : ![p.1, p.2] ∈ U)
    (holF : JetHolomorphicOn (n + 1) f U) (holG : JetHolomorphicOn (n + 1) g U)
    (lower : ∀ q ∈ U, restriction n (f q) = restriction n (g q)) :
    ∀ d, restriction n (finiteScalarFamilyGraphPoint f p d) =
      restriction n (finiteScalarFamilyGraphPoint g p d) := by
  let q : K5Dir := ![p.1, p.2]
  let F := fun w : ℂ × K5Dir => jetLift (n + 1) (f w.2) w.1
  let G := fun w : ℂ × K5Dir => jetLift (n + 1) (g w.2) w.1
  have lift (a : JetAlgebra (n + 1)) : jetTrunc n (jetLift (n + 1) a) = restriction n a :=
    (reduce n (n + 1) (Nat.le_succ n) _).symm.trans (congrArg (restriction n) (liftJet (n + 1) a))
  have near : ∀ᶠ u in 𝓝 q, jetTrunc n (fun ε => F (ε, u)) = jetTrunc n (fun ε => G (ε, u)) := by
    filter_upwards [op.mem_nhds mem] with u hu
    exact (lift (f u)).trans ((lower u hu).trans (lift (g u)).symm)
  have same := adjRest.2.2.2.2.2.2.2.2 n F G
    (fun _ => q) (fun _ => q) analyticAt_const analyticAt_const
    (moserLift_scalarPoly_analytic osgood (n + 1) f op holF q mem)
    (moserLift_scalarPoly_analytic osgood (n + 1) g op holG q mem) rfl near
  intro d
  exact (reduce n (n + 1) (Nat.le_succ n) _).trans
    ((congrFun same d).trans (reduce n (n + 1) (Nat.le_succ n) _).symm)

private theorem moserLift_eval_difference_at_top
    (movingPt : T_5_moser_stage_moving_point_v1) (trialCech : T_5_moser_trial_scalar_cech_v1)
    (n : ℕ) (f g : K5Dir → JetAlgebra (n + 1)) {U : Set K5Dir} (op : IsOpen U)
    (holF : JetHolomorphicOn (n + 1) f U) (holG : JetHolomorphicOn (n + 1) g U)
    (lower : ∀ q ∈ U, restriction n (f q) = restriction n (g q))
    (α β : JetAlgebra (n + 1)) (target : ![residue (n + 1) α, residue (n + 1) β] ∈ U) :
    finiteScalarEval f α β - finiteScalarEval g α β =
      f ![residue (n + 1) α, residue (n + 1) β] - g ![residue (n + 1) α, residue (n + 1) β] := by
  let Y := fun ε : ℂ => ![jetLift (n + 1) α ε, jetLift (n + 1) β ε]
  have aY : AnalyticAt ℂ Y 0 := moserLift_angles_analytic α β
  have y0 : Y 0 = ![residue (n + 1) α, residue (n + 1) β] := by
    simp only [Y, movingPt.1]
  have read := trialCech.1 n f g op holF holG lower Y aY (y0.symm ▸ target)
  rw [y0] at read
  exact read

private theorem moserLift_polynomial (lift : T_5_jet_lift) {n : ℕ} (a : JetAlgebra n) :
    jetLift (n + 1) (jetCoeffLift n a) = jetLift n a := by
  have eq : coefficientPolynomial (n + 1) (jetCoeffLift n a) = coefficientPolynomial n a := by
    ext k
    exact (lift n).2.1 a k
  unfold jetLift
  rw [eq]

private theorem moserLift_representative (lift : T_5_jet_lift) {n : ℕ} (f : FiniteScalarFamily n) :
    finiteTrialScalarOfLower f = fun i v => jetLift (n + 1) (finiteScalarLift f i v.2) v.1 :=
  funext fun i => funext fun v => congrFun (moserLift_polynomial lift (f i v.2)).symm v.1

private theorem moserLift_graph_read (lift : T_5_jet_lift) {n : ℕ}
    (f : FiniteScalarFamily n) (i : K5Chart) (p : ℂ × ℂ) :
    jetTruncVec (n + 1) (fun ε => finiteTrialScalarGraph (finiteTrialScalarOfLower f) i (ε, trialDirection p)) =
      finiteScalarFamilyGraphPoint (finiteScalarLift f i) p := by
  let Y := fun ε => k5Jet1 (fun q => jetLift n (f i q) ε) (trialDirection p)
  let W := fun ε => k5Jet1 (fun q => jetLift (n + 1) (finiteScalarLift f i q) ε) (trialDirection p)
  have eq : Y = W := by
    funext ε
    have value : (fun q => jetLift n (f i q) ε) = (fun q => jetLift (n + 1) (finiteScalarLift f i q) ε) :=
      funext fun q => congrFun (moserLift_polynomial lift (f i q)).symm ε
    exact congrArg (fun h : K5Dir → ℂ => k5Jet1 h (trialDirection p)) value
  exact congrArg (jetTruncVec (n + 1)) eq

private theorem moserLift_eval_read_at_path
    (compInner : T_6_jet_multivariate_comp_inner) (liftJet : T_6_jet_trunc_lift)
    {N : ℕ} (f : K5Dir → JetAlgebra N) (Y : ℂ → K5Dir)
    (aY : AnalyticAt ℂ Y 0)
    (aF : AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, Y 0))
    (α β : JetAlgebra N) (angle : jetTruncVec N Y = ![α, β]) :
    jetTrunc N (fun ε => jetLift N (f (Y ε)) ε) = finiteScalarEval f α β := by
  let W := fun ε => (![jetLift N α ε, jetLift N β ε] : K5Dir)
  have jets : jetTruncVec N W = ![α, β] := by
    funext d
    fin_cases d
    · exact liftJet N α
    · exact liftJet N β
  exact compInner (Fin 2) N (fun w => jetLift N (f w.2) w.1) Y W aY
    (moserLift_angles_analytic α β) aF (angle.trans jets.symm)

private theorem moserLift_sourceImage_read
    (lift : T_5_jet_lift) (res : T_6_jet_trunc_residue) (trialScalar : T_5_moser_trial_scalar_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C) (f : FiniteScalarFamily n)
    (i j : K5Chart) (p : ℂ × ℂ)
    (hol : AnalyticAt ℂ (finiteTrialScalarOfLower f i) (0, trialDirection p))
    (retained : finiteTrialScalarGraph (finiteTrialScalarOfLower f) i (0, trialDirection p) ∈ C.overlap i j) :
    let Z := finiteScalarFamilyGraphPoint (finiteScalarLift f i) p
    let X := fun ε => finiteTrialScalarImage C (finiteTrialScalarOfLower f) i j (ε, trialDirection p)
    stagePointJetBody (n + 1) Z = finiteTrialScalarGraph (finiteTrialScalarOfLower f) i (0, trialDirection p) ∧
      jetTruncVec (n + 1) X = stagePointJetEval (n + 1) (C.point i j) Z := by
  intro Z X
  let F := finiteTrialScalarOfLower f
  let q := trialDirection p
  let Y := fun ε => finiteTrialScalarGraph F i (ε, q)
  have rep : jetTruncVec (n + 1) Y = Z := moserLift_graph_read lift f i p
  have body : stagePointJetBody (n + 1) (jetTruncVec (n + 1) Y) = finiteTrialScalarGraph F i (0, q) :=
    funext fun d => res (n + 1) _
  have image : jetTruncVec (n + 1) X = stagePointJetEval (n + 1) (C.point i j) (jetTruncVec (n + 1) Y) :=
    trialScalar.2.2.2.2.2.1 C stage F i j (fun _ => q) analyticAt_const hol retained
  exact ⟨(congrArg (stagePointJetBody (n + 1)) rep).symm.trans body,
    image.trans (congrArg (stagePointJetEval (n + 1) (C.point i j)) rep)⟩

private theorem moserLift_targetScalar_read
    (lift : T_5_jet_lift) (compInner : T_6_jet_multivariate_comp_inner) (liftJet : T_6_jet_trunc_lift)
    (adjRest : T_5_moser_adjacent_point_restriction_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    {n : ℕ} (f : FiniteScalarFamily n) (j : K5Chart)
    (X : ℂ → P9Pt) (aX : AnalyticAt ℂ X 0)
    (aF : AnalyticAt ℂ (finiteTrialScalarOfLower f j) (0, k5GraphQ (X 0)))
    (W : Fin 5 → JetAlgebra (n + 1)) (readX : jetTruncVec (n + 1) X = W) :
    finitePointU (jetTruncVec (n + 1) (fun ε => k5Jet1 (fun q => finiteTrialScalarOfLower f j (ε, q))
      (k5GraphQ (X ε)))) = finiteScalarEval (finiteScalarLift f j) (W 2) (W 4) := by
  let F := finiteTrialScalarOfLower f
  let Y := fun ε => k5GraphQ (X ε)
  let Z := fun ε => k5Jet1 (fun q => F j (ε, q)) (Y ε)
  have aY : AnalyticAt ℂ Y 0 := trialScalar.1 aX
  have aZ : AnalyticAt ℂ Z 0 := (adjRest.2.2.2.2.2.2.2.1 (F j) aF).comp
    (f := fun ε : ℂ => (ε, Y ε)) (analyticAt_id.prod aY)
  have value (ε : ℂ) : k5GraphU (Z ε) = F j (ε, Y ε) := by
    simp [Z, k5GraphU, k5Jet1]
  have angles : jetTruncVec (n + 1) Y = ![W 2, W 4] := by
    funext d
    fin_cases d
    · exact congrFun readX 2
    · exact congrFun readX 4
  have eq : F j = fun w : ℂ × K5Dir => jetLift (n + 1) (finiteScalarLift f j w.2) w.1 :=
    congrFun (moserLift_representative lift f) j
  have aJ : AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift (n + 1) (finiteScalarLift f j w.2) w.1) (0, Y 0) :=
    eq ▸ aF
  calc
    _ = jetTrunc (n + 1) (fun ε => k5GraphU (Z ε)) := (trialScalar.2.2.2.2.2.2.1 _ Z aZ).symm
    _ = jetTrunc (n + 1) (fun ε => jetLift (n + 1) (finiteScalarLift f j (Y ε)) ε) := by
      apply congrArg (jetTrunc (n + 1))
      exact funext fun ε => (value ε).trans (congrFun eq (ε, Y ε))
    _ = _ := moserLift_eval_read_at_path compInner liftJet (finiteScalarLift f j) Y aY aJ _ _ angles

private theorem moserLift_edge_read
    (lift : T_5_jet_lift) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C) (f : FiniteScalarFamily n)
    (R : ℝ) (hr : 1 < R) (S : IsFiniteTrialScalarOn n C (finiteTrialScalarOfLower f) R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
    IsFiniteScalarLiftEdgeAt n C f σ τ p := by
  let N := n + 1
  let i := σ.swap
  let j := τ.swap
  let F := finiteTrialScalarOfLower f
  let q := trialDirection p
  let Z := finiteScalarFamilyGraphPoint (finiteScalarLift f i) p
  let W := stagePointJetEval N (C.point i j) Z
  let X := fun ε => finiteTrialScalarImage C F i j (ε, q)
  let V := fun ε => finiteTrialScalarTarget C F i j (ε, q)
  have retained := S.retained σ τ p hp
  have hol := S.hol i q (scalarFam.2.2.1 hp)
  have body : stagePointJetBody N Z = finiteTrialScalarGraph F i (0, q) :=
    (moserLift_sourceImage_read lift res trialScalar C stage f i j p hol retained).1
  have readX : jetTruncVec N X = W :=
    (moserLift_sourceImage_read lift res trialScalar C stage f i j p hol retained).2
  have reference := trialScalar.2.2.2.2.2.2.2.2.2.1 C F R hr flat σ τ p hp retained
  have imageBody : stagePointJetBody N W = X 0 :=
    (congrArg (stagePointJetBody N) readX).symm.trans (funext fun d => res N _)
  have sourceAngle : (stagePointJetBody N Z 2, stagePointJetBody N Z 4) = p :=
    (congrArg (fun z : P9Pt => (z 2, z 4)) body).trans rfl
  have targetAngle : (![residue N (W 2), residue N (W 4)] : K5Dir) = trialDirection (p1p1Coord σ τ p) :=
    (congrArg k5GraphQ imageBody).trans reference.2.1
  have aI := trialScalar.2.1 C stage F i j q hol retained
  have aX : AnalyticAt ℂ X 0 := aI.comp (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have aF := S.hol j _ reference.2.2
  refine ⟨body.symm ▸ retained, body.symm ▸ reference.1, sourceAngle, targetAngle, ?_, ?_⟩
  · have defect := trialScalar.2.2.2.2.2.2.2.1 N C F i j (fun _ => q) analyticAt_const aI aF
    have target : finitePointU (jetTruncVec N V) = finiteScalarEval (finiteScalarLift f j) (W 2) (W 4) :=
      moserLift_targetScalar_read lift compInner liftJet adjRest trialScalar f j X aX aF W readX
    change finiteTrialScalarEdgeJet n C F σ τ p = finitePointU (jetTruncVec N X) - finitePointU (jetTruncVec N V)
      at defect
    rw [readX, target] at defect
    exact defect
  · change restriction n (jetTrunc N (fun ε => finiteTrialScalarDefect C F i j (ε, q))) = 0
    rw [reduce n N (Nat.le_succ n)]
    have low := trialScalar.2.2.2.2.2.2.2.1 n C F i j (fun _ => q) analyticAt_const aI aF
    rw [S.lower σ τ p hp, sub_self] at low
    exact low

private theorem moserLift_dirDomain_mono {r R : ℝ} (h : r ≤ R) :
    finiteScalarDirectionDomain r ⊆ finiteScalarDirectionDomain R :=
  fun _ hq => ⟨hq.1.trans_le h, hq.2.trans_le h⟩

private theorem moserLift_overlap_mono {r R : ℝ} (hr : 1 < r) (h : r < R)
    {σ τ : P1P1Chart} : p1p1Overlap r σ τ ⊆ p1p1Overlap R σ τ := by
  have inv : R⁻¹ < r⁻¹ := (inv_lt_inv₀ (zero_lt_one.trans (hr.trans h)) (zero_lt_one.trans hr)).mpr h
  intro p hp
  exact ⟨⟨hp.1.1.trans h, fun hs => inv.trans (hp.1.2 hs)⟩,
    ⟨hp.2.1.trans h, fun ht => inv.trans (hp.2.2 ht)⟩⟩

private theorem moserLift_correctHighest_restriction (lift : T_5_jet_lift)
    {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) (i : K5Chart) (q : K5Dir) :
    restriction n (finiteScalarCorrectHighest f g i q) = f i q := by
  rw [finiteScalarCorrectHighest, map_add, map_smul, restriction_highestGenerator, smul_zero, add_zero, (lift n).1]

private theorem moserLift_correctHighest_hol (basic : T_5_jet_coeff_basic) (lift : T_5_jet_lift)
    {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) {r R : ℝ} (nest : r ≤ R)
    (holF : ∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R))
    (holG : IsP1P1Cochain0 r g) (i : K5Chart) :
    JetHolomorphicOn (n + 1) (finiteScalarCorrectHighest f g i) (finiteScalarDirectionDomain r) := by
  let A := fun q : K5Dir => (q 0, q 1)
  have hA : Differentiable ℂ A := (differentiable_apply 0).prodMk (differentiable_apply 1)
  have maps : Set.MapsTo A (finiteScalarDirectionDomain r) (p1p1ChartDomain r) :=
    fun _ hq => ⟨⟨hq.1, False.elim⟩, ⟨hq.2, False.elim⟩⟩
  have curve : DifferentiableOn ℂ (fun q : K5Dir => g i.swap (A q)) (finiteScalarDirectionDomain r) :=
    (holG i.swap).comp hA.differentiableOn maps
  have base := (lift n).2.2.2.2.2.2 K5Dir (finiteScalarDirectionDomain r) (f i)
    (fun d => (holF i d).mono (moserLift_dirDomain_mono nest))
  intro k
  have eq : (fun q => jetCoeff (n + 1) (finiteScalarCorrectHighest f g i q) k) =
      (fun q => jetCoeff (n + 1) (jetCoeffLift n (f i q)) k +
        g i.swap (A q) * jetCoeff (n + 1) (highestGenerator n) k) := by
    funext q
    simp only [finiteScalarCorrectHighest, (basic (n + 1)).1, (basic (n + 1)).2.1, A]
  rw [eq]
  exact (base k).add (curve.mul (differentiableOn_const _))

private theorem moserLift_oldScalarLift_sub (lift : T_5_jet_lift) (n : ℕ) (u v : JetAlgebra n) :
    jetCoeffLift n (u - v) = jetCoeffLift n u - jetCoeffLift n v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← (lift n).2.2.1, sub_add_cancel]

private theorem moserLift_oldScalarLift_const (lift : T_5_jet_lift) (basic : T_5_jet_coeff_basic)
    (n : ℕ) (a : ℂ) :
    jetCoeffLift n (algebraMap ℂ (JetAlgebra n) a) = algebraMap ℂ (JetAlgebra (n + 1)) a := by
  apply (basic (n + 1)).2.2.2.2.2
  intro k _
  rw [(lift n).2.1, (basic n).2.2.2.1, (basic (n + 1)).2.2.2.1]

private theorem moserLift_correctHighest_at_four
    {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ)
    (zero : ∀ a b : Bool, g (false, false) ((if a then 1 else 0), (if b then 1 else 0)) = 0) :
    ∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
      finiteScalarCorrectHighest f g (false, false) q = jetCoeffLift n (f (false, false) q) := by
  intro a b q
  change jetCoeffLift n (f (false, false) q) +
    g (false, false) ((if a then 1 else 0), (if b then 1 else 0)) • highestGenerator n = _
  rw [zero a b, zero_smul, add_zero]

private theorem moserLift_correctHighest_four (basic : T_5_jet_coeff_basic) (lift : T_5_jet_lift)
    {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) (x : MPt)
    (old : finiteScalarFourEvaluation (f (false, false)) = fun o => algebraMap ℂ (JetAlgebra n) (x o))
    (zero : ∀ a b : Bool, g (false, false) ((if a then 1 else 0), (if b then 1 else 0)) = 0) :
    finiteScalarFourEvaluation (finiteScalarCorrectHighest f g (false, false)) =
      fun o => algebraMap ℂ (JetAlgebra (n + 1)) (x o) := by
  have keep := moserLift_correctHighest_at_four f g zero
  have a : finiteScalarCorrectHighest f g (false, false) ![0, 0] = jetCoeffLift n (f (false, false) ![0, 0]) :=
    keep false false
  have b : finiteScalarCorrectHighest f g (false, false) ![1, 0] = jetCoeffLift n (f (false, false) ![1, 0]) :=
    keep true false
  have c : finiteScalarCorrectHighest f g (false, false) ![0, 1] = jetCoeffLift n (f (false, false) ![0, 1]) :=
    keep false true
  have d : finiteScalarCorrectHighest f g (false, false) ![1, 1] = jetCoeffLift n (f (false, false) ![1, 1]) :=
    keep true true
  have liftFour : finiteScalarFourEvaluation (finiteScalarCorrectHighest f g (false, false)) =
      fun o => jetCoeffLift n (finiteScalarFourEvaluation (f (false, false)) o) := by
    funext o
    simp only [finiteScalarFourEvaluation, a, b, c, d]
    split_ifs <;> simp only [moserLift_oldScalarLift_sub lift, (lift n).2.2.1]
  rw [liftFour, old]
  exact funext fun o => moserLift_oldScalarLift_const lift basic n (x o)

private theorem moserLift_edge_highest
    (formula : T_6_jet_coeff_trunc_formula) (polDisp : T_5_finite_polarized_displacement)
    (n : ℕ) (C : GenerationStage (n + 1)) (f : FiniteScalarFamily n)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (edge : IsFiniteScalarLiftEdgeAt n C f σ τ p) :
    finiteTrialScalarEdgeJet n C (finiteTrialScalarOfLower f) σ τ p =
      ampTaylorCoeff (fun ε => finiteTrialScalarDefect C (finiteTrialScalarOfLower f) σ.swap τ.swap
        (ε, trialDirection p)) (n + 1) • highestGenerator n := by
  let N := n + 1
  let E := finiteTrialScalarEdgeJet n C (finiteTrialScalarOfLower f) σ τ p
  have lower : restriction n E = restriction n (0 : JetAlgebra N) :=
    edge.defect_lower.trans (map_zero _).symm
  have h := polDisp n false E 0 lower
  simpa only [sub_zero, polarizedFrameSign, Bool.false_eq_true, ite_false, one_mul, E, N,
    finiteTrialScalarEdgeJet, formula (n + 1), le_refl, ite_true] using h

private theorem moserLift_endpointValue
    {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) (σ : P1P1Chart) (p : ℂ × ℂ) :
    finiteScalarCorrectHighest f g σ.swap (trialDirection p) =
      finiteScalarLift f σ.swap (trialDirection p) + g σ p • highestGenerator n := by
  change _ + g σ.swap.swap (p.1, p.2) • highestGenerator n = _
  rw [Prod.swap_swap]

private theorem moserLift_correctHighest_displacement
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic) (lift : T_5_jet_lift)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (transport : T_5_cech_overlap_transport)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (pointTop : T_5_moser_point_top_scalar_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ)
    (r R : ℝ) (hr : 1 < r) (shrink : r ≤ R)
    (holF : ∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R))
    (holG : IsP1P1Cochain0 r g)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r σ τ)
    (edge : IsFiniteScalarLiftEdgeAt n C f σ τ p) :
    let Z := finiteScalarFamilyGraphPoint (finiteScalarLift f σ.swap) p
    let W := finiteScalarFamilyGraphPoint (finiteScalarCorrectHighest f g σ.swap) p
    let A := stagePointJetEval (n + 1) (C.point σ.swap τ.swap) W
    let B := stagePointJetEval (n + 1) (C.point σ.swap τ.swap) Z
    stagePointJetBody (n + 1) W ∈ C.overlap σ.swap τ.swap ∧
    finitePointU A - finitePointU B =
      (k5Multiplier σ.swap τ.swap (stagePointJetBody (n + 1) Z) * g σ p) • highestGenerator n ∧
    finiteScalarEval (finiteScalarCorrectHighest f g τ.swap) (A 2) (A 4) -
      finiteScalarEval (finiteScalarLift f τ.swap) (B 2) (B 4) =
      g τ (p1p1Coord σ τ p) • highestGenerator n := by
  let N := n + 1
  let U := finiteScalarDirectionDomain r
  let i := σ.swap
  let j := τ.swap
  let q := trialDirection p
  let p' := p1p1Coord σ τ p
  let f₀ := finiteScalarLift f
  let f₁ := finiteScalarCorrectHighest f g
  let Z := finiteScalarFamilyGraphPoint (f₀ i) p
  let W := finiteScalarFamilyGraphPoint (f₁ i) p
  let B := stagePointJetEval N (C.point i j) Z
  let A := stagePointJetEval N (C.point i j) W
  let z := stagePointJetBody N Z
  let H := highestGenerator n
  let m := k5Multiplier i j z
  have op : IsOpen U := moserLift_dirDomain_open r
  have src : q ∈ U := scalarFam.2.2.1 hp
  have liftHol (l : K5Chart) : JetHolomorphicOn N (f₀ l) U :=
    (lift n).2.2.2.2.2.2 K5Dir U (f l) (fun k => (holF l k).mono (moserLift_dirDomain_mono shrink))
  have newHol (l : K5Chart) : JetHolomorphicOn N (f₁ l) U :=
    moserLift_correctHighest_hol basic lift f g shrink holF holG l
  have lower (l : K5Chart) (b : K5Dir) :
      restriction n (f₁ l b) = restriction n (f₀ l b) :=
    (moserLift_correctHighest_restriction lift f g l b).trans ((lift n).1 (f l b)).symm
  have agrees := moserLift_graphPoint_lower osgood liftJet reduce adjRest
    n (f₁ i) (f₀ i) p op src (newHol i) (liftHol i) (fun b _ => lower i b)
  have body : stagePointJetBody N W = z := by
    funext d
    exact (adjRest.2.2.2.2.2.1 n (W d)).symm.trans
      ((congrArg (residue n) (agrees d)).trans (adjRest.2.2.2.2.2.1 n (Z d)))
  have keep : stagePointJetBody N W ∈ C.overlap i j := body.symm ▸ edge.retained
  have regular : stagePointJetBody N W ∈ k5Overlap i j := body.symm ▸ edge.regular
  have inW := scalarFam.2.2.2.1 (f₁ i) p
  have inZ := scalarFam.2.2.2.1 (f₀ i) p
  have angle (d : Fin 5) (hd : d = 2 ∨ d = 4) : A d = B d :=
    pointTop.1 n (C.point i j) i j d hd (stage.2.1 i j).1 (stage.2.2.2.2.1 i j d)
      (fun y hy => congrFun (flat i j y hy) d) W Z keep agrees
      (inW.1.trans inZ.1.symm) (inW.2.trans inZ.2.symm)
  have valW : finitePointU W = f₁ i q := scalarFam.2.2.2.2.1 (f₁ i) p
    (moserLift_scalarPoly_analytic osgood N (f₁ i) op (newHol i) q src)
  have valZ : finitePointU Z = f₀ i q := scalarFam.2.2.2.2.1 (f₀ i) p
    (moserLift_scalarPoly_analytic osgood N (f₀ i) op (liftHol i) q src)
  have sourceValue : f₁ i q = f₀ i q + g σ p • H := moserLift_endpointValue f g σ p
  have sourceDiff : finitePointU W - finitePointU Z = g σ p • H := by
    rw [valW, valZ, sourceValue, add_sub_cancel_left]
  have imageDiff : finitePointU A - finitePointU B = (m * g σ p) • H := by
    have h := pointTop.2.2.1 n (C.point i j) i j (stage.2.1 i j).1 (stage.2.2.2.2.1 i j) (flat i j) W Z p
      keep regular agrees inW inZ
    change finitePointU A - finitePointU B =
      algebraMap ℂ (JetAlgebra N) (k5Multiplier i j (stagePointJetBody N W)) *
      (finitePointU W - finitePointU Z) at h
    rw [body, sourceDiff, ← Algebra.smul_def, smul_smul] at h
    exact h
  have targetAngle : (![residue N (B 2), residue N (B 4)] : K5Dir) = trialDirection p' := edge.targetAngle
  have target : (![residue N (B 2), residue N (B 4)] : K5Dir) ∈ U := by
    rw [targetAngle]
    exact scalarFam.2.2.1 (transport r σ τ τ p hr hp hp).1
  have targetValue : f₁ j (trialDirection p') = f₀ j (trialDirection p') + g τ p' • H :=
    moserLift_endpointValue f g τ p'
  have targetDiff : finiteScalarEval (f₁ j) (A 2) (A 4) -
      finiteScalarEval (f₀ j) (B 2) (B 4) = g τ p' • H := by
    have h := moserLift_eval_difference_at_top movingPt trialCech n (f₁ j) (f₀ j) op
      (newHol j) (liftHol j) (fun b _ => lower j b) (B 2) (B 4) target
    rw [targetAngle, targetValue, add_sub_cancel_left] at h
    rw [angle 2 (Or.inl rfl), angle 4 (Or.inr rfl)]
    exact h
  exact ⟨keep, imageDiff, targetDiff⟩

private theorem moserLift_correctHighest_action
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic) (lift : T_5_jet_lift)
    (formula : T_6_jet_coeff_trunc_formula)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (transport : T_5_cech_overlap_transport)
    (polDisp : T_5_finite_polarized_displacement) (cechOrient : T_5_scalar_graph_cech_orientation)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (pointTop : T_5_moser_point_top_scalar_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ)
    (r R : ℝ) (hr : 1 < r) (shrink : r ≤ R)
    (holF : ∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R))
    (holG : IsP1P1Cochain0 r g)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r σ τ)
    (edge : IsFiniteScalarLiftEdgeAt n C f σ τ p)
    (primitive : finiteTrialScalarResidual n C (finiteTrialScalarOfLower f) σ τ p =
      p1p1CechDelta0 1 1 g σ τ p) :
    FiniteScalarFamilyActionAt C (finiteScalarCorrectHighest f g) σ τ p := by
  let N := n + 1
  let i := σ.swap
  let j := τ.swap
  let q := trialDirection p
  let p' := p1p1Coord σ τ p
  let F := finiteTrialScalarOfLower f
  let f₀ := finiteScalarLift f
  let f₁ := finiteScalarCorrectHighest f g
  let Z := finiteScalarFamilyGraphPoint (f₀ i) p
  let W := finiteScalarFamilyGraphPoint (f₁ i) p
  let B := stagePointJetEval N (C.point i j) Z
  let A := stagePointJetEval N (C.point i j) W
  let z := stagePointJetBody N Z
  let H := highestGenerator n
  let m := k5Multiplier i j z
  let M := p1p1Mult 1 1 σ τ p
  let D := ampTaylorCoeff (fun ε => finiteTrialScalarDefect C F i j (ε, q)) N
  have moved := moserLift_correctHighest_displacement osgood basic lift liftJet reduce transport
    movingPt adjRest scalarFam pointTop trialCech C stage f g r R hr shrink holF holG flat σ τ p hp edge
  obtain ⟨keep, imageDiff, targetDiff⟩ := moved
  have baseline : finitePointU B = D • H + finiteScalarEval (f₀ j) (B 2) (B 4) :=
    sub_eq_iff_eq_add.mp (edge.defect.symm.trans (moserLift_edge_highest formula polDisp n C f σ τ p edge))
  have unit : M * m = 1 := by
    have h := (cechOrient σ τ z edge.regular g (fun _ => 0)).1
    change p1p1Mult 1 1 σ τ (z 2, z 4) * m = 1 at h
    have sourceAngle : (z 2, z 4) = p := edge.sourceAngle
    rw [sourceAngle] at h
    exact h
  have delta : M * D = M * g τ p' - g σ p := primitive
  have one : m * M = 1 := (mul_comm m M).trans unit
  have value : g τ p' = D + m * g σ p := by
    have h := congrArg (fun c : ℂ => m * c) delta
    rw [mul_sub, ← mul_assoc, one, one_mul, ← mul_assoc, one, one_mul] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  refine ⟨keep, ?_⟩
  change finiteScalarEval (f₁ j) (A 2) (A 4) = finitePointU A
  calc
    _ = g τ p' • H + finiteScalarEval (f₀ j) (B 2) (B 4) := sub_eq_iff_eq_add.mp targetDiff
    _ = (m * g σ p) • H + (D • H + finiteScalarEval (f₀ j) (B 2) (B 4)) := by
      rw [value, add_smul]
      abel
    _ = (m * g σ p) • H + finitePointU B := congrArg ((m * g σ p) • H + ·) baseline.symm
    _ = _ := (sub_eq_iff_eq_add.mp imageDiff).symm

theorem S_5_moser_lifted_correction_v1_v1
    (osgood : T_holo_osgood)
    (basic : T_5_jet_coeff_basic)
    (lift : T_5_jet_lift)
    (formula : T_6_jet_coeff_trunc_formula)
    (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (reduce : T_6_jet_trunc_truncate)
    (transport : T_5_cech_overlap_transport)
    (polDisp : T_5_finite_polarized_displacement)
    (cechOrient : T_5_scalar_graph_cech_orientation)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (pointTop : T_5_moser_point_top_scalar_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1) :
    T_5_moser_lifted_correction_v1 :=
  ⟨moserLift_dirDomain_mono,
   moserLift_overlap_mono,
   moserLift_correctHighest_restriction lift,
   moserLift_correctHighest_hol basic lift,
   moserLift_correctHighest_at_four,
   moserLift_correctHighest_four basic lift,
   moserLift_edge_read lift compInner liftJet res reduce adjRest scalarFam trialScalar,
   moserLift_correctHighest_action osgood basic lift formula liftJet reduce transport
     polDisp cechOrient movingPt adjRest scalarFam pointTop trialCech⟩

end ProjectiveTwistorEinsteinGerms.Cards
