module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_normalized_scalar_graph_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_projection_polynomial_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

private theorem msr_finiteScalarDirectionDomain_open (R : ℝ) :
    IsOpen (finiteScalarDirectionDomain R) := by
  have q0 : Continuous (fun p : K5Dir => p 0) := continuous_apply 0
  have q1 : Continuous (fun p : K5Dir => p 1) := continuous_apply 1
  exact (isOpen_lt q0.norm continuous_const).inter (isOpen_lt q1.norm continuous_const)

private theorem msr_finiteScalarCoeff_zero (moving : T_5_moser_stage_moving_point_v1)
    (N : ℕ) (a : JetAlgebra N) : jetCoeff N a 0 = residue N a := by
  rw [← moving.1 N a, jetCoeff, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem msr_flatGraphScalar_frame (σ τ : P1P1Chart) (z : P9Pt)
    (valid : z ∈ k5Overlap σ.swap τ.swap) :
    let w := k5Transition σ.swap τ.swap z
    let p := (z 2, z 4)
    (w 2, w 4) = p1p1Coord σ τ p ∧
    p1p1Mult 1 1 σ τ p * k5GraphU w = k5GraphU z := by
  intro w p
  obtain ⟨h₁, h₀⟩ := valid
  by_cases a : σ.1 = τ.1 <;> by_cases b : σ.2 = τ.2 <;>
    simp [w, p, Prod.swap, k5Transition, k5FlipPi, k5FlipKappa, k5GraphU,
      p1p1Coord, p1FactorCoord, p1p1Mult, p1FactorMult, a, b] at *
  all_goals field_simp [*]
  all_goals ring

private theorem msr_finiteScalarResidue_gluing (moving : T_5_moser_stage_moving_point_v1)
    (res : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (x : MPt) (R : ℝ) (hr : 1 < R)
    (flat : ∀ i j, ∀ z ∈ C.overlap i j,
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (graph : ∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt C σ τ x p) :
    IsP1P1Cocycle0 1 1 R (finiteScalarResidue C x) := by
  intro σ τ p hp
  let Z := finiteFixedGraphPoint C σ.swap x p
  let W := stagePointJetEval N (C.point σ.swap τ.swap) Z
  let z := stagePointJetBody N Z
  let w := stagePointJetBody N W
  obtain ⟨inside, action⟩ := graph σ τ p hp
  have z0 : z = k5Jet1 (fun q => jetLift N (C.graph σ.swap x q) 0) ![p.1, p.2] := by
    funext d
    exact res N _
  have angle : (z 2, z 4) = p := by
    rw [z0]
    rfl
  have valid : z ∈ k5Overlap σ.swap τ.swap := by
    have p2 : z 2 = p.1 := congrArg Prod.fst angle
    have p4 : z 4 = p.2 := congrArg Prod.snd angle
    have positive : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [p4]
      exact norm_pos_iff.mp (positive.trans (hp.2.2 h))
    · rw [p2]
      exact norm_pos_iff.mp (positive.trans (hp.1.2 h))
  have w0 : w = k5Transition σ.swap τ.swap z :=
    (moving.2.2.1 N (C.point σ.swap τ.swap) Z).trans (flat _ _ z inside)
  have frame := msr_flatGraphScalar_frame σ τ z valid
  change ((k5Transition σ.swap τ.swap z) 2, (k5Transition σ.swap τ.swap z) 4) = _ ∧ _ at frame
  rw [← w0, angle] at frame
  have scalar : finiteScalarResidue C x τ (w 2, w 4) = k5GraphU w := by
    have h := congrArg (residue N) action
    change residue N (jetTrunc N
          (fun ε => jetLift N (C.graph τ.swap x ![jetLift N (W 2) ε, jetLift N (W 4) ε]) ε)) =
      residue N (W 0 + W 2 * W 1) at h
    rw [res N _] at h
    simpa only [finiteScalarResidue, moving.1, map_add, map_mul, k5GraphU, w, stagePointJetBody]
      using h
  have sourceValue : k5GraphU z = finiteScalarResidue C x σ p := by
    rw [z0]
    simp [k5GraphU, k5Jet1, finiteScalarResidue, moving.1]
  change p1p1Mult 1 1 σ τ p * finiteScalarResidue C x τ (p1p1Coord σ τ p) -
    finiteScalarResidue C x σ p = 0
  rw [← frame.1, scalar, frame.2, sourceValue, sub_self]

private theorem msr_finiteScalarResidue_holomorphic (moving : T_5_moser_stage_moving_point_v1)
    {N : ℕ} (C : GenerationStage N) (x : MPt) (R : ℝ)
    (hol : ∀ σ : P1P1Chart, JetHolomorphicOn N (C.graph σ.swap x) (finiteScalarDirectionDomain R)) :
    IsP1P1Cochain0 R (finiteScalarResidue C x) := by
  intro σ
  let Q : ℂ × ℂ → K5Dir := fun p => ![p.1, p.2]
  have differentiableQ : Differentiable ℂ Q := by
    apply differentiable_pi.mpr
    intro l
    fin_cases l
    · exact differentiable_fst
    · exact differentiable_snd
  have maps : Set.MapsTo Q (p1p1ChartDomain R) (finiteScalarDirectionDomain R) := by
    intro p hp
    exact ⟨hp.1.1, hp.2.1⟩
  have equation : finiteScalarResidue C x σ =
      (fun p => jetCoeff N (C.graph σ.swap x p) 0) ∘ Q :=
    funext fun p => (msr_finiteScalarCoeff_zero moving N (C.graph σ.swap x (Q p))).symm
  rw [equation]
  exact (hol σ 0).comp differentiableQ.differentiableOn maps

private theorem msr_fourValues_of_generationEvaluation_eq {f g : K5Dir → ℂ}
    (same : generationEvaluation f = generationEvaluation g) :
    ∀ a b : Bool, f ![(if a then 1 else 0), (if b then 1 else 0)] =
      g ![(if a then 1 else 0), (if b then 1 else 0)] := by
  have h00 := congrFun same (0, 0)
  have h10 := congrFun same (1, 0)
  have h01 := congrFun same (0, 1)
  have h11 := congrFun same (1, 1)
  norm_num [generationEvaluation] at h00 h10 h01 h11
  intro a b
  cases a <;> cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · exact h00
  · linear_combination h01 + h00
  · linear_combination h10 + h00
  · linear_combination h11 + h10 + h01 + h00

private theorem msr_finiteScalarResidue_unique
    (moving : T_5_moser_stage_moving_point_v1)
    (uniq : T_5_normalized_scalar_graph_uniqueness)
    (res : T_6_jet_trunc_residue)
    {M N : ℕ} (C : GenerationStage M) (B : GenerationStage N)
    (x : MPt) (R : ℝ) (hr : 1 < R)
    (holC : ∀ σ : P1P1Chart, JetHolomorphicOn M (C.graph σ.swap x) (finiteScalarDirectionDomain R))
    (holB : ∀ σ : P1P1Chart, JetHolomorphicOn N (B.graph σ.swap x) (finiteScalarDirectionDomain R))
    (flatC : ∀ i j, ∀ z ∈ C.overlap i j, stagePointJetBody M (C.point i j z) = k5Transition i j z)
    (flatB : ∀ i j, ∀ z ∈ B.overlap i j, stagePointJetBody N (B.point i j z) = k5Transition i j z)
    (actC : ∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt C σ τ x p)
    (actB : ∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt B σ τ x p)
    (fourC : generationEvaluation (fun q => residue M (C.graph (false, false) x q)) = x)
    (fourB : generationEvaluation (fun q => residue N (B.graph (false, false) x q)) = x) :
    ∀ σ p, p ∈ p1p1ChartDomain R → finiteScalarResidue C x σ p = finiteScalarResidue B x σ p := by
  have glueC := msr_finiteScalarResidue_gluing moving res C x R hr flatC actC
  have glueB := msr_finiteScalarResidue_gluing moving res B x R hr flatB actB
  refine uniq R hr _ _
    (msr_finiteScalarResidue_holomorphic moving C x R holC)
    (msr_finiteScalarResidue_holomorphic moving B x R holB) ?_ ?_
  · intro σ τ p hp
    exact (glueC σ τ p hp).trans (glueB σ τ p hp).symm
  · intro a b
    exact msr_fourValues_of_generationEvaluation_eq (fourC.trans fourB.symm) a b

private theorem msr_finiteScalarFourEvaluation_restriction (n : ℕ) (f : K5Dir → JetAlgebra (n + 1)) :
    (fun i => restriction n (finiteScalarFourEvaluation f i)) =
      finiteScalarFourEvaluation (fun q => restriction n (f q)) := by
  funext i
  simp only [finiteScalarFourEvaluation]
  split_ifs <;> simp only [map_add, map_sub]

private theorem msr_finiteScalarFourEvaluation_residue (N : ℕ) (f : K5Dir → JetAlgebra N) :
    (fun i => residue N (finiteScalarFourEvaluation f i)) =
      generationEvaluation (fun q => residue N (f q)) := by
  funext i
  simp only [finiteScalarFourEvaluation, generationEvaluation]
  split_ifs <;> simp only [map_add, map_sub]

private theorem msr_scalarRestrictionHolomorphic (coeff : T_5_jet_coeff_truncate)
    {n : ℕ} (f : K5Dir → JetAlgebra (n + 1)) (U : Set K5Dir)
    (hol : JetHolomorphicOn (n + 1) f U) :
    JetHolomorphicOn n (fun q => restriction n (f q)) U := by
  intro j
  have formula : (fun q => jetCoeff n (restriction n (f q)) j) =
      (fun q => if j ≤ n then jetCoeff (n + 1) (f q) j else 0) :=
    funext fun q => coeff n (n + 1) (Nat.le_succ n) (f q) j
  rw [formula]
  by_cases low : j ≤ n
  · simpa only [ite_eq_left low] using hol j
  · simpa only [ite_eq_right low] using differentiableOn_const (0 : ℂ)

private theorem msr_scalarStagePolynomial_analyticAt
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    {N : ℕ} (f : K5Dir → JetAlgebra N) {U : Set K5Dir}
    (op : IsOpen U) (hol : JetHolomorphicOn N f U) (q : K5Dir) (hq : q ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, q) := by
  let D : K5Dir → Unit → JetAlgebra N := fun p _ => f p
  exact (analyticAt_pi_iff.mp (projAnalytic N D op (fun _ => hol) q hq 0)) ()

private theorem msr_scalarLift_restriction (liftJet : T_6_jet_trunc_lift)
    (reduce : T_6_jet_trunc_truncate) (n : ℕ) (a : JetAlgebra (n + 1)) :
    jetTrunc n (jetLift (n + 1) a) = restriction n a :=
  (reduce n (n + 1) (Nat.le_succ n) _).symm.trans (congrArg (restriction n) (liftJet (n + 1) a))

private theorem msr_finiteScalarEval_restriction
    (moving : T_5_moser_stage_moving_point_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (coeff : T_5_jet_coeff_truncate)
    (compInner : T_6_jet_multivariate_comp_inner) (compOuter : T_6_jet_multivariate_comp_outer)
    (formula : T_6_jet_coeff_trunc_formula)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (n : ℕ) (f : K5Dir → JetAlgebra (n + 1)) {U : Set K5Dir} (op : IsOpen U)
    (hol : JetHolomorphicOn (n + 1) f U) (α β : JetAlgebra (n + 1))
    (target : ![residue (n + 1) α, residue (n + 1) β] ∈ U) :
    restriction n (finiteScalarEval f α β) =
      finiteScalarEval (fun q => restriction n (f q)) (restriction n α) (restriction n β) := by
  let Y := fun ε => ![jetLift (n + 1) α ε, jetLift (n + 1) β ε]
  let Z := fun ε => ![jetLift n (restriction n α) ε, jetLift n (restriction n β) ε]
  let F := fun w : ℂ × K5Dir => jetLift (n + 1) (f w.2) w.1
  let G := fun w : ℂ × K5Dir => jetLift n (restriction n (f w.2)) w.1
  have poly (N : ℕ) (a : JetAlgebra N) : AnalyticAt ℂ (jetLift N a) 0 := by
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have aY : AnalyticAt ℂ Y 0 := by
    apply analyticAt_pi_iff.mpr
    intro l
    fin_cases l
    · exact poly (n + 1) α
    · exact poly (n + 1) β
  have aZ : AnalyticAt ℂ Z 0 := by
    apply analyticAt_pi_iff.mpr
    intro l
    fin_cases l
    · exact poly n (restriction n α)
    · exact poly n (restriction n β)
  have Y0 : Y 0 = ![residue (n + 1) α, residue (n + 1) β] := by
    simp only [Y, moving.1]
  have same (a : JetAlgebra (n + 1)) :
      jetTrunc n (jetLift (n + 1) a) = jetTrunc n (jetLift n (restriction n a)) :=
    (msr_scalarLift_restriction liftJet reduce n a).trans (liftJet n _).symm
  have inner : jetTruncVec n Y = jetTruncVec n Z := by
    funext l
    fin_cases l
    · exact same α
    · exact same β
  have aF : AnalyticAt ℂ F (0, Y 0) :=
    msr_scalarStagePolynomial_analyticAt projAnalytic f op hol (Y 0) (Y0.symm ▸ target)
  have aG : AnalyticAt ℂ G (0, Y 0) :=
    msr_scalarStagePolynomial_analyticAt projAnalytic _ op (msr_scalarRestrictionHolomorphic coeff f U hol)
      (Y 0) (Y0.symm ▸ target)
  have outer : ∀ᶠ q in 𝓝 (Y 0), ∀ j ≤ n,
      ampTaylorCoeff (fun ε => F (ε, q)) j = ampTaylorCoeff (fun ε => G (ε, q)) j := by
    filter_upwards with q
    intro j hj
    have h := congrArg (fun a => jetCoeff n a j) (same (f q))
    change jetCoeff n (jetTrunc n (fun ε => F (ε, q))) j =
      jetCoeff n (jetTrunc n (fun ε => G (ε, q))) j at h
    rw [formula n (fun ε => F (ε, q)) j, formula n (fun ε => G (ε, q)) j] at h
    simpa only [ite_eq_left hj] using h
  exact (reduce n (n + 1) (Nat.le_succ n) _).trans
    ((compOuter K5Dir n F G Y aY aF aG outer).trans (compInner (Fin 2) n G Y Z aY aZ aG inner))

private theorem msr_sec5FiniteScalarAction_restriction
    (moving : T_5_moser_stage_moving_point_v1)
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (coeff : T_5_jet_coeff_truncate) (formula : T_6_jet_coeff_trunc_formula)
    (compInner : T_6_jet_multivariate_comp_inner) (compOuter : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (σ τ : P1P1Chart) (x : MPt) (p : ℂ × ℂ) {U V : Set K5Dir}
    (openU : IsOpen U) (openV : IsOpen V) :
    let C := E.stage (n + 1) b
    let B := E.stage n b
    let i := σ.swap
    let j := τ.swap
    let Z := finiteFixedGraphPoint C i x p
    let W := stagePointJetEval (n + 1) (C.point i j) Z
    let f := fun s u => restriction n (C.graph s x u)
    let Z' := jetTruncVec n (fun ε => k5Jet1 (fun u => jetLift n (f i u) ε) ![p.1, p.2])
    let W' := stagePointJetEval n (B.point i j) Z'
    ![p.1, p.2] ∈ U →
    ![residue (n + 1) (W 2), residue (n + 1) (W 4)] ∈ V →
    JetHolomorphicOn (n + 1) (C.graph i x) U →
    JetHolomorphicOn (n + 1) (C.graph j x) V →
    FiniteScalarGraphActionAt C σ τ x p →
    stagePointJetBody n Z' ∈ B.overlap i j ∧
      finiteScalarEval (f j) (W' 2) (W' 4) = W' 0 + W' 2 * W' 1 := by
  intro C B i j Z W f Z' W' source target holU holV action
  let u : K5Dir := ![p.1, p.2]
  let F := fun w : ℂ × K5Dir => jetLift (n + 1) (C.graph i x w.2) w.1
  let G := fun w : ℂ × K5Dir => jetLift n (f i w.2) w.1
  have aF : AnalyticAt ℂ F (0, u) :=
    msr_scalarStagePolynomial_analyticAt projAnalytic (C.graph i x) openU holU u source
  have aG : AnalyticAt ℂ G (0, u) :=
    msr_scalarStagePolynomial_analyticAt projAnalytic _ openU
      (msr_scalarRestrictionHolomorphic coeff (C.graph i x) U holU) u source
  have stationary : ∀ᶠ q in 𝓝 u, jetTrunc n (fun ε => F (ε, q)) = jetTrunc n (fun ε => G (ε, q)) := by
    filter_upwards with q
    exact (msr_scalarLift_restriction liftJet reduce n (C.graph i x q)).trans (liftJet n (f i q)).symm
  have jets := adj.2.2.2.2.2.2.2.2 n F G
    (fun _ => u) (fun _ => u) analyticAt_const analyticAt_const aF aG rfl stationary
  have zEq : (fun d => restriction n (Z d)) = Z' := by
    funext d
    exact (reduce n (n + 1) (Nat.le_succ n) _).trans (congrFun jets d)
  have za : stagePointJetBody n Z' = stagePointJetBody (n + 1) Z := by
    rw [← zEq]
    funext d
    exact adj.2.2.2.2.2.1 n (Z d)
  obtain ⟨overlap, transfer⟩ := action
  have src := run.1.2.2.2 b hb
  have dom := (src.2.2.2.2.2.2.2 n).1 i j
  have highStage := src.1 (n + 1)
  have lowStage := src.1 n
  have holLow (d : Fin 5) : JetHolomorphicOn n (fun z => B.point i j z d) (C.overlap i j) :=
    fun m => (lowStage.2.2.2.2.1 i j d m).mono dom
  have wEq : (fun d => restriction n (W d)) = W' := by
    change (fun d => restriction n (W d)) = stagePointJetEval n (B.point i j) Z'
    rw [← zEq]
    exact adj.2.2.2.1 n (C.point i j) (B.point i j) (highStage.2.1 i j).1
      (highStage.2.2.2.2.1 i j) holLow (adj.2.2.2.2.1 run n b hb i j) Z overlap
  have H := msr_finiteScalarEval_restriction moving projAnalytic coeff compInner compOuter formula
    liftJet reduce n (C.graph j x) openV holV (W 2) (W 4) target
  change finiteScalarEval (C.graph j x) (W 2) (W 4) = W 0 + W 2 * W 1 at transfer
  have low := H.symm.trans (congrArg (restriction n) transfer)
  refine ⟨za.symm ▸ dom overlap, ?_⟩
  change finiteScalarEval (f j) (restriction n (W 2)) (restriction n (W 4)) =
    restriction n (W 0 + W 2 * W 1) at low
  rw [map_add, map_mul] at low
  rw [congrFun wEq 0, congrFun wEq 1, congrFun wEq 2, congrFun wEq 4] at low
  exact low

theorem S_5_moser_scalar_residue_v1_v1
    (moving : T_5_moser_stage_moving_point_v1)
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (uniq : T_5_normalized_scalar_graph_uniqueness)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (coeff : T_5_jet_coeff_truncate)
    (formula : T_6_jet_coeff_trunc_formula)
    (compInner : T_6_jet_multivariate_comp_inner)
    (compOuter : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (reduce : T_6_jet_trunc_truncate) :
    T_5_moser_scalar_residue_v1 :=
  ⟨msr_finiteScalarDirectionDomain_open,
    msr_flatGraphScalar_frame,
    msr_finiteScalarResidue_gluing moving res,
    msr_finiteScalarResidue_holomorphic moving,
    msr_finiteScalarResidue_unique moving uniq res,
    msr_finiteScalarFourEvaluation_restriction,
    msr_finiteScalarFourEvaluation_residue,
    msr_scalarStagePolynomial_analyticAt projAnalytic,
    msr_finiteScalarEval_restriction moving projAnalytic coeff compInner compOuter formula liftJet reduce,
    msr_sec5FiniteScalarAction_restriction moving adj projAnalytic coeff formula compInner compOuter liftJet reduce⟩

end ProjectiveTwistorEinsteinGerms.Cards
