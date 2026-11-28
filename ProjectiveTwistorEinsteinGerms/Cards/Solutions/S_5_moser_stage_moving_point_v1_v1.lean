module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_projection_polynomial_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators

private theorem msmp_jetLift_zero_is_residue (N : ℕ) (a : JetAlgebra N) :
    jetLift N a 0 = residue N a := by
  calc
    _ = residue N (AdjoinRoot.mk (vanishingPolynomial N) (coefficientPolynomial N a)) :=
      (residue_mk _ _).symm
    _ = residue N a := congrArg (residue N) (coefficientPolynomial_represents N a)

private theorem msmp_jetHolomorphicOn_of_jointAnalyticAt
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (N : ℕ) (F : ℂ × X → ℂ) {U : Set X}
    (aF : ∀ p ∈ U, AnalyticAt ℂ F (0, p)) :
    JetHolomorphicOn N (fun p => jetTrunc N (fun ε => F (ε, p))) U := by
  intro m
  have identify : (fun p => jetCoeff N (jetTrunc N (fun ε => F (ε, p))) m) =
      (fun p => if m ≤ N then ampTaylorCoeff (fun ε => F (ε, p)) m else 0) :=
    funext fun p => reads N (fun ε => F (ε, p)) m
  rw [identify]
  by_cases hm : m ≤ N
  · simp only [ite_eq_left hm]
    intro p hp
    obtain ⟨r, hr, inside⟩ := Metric.eventually_nhds_iff.mp (aF p hp).eventually_analyticAt
    have box : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Metric.ball p r) := by
      rintro ⟨ε, x⟩ ⟨hε, hx⟩
      exact inside (by rw [Prod.dist_eq]; exact max_lt hε hx)
    exact ((commute X _ r F Metric.isOpen_ball hr box).1 m p
      (Metric.mem_ball_self hr)).differentiableAt.differentiableWithinAt
  · simp only [ite_eq_right hm]
    exact differentiableOn_const _

private theorem msmp_stagePointJetCurve_analyticAt (N : ℕ) (Z : Fin 5 → JetAlgebra N) :
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0 := by
  apply analyticAt_pi_iff.mpr
  intro d
  unfold jetLift
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private theorem msmp_stagePointJetEval_body (res : T_6_jet_trunc_residue) (N : ℕ)
    (f : P9Pt → Fin 5 → JetAlgebra N) (Z : Fin 5 → JetAlgebra N) :
    stagePointJetBody N (stagePointJetEval N f Z) = stagePointJetBody N (f (stagePointJetBody N Z)) := by
  funext d
  change residue N (jetTrunc N (fun ε => jetLift N (f (fun s => jetLift N (Z s) ε) d) ε)) =
    residue N (f (fun s => residue N (Z s)) d)
  rw [res]
  simp only [msmp_jetLift_zero_is_residue]

private theorem msmp_stageJetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (same : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, same.iteratedDeriv_eq k]

private theorem msmp_stagePointJetEval_congr (N : ℕ) {f g : P9Pt → Fin 5 → JetAlgebra N}
    (Z : Fin 5 → JetAlgebra N) (same : f =ᶠ[𝓝 (stagePointJetBody N Z)] g) :
    stagePointJetEval N f Z = stagePointJetEval N g Z := by
  let X := fun ε : ℂ => fun d => jetLift N (Z d) ε
  have X0 : X 0 = stagePointJetBody N Z := funext fun d => msmp_jetLift_zero_is_residue N (Z d)
  have t : Tendsto X (𝓝 0) (𝓝 (stagePointJetBody N Z)) :=
    X0 ▸ (msmp_stagePointJetCurve_analyticAt N Z).continuousAt.tendsto
  funext d
  apply msmp_stageJetTrunc_congr
  exact (t.eventually same).mono fun ε h => congrArg (fun F : Fin 5 → JetAlgebra N => jetLift N (F d) ε) h

private theorem msmp_stageJetLift_constant (N : ℕ) (c ε : ℂ) :
    jetLift N (algebraMap ℂ (JetAlgebra N) c) ε = c := by
  have h : (algebraMap ℂ (JetAlgebra N) c) =
      AdjoinRoot.mk (vanishingPolynomial N) (Polynomial.C c) := (AdjoinRoot.mk_C c).symm
  have small : (Polynomial.C c).degree < (vanishingPolynomial N).degree := by
    unfold vanishingPolynomial
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_C_lt.trans_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
  rw [jetLift, h, coefficientPolynomial, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).2 small, Polynomial.eval_C]

private theorem msmp_stagePointJetEval_id (liftJet : T_6_jet_trunc_lift)
    (N : ℕ) (Z : Fin 5 → JetAlgebra N) :
    stagePointJetEval N (fun w d => algebraMap ℂ (JetAlgebra N) (w d)) Z = Z := by
  funext d
  simpa only [stagePointJetEval, msmp_stageJetLift_constant] using liftJet N (Z d)

private theorem msmp_finiteStageMovingPointCocycle
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (compVec : T_6_jet_multivariate_comp_vec) (compLift : T_6_jet_multivariate_comp_lift)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C)
    (i j k : K5Chart) (Z : Fin 5 → JetAlgebra N)
    (source : stagePointJetBody N Z ∈ C.overlap i j)
    (target : stagePointJetBody N (stagePointJetEval N (C.point i j) Z) ∈ C.overlap j k) :
    stagePointJetBody N Z ∈ C.overlap i k ∧
      stagePointJetEval N (C.point j k) (stagePointJetEval N (C.point i j) Z) =
      stagePointJetEval N (C.point i k) Z := by
  let x := stagePointJetBody N Z
  let X := fun ε : ℂ => fun d => jetLift N (Z d) ε
  let F := finiteProjectionPolynomial N (C.point i j)
  let G := finiteProjectionPolynomial N (C.point j k)
  let H := finiteProjectionPolynomial N (C.point i k)
  let J := fun u : ℂ × P9Pt => G (u.1, F u)
  let Y := fun ε : ℂ => F (ε, X ε)
  let W := stagePointJetEval N (C.point i j) Z
  obtain ⟨_, openDomains, _, _, coeffs, _, cocycle⟩ := stage
  have value (u : P9Pt) : F (0, u) = stagePointJetBody N (C.point i j u) :=
    funext fun d => msmp_jetLift_zero_is_residue N (C.point i j u d)
  have middle : F (0, x) ∈ C.overlap j k := by
    rw [value, ← msmp_stagePointJetEval_body res N (C.point i j) Z]
    exact target
  have nextBody (u : P9Pt) (h : F (0, u) ∈ C.overlap j k) :
      (fun d => residue N (C.point i j u d)) ∈ C.overlap j k := by
    rw [value] at h
    exact h
  have close : x ∈ C.overlap i k := (cocycle i j k x source (nextBody x middle)).1
  have anaF : AnalyticAt ℂ F (0, x) :=
    projAnalytic N (C.point i j) (openDomains i j).1 (coeffs i j) x source 0
  have anaG : AnalyticAt ℂ G (0, F (0, x)) :=
    projAnalytic N (C.point j k) (openDomains j k).1 (coeffs j k) _ middle 0
  have anaH : AnalyticAt ℂ H (0, x) :=
    projAnalytic N (C.point i k) (openDomains i k).1 (coeffs i k) x close 0
  have anaJ : AnalyticAt ℂ J (0, x) := by
    change AnalyticAt ℂ (G ∘ fun u : ℂ × P9Pt => (u.1, F u)) (0, x)
    exact anaG.comp (f := fun u : ℂ × P9Pt => (u.1, F u)) (analyticAt_fst.prod anaF)
  have anaX : AnalyticAt ℂ X 0 := msmp_stagePointJetCurve_analyticAt N Z
  have X0 : X 0 = x := funext fun d => msmp_jetLift_zero_is_residue N (Z d)
  have anaY : AnalyticAt ℂ Y 0 := AnalyticAt.comp_of_eq (g := F) (f := fun ε => (ε, X ε))
    anaF (analyticAt_id.prod anaX) (Prod.ext rfl X0)
  have onMiddle : ∀ᶠ u : P9Pt in 𝓝 x, F (0, u) ∈ C.overlap j k := by
    have c : ContinuousAt (fun u : P9Pt => F (0, u)) x :=
      (anaF.comp (f := fun u : P9Pt => ((0 : ℂ), u)) (analyticAt_const.prod analyticAt_id)).continuousAt
    exact c.tendsto.eventually ((openDomains j k).1.mem_nhds middle)
  have stationary : ∀ᶠ u : P9Pt in 𝓝 x,
      jetTruncVec N (fun ε => J (ε, u)) = jetTruncVec N (fun ε => H (ε, u)) := by
    filter_upwards [(openDomains i j).1.mem_nhds source, onMiddle] with u hu hm
    funext d
    change generationPointComp N (C.point j k) (C.point i j) u d =
      jetTrunc N (jetLift N (C.point i k u d))
    rw [liftJet, (cocycle i j k u hu (nextBody u hm)).2 d]
  have total := compVec (Fin 5) (Fin 5) N J H X X anaX anaX
    (X0.symm ▸ anaJ) (X0.symm ▸ anaH) (X0.symm ▸ stationary) rfl
  refine ⟨close, ?_⟩
  funext d
  have ag : AnalyticAt ℂ (fun u : ℂ × P9Pt => G u d) (0, Y 0) := by
    change AnalyticAt ℂ (fun u : ℂ × P9Pt => G u d) (0, F (0, X 0))
    rw [X0]
    exact (analyticAt_pi_iff.mp anaG) d
  have inner := compLift (Fin 5) N (fun u : ℂ × P9Pt => G u d) Y anaY ag
  have evaluated : jetTrunc N (fun ε => G (ε, Y ε) d) =
      stagePointJetEval N (C.point j k) (stagePointJetEval N (C.point i j) Z) d := by
    have truncY : jetTruncVec N Y = W := rfl
    rw [truncY] at inner
    have liftOuter (ε : ℂ) :
        jetTrunc N (fun δ => G (δ, fun s => jetLift N (W s) ε) d) =
          C.point j k (fun s => jetLift N (W s) ε) d := by
      change jetTrunc N (jetLift N (C.point j k (fun s => jetLift N (W s) ε) d)) = _
      exact liftJet N _
    change jetTrunc N (fun ε => G (ε, Y ε) d) =
        jetTrunc N (fun ε => jetLift N (jetTrunc N (fun δ =>
          G (δ, fun s => jetLift N (W s) ε) d)) ε) at inner
    simp only [liftOuter] at inner
    exact inner
  exact evaluated.symm.trans (congrFun total d)

private theorem msmp_finiteStageMovingPointInverse
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (compVec : T_6_jet_multivariate_comp_vec) (compLift : T_6_jet_multivariate_comp_lift)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C)
    (i j : K5Chart) (Z : Fin 5 → JetAlgebra N) (source : stagePointJetBody N Z ∈ C.overlap i j) :
    stagePointJetBody N (stagePointJetEval N (C.point i j) Z) ∈ C.overlap j i ∧
    stagePointJetEval N (C.point j i) (stagePointJetEval N (C.point i j) Z) = Z := by
  have back : stagePointJetBody N (stagePointJetEval N (C.point i j) Z) ∈ C.overlap j i := by
    rw [msmp_stagePointJetEval_body res]
    exact (stage.2.2.2.2.2.1 i j _ source).1
  obtain ⟨inside, compose⟩ :=
    msmp_finiteStageMovingPointCocycle projAnalytic compVec compLift liftJet res C stage i j i Z source back
  have diagonal : C.point i i =ᶠ[𝓝 (stagePointJetBody N Z)] fun w d => algebraMap ℂ (JetAlgebra N) (w d) := by
    filter_upwards [(stage.2.1 i i).1.mem_nhds inside] with w hw
    exact funext fun d => (stage.2.2.1 i).2 w ((stage.2.1 i i).2 hw) d
  exact ⟨back, compose.trans ((msmp_stagePointJetEval_congr N Z diagonal).trans (msmp_stagePointJetEval_id liftJet N Z))⟩

theorem S_5_moser_stage_moving_point_v1_v1
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula)
    (compVec : T_6_jet_multivariate_comp_vec)
    (compLift : T_6_jet_multivariate_comp_lift)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue) :
    T_5_moser_stage_moving_point_v1 :=
  ⟨msmp_jetLift_zero_is_residue,
    fun {_X} _ _ _ N F {_U} aF => msmp_jetHolomorphicOn_of_jointAnalyticAt commute reads N F aF,
    msmp_stagePointJetEval_body res,
    msmp_stagePointJetEval_congr,
    msmp_finiteStageMovingPointCocycle projAnalytic compVec compLift liftJet res,
    msmp_finiteStageMovingPointInverse projAnalytic compVec compLift liftJet res⟩

end ProjectiveTwistorEinsteinGerms.Cards
