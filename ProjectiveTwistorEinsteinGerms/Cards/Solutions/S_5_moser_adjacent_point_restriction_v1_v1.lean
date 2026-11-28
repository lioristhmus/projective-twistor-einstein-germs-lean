module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_projection_polynomial_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_graph_scalar_derivatives
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators

private theorem mapr_generationContactField_congr {h h' f f' : P9Pt → ℂ} {z : P9Pt}
    (hh : h =ᶠ[𝓝 z] h') (hf : f =ᶠ[𝓝 z] f') :
    p9ContactField h f z = p9ContactField h' f' z := by
  have dh : fderiv ℂ h z = fderiv ℂ h' z := hh.fderiv_eq
  have df : fderiv ℂ f z = fderiv ℂ f' z := hf.fderiv_eq
  simp only [p9ContactField, p9D, hh.self_of_nhds, dh, df]

private theorem mapr_generationContactField_zero (h : P9Pt → ℂ) (z : P9Pt) :
    p9ContactField h (fun _ => 0) z = 0 := by
  simp [p9ContactField, p9D]

private theorem mapr_generationParameter_power_zero (N m : ℕ) (large : N + 1 ≤ m) :
    parameter N ^ m = 0 := by
  have sum : N + 1 + (m - (N + 1)) = m := by omega
  rw [← sum, pow_add, parameter_pow_succ, zero_mul]

private theorem mapr_generationJetCoeff_sum {ι : Type} (N k : ℕ)
    (s : Finset ι) (f : ι → JetAlgebra N) :
    jetCoeff N (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff N (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem mapr_generationLogAction_increases_order (basic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N)
    (d : ℕ) (input : ∀ w l, l < d → jetCoeff N (f w) l = 0)
    (z : P9Pt) (r : ℕ) (hr : r < d + 1) :
    jetCoeff N (generationLogAction N h f z) r = 0 := by
  simp only [generationLogAction, mapr_generationJetCoeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l < d
  · have vanishes : (fun w => jetCoeff N (f w) l) = (fun _ : P9Pt => (0 : ℂ)) :=
      funext fun w => input w l hl
    rw [vanishes, mapr_generationContactField_zero]
    simp [jetCoeff]
  · by_cases e : k + 1 + l ≤ N
    · have ne : r ≠ k + 1 + l := by omega
      rw [← Algebra.smul_def, (basic N).2.1, (basic N).2.2.2.2.1 _ _ e, ite_eq_right ne, mul_zero]
    · rw [mapr_generationParameter_power_zero N _ (by omega), mul_zero]
      simp [jetCoeff]

private theorem mapr_generationLogAction_iterate_order (basic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (d : ℕ) :
    ∀ z r, r < d → jetCoeff N (((generationLogAction N h)^[d]) f z) r = 0 := by
  induction d with
  | zero =>
      intro z r hr
      exact (Nat.not_lt_zero r hr).elim
  | succ d ih =>
      intro z r hr
      rw [Function.iterate_succ_apply']
      exact mapr_generationLogAction_increases_order basic N h _ d ih z r hr

private theorem mapr_generationLogAction_nilpotent (basic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (z : P9Pt) :
    ((generationLogAction N h)^[N + 1]) f z = 0 := by
  apply (basic N).2.2.2.2.2
  intro r hr
  rw [mapr_generationLogAction_iterate_order basic N h f (N + 1) z r (Nat.lt_succ_of_le hr)]
  simp [jetCoeff]

private theorem mapr_generationLogAction_restriction (coeff : T_5_jet_coeff_truncate)
    (n : ℕ) (h h' : ℕ → P9Pt → ℂ)
    (f : P9Pt → JetAlgebra (n + 1)) (g : P9Pt → JetAlgebra n) {U : Set P9Pt}
    (openU : IsOpen U)
    (logs : ∀ w ∈ U, ∀ k ≤ n, h k w = h' k w)
    (input : ∀ w ∈ U, restriction n (f w) = g w) (z : P9Pt) (hz : z ∈ U) :
    restriction n (generationLogAction (n + 1) h f z) = generationLogAction n h' g z := by
  let term := fun k l => restriction n
    (algebraMap ℂ (JetAlgebra (n + 1))
      (p9ContactField (h (k + 1)) (fun w => jetCoeff (n + 1) (f w) l) z) *
      parameter (n + 1) ^ (k + 1 + l))
  have high (k l) (large : n + 1 ≤ k + 1 + l) : term k l = 0 := by
    dsimp [term]
    rw [map_mul, map_pow, restriction_parameter, mapr_generationParameter_power_zero n _ large, mul_zero]
  have low (k l) (hk : k < n) (hl : l ≤ n) :
      term k l = algebraMap ℂ (JetAlgebra n)
        (p9ContactField (h' (k + 1)) (fun w => jetCoeff n (g w) l) z) * parameter n ^ (k + 1 + l) := by
    have eqLog : h (k + 1) =ᶠ[𝓝 z] h' (k + 1) := by
      filter_upwards [openU.mem_nhds hz] with w hw
      exact logs w hw (k + 1) (Nat.succ_le_of_lt hk)
    have eqInput : (fun w => jetCoeff (n + 1) (f w) l) =ᶠ[𝓝 z] (fun w => jetCoeff n (g w) l) := by
      filter_upwards [openU.mem_nhds hz] with w hw
      have c := coeff n (n + 1) (Nat.le_succ n) (f w) l
      change jetCoeff n (restriction n (f w)) l = _ at c
      rw [input w hw, ite_eq_left hl] at c
      exact c.symm
    have eqCoefficient :
        restriction n (algebraMap ℂ (JetAlgebra (n + 1))
          (p9ContactField (h (k + 1)) (fun w => jetCoeff (n + 1) (f w) l) z)) =
        algebraMap ℂ (JetAlgebra n) (p9ContactField (h' (k + 1)) (fun w => jetCoeff n (g w) l) z) :=
      ((restriction n).commutes _).trans
        (congrArg (algebraMap ℂ (JetAlgebra n)) (mapr_generationContactField_congr eqLog eqInput))
    have eqPower : restriction n (parameter (n + 1) ^ (k + 1 + l)) = parameter n ^ (k + 1 + l) := by
      rw [map_pow, restriction_parameter]
    exact (map_mul (restriction n) _ _).trans (congrArg₂ (· * ·) eqCoefficient eqPower)
  simp only [generationLogAction, map_sum]
  change (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range ((n + 1) + 1), term k l) = _
  calc
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range ((n + 1) + 1), term k l := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.le_succ n))
      intro k _ nk
      have hk : n ≤ k := Nat.le_of_not_gt (fun h => nk (Finset.mem_range.mpr h))
      apply Finset.sum_eq_zero
      intro l _
      exact high k l (by omega)
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n + 1), term k l := by
      apply Finset.sum_congr rfl
      intro k _
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.le_succ (n + 1)))
      intro l _ nl
      have hl : n + 1 ≤ l := Nat.le_of_not_gt (fun h => nl (Finset.mem_range.mpr h))
      exact high k l (by omega)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      exact low k l (Finset.mem_range.mp hk) (Nat.le_of_lt_succ (Finset.mem_range.mp hl))

private theorem mapr_generationPointFromLog_restriction
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (n : ℕ) (h h' : ℕ → P9Pt → ℂ) {U : Set P9Pt} (openU : IsOpen U)
    (logs : ∀ w ∈ U, ∀ k ≤ n, h k w = h' k w)
    (i j : K5Chart) (z : P9Pt) (hz : k5Transition i j z ∈ U) (d : Fin 5) :
    restriction n (generationPointFromLog (n + 1) h i j z d) = generationPointFromLog n h' i j z d := by
  let f := fun w : P9Pt => algebraMap ℂ (JetAlgebra (n + 1)) (w d)
  let g := fun w : P9Pt => algebraMap ℂ (JetAlgebra n) (w d)
  have iter (m : ℕ) : ∀ w ∈ U,
      restriction n (((generationLogAction (n + 1) h)^[m]) f w) =
        ((generationLogAction n h')^[m]) g w := by
    induction m with
    | zero =>
        intro w _
        exact (restriction n).commutes (w d)
    | succ m ih =>
        intro w hw
        simp only [Function.iterate_succ_apply']
        exact mapr_generationLogAction_restriction coeff n h h' _ _ openU logs ih w hw
  have term (m : ℕ) :
      restriction n (algebraMap ℂ (JetAlgebra (n + 1)) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
        ((generationLogAction (n + 1) h)^[m]) f (k5Transition i j z)) =
      algebraMap ℂ (JetAlgebra n) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
        ((generationLogAction n h')^[m]) g (k5Transition i j z) := by
    rw [map_mul, (restriction n).commutes, iter m _ hz]
  simp only [generationPointFromLog, map_sum]
  change (∑ m ∈ Finset.range ((n + 1) + 1),
    restriction n (algebraMap ℂ _ (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
      ((generationLogAction (n + 1) h)^[m]) f (k5Transition i j z))) = _
  simp only [term]
  rw [Finset.sum_range_succ]
  simp only [mapr_generationLogAction_nilpotent basic n h' g, mul_zero, add_zero, g]

private theorem mapr_generationJetCoeff_zero_residue (N : ℕ) (a : JetAlgebra N) :
    jetCoeff N a 0 = residue N a := by
  have eq := residue_mk N (coefficientPolynomial N a)
  rw [coefficientPolynomial_represents N a] at eq
  simpa only [jetCoeff, Polynomial.coeff_zero_eq_eval_zero] using eq.symm

private theorem mapr_generationPointFromLog_residue (basic : T_5_jet_coeff_basic) (N : ℕ)
    (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (d : Fin 5) :
    residue N (generationPointFromLog N h i j z d) = k5Transition i j z d := by
  simp only [generationPointFromLog, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
    exact (residue N).commutes (k5Transition i j z d)
  · intro m _ hm
    let value := ((generationLogAction N h)^[m])
      (fun w : P9Pt => algebraMap ℂ (JetAlgebra N) (w d)) (k5Transition i j z)
    have zero : residue N value = 0 := by
      rw [← mapr_generationJetCoeff_zero_residue N value]
      exact mapr_generationLogAction_iterate_order basic N h _ m _ 0 (Nat.pos_of_ne_zero hm)
    rw [map_mul, zero, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim

private theorem mapr_sec5IndependentPoint_restriction
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (independent : P.independent i j) (z : P9Pt)
    (hz : z ∈ (E.stage (n + 1) b).overlap i j) (d : Fin 5) :
    restriction n ((E.stage (n + 1) b).point i j z d) = (E.stage n b).point i j z d := by
  have src := run.1.2.2.2 b hb
  have step := src.2.2.2.2.2.2.2 n
  have points := src.2.2.2.2.2.1
  have high (q : Fin 5) := points (n + 1) i j independent z hz q
  have low := points n i j independent z (step.1 i j hz) d
  have openU := ((src.1 (n + 1)).2.1 j i).1
  have reverse := ((src.1 (n + 1)).2.2.2.2.2.1 i j z hz).1
  have flat : (fun q => residue (n + 1) ((E.stage (n + 1) b).point i j z q)) = k5Transition i j z := by
    funext q
    exact (congrArg (residue (n + 1)) (high q)).trans
      (mapr_generationPointFromLog_residue basic (n + 1) _ i j z q)
  rw [flat] at reverse
  rw [high d, low]
  exact mapr_generationPointFromLog_restriction basic coeff n _ _ openU
    (step.2.2.1 i j independent) i j z reverse d

private theorem mapr_adjacentStagePointCurve_analyticAt (N : ℕ) (Z : Fin 5 → JetAlgebra N) :
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0 := by
  apply analyticAt_pi_iff.mpr
  intro d
  unfold jetLift
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private theorem mapr_scalarRestrictionPoint_residue (n : ℕ) (a : JetAlgebra (n + 1)) :
    residue n (restriction n a) = residue (n + 1) a := by
  have equality : (residue n).comp (restriction n) = residue (n + 1) := by
    apply AdjoinRoot.algHom_ext
    change residue n (restriction n (parameter (n + 1))) = residue (n + 1) (parameter (n + 1))
    simp
  exact DFunLike.congr_fun equality a

private theorem mapr_stagePointJetEval_constant
    (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (z : P9Pt) :
    stagePointJetEval N f (fun d => algebraMap ℂ (JetAlgebra N) (z d)) = f z := by
  have constant (c ε : ℂ) : jetLift N (algebraMap ℂ (JetAlgebra N) c) ε = c := by
    have polynomial : coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c) = Polynomial.C c := by
      ext m
      change jetCoeff N (algebraMap ℂ (JetAlgebra N) c) m = _
      rw [(basic N).2.2.2.1]
      simp [Polynomial.coeff_C]
    change (coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c)).eval ε = c
    rw [polynomial, Polynomial.eval_C]
  funext d
  simpa only [stagePointJetEval, constant] using liftJet N (f z d)

private theorem mapr_stagePointJetEval_restriction
    (moving : T_5_moser_stage_moving_point_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (compVec : T_6_jet_multivariate_comp_vec) (liftJet : T_6_jet_trunc_lift)
    (reduce : T_6_jet_trunc_truncate)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (g : P9Pt → Fin 5 → JetAlgebra n)
    {U : Set P9Pt} (op : IsOpen U)
    (fHol : ∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (gHol : ∀ d, JetHolomorphicOn n (fun z => g z d) U)
    (pointReduce : ∀ z ∈ U, ∀ d, restriction n (f z d) = g z d)
    (W : Fin 5 → JetAlgebra (n + 1)) (mem : stagePointJetBody (n + 1) W ∈ U) :
    (fun d => restriction n (stagePointJetEval (n + 1) f W d)) =
      stagePointJetEval n g (fun d => restriction n (W d)) := by
  let Y := fun ε : ℂ => fun d => jetLift (n + 1) (W d) ε
  let Z := fun ε : ℂ => fun d => jetLift n (restriction n (W d)) ε
  let F := finiteProjectionPolynomial (n + 1) f
  let G := finiteProjectionPolynomial n g
  have y0 : Y 0 = stagePointJetBody (n + 1) W :=
    funext fun d => moving.1 (n + 1) (W d)
  have yU : Y 0 ∈ U := y0.symm ▸ mem
  have aF : AnalyticAt ℂ F (0, Y 0) := projAnalytic (n + 1) f op fHol (Y 0) yU 0
  have aG : AnalyticAt ℂ G (0, Y 0) := projAnalytic n g op gHol (Y 0) yU 0
  have qY (a : JetAlgebra (n + 1)) : jetTrunc n (jetLift (n + 1) a) = restriction n a :=
    (reduce n (n + 1) (Nat.le_succ n) _).symm.trans (congrArg (restriction n) (liftJet (n + 1) a))
  have inner : jetTruncVec n Y = jetTruncVec n Z :=
    funext fun d => (qY (W d)).trans (liftJet n (restriction n (W d))).symm
  have outer : ∀ᶠ z in 𝓝 (Y 0), jetTruncVec n (fun ε => F (ε, z)) = jetTruncVec n (fun ε => G (ε, z)) := by
    filter_upwards [op.mem_nhds yU] with z hz
    funext d
    exact (qY (f z d)).trans ((pointReduce z hz d).trans (liftJet n (g z d)).symm)
  have comp := compVec (Fin 5) (Fin 5) n F G Y Z
    (mapr_adjacentStagePointCurve_analyticAt (n + 1) W)
    (mapr_adjacentStagePointCurve_analyticAt n (fun d => restriction n (W d))) aF aG outer inner
  funext d
  exact (reduce n (n + 1) (Nat.le_succ n) _).trans (congrFun comp d)

private theorem mapr_sec5ReversePoint_restriction
    (moving : T_5_moser_stage_moving_point_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (compVec : T_6_jet_multivariate_comp_vec)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (independent : P.independent j i) (z : P9Pt)
    (hz : z ∈ (E.stage (n + 1) b).overlap i j) (d : Fin 5) :
    restriction n ((E.stage (n + 1) b).point i j z d) = (E.stage n b).point i j z d := by
  let C := E.stage (n + 1) b
  let B := E.stage n b
  let W := C.point i j z
  let V := fun d => restriction n (W d)
  have src := run.1.2.2.2 b hb
  have nextStage := src.1 (n + 1)
  have oldStage := src.1 n
  have nested := (src.2.2.2.2.2.2.2 n).1 j i
  have ⟨target, inverse⟩ := nextStage.2.2.2.2.2.1 i j z hz
  have oldTarget : stagePointJetBody n V ∈ B.overlap j i := by
    have same : stagePointJetBody n V = stagePointJetBody (n + 1) W :=
      funext fun d => mapr_scalarRestrictionPoint_residue n (W d)
    rw [same]
    exact nested target
  have holB (s : Fin 5) : JetHolomorphicOn n
      (fun w => B.point j i w s) (C.overlap j i) :=
    fun m => (oldStage.2.2.2.2.1 j i s m).mono nested
  have restrained := mapr_stagePointJetEval_restriction moving projAnalytic compVec liftJet reduce n
    (C.point j i) (B.point j i) (nextStage.2.1 j i).1 (nextStage.2.2.2.2.1 j i) holB
    (mapr_sec5IndependentPoint_restriction basic coeff run n b hb j i independent) W target
  have eqHigh : stagePointJetEval (n + 1) (C.point j i) W =
      (fun d => algebraMap ℂ (JetAlgebra (n + 1)) (z d)) := funext inverse
  have eqLow : stagePointJetEval n (B.point j i) V = fun d => algebraMap ℂ (JetAlgebra n) (z d) := by
    rw [← restrained, eqHigh]
    exact funext fun d => (restriction n).commutes (z d)
  have invLow := (moving.2.2.2.2.2 B oldStage j i V oldTarget).2
  rw [eqLow, mapr_stagePointJetEval_constant basic liftJet] at invLow
  exact (congrFun invLow d).symm

private theorem mapr_sec5AdjacentPoint_restriction
    (moving : T_5_moser_stage_moving_point_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (compVec : T_6_jet_multivariate_comp_vec)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ (E.stage (n + 1) b).overlap i j) (d : Fin 5) :
    restriction n ((E.stage (n + 1) b).point i j z d) = (E.stage n b).point i j z d := by
  by_cases same : i = j
  · subst j
    have src := run.1.2.2.2 b hb
    have next := src.1 (n + 1)
    have previous := src.1 n
    have old := (src.2.2.2.2.2.2.2 n).1 i i hz
    rw [(next.2.2.1 i).2 z ((next.2.1 i i).2 hz) d,
      (previous.2.2.1 i).2 z ((previous.2.1 i i).2 old) d]
    exact (restriction n).commutes (z d)
  · by_cases independent : P.independent i j
    · exact mapr_sec5IndependentPoint_restriction basic coeff run n b hb i j independent z hz d
    · have back := (run.1.2.2.1 j i (Ne.symm same)).2 independent
      exact mapr_sec5ReversePoint_restriction moving projAnalytic basic coeff compVec liftJet reduce
        run n b hb i j back z hz d

private theorem mapr_sec5CorrectedPoint_residue
    (moving : T_5_moser_stage_moving_point_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (compVec : T_6_jet_multivariate_comp_vec)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (N : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ (E.stage N b).overlap i j) (d : Fin 5) :
    residue N ((E.stage N b).point i j z d) = k5Transition i j z d := by
  have src := run.1.2.2.2 b hb
  induction N with
  | zero =>
      rw [src.2.1 i j z hz d]
      exact (residue 0).commutes _
  | succ N ih =>
      have step := src.2.2.2.2.2.2.2 N
      calc
        _ = residue N (restriction N ((E.stage (N + 1) b).point i j z d)) :=
          (mapr_scalarRestrictionPoint_residue N _).symm
        _ = residue N ((E.stage N b).point i j z d) :=
          congrArg (residue N) (mapr_sec5AdjacentPoint_restriction moving projAnalytic basic coeff
            compVec liftJet reduce run N b hb i j z hz d)
        _ = _ := ih (step.1 i j hz)

private theorem mapr_partialAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {z : ℂ × E} (hF : AnalyticAt ℂ F z) (v : E) :
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1, p)) w.2 v) z := by
  have joint : AnalyticAt ℂ (fun w => fderiv ℂ F w ((0 : ℂ), v)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hF.fderiv
  refine joint.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  have spatialDerivative := hw.differentiableAt.hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w.1 w.2)
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) spatialDerivative.fderiv).symm

private theorem mapr_scalarGraphJetAlong_analytic (H : ℂ × K5Dir → ℂ) {w : ℂ × K5Dir}
    (aH : AnalyticAt ℂ H w) :
    AnalyticAt ℂ (fun u : ℂ × K5Dir => k5Jet1 (fun p => H (u.1, p)) u.2) w := by
  have angle (j : Fin 2) : AnalyticAt ℂ (fun u : ℂ × K5Dir => u.2 j) w :=
    (analyticAt_pi_iff.mp analyticAt_snd) j
  have angularPartial (j : Fin 2) : AnalyticAt ℂ
      (fun u : ℂ × K5Dir => fderiv ℂ (fun p => H (u.1, p)) u.2 (Pi.single j 1)) w :=
    mapr_partialAnalytic aH (Pi.single j 1)
  apply analyticAt_pi_iff.mpr
  intro d
  fin_cases d
  · exact aH.fun_sub ((angle 0).fun_mul (angularPartial 0))
  · exact angularPartial 0
  · exact angle 0
  · exact (angularPartial 1).fun_neg
  · exact angle 1

private theorem mapr_movingScalarGraphJet_congr
    (graphDerivs : T_6_3_finite_graph_scalar_derivatives)
    (compInner : T_6_jet_multivariate_comp_inner)
    (n : ℕ) (F G : ℂ × K5Dir → ℂ) (Y W : ℂ → K5Dir)
    (aY : AnalyticAt ℂ Y 0) (aW : AnalyticAt ℂ W 0)
    (aF : AnalyticAt ℂ F (0, Y 0)) (aG : AnalyticAt ℂ G (0, Y 0))
    (angles : jetTruncVec n Y = jetTruncVec n W)
    (scalar : ∀ᶠ p in 𝓝 (Y 0), jetTrunc n (fun ε => F (ε, p)) = jetTrunc n (fun ε => G (ε, p))) :
    jetTruncVec n (fun ε => k5Jet1 (fun p => F (ε, p)) (Y ε)) =
      jetTruncVec n (fun ε => k5Jet1 (fun p => G (ε, p)) (W ε)) := by
  let V : (ℂ × K5Dir → ℂ) → ℂ → P9Pt := fun H ε =>
    ![H (ε, Y ε), fderiv ℂ (fun u => H (ε, u)) (Y ε) (Pi.single 0 1), Y ε 0,
      fderiv ℂ (fun u => H (ε, u)) (Y ε) (Pi.single 1 1), Y ε 1]
  let join := fun ε : ℂ => (ε, Y ε)
  have aJoin : AnalyticAt ℂ join 0 := analyticAt_id.prod aY
  have aV (H : ℂ × K5Dir → ℂ) (aH : AnalyticAt ℂ H (0, Y 0)) :
      AnalyticAt ℂ (V H) 0 := by
    apply analyticAt_pi_iff.mpr
    intro d
    fin_cases d
    · exact AnalyticAt.comp_of_eq (f := join) aH aJoin rfl
    · exact AnalyticAt.comp_of_eq (f := join) (mapr_partialAnalytic aH (Pi.single 0 1)) aJoin rfl
    · exact (analyticAt_pi_iff.mp aY) 0
    · exact AnalyticAt.comp_of_eq (f := join) (mapr_partialAnalytic aH (Pi.single 1 1)) aJoin rfl
    · exact (analyticAt_pi_iff.mp aY) 1
  have jet := graphDerivs n F G Y aY aF aG scalar
  have inner : jetTruncVec n (V F) = jetTruncVec n (V G) := by
    funext d
    fin_cases d
    · exact jet.1
    · exact jet.2 (Pi.single 0 1)
    · rfl
    · exact jet.2 (Pi.single 1 1)
    · rfl
  let M : ℂ × P9Pt → P9Pt := fun w =>
    ![w.2 0 - w.2 2 * w.2 1, w.2 1, w.2 2, -w.2 3, w.2 4]
  have aM : AnalyticAt ℂ M (0, V F 0) := by
    have one (d : Fin 5) : AnalyticAt ℂ (fun w : ℂ × P9Pt => w.2 d) (0, V F 0) :=
      (analyticAt_pi_iff.mp analyticAt_snd) d
    apply analyticAt_pi_iff.mpr
    intro d
    fin_cases d
    · exact (one 0).fun_sub ((one 2).fun_mul (one 1))
    · exact one 1
    · exact one 2
    · exact (one 3).fun_neg
    · exact one 4
  have aGraph := analyticAt_pi_iff.mp (mapr_scalarGraphJetAlong_analytic G aG)
  funext d
  exact (compInner (Fin 5) n (fun v => M v d) (V F) (V G) (aV F aF) (aV G aG)
      ((analyticAt_pi_iff.mp aM) d) inner).trans
    (compInner (Fin 2) n (fun v => k5Jet1 (fun p => G (v.1, p)) v.2 d) Y W aY aW (aGraph d) angles)

theorem S_5_moser_adjacent_point_restriction_v1_v1
    (moving : T_5_moser_stage_moving_point_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (graphDerivs : T_6_3_finite_graph_scalar_derivatives)
    (basic : T_5_jet_coeff_basic)
    (coeff : T_5_jet_coeff_truncate)
    (compVec : T_6_jet_multivariate_comp_vec)
    (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift)
    (reduce : T_6_jet_trunc_truncate) :
    T_5_moser_adjacent_point_restriction_v1 :=
  ⟨mapr_generationLogAction_nilpotent basic,
    mapr_generationPointFromLog_restriction basic coeff,
    mapr_generationPointFromLog_residue basic,
    mapr_stagePointJetEval_restriction moving projAnalytic compVec liftJet reduce,
    mapr_sec5AdjacentPoint_restriction moving projAnalytic basic coeff compVec liftJet reduce,
    mapr_scalarRestrictionPoint_residue,
    mapr_sec5CorrectedPoint_residue moving projAnalytic basic coeff compVec liftJet reduce,
    mapr_scalarGraphJetAlong_analytic,
    mapr_movingScalarGraphJet_congr graphDerivs compInner⟩

end ProjectiveTwistorEinsteinGerms.Cards
