module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set FixedTangent
open scoped Topology

private theorem moserTrialPt_stagePointJetEval_constant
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

private theorem moserTrialPt_sourceIndependent
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {D : GenerationStages k}
    (run : IsSec5SourceExecution P a D) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (independent : P.independent i j) (z : P9Pt)
    (hz : z ∈ (D (n + 1) b).overlap i j) (d : Fin 5) :
    restriction n ((D (n + 1) b).point i j z d) = (D n b).point i j z d := by
  have src := run.2.2.2 b hb
  have step := src.2.2.2.2.2.2.2 n
  have points := src.2.2.2.2.2.1
  have high (q : Fin 5) := points (n + 1) i j independent z hz q
  have low := points n i j independent z (step.1 i j hz) d
  have openU := ((src.1 (n + 1)).2.1 j i).1
  have reverse := ((src.1 (n + 1)).2.2.2.2.2.1 i j z hz).1
  have flat : (fun q => residue (n + 1) ((D (n + 1) b).point i j z q)) = k5Transition i j z := by
    funext q
    exact (congrArg (residue (n + 1)) (high q)).trans (adjRest.2.2.1 (n + 1) _ i j z q)
  rw [flat] at reverse
  rw [high d, low]
  exact adjRest.2.1 n _ _ openU (step.2.2.1 i j independent) i j z reverse d

private theorem moserTrialPt_sourceReverse
    (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {D : GenerationStages k}
    (run : IsSec5SourceExecution P a D) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (independent : P.independent j i) (z : P9Pt)
    (hz : z ∈ (D (n + 1) b).overlap i j) (d : Fin 5) :
    restriction n ((D (n + 1) b).point i j z d) = (D n b).point i j z d := by
  let C := D (n + 1) b
  let B := D n b
  let W := C.point i j z
  let V := fun d => restriction n (W d)
  have src := run.2.2.2 b hb
  have nextStage := src.1 (n + 1)
  have oldStage := src.1 n
  have nested := (src.2.2.2.2.2.2.2 n).1 j i
  have ⟨target, inverse⟩ := nextStage.2.2.2.2.2.1 i j z hz
  have oldTarget : stagePointJetBody n V ∈ B.overlap j i := by
    have same : stagePointJetBody n V = stagePointJetBody (n + 1) W :=
      funext fun d => adjRest.2.2.2.2.2.1 n (W d)
    rw [same]
    exact nested target
  have holB (s : Fin 5) : JetHolomorphicOn n
      (fun w => B.point j i w s) (C.overlap j i) :=
    fun m => (oldStage.2.2.2.2.1 j i s m).mono nested
  have restrained := adjRest.2.2.2.1 n
    (C.point j i) (B.point j i) (nextStage.2.1 j i).1 (nextStage.2.2.2.2.1 j i) holB
    (moserTrialPt_sourceIndependent adjRest run n b hb j i independent) W target
  have eqHigh : stagePointJetEval (n + 1) (C.point j i) W =
      (fun d => algebraMap ℂ (JetAlgebra (n + 1)) (z d)) := funext inverse
  have eqLow : stagePointJetEval n (B.point j i) V = fun d => algebraMap ℂ (JetAlgebra n) (z d) := by
    rw [← restrained, eqHigh]
    exact funext fun d => (restriction n).commutes (z d)
  have invLow := (movingPt.2.2.2.2.2 B oldStage j i V oldTarget).2
  rw [eqLow, moserTrialPt_stagePointJetEval_constant basic liftJet] at invLow
  exact (congrFun invLow d).symm

private theorem moserTrialPt_sourceAdjacent
    (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {D : GenerationStages k}
    (run : IsSec5SourceExecution P a D) (n : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ (D (n + 1) b).overlap i j) (d : Fin 5) :
    restriction n ((D (n + 1) b).point i j z d) = (D n b).point i j z d := by
  by_cases same : i = j
  · subst j
    have src := run.2.2.2 b hb
    have next := src.1 (n + 1)
    have previous := src.1 n
    have old := (src.2.2.2.2.2.2.2 n).1 i i hz
    rw [(next.2.2.1 i).2 z ((next.2.1 i i).2 hz) d,
      (previous.2.2.1 i).2 z ((previous.2.1 i i).2 old) d]
    exact (restriction n).commutes (z d)
  · by_cases independent : P.independent i j
    · exact moserTrialPt_sourceIndependent adjRest run n b hb i j independent z hz d
    · have back := (run.2.2.1 j i (Ne.symm same)).2 independent
      exact moserTrialPt_sourceReverse basic liftJet movingPt adjRest run n b hb i j back z hz d

private theorem moserTrialPt_sourceResidue
    (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {D : GenerationStages k}
    (run : IsSec5SourceExecution P a D) (N : ℕ) (b : GenerationParam k) (hb : b ∈ a.base)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ (D N b).overlap i j) (d : Fin 5) :
    residue N ((D N b).point i j z d) = k5Transition i j z d := by
  have src := run.2.2.2 b hb
  induction N with
  | zero =>
      rw [src.2.1 i j z hz d]
      exact (residue 0).commutes _
  | succ N ih =>
      have step := src.2.2.2.2.2.2.2 N
      calc
        _ = residue N (restriction N ((D (N + 1) b).point i j z d)) :=
          (adjRest.2.2.2.2.2.1 N _).symm
        _ = residue N ((D N b).point i j z d) :=
          congrArg (residue N) (moserTrialPt_sourceAdjacent basic liftJet movingPt adjRest
            run N b hb i j z hz d)
        _ = _ := ih (step.1 i j hz)

private theorem moserTrialPt_fromRetainedLogs
    (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (n : ℕ) (P : GenerationPresentation) (B : GenerationStage n) (C : GenerationStage (n + 1))
    (lowerStage : IsFiniteContactStage B) (stage : IsFiniteContactStage C)
    (orient : ∀ i j : K5Chart, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (nest : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (newPoint : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z)
    (oldPoint : ∀ i j, P.independent i j → ∀ z ∈ B.overlap i j,
      B.point i j z = generationPointFromLog n (B.logCoeff i j) i j z)
    (logs : ∀ i j, P.independent i j → ∀ z ∈ C.overlap j i, ∀ t ≤ n, C.logCoeff i j t z = B.logCoeff i j t z)
    (flatB : ∀ i j z, z ∈ B.overlap i j → stagePointJetBody n (B.point i j z) = k5Transition i j z) :
    (∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d) ∧
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) := by
  have direct (i j : K5Chart) (ind : P.independent i j) (z : P9Pt) (hz : z ∈ C.overlap i j) (d : Fin 5) :
      restriction n (C.point i j z d) = B.point i j z d := by
    have back := (stage.2.2.2.2.2.1 i j z hz).1
    have flat : (fun k => residue (n + 1) (C.point i j z k)) = k5Transition i j z := by
      funext k
      rw [newPoint i j ind z hz]
      exact adjRest.2.2.1 _ _ _ _ _ _
    rw [flat] at back
    rw [newPoint i j ind z hz, oldPoint i j ind z (nest i j hz)]
    exact adjRest.2.1 n _ _ (stage.2.1 j i).1 (logs i j ind) i j z back d
  have all (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) (d : Fin 5) :
      restriction n (C.point i j z d) = B.point i j z d := by
    by_cases eq : i = j
    · subst j
      have old := nest i i hz
      rw [(stage.2.2.1 i).2 z ((stage.2.1 i i).2 hz) d,
        (lowerStage.2.2.1 i).2 z ((lowerStage.2.1 i i).2 old) d]
      exact (restriction n).commutes (z d)
    by_cases useLog : P.independent i j
    · exact direct i j useLog z hz d
    have independent := (orient j i (Ne.symm eq)).2 useLog
    let W := C.point i j z
    let V := fun d => restriction n (W d)
    have nested := nest j i
    have ⟨target, inverse⟩ := stage.2.2.2.2.2.1 i j z hz
    have oldTarget : stagePointJetBody n V ∈ B.overlap j i := by
      have same : stagePointJetBody n V = stagePointJetBody (n + 1) W :=
        funext fun d => adjRest.2.2.2.2.2.1 n (W d)
      rw [same]
      exact nested target
    have holB (s : Fin 5) : JetHolomorphicOn n
        (fun w => B.point j i w s) (C.overlap j i) :=
      fun m => (lowerStage.2.2.2.2.1 j i s m).mono nested
    have restrained := adjRest.2.2.2.1 n
      (C.point j i) (B.point j i) (stage.2.1 j i).1 (stage.2.2.2.2.1 j i) holB
      (direct j i independent) W target
    have eqHigh : stagePointJetEval (n + 1) (C.point j i) W =
        (fun d => algebraMap ℂ (JetAlgebra (n + 1)) (z d)) := funext inverse
    have eqLow : stagePointJetEval n (B.point j i) V = fun d => algebraMap ℂ (JetAlgebra n) (z d) := by
      rw [← restrained, eqHigh]
      exact funext fun d => (restriction n).commutes (z d)
    have invLow := (movingPt.2.2.2.2.2 B lowerStage j i V oldTarget).2
    rw [eqLow, moserTrialPt_stagePointJetEval_constant basic liftJet] at invLow
    exact (congrFun invLow d).symm
  refine ⟨all, ?_⟩
  intro i j z hz
  funext d
  exact (adjRest.2.2.2.2.2.1 n _).symm.trans
    ((congrArg (residue n) (all i j z hz d)).trans (congrFun (flatB i j z (nest i j hz)) d))

theorem S_5_moser_trial_point_restriction_v1_v1
    (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1) :
    T_5_moser_trial_point_restriction_v1 :=
  ⟨moserTrialPt_sourceAdjacent basic liftJet movingPt adjRest,
   moserTrialPt_sourceResidue basic liftJet movingPt adjRest,
   moserTrialPt_fromRetainedLogs basic liftJet movingPt adjRest⟩

end ProjectiveTwistorEinsteinGerms.Cards
