module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_d9_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- One retained step read from the actual moving optical clock. The Čech
representative, its connecting map and the actual highest logarithm correction
are evaluated on the same cover. The final clauses refer to this execution's
pre-constant and corrected readouts. -/
def HasH5ExecutedClockPreservationAt {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) : Prop :=
  let C := E.trial N p
  let R := E.trialReadout N p
  let previous := E.stage N p
  let next := E.stage (N+1) p
  let nextR := E.readout (N+1) p
  let B := E.beforeConstant N p
  let K := E.beforeConstantReadout N p
  let O : Sec5StepOutput N := ⟨next, nextR, E.zeroLift N p, C, R, B, K⟩
  (∀ i j, ∀ z ∈ C.overlap i j, ∀ b : Fin 2,
    jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
    (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
      trialActualDefectAtOrder N (strictTrialRebundle C R) i j z b) ∧
  (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
    (∀ b : Index,
      jetTrunc (N+1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) =
        jetTrunc (N+1) (fun ε =>
          R.lift.rayPoint ε j (h5TrialOperatorTransition E N p ε i j z) 0 b)) ∧
    ∀ b : Fin 2, (-1/2 : ℂ) *
      ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
        ampTaylorCoeff (fun ε => h5OperatorOpticalColumn E N p ε i j z b) (N+1)) ∧
  (∃ (rpt rdir ρ r : ℝ) (d : ℂ → MPt → ℂ),
    HasSec5StageTrialTheorem55Hyp P C R rpt rdir ρ r d ∧
    let κ := h5TrialClockCochain C R r
    (∀ m, κ m = h5D9Cochain C R r m) ∧
    ∃ (J : ∀ n : ℕ, WWeightedH1 r (n+2) ≃ₗ[ℂ] D5Q (n+2))
      (hc : ∀ n : ℕ, WKernelZ1 r (n+2) (κ (n+2))),
      let cls := fun n : ℕ =>
        J n (Submodule.Quotient.mk (⟨κ (n+2), hc n⟩ : wKernelCocycles r (n+2)))
      let Z := fun n : ℕ =>
        (if N = 0 then (generationPlus (a.input p) (n+2-2),
          generationMinus (a.input p) (n+2-2)) else 0) - next.trialRecord (n+2)
      let δ := fun n : ℕ => -d5L (n+2) (cls n) + d5Iota (n+2) (Z n)
      (∀ (n : ℕ) (q : wKernelCocycles r (n+2)) (A : d5SymTF n) (u : WChart0),
        WConnects r (n+2) q A.1 u → J n (Submodule.Quotient.mk q) = Submodule.Quotient.mk A) ∧
      (∀ n, let A := ft3TrialSchoutenOf N R.lift.rawMetric (n+2)
        WConnects r (n+2) (⟨κ (n+2), hc n⟩ : wKernelCocycles r (n+2)) A.1
          (wTrialPrimitive A.1) ∧
        cls n = Submodule.Quotient.mk A ∧ cls n = next.opticalClass (n+2) ∧
        d5SymbolD (n+2) (cls n) = 0 ∧
        d5Obstruction (n+2) (δ n) = -cls n ∧ d5Record (n+2) (δ n) = Z n ∧
        ∀ v : D5C (n+2), d5Obstruction (n+2) v = -cls n → d5Record (n+2) v = Z n →
          v = δ n) ∧
      (∀ n u v : ℕ,
        residuePlusComp (n+2-2) (next.trialRecord (n+2)).1 u v =
          ampTaylorCoeff (fun ε => residuePlusComp (n+2-2)
            (germPlusRecord (generationEinsteinTrace (R.lift.rawMetric ε) 0)
              (R.lift.rawMetric ε) (n+2-2)) u v) (N+1) ∧
        residueMinusComp (n+2-2) (next.trialRecord (n+2)).2 u v =
          ampTaylorCoeff (fun ε => residueMinusComp (n+2-2)
            (germMinusRecord (generationEinsteinTrace (R.lift.rawMetric ε) 0)
              (R.lift.rawMetric ε) (n+2-2)) u v) (N+1)) ∧
      ∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
        HasSum (fun n => P.liftCorrection (n+2) (δ n) i j z)
          (next.logCoeff i j (N+1) z - C.logCoeff i j (N+1) z)) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap i j, ∀ b : Fin 5,
    next.point i j z b = generationPointFromLog (N+1) (next.logCoeff i j) i j z b) ∧
  (∀ i, B.chart i = next.chart i) ∧ (∀ i j, B.overlap i j = next.overlap i j) ∧
  Sec5StepBeforeConstant previous O ∧ Sec5StepConstantCorrection a p O ∧
  IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) next nextR

end ProjectiveTwistorEinsteinGerms.Cards
end
