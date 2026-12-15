module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_fixed_reference_switches_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem kappaTwice (q : F1PhasePt) : h5KappaRefPhase (h5KappaRefPhase q) = q := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5KappaRefPhase]

private theorem phaseCommutes (q : F1PhasePt) :
    h5KappaRefPhase (h5PiRefPhase q) = h5PiRefPhase (h5KappaRefPhase q) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5KappaRefPhase,h5PiRefPhase]
  simp [add_comm]

private theorem piTwice (q : F1PhasePt) (hz : q.1 2 ≠ 0) :
    h5PiRefPhase (h5PiRefPhase q) = q := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5PiRefPhase]
  all_goals field_simp [hz]
  all_goals ring

private theorem kappaAlong (q : F1PhasePt) (t : ℂ) :
    h5KappaRefPhase (q+t • h5PiTraceDirection) =
      h5KappaRefPhase q + t • h5PiTraceDirection := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5KappaRefPhase,h5PiTraceDirection]
  all_goals simp [Matrix.vecHead,Matrix.vecTail]

private theorem piAlong (q : F1PhasePt) (t : ℂ) :
    h5PiRefPhase (q+t • h5PiTraceDirection) =
      h5PiRefPhase q + ((-(q.1 2)^2)*t) • h5PiTraceDirection := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5PiRefPhase,h5PiTraceDirection]
  all_goals simp [Matrix.vecHead,Matrix.vecTail]
  ring

private theorem kappaPiRaw (P : F1ZSym) :
    h5KappaRefOp (h5PiRefRaw P) = h5PiRefRaw (h5KappaRefOp P) := by
  funext d y p
  change h5PiTraceEval (h5PiRawTrace P d (h5KappaRefPhase (y,p))) =
    h5PiTraceEval (h5PiRawTrace (h5KappaRefOp P) d (y,p))
  apply congrArg h5PiTraceEval
  funext j t
  have hz : (h5KappaRefPhase (y,p)).1 2 = y 2 := rfl
  have ha := kappaAlong (h5PiRefPhase (y,p)) t
  change (-(h5KappaRefPhase (y,p)).1 2)^j * h5PiBinom ((d : ℂ)+(j : ℂ)+1) j *
      f1ZPiece P (d+(j : ℤ)) (h5PiRefPhase (h5KappaRefPhase (y,p)) + t • h5PiTraceDirection)
    = (-(y 2))^j * h5PiBinom ((d : ℂ)+(j : ℂ)+1) j *
      f1ZPiece P (d+(j : ℤ)) (h5KappaRefPhase (h5PiRefPhase (y,p) + t • h5PiTraceDirection))
  rw [hz,ha,phaseCommutes]

theorem S_h_5_fixed_reference_switches_v1_v1 : T_h_5_fixed_reference_switches_v1 := by
  refine ⟨kappaTwice,phaseCommutes,piTwice,piAlong,?_,kappaPiRaw⟩
  intro P
  funext d y p
  exact congrArg (f1ZPiece P d) (kappaTwice (y,p))

end ProjectiveTwistorEinsteinGerms.Cards
end
