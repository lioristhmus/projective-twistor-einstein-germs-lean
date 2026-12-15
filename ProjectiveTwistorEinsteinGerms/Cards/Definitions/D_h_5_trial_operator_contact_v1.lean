module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical

/-- The order-one generator on the target chart of the finite trial. The amplitude
index is the one of `E.trial`, and the zero coefficient is prescribed by F.1. -/
def h5TrialSkew {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (i j : K5Chart) : F1JetSym (N + 1) :=
  f1JetSkewOfLog (N + 1) ((E.trial N p).logCoeff i j)

/-- The cone over a contact coordinate domain, using the original two projective
momenta and the scale coordinate in F.1. -/
def h5PhaseOver (V : Set P9Pt) : Set F1PhasePt :=
  {q | q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ V}

/-- A degree-zero observation of an original contact chart coordinate with its canonical
normal symbol. Angular ratios use the same nonzero-momentum sector as the trial. -/
def h5CoordinateObservable (M : ℕ) (d : Fin 5) : F1JetSym M :=
  f1JetOfCoeffs M (fun r =>
    if r = 0 then f1OfDrop 0 (f1DropQ0 (fun q => f1PhaseToContact q d)) else f1ZZero)

/-- The point read from an actual order-zero operator conjugation. The local negative
point flow in the target chart is evaluated after the flat reference transition. -/
def h5TrialOperatorPoint {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (i j : K5Chart) (z : P9Pt) (d : Fin 5) : JetAlgebra (N + 1) :=
  let M := N + 1
  let B := h5TrialSkew E N p i j
  let Uminus := f1JetExp M (f1JetNeg M B)
  let Uplus := f1JetExp M B
  f1JetPrincipal M 0 (f1JetAd M M 0 Uminus Uplus (h5CoordinateObservable M d))
    (f1ContactToPhase (k5Transition i j z) 1)

/-- The polynomial representative of the point read from the order-zero action. -/
def h5TrialOperatorTransition {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt) : P9Pt :=
  fun d => jetLift (N + 1) (h5TrialOperatorPoint E N p i j z d) ε

/-- Pull back the target contact form by the point read from the order-zero action. -/
def h5TrialOperatorMultiplier {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt) : ℂ :=
  let φ := h5TrialOperatorTransition E N p ε i j
  k5Alpha (φ z) (fderiv ℂ φ z (Pi.single 0 1))

end ProjectiveTwistorEinsteinGerms.Cards

end
