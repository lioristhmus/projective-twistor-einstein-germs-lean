module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical

/-- In the original conic chart, lift a degree-zero analytic scalar to a pure
principal normal symbol, coefficient by coefficient in the same amplitude algebra. -/
def h5ScalarLift (M : ℕ) (f : P9Pt → JetAlgebra M) : F1JetSym M :=
  fun d y p => if d = 0 then f (f1PhaseToContact (y, p)) else 0

/-- The negative finite Hamiltonian exponential on any scalar observation in the
target chart, with precisely the sign and truncation used for the five coordinates. -/
def h5ScalarLogExp (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M)
    (x : P9Pt) : JetAlgebra M :=
  ∑ n ∈ Finset.range (M + 1), (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) •
    ((generationLogAction M h)^[n]) f x

/-- The principal action of the actual negative adjoint operator of the same trial,
at an arbitrary point in its target-side cone. -/
def h5TrialScalarAd {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (i j : K5Chart) (f : P9Pt → JetAlgebra (N + 1))
    (q : F1PhasePt) : JetAlgebra (N + 1) :=
  let M := N + 1
  let B := h5TrialSkew E N p i j
  f1JetPrincipal M 0
    (f1JetAd M M 0 (f1JetExp M (f1JetNeg M B)) (f1JetExp M B) (h5ScalarLift M f)) q

end ProjectiveTwistorEinsteinGerms.Cards

end
