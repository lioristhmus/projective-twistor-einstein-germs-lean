module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Literal relative double phase overlap of the original stored family. -/
def h4RelOldDoublePhaseV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω : Set (H1PassiveParameterV1 k)) (i j : ι) : Set (H1PassiveParameterV1 k × F1PhasePt) :=
  {u | u.1 ∈ Ω ∧ u.2 ∈ (O u.1.1 u.1.2).OOp i j}

/-- Full nonzero conification of one contact-coordinate neighborhood. -/
def h4RelDoubleConeV1 (U : Set P9Pt) : Set F1PhasePt :=
  {q | q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ U}

/-- Literal forward phase map over the same parameter of the old contact transition. -/
def h4RelOldDoubleMapV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (i j : ι) (u : H1PassiveParameterV1 k × F1PhasePt) : H1PassiveParameterV1 k × F1PhasePt :=
  let Q := O u.1.1 u.1.2
  (u.1, f1ContactSymplect (Q.phiY i j) (Q.cY i j) u.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
