module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology BigOperators

/-- The actual independent corrected edge is read on all five contact
coordinates by the negative finite skew-lift conjugation of its own
corrected logarithm, in the target reference chart. The same skew lift
has the specified homogeneous principal coefficient at every degree. -/
def T_9_7_corrected_source_log_phase_tests_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) (i j : K5Chart) (z : P9Pt) (q : F1PhasePt),
    let C := E.stage N p
    let U := h5PhaseOver (C.overlap j i)
    let B := f1JetSkewOfLog N (C.logCoeff i j)
    HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    P.independent i j → z ∈ C.overlap i j →
    q ∈ f1ConicSector → f1PhaseToContact q = k5Transition i j z →
    (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) ∧
    f1JetInIdeal N U B ∧
    (∀ r ≤ N, ∀ u ∈ U, f1Principal 1 (f1JetCoeff N r B) u =
      if r = 0 then 0 else f1HomLift (C.logCoeff i j r) u) ∧
    (∀ b : Fin 5, C.point i j z b =
      f1JetPrincipal N 0
        (f1JetAd N N 0 (f1JetExp N (f1JetNeg N B)) (f1JetExp N B)
          (h5CoordinateObservable N b)) q)

end ProjectiveTwistorEinsteinGerms.Cards

end
