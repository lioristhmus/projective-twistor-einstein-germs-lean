module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped BigOperators

/-- A moving analytic zero-order total symbol is read by the negative
conjugation of the actual independent corrected edge's skew logarithm.
The classical argument is that edge's complete five-coordinate point jet. -/
def T_9_7_corrected_source_moving_observation_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) (i j : K5Chart) (z : P9Pt) (q : F1PhasePt),
    let C := E.stage N p
    let B := f1JetSkewOfLog N (C.logCoeff i j)
    let y := k5Transition i j z
    let pw := fun ε d => jetLift N (C.point i j z d) ε
    HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    P.independent i j → z ∈ C.overlap i j →
    q ∈ f1ConicSector → f1PhaseToContact q = y →
    ∀ (V : Set P9Pt), IsOpen V → V ⊆ C.overlap j i → y ∈ V →
      ∀ Q : F1JetSym N, (∀ r ≤ N, f1ZIsAnalytic 0 (h5PhaseOver V) (f1JetCoeff N r Q)) →
        let f := fun r (w : P9Pt) =>
          f1Principal 0 (f1JetCoeff N r Q) (f1ContactToPhase w 1)
        f1JetPrincipal N 0
          (f1JetAd N N 0 (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Q) q =
          jetTrunc N (fun ε => ∑ r ∈ Finset.range (N+1), ε ^ r * f r (pw ε))

end ProjectiveTwistorEinsteinGerms.Cards

end
