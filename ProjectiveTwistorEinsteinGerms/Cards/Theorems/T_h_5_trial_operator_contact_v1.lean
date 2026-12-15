module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set
open scoped Classical

/-- The contact part of Proposition H.5, manuscript v1.1 L4774–4783.
For the same executed trial, recover all nonzero Hamiltonian coefficients from the
F.1 skew generator and recover its actual point transition and contact multiplier
from the action on degree-zero coordinate symbols. -/
def T_h_5_trial_operator_contact_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
      {N : ℕ} {p : GenerationParam k},
    HasNonCircularSec5TrialStageAt P a E N p →
    (∀ i j : K5Chart,
      let M := N + 1
      let U := h5PhaseOver ((E.trial N p).overlap j i)
      let B := h5TrialSkew E N p i j
      let Uplus := f1JetExp M B
      let Uminus := f1JetExp M (f1JetNeg M B)
      ((∀ r ≤ M, f1ZIsAnalytic 1 U (f1JetCoeff M r B)) ∧
        f1JetInIdeal M U B ∧
        (∀ r ≤ M, ∀ q ∈ U, f1Principal 1 (f1JetCoeff M r B) q =
          if r = 0 then 0 else q.2 0 * (E.trial N p).logCoeff i j r (f1PhaseToContact q))) ∧
      (∀ r, 0 < r → r ≤ M → ∀ z ∈ (E.trial N p).overlap j i,
        f1Principal 1 (f1JetCoeff M r B) (f1ContactToPhase z 1) =
          (E.trial N p).logCoeff i j r z) ∧
      (f1JetEqOn M U (f1JetProd M M M Uplus Uminus) (f1JetOne M) ∧
        f1JetEqOn M U (f1JetProd M M M Uminus Uplus) (f1JetOne M))) ∧
    (∀ i j : K5Chart, P.independent i j →
      (∀ z ∈ (E.trial N p).overlap i j,
        h5TrialOperatorPoint E N p i j z = (E.trial N p).point i j z) ∧
      ∀ ε : ℂ,
        EqOn (h5TrialOperatorTransition E N p ε i j)
          (ft4PolyTransition (E.trial N p).point ε i j) ((E.trial N p).overlap i j) ∧
        EqOn (h5TrialOperatorMultiplier E N p ε i j)
          (strictContactMultiplier (E.trial N p) ε i j) ((E.trial N p).overlap i j))

end ProjectiveTwistorEinsteinGerms.Cards

end
