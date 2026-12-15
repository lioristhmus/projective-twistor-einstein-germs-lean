module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped BigOperators

/-- On an actual independent corrected overlap, composing the old local
conjugation with the specified flat reference gives the pullback along
the actual raw phase of the same readout. -/
def T_9_7_corrected_raw_edge_actual_principal_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) (i j : K5Chart) (L : FiniteSourceMetricLift),
    let C := E.stage N p
    let G := E.readout N p
    let B := f1JetSkewOfLog N (C.logCoeff i j)
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let raw := fun ε => f1ContactSymplect ((L.raw ε).2.2.1 i j) ((L.raw ε).2.2.2.2.1 i j)
    HasFixedRuleSec5Transcript P a E → p ∈ a.base → P.independent i j →
    IsSourceStageReadout C G → IsStrictSourceContactMultiplierV2 C G →
    L.toRawSourceOpticalLift = G.lift →
    ∀ (U : Set F1PhasePt) (D : Set P9Pt) (r : F1ZSym → F1ZSym),
      IsOpen D → D ⊆ C.overlap j i →
      U ⊆ h5PhaseOver (C.overlap i j) →
      MapsTo R U (h5PhaseOver D) →
      f1IsLocalOpMap (h5PhaseOver D) U r (fun f q => f (R q)) →
      ∀ (Q : F1JetSym N), (∀ b ≤ N, f1ZIsAnalytic 0 (h5PhaseOver D) (f1JetCoeff N b Q)) →
        let A := f1JetExtend N r
          (f1JetAd N N 0 (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Q)
        (∀ b ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N b A)) ∧
        ∀ q ∈ U, f1JetPrincipal N 0 A q =
          jetTrunc N (fun ε => ∑ b ∈ Finset.range (N+1),
            ε ^ b * f1Principal 0 (f1JetCoeff N b Q) (raw ε q))

end ProjectiveTwistorEinsteinGerms.Cards

end
