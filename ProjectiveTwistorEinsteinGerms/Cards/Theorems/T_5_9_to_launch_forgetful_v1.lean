module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 to Launch-Interface Forgetful Bridge (`T_5_9_to_launch_forgetful_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) bridging the finite-side predicates
produced by Proposition 5.9 (`HasFixedRuleSec5Transcript`, `IsFullFiniteSourceNormalizationV2`)
to the general v10 launch interfaces (`HasSec5ExecutionTranscript`,
`IsLaunchFiniteSourceNormalization`) for an arbitrary `GenerationPresentation`:

1. `HasFixedRuleSec5Transcript P a E → HasSec5ExecutionTranscript P a E`;
2. `IsFullFiniteSourceNormalizationV2 P a E F → IsLaunchFiniteSourceNormalization P a E F`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Forgetful bridge from Proposition 5.9's fixed-trial-rule transcript and full finite-side
normalization (`HasFixedRuleSec5Transcript`, `IsFullFiniteSourceNormalizationV2`) to the general
v10 launch predicates (`HasSec5ExecutionTranscript`, `IsLaunchFiniteSourceNormalization`) for an
arbitrary presentation `P`. -/
def T_5_9_to_launch_forgetful_v1 : Prop :=
  (∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k),
    HasFixedRuleSec5Transcript P a E → HasSec5ExecutionTranscript P a E) ∧
  (∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
    IsFullFiniteSourceNormalizationV2 P a E F →
      IsLaunchFiniteSourceNormalization P a E F)

end ProjectiveTwistorEinsteinGerms.Cards

end
