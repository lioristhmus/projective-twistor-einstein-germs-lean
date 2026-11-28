module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1

/-!
# Theorem 6.3 Universal Comparison for Arbitrary Admissible Presentations (`T_6_3_universal_comparison_any_presentation_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) lifting Branch 3a of Theorem 6.3
(`T_6_3_coefficient_comparison_convergence_v2`) outside the outer existential `∃ P` to any
presentation `P` satisfying `IsGenerationPresentation P`: given any bounded holomorphic family
`IsGenerationInput a`, any legacy §5 execution transcript `HasSec5ExecutionTranscript P a E`,
any Cartan generation witness `IsCartanGenerationWitness P a W`, any launch finite-side
normalization `IsLaunchFiniteSourceNormalization P a E F`, and any launch analytic normalization
`IsLaunchAnalyticNormalization P a W B` sharing `P`, the pair `(F, B)` satisfies the full
Theorem 6.3 comparison and convergence bundle `StoredTupleAgreementStrictV2 a F B`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Universal Theorem 6.3 comparison and convergence (`StoredTupleAgreementStrictV2 a F B`)
for any admissible generation presentation `P` (`IsGenerationPresentation P`) and arbitrary
launch finite and analytic normalizations sharing `P`. -/
def T_6_3_universal_comparison_any_presentation_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
  ∀ (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (W : CartanGenerationWitness k) (F : FiniteGenerationNormalization k)
    (B : AnalyticGenerationNormalization k),
    IsGenerationInput a →
    HasSec5ExecutionTranscript P a E →
    IsCartanGenerationWitness P a W →
    IsLaunchFiniteSourceNormalization P a E F →
    IsLaunchAnalyticNormalization P a W B →
    StoredTupleAgreementStrictV2 a F B

end ProjectiveTwistorEinsteinGerms.Cards

end
