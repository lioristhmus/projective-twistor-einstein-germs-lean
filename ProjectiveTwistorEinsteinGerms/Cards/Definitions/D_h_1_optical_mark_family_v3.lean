module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Bounded H.1 families with the supplied optical central marking holomorphic in the
retained density frame on the common parameter chart. The pointwise normalization
`beta0 * e0 ^ 2 = 1` is the one in Definition 5.6's affine tuple. -/
def IsOpBoundedFamilyV3 {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C)
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) : Prop :=
  IsOpBoundedFamilyV2 a Tin D O ∧
    AnalyticOnNhd ℂ (fun z : GenerationParam k × ℂ => (O z.1 z.2).e0)
      (a.base ×ˢ Metric.ball (0 : ℂ) Tin)

end ProjectiveTwistorEinsteinGerms.Cards
