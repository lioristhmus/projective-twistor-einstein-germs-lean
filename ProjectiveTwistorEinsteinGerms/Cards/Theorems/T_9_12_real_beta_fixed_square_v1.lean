module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_real_beta_fixed_square_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem 9.12, H.4 and J.6. For a single preassigned canonical model
and objectwise beta, form the normalized mixed squares on the original
fixed-mark fibres of a conjugate pair. The affine real comparison can vary
after the choice of conjugate roots. No restriction on the value of Λ
beyond its conjugate pairing is imposed. -/
def T_9_12_real_beta_fixed_square_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    ∀ (Λ Λbar : ℂ), Λbar = star Λ →
      ∀ {ι κ α γ : Type} [Fintype α] [Fintype γ]
        (O : IndependentOperatorTuple ι) (Obar : IndependentOperatorTuple κ)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (rootbar : H4OriginalRootAtEndpointV1 (α := γ) Obar 0)
        (hO : IsIndependentOperatorObjectV2 Λ O)
        (hObar : IsIndependentOperatorObjectV2 Λbar Obar),
        Thm912RealBetaFixedSquaresV1 (β Λ O root hO) (β Λbar Obar rootbar hObar)

end ProjectiveTwistorEinsteinGerms.Cards

end
