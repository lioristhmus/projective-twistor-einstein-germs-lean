module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_conjugate_original_root_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- H.4 and J.6 at the Lorentz comparison of Theorem 9.12. Any specified
original endpoint root supplies a conjugate original root on the conjugate
operator object at zero, including the laws on all actual double and triple
overlaps. This applies to both ends of the same fixed-mark comparison. -/
def T_9_12_conjugate_original_root_v1 : Prop :=
  ∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (r : H4OriginalRootAtEndpointV1 (α := α) O 0),
    ∃ rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple O) 0,
      IsConjugateOriginalRootV1 r rc

end ProjectiveTwistorEinsteinGerms.Cards

end
