module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- Read the same rooted object's single chosen β entry at the same old atlas.
The recovered metric need only agree as a germ. The caller supplies the literal
fiber and root; this theorem never replaces a chosen root by another witness. -/
def T_9_12_same_root_beta_fiber_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
      (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
      g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
    ∀ (Λ : ℂ) {ι α : Type} [Fintype α]
      (O : IndependentOperatorTuple ι)
      (K_ep : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (hO : IsIndependentOperatorObjectV2 Λ O)
      (G : MetricField) (hG : IsMarkedEinsteinGerm Λ G),
      CalibratedAffineRecovers (opToCalibratedAffine O) G →
      let B := β Λ O K_ep hO
      IsValidJ6eObjectBetaEntry Λ O K_ep Can B →
      G =ᶠ[𝓝 (0 : Point)] B.gE ∧ Can Λ G hG = Can Λ B.gE B.hgE

end ProjectiveTwistorEinsteinGerms.Cards

end
