module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Apply J.6 to the actual requests and retained roots of the original
payload. The four choices are parameters shared with the other clauses. -/
def T_9_12_original_selections_at_v2_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P pick →
    (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
    (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    D_9_12_original_selections_at_v2_projective_v1 P pick Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
