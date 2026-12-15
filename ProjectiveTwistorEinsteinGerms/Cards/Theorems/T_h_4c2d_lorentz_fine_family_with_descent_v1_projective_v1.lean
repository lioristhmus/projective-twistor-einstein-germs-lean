module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_fine_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_prescribed_fine_real_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_family_with_descent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- H.1, H.4, G.5, J.7 and Theorem 9.12. Separation at the retained
incidences gives both original Lorentz families with the simultaneous
descent of their actual rooted comparisons on the full retained set. -/
def T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
    IsH1SeparatedAtRetainedIncidenceV1Projective F → H4OriginalLorentzWithDescentAtV1Projective F

end ProjectiveTwistorEinsteinGerms.Cards

end
