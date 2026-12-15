module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_varying_beta_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Finite simultaneous H.2 windows over every H.1 root core. They
retain all sky directions at every marked point and realize the given
J.6 comparison in transverse coordinates. Identifying quantizations
up to normalized comparison and gluing are separate assertions. -/
def T_9_12_quantized_beta_cover_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ g hg, IsValidJ6eCanonicalModelData Λ g (Can Λ g hg)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites),
    ∃ (n : α → ℕ) (W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι),
      Thm912QuantizedBetaCoverV1Projective Can β F n W

end ProjectiveTwistorEinsteinGerms.Cards
end
