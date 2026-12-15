module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- H.1, H.4 and J.6 at the original marks. Restrict the three compact
cores to the zero section over the entire retained parameter disk.
Keep the original open parents, operators, generators and rooted lines.
One finite cover works for every such mark and every original endpoint
root. The identity marking supplies the input to the sky refinement
and to the comparison on each window. The original family remains
available for prescribed images away from the marks. -/
def T_9_12_center_beta_cover_v1_projective_v1 : Prop :=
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
    let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) R
    let Z := K ×ˢ ({0} : Set MPt)
    ∃ (F₀ : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O Z)
      (N : α → ℕ) (W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι),
      F₀.base.pointCore = Z ∧
      F₀.base.pointCore = F.base.pointCore ∩ {s | s.2 = 0} ∧
      (∀ i, F₀.base.labelledCore i = F.base.labelledCore i ∩ {u | u.1.2 = 0}) ∧
      (∀ c, F₀.base.rootCore c = F.base.rootCore c ∩ {u | u.1.2 = 0}) ∧
      F₀.param = F.param ∧ F₀.skyParent = F.skyParent ∧
      F₀.torsorParent = F.torsorParent ∧ F₀.base.pointParent = F.base.pointParent ∧
      F₀.base.opParent = F.base.opParent ∧ F₀.base.localGenerator = F.base.localGenerator ∧
      F₀.base.rootAtlas.index = F.base.rootAtlas.index ∧
      F₀.base.rootAtlas.X = F.base.rootAtlas.X ∧ F₀.base.rootAtlas.V = F.base.rootAtlas.V ∧
      F₀.base.rootAtlas.standard = F.base.rootAtlas.standard ∧
      F₀.base.rootAtlas.flat = F.base.rootAtlas.flat ∧
      (∀ c, HEq (F₀.base.rootAtlas.line c) (F.base.rootAtlas.line c)) ∧
      Thm912QuantizedBetaCoverV1Projective Can β F₀ N W ∧
      (∀ s ∈ F₀.base.pointCore, ∃ e : MPt ≃L[ℂ] MPt,
        let P := thm912MarkInV1 s.2 e
        P 0 = s.2 ∧ IsIndependentOperatorObjectV2 (L s.1.1 s.1.2)
          (h4ReindexPointV1 (O s.1.1 s.1.2) P)) ∧
      ∀ p ∈ K,
        let s : H1PassivePointV1 k := (p,0)
        let Q := O p.1 p.2
        let Λ := L p.1 p.2
        ∃ hQ : IsIndependentOperatorObjectV2 Λ Q,
          (∃ old : H4OriginalRootAtEndpointV1 (α := α) Q 0,
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas s old) ∧
          ∀ old : H4OriginalRootAtEndpointV1 (α := α) Q 0,
            (h4EndpointKeepsRootAtlasV1 F.base.rootAtlas s old ↔
              h4EndpointKeepsRootAtlasV1 F₀.base.rootAtlas s old) ∧
            Thm912ReindexedRootV1 (O := Q) id old old ∧
            Thm912PhysicalSkyV1Projective Can β F₀ N W s Λ id id old hQ

end ProjectiveTwistorEinsteinGerms.Cards
end
