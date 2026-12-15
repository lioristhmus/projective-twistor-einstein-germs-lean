module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_h1_faithful_separated_representative_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Topology

/-- H.1 on the full retained incidence. A Hausdorff representative with the
exact identifications of the original moving charts, covering each retained
class in some chart, is equivalent to joint separation at the literal
original sky reads. Neither openness of the projection nor a closed-graph
test on products of caps is required as input. -/
def T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    (∃ (r : Setoid (Sigma A)) (q : ↥S → Quotient r),
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      (∀ u : ↥S, let y := h4c2dRetainedSkyReadV1 O u.val
        ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
          q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) ∧
      ∃ (Z : Type) (_ : TopologicalSpace Z),
        T2Space Z ∧ Nonempty (H1FaithfulSeparatedRepresentativeV1 r (Set.range q) Z)) ↔
    IsH1SeparatedAtRetainedIncidenceV1Projective F

end ProjectiveTwistorEinsteinGerms.Cards
