module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_h1_faithful_separated_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_whole_incidence_moving_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_family_with_descent_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Topology

/-- H.1. Original moving charts identify exactly the given atlas pairs at
equal parameters. Their quotient classes at the literal retained sky reads
are covered in a Hausdorff representative preserving these identifications. -/
def HasH1FaithfulSeparatedGermAtV3
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites) : Prop :=
    let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (r : Setoid (Sigma A)) (q : ↥S → Quotient r),
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      (∀ u : ↥S, let y := h4c2dRetainedSkyReadV1 O u.val
        ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
          q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) ∧
      ∃ (Z : Type) (_ : TopologicalSpace Z),
        T2Space Z ∧ Nonempty (H1FaithfulSeparatedRepresentativeV1 r (Set.range q) Z)

/-- For the same bounded independent family, characterize the separated
germ and derive both the moving fourfold law on common finite refinements
of the full incidence and the Lorentz lifts with prescribed descent.
The lift data fixed before the precision include the recovered metric and
transport. Identifying these with data of other comparisons is separate. -/
def H4LorentzRealFamilyV3 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites),
    (HasH1FaithfulSeparatedGermAtV3 F ↔ IsH1SeparatedAtRetainedIncidenceV1 F) ∧
    (HasH1FaithfulSeparatedGermAtV3 F →
      H4WholeIncidenceMovingAtV1 F ∧ H4OriginalLorentzWithDescentAtV1 F)

end ProjectiveTwistorEinsteinGerms.Cards
