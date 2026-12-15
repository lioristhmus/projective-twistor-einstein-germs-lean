module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- H.1, restricted to the separation of distinct retained rays in the
original total contact atlas. Pull disjoint open neighborhoods in the
separated germ back to the two charts supplying the given sky values.
The physical points may differ; only their passive parameters agree.
The open sets vary in both parameter and contact coordinates. -/
def IsH1SeparatedAtRetainedIncidenceV1
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites) : Prop :=
  let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
  let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
  ∀ u v : ↥S,
    let a := h4c2dRetainedSkyReadV1 O u.val
    let b := h4c2dRetainedSkyReadV1 O v.val
    let P := O u.val.1.1.1 u.val.1.1.2
    u.val.1.1 = v.val.1.1 → ¬ AtlasSame P.OY P.phiY a b →
    ∀ (ha : (u.val.1.1,a.2) ∈ h4c2dActualGermChartV1 O F.param a.1)
      (hb : (v.val.1.1,b.2) ∈ h4c2dActualGermChartV1 O F.param b.1),
      ∃ (U : Set (A a.1)) (V : Set (A b.1)),
        IsOpen U ∧ IsOpen V ∧ ⟨(u.val.1.1,a.2),ha⟩ ∈ U ∧ ⟨(v.val.1.1,b.2),hb⟩ ∈ V ∧
        ∀ x ∈ U, ∀ y ∈ V, x.val.1 = y.val.1 →
          let P' := O x.val.1.1 x.val.1.2
          ¬ AtlasSame P'.OY P'.phiY (a.1,x.val.2) (b.1,y.val.2)

end ProjectiveTwistorEinsteinGerms.Cards
