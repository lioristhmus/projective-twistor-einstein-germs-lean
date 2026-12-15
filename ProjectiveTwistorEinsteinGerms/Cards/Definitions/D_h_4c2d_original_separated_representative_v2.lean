module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- The chosen original H.1 separated open representative, attached to
the very same bounded family, original labelled cores and retained rays.
No quotient, relative B2 property, operator comparison or common
refinement is a field of this record. -/
structure H4OriginalSeparatedRepresentativeOnSameFamilyV2
    {k : ℕ} {ι V E U C α β Z : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace Z] [T2Space Z]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites)
    (Ω : Set (H1PassiveParameterV1 k)) (Kc Kr : Set (H1PassivePointV1 k))
    (realRay : H4RetainedSkyInputV1 k → Prop) where
  P_sky : Set (H1PassivePointV1 k)
  sky : H1RelativeContactSkyCoordinatesV1 F.param P_sky
    (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O)
  chart : ι → Set Z
  cap : ∀ i, Set ↥(h4c2dActualGermChartV1 O Ω i)
  coord : ∀ i, ↥(chart i) ≃ₜ ↥(cap i)
  chart_open : ∀ i, IsOpen (chart i)
  cap_open : ∀ i, IsOpen (cap i)
  same : ∀ i j (x : ↥(chart i)) (y : ↥(chart j)),
    x.val = y.val ↔
    let u := (coord i x).val.val
    let v := (coord j y).val.val
    u.1 = v.1 ∧ AtlasSame (O u.1.1 u.1.2).OY (O u.1.1 u.1.2).phiY
      (i,u.2) (j,v.2)
  original_labelled_reads : ∀ (u : ↥(h4c2dRetainedSkyInputsV1 Kc Kr realRay)) i (v : H3ModQ),
      let P := O u.val.1.1.1 u.val.1.1.2
      let σ := P.modPatch i
      (u.val.1,v) ∈ F.base.labelledCore i →
      P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) →
      ∃ x : ↥(cap i), x.val.val =
        (u.val.1.1, atlasCoord P.phiY (P.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)

end ProjectiveTwistorEinsteinGerms.Cards

end
