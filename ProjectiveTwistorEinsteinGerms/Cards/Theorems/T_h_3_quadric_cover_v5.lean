module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_framed_local_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Matrix

/-- H.3, the common cone for a comparison on the whole sky. Lift any
open connected angular cover to relatively open connected sets of the
punctured Segre quadric. The angular readings use the full chart, including
all nonzero fibre coordinates, and agree by the specified transitions. -/
def T_h_3_quadric_cover_v5 : Prop :=
  ∀ {α : Type} (σ : α → P1P1Chart) (V : α → Set H3ModQ),
    (∀ i, IsOpen (V i) ∧ IsPreconnected (V i) ∧ (V i).Nonempty) →
    (∀ (γ : P1P1Chart) (w : ℂ × ℂ), ∃ i, ∃ u ∈ V i,
      P1P1Same γ.1 γ.2 w (σ i).1 (σ i).2 (u 0,u 1)) →
    ∃ Z : α → Set F1QuadricPt,
      let U := fun i => f1SkyConeSet ∩ Z i
      let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
      (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) ∧
      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
      (∀ i, ContinuousOn (q i) (U i)) ∧
      (∀ i, ∀ z ∈ U i, z ∈ f1SkyConeChartDom (σ i) ∧ q i z ∈ V i) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j,
        P1P1Same (σ i).1 (σ i).2 (q i z 0,q i z 1) (σ j).1 (σ j).2 (q j z 0,q j z 1) ∧
        (let w := p1p1Coord (σ i) (σ j) (q i z 0,q i z 1)
         (![w.1,w.2] : H3ModQ)) = q j z

end ProjectiveTwistorEinsteinGerms.Cards
end
