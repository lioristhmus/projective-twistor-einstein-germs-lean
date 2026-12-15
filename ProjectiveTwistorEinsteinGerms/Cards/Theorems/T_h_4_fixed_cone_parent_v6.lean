module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Choose the angular chart labels once. Every point of the resulting
finite conic cover stays in the prescribed cores while both the point
and the passive parameters vary on the same ball. -/
def T_h_4_fixed_cone_parent_v6 : Prop :=
  ∀ {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (A : H3OriginAtlasV6 D ι β E)
    (n : ℕ) (r : Fin n → Fin A.M)
    (V : Fin n → Set H3ModQ) (μ : D × MPt) (η : ℝ),
    (∀ i, IsOpen (V i)) →
    (∀ i, IsCompact (A.core i)) →
    (∀ i x, (μ,x) ∈ A.core i → ∃ b, r b = i ∧ x ∈ V b) →
    0 < η →
    (∀ (γ : P1P1Chart) w, ∃ i, ∃ u : H3ModQ,
      P1P1Same γ.1 γ.2 w (A.angle i).1 (A.angle i).2 (u 0,u 1) ∧
      closedBall (μ,u) η ⊆ A.core i) →
    ∃ (α : Type) (_ : Fintype α) (d : α → Fin n) (Z₀ : α → Set F1QuadricPt),
      let u := r ∘ d
      let σ := A.angle ∘ u
      let U := fun i => f1SkyConeSet ∩ Z₀ i
      let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
      (∀ i, IsOpen (Z₀ i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
        ContinuousOn (q i) (U i) ∧
        ∀ z ∈ U i, z ∈ f1SkyConeChartDom (σ i) ∧ q i z ∈ V (d i) ∧
          ∀ ν ∈ closedBall μ η, (ν,q i z) ∈ A.core (u i)) ∧
      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j,
        P1P1Same (σ i).1 (σ i).2 (q i z 0,q i z 1) (σ j).1 (σ j).2 (q j z 0,q j z 1) ∧
        (let v := p1p1Coord (σ i) (σ j) (q i z 0,q i z 1)
         (![v.1,v.2] : H3ModQ)) = q j z)

end ProjectiveTwistorEinsteinGerms.Cards
end
