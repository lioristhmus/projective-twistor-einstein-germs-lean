module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Read the actual returned simple on a finite cover of the entire
original cone. The charts at each moving point refine the very same
verticals as the joint finite squares. -/
def T_h_4_fixed_cone_return_v6 : Prop :=
  ∀ {D ι κ β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (A : H3OriginAtlasV6 D ι β E)
    (n : ℕ) (r : Fin n → Fin A.M) (L : Fin n → H4NativeLinkV6 D ι κ)
    (V : Fin n → Set H3ModQ) (μ : D × MPt) (η : ℝ),
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    let W := Y μ.1
    (∀ i, (L i).valid O Z f h p ∧ IsOpen (V i) ∧ V i ⊆ (L i).St) →
    (∀ i, μ ∈ (L i).Ω) →
    (∀ i, IsCompact (A.core i)) →
    (∀ i x, (μ,x) ∈ A.core i → ∃ b, r b = i ∧ x ∈ V b) →
    0 < η →
    (∀ (γ : P1P1Chart) w, ∃ i, ∃ u : H3ModQ,
      P1P1Same γ.1 γ.2 w (A.angle i).1 (A.angle i).2 (u 0,u 1) ∧
      closedBall (μ,u) η ⊆ A.core i) →
    (∀ j, W.UOp j ⊆ f1ConicSector) → OpIsLocallyStandardModuleAtV2 W μ.2 →
    ∃ (α : Type) (_ : Fintype α) (d : α → Fin n)
      (F : α → H3FibreWindowV5) (Z₀ : α → Set F1QuadricPt),
      let l := L ∘ d
      let u := r ∘ d
      let σ := A.angle ∘ u
      let U := fun i => f1SkyConeSet ∩ Z₀ i
      let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
      let w := fun i z => (l i).χ μ (q i z)
      (∀ i, H3FibreWindowFitsV5 Y μ (l i).j (l i).b (F i) ∧
        IsOpen (Z₀ i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
        ContinuousOn (q i) (U i) ∧ ContinuousOn (w i) (U i) ∧
        ∀ z ∈ U i, z ∈ f1SkyConeChartDom (σ i) ∧ (μ,q i z) ∈ A.core (u i) ∧
          q i z ∈ V (d i) ∧ w i z ∈ (F i).V) ∧
      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j,
        P1P1Same (σ i).1 (σ i).2 (q i z 0,q i z 1) (σ j).1 (σ j).2 (q j z 0,q j z 1) ∧
        (let v := p1p1Coord (σ i) (σ j) (q i z 0,q i z 1)
         (![v.1,v.2] : H3ModQ)) = q j z)

end ProjectiveTwistorEinsteinGerms.Cards
end
