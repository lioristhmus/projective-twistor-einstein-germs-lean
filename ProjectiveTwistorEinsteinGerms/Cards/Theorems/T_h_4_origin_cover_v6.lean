module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_cover_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- Simultaneous passage from the marked old phase triples to all
the moving sky triples on the same finite retained atlas. -/
def T_h_4_origin_cover_v6 : Prop :=
  ∀ {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (Ω : Set D), IsOpen Ω → Ω ⊆ s.V →
    ∀ (Λ : D → ℂ) (O : D → IndependentOperatorTuple ι)
      (back : D → ι → ι → F1ZSym → F1ZSym),
      (∀ p ∈ Ω, (O p).UY = s.U p ∧ (O p).OY = s.O p ∧ (O p).phiY = s.phi p ∧
        (O p).alphaY = s.alpha p ∧ (O p).cY = s.c p) →
      (∀ p ∈ Ω, H3OriginAlgebraV4 (Λ p) (O p)) →
      H3PassiveInvertibleEdgesV5 Ω O back →

      (∀ i j k, IsOpen {x : D × F1PhasePt | x.1 ∈ Ω ∧ x.2 ∈ (O x.1).O3Op i j k}) →
    ∀ (R : ∀ d, H3GeometricRootV4 (O d))
      (G : Set (D × MPt)) (H : H3OriginAtlasV6 D ι β E)
      (B : Set D) (r η t : ℝ), H.valid O R G B r η t →
      (∀ e, H.liveEdge O e) → H.liveTriangles O → (∀ p ∈ G, p.1 ∈ Ω) →
    (∀ p ∈ G, IsHoloAtlas 5 (O p.1).UY (O p.1).OY (O p.1).phiY ∧
      IsSkyChartCompatible (O p.1).OY (O p.1).phiY ((O p.1).Q p.2) ∧
      ∀ y : ι × P9Pt, ∀ u : ℂ, u ≠ 0 → ∀ i j k,
        AtlasInChart (O p.1).OY y i → AtlasInChart (O p.1).OY y j →
        AtlasInChart (O p.1).OY y k →
        f1ContactToPhase (atlasCoord (O p.1).phiY y i) u ∈ (O p.1).O3Op i j k) →

      H4OriginCoverV6 s Ω O H

end ProjectiveTwistorEinsteinGerms.Cards

end
