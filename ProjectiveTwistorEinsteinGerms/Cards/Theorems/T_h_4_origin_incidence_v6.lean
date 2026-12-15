module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- At any point of a closed-star incidence triple we find the three
actual tiles, with the *same* marked phase in the old triple domain.
The last clause takes an arbitrary predicate on windows (in particular,
one carrying all module and operator witnesses) to give a finite
buffered cover. Repeated indices and the diagonal are allowed. -/
def T_h_4_origin_incidence_v6 : Prop :=
  ∀ {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (R : ∀ d, H3GeometricRootV4 (O d))
    (G : Set (D × MPt)) (H : H3OriginAtlasV6 D ι β E)
    (B : Set D) (r η t : ℝ), H.valid O R G B r η t →
    (∀ p ∈ G, IsHoloAtlas 5 (O p.1).UY (O p.1).OY (O p.1).phiY ∧
      IsSkyChartCompatible (O p.1).OY (O p.1).phiY ((O p.1).Q p.2) ∧
      ∀ y : ι × P9Pt, ∀ u : ℂ, u ≠ 0 → ∀ i j k,
        AtlasInChart (O p.1).OY y i → AtlasInChart (O p.1).OY y j →
        AtlasInChart (O p.1).OY y k →
        f1ContactToPhase (atlasCoord (O p.1).phiY y i) u ∈ (O p.1).O3Op i j k) →
    let meets := fun l m (q w : H3ModQ) =>
      P1P1Same (H.angle l).1 (H.angle l).2 (q 0,q 1) (H.angle m).1 (H.angle m).2 (w 0,w 1)
    let pair := fun l m => {y | y ∈ H.core l ∧ ∃ w, (y.1,w) ∈ H.core m ∧ meets l m y.2 w}
    let K := fun l m n => pair l m ∩ pair l n
    let move := fun l m (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab (H.slot l)) (H.lab (H.slot m))
    (∀ l m n, IsCompact (K l m n) ∧ ∀ x ∈ K l m n,
      let p := x.1
      let q := x.2
      let i := H.slot l
      let j := H.slot m
      let k := H.slot n
      let y := move l m p q
      let w := move l n p q
      let z := (H.N i).f p (![0,q 0,q 1], ![1,0,0])
      p ∈ G ∧ (p,y) ∈ H.core m ∧ (p,w) ∈ H.core n ∧
      meets l m q y ∧ meets l n q w ∧ meets m n y w ∧
      z ∈ (O p.1).O3Op (H.lab i) (H.lab j) (H.lab k) ∧
      ∃ e f g, H.left e = i ∧ H.right e = k ∧ H.left f = i ∧ H.right f = j ∧
        H.left g = j ∧ H.right g = k ∧
        closedBall x t ⊆ (H.tile e).W ×ˢ (H.tile e).X ∧
        closedBall x t ⊆ (H.tile f).W ×ˢ (H.tile f).X ∧
        closedBall (p,y) t ⊆ (H.tile g).W ×ˢ (H.tile g).X) ∧
    ∀ good : Fin H.M → Fin H.M → Fin H.M → Set ((D × MPt) × H3ModQ) → Prop,
      (∀ l m n, ∀ x ∈ K l m n, ∃ U, IsOpen U ∧ x ∈ U ∧ good l m n U) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ l m n, ∃ A : Finset (Set ((D × MPt) × H3ModQ)),
        (∀ U ∈ A, IsOpen U ∧ good l m n U) ∧
        ∀ x ∈ K l m n, ∃ U ∈ A, closedBall x δ ⊆ U

end ProjectiveTwistorEinsteinGerms.Cards

end
