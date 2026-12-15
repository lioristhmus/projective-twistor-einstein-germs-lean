module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- The actual horizontal tile and any of the mixed squares compute the
discrepancy with the actual regenerated transition in the given frames. -/
def T_h_4_native_tile_hit_v6 : Prop :=
  ∀ {D ι κ β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (H : H3OriginAtlasV6 D ι β E) (R : ∀ b, H3GeometricRootV4 (O b))
    (G : Set (D × MPt)) (μ : D × MPt),
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    let W := Y μ.1
    IsHoloAtlas 5 W.UY W.OY W.phiY →
    IsSkyChartCompatible W.OY W.phiY (W.Q μ.2) →
    IsSkyEmbedding W.OY W.phiY (W.Q μ.2) →
    H3AngularDomainsAtV4 W μ.2 →
    (∀ i j (d : κ × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart W.OY d i →
      AtlasInChart W.OY d j → f1ContactToPhase (atlasCoord W.phiY d i) t ∈ W.OOp i j) →
    (∀ i j, MapsTo f1PhaseToContact (W.OOp i j) (W.OY i j)) →
    OpIsLocallyStandardModuleAtV2 W μ.2 →
    (∀ i j, f1IsSheafLocalOpMap (W.UOp j) (W.OOp i j) (W.phiOp i j)
      (f1ContactSymplect (W.phiY i j) (W.cY i j))) →
    ∀ (l m : H4NativeLinkV6 D ι κ) (a b : β) (e : E) (q : H3ModQ)
      (A B : H3FibreWindowV5)
      (Δ : Set D) (P M N S : Set F1PhasePt) (U : D → F1ZSym),
    let χ := h3FibreMoveV5 (O μ.1) l.i m.i
    let J := H.symbol O a b μ
    let Q := fun w => l.G μ (h3OriginActionV6 l.a μ (U μ.1) ((H.tile e).send μ (m.F μ w)))
    let K := fun v => (l.gain μ v)⁻¹
    l.valid O Z f h p → m.valid O Z f h p → μ ∈ l.Ω → μ ∈ m.Ω →
    l.i = H.lab a → m.i = H.lab b → l.a = H.N a → m.a = H.N b →
    H.left e = a → H.right e = b →
    H.edge O R G e → H.liveEdge O e →
    μ ∈ (H.tile e).W → q ∈ (H.tile e).X → q ∈ l.St → χ q ∈ m.St →
    l.square m O Z Δ P M N S U → μ.1 ∈ Δ →
    l.a.f μ (h1ChosenStraighteningAxisV1 q 1) ∈ P →
    H3FibreWindowFitsV5 Y μ l.j l.b A → H3FibreWindowFitsV5 Y μ m.j m.b B →
    l.χ μ q ∈ A.V → m.χ μ (χ q) ∈ B.V →
    let J' := fun y => let a := l.χInv μ y; m.gain μ (χ a) * J a * K a
    h3FibreMoveV5 W l.j m.j (l.χ μ q) = m.χ μ (χ q) ∧
    J' (l.χ μ q) = m.gain μ (χ q) * J q / l.gain μ q ∧
    H3FibreGermRatioV5 W μ.2 l.j m.j A B (l.χ μ q) Q J' ∧
    ∀ (R : Set H3ModQ), IsOpen R → m.χ μ (χ q) ∈ R →
      ∀ w, opModIsAnalytic 0 (h1SymbolCone R) w →
        opModPrincipal 0 (Q w) (l.χ μ q 0,l.χ μ q 1) 1 =
        opModPrincipal 0 w (m.χ μ (χ q) 0,m.χ μ (χ q) 1) 1 * J' (l.χ μ q)

end ProjectiveTwistorEinsteinGerms.Cards
end
