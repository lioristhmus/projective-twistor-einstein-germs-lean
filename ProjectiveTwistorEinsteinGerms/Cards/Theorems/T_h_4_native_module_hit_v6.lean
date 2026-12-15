module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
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

/-- Glue the actual original module edge through the two moving
comparisons to the actual target edge. This determines a nonzero
locally constant discrepancy of the fixed-fibre readings, with an
exact identity on arbitrary small tests at every section order. -/
def T_h_4_native_module_hit_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l m : H4NativeLinkV6 D ι κ)
    (Δ : Set D) (P M N S : Set F1PhasePt) (U : D → F1ZSym),
    l.valid O Z f h p → m.valid O Z f h p → l.square m O Z Δ P M N S U →
    ∀ (μ : D × MPt) (T V : Set H3ModQ) (z t u v : ℝ)
      (L : OpModSec → OpModSec) (J : H3ModQ → ℂ),
    let Ξ := f1ContactSymplect ((O μ.1).phiY l.i m.i) ((O μ.1).cY l.i m.i)
    let Ψ := f1ContactSymplect ((Z μ.1).phiY l.j m.j) ((Z μ.1).cY l.j m.j)
    let χ := h3FibreMoveV5 (O μ.1) l.i m.i
    let Φ := fun w => m.a.r μ (Ξ (l.a.f μ w))
    let Q := fun w => l.G μ (h3OriginActionV6 l.a μ (U μ.1) (L (m.F μ w)))
    let K := fun q => (l.gain μ q)⁻¹
    μ.1 ∈ Δ → μ ∈ l.Ω → μ ∈ m.Ω →
    IsOpen T → IsOpen V → 0 < z → 0 < t → 0 < u → 0 < v →
    h3Tube T z t ⊆ h3Tube l.a.V l.a.z l.a.θ →
    h3Tube V u v ⊆ h3Tube m.a.V m.a.z m.a.θ →
    (∀ y ∈ h1SymbolCone T, opModPrincipal 0 (L opModGen0) y.1 y.2 = J ![y.1.1,y.1.2]) →
    (∀ q ∈ T, J q ≠ 0) →
    (∀ w ∈ h3Tube T z t, Ξ (l.a.f μ w) = m.a.f μ (Φ w)) →
    (∀ q ∈ T, ∃ c : ℂ, c ≠ 0 ∧ ∀ d : ℂ, d ≠ 0 →
      Φ (h1ChosenStraighteningAxisV1 q d) = h1ChosenStraighteningAxisV1 (χ q) (c*d)) →
    (∀ X Y r s, IsOpen X → X ⊆ T → IsOpen Y → Y ⊆ V → 0 < r → r ≤ z → r ≤ t →
      0 < s → s ≤ u → s ≤ v → MapsTo χ X Y → MapsTo Φ (h3Tube X r r) (h3Tube Y s s) →
      H3OriginSemilinearV6 l.a μ m.a μ X Y r r s s Ξ ((O μ.1).phiOp l.i m.i) L) →
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    let W := Y μ.1
    IsHoloAtlas 5 W.UY W.OY W.phiY →
    IsSkyChartCompatible W.OY W.phiY (W.Q μ.2) →
    IsSkyEmbedding W.OY W.phiY (W.Q μ.2) →
    H3AngularDomainsAtV4 W μ.2 →
    (∀ i j (d : κ × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart W.OY d i →
      AtlasInChart W.OY d j → f1ContactToPhase (atlasCoord W.phiY d i) t ∈ W.OOp i j) →
    MapsTo f1PhaseToContact (W.OOp l.j m.j) (W.OY l.j m.j) →
    OpIsLocallyStandardModuleAtV2 W μ.2 →
    f1IsSheafLocalOpMap (W.UOp m.j) (W.OOp l.j m.j) (W.phiOp l.j m.j) Ψ →
    ∀ (q : H3ModQ) (A B : H3FibreWindowV5),
    q ∈ l.St → q ∈ T → χ q ∈ V → χ q ∈ m.St →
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
