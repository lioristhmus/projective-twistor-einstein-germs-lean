module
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

/-- Identify a transition constructed in moving coordinates with the
original physical target transition. The only semilinearity tests
required are cofinal in the two sets of angular neighbourhoods. -/
def T_h_4_native_overlap_ratio_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt) (i j : ι)
    (a b : H3JointVertexV5 (D × MPt)) (A B : H3FibreWindowV5)
    (q : H3ModQ) (Q : OpModSec → OpModSec) (J : H3ModQ → ℂ),
    let Y := O p.1
    IsHoloAtlas 5 Y.UY Y.OY Y.phiY →
    IsSkyChartCompatible Y.OY Y.phiY (Y.Q p.2) →
    H3AngularDomainsAtV4 Y p.2 →
    (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
      AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) →
    OpIsLocallyStandardModuleAtV2 Y p.2 →
    f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
      (f1ContactSymplect (Y.phiY i j) (Y.cY i j)) →
    H3FibreWindowFitsV5 O p i a A → H3FibreWindowFitsV5 O p j b B →
    q ∈ A.V → h3FibreMoveV5 Y i j q ∈ B.V →
    let χ := h3FibreMoveV5 Y i j
    let Ξ := f1ContactSymplect (Y.phiY i j) (Y.cY i j)
    let ψ := fun P => a.up p (Y.phiOp i j (b.down p P))
    ∀ (Vt Vs : Set H3ModQ) (rs : ℝ), IsOpen Vt → q ∈ Vt → IsOpen Vs → χ q ∈ Vs → 0 < rs →
    (∀ u ∈ Vt, ((u 0,u 1), (1 : ℂ)) ∈ opModDomOv Y p.2 i j ∧ J u ≠ 0) →
    (∀ w ∈ h1SymbolCone Vt, opModPrincipal 0 (Q opModGen0) w.1 w.2 = J ![w.1.1,w.1.2]) →
    (∀ u ∈ Vt, ∀ Z : Set H3ModQ, IsOpen Z → χ u ∈ Z → Z ⊆ Vs →
      ∀ s : ℝ, 0 < s → s ≤ rs →
        (∃ W : Set F1PhasePt, IsOpen W ∧ f1IsConic W ∧ W ⊆ Y.OOp i j ∧
          a.f p (h1ChosenStraighteningAxisV1 u 1) ∈ W ∧ MapsTo Ξ W (b.f p '' h3Tube Z s s)) ∧
        ∃ V : Set H3ModQ, IsOpen V ∧ u ∈ V ∧ h4IsOpModSemiOn (h3Tube Z s s)
          (h1SymbolCone Z) (h1SymbolCone V) h4GermStdModAct h4GermStdModAct ψ Q) →
    H3FibreGermRatioV5 Y p.2 i j A B q Q J

end ProjectiveTwistorEinsteinGerms.Cards
end
