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

/-- Transport the original cone coordinates to actual returned
coordinates. The numerical product law forces one simultaneous
rescaling, even when the pair operators are available only as germs. -/
def T_h_4_mixed_fibre_scaling_v6 : Prop :=
  ∀ {D ι α : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt)
    (Z : α → Set F1QuadricPt) (label : α → ι) (N : α → H3JointVertexV5 (D × MPt))
    (A : α → H3FibreWindowV5) (q : α → F1QuadricPt → H3ModQ)
    (J : α → α → H3ModQ → ℂ),
    let Y := O p.1
    let x := p.2
    let U := fun i => f1SkyConeSet ∩ Z i
    f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
      (opClassicalSymbolMap Y.phiY Y.cY) →
    OpIsLocallyStandardModuleAtV2 Y x →
    (∀ i j k (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d i →
      AtlasInChart Y.OY d j → AtlasInChart Y.OY d k →
      f1ContactToPhase (atlasCoord Y.phiY d i) t ∈ Y.O3Op i j k) →
    (∀ i, H3FibreWindowFitsV5 O p (label i) (N i) (A i) ∧
      IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ i, ContinuousOn (q i) (U i)) →
    (∀ i j, ∀ z ∈ U i ∩ U j, h3FibreMoveV5 Y (label i) (label j) (q i z) = q j z) →
    (∀ i j, ∀ z ∈ U i ∩ U j, ∃ Q,
      H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z) Q (J i j) ∧
      ∀ R, IsOpen R → q j z ∈ R → ∀ v, opModIsAnalytic 0 (h1SymbolCone R) v →
        opModPrincipal 0 (Q v) (q i z 0,q i z 1) 1 =
          opModPrincipal 0 v (q j z 0,q j z 1) 1 * J i j (q i z)) →
    (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, J i j (q i z) * J j k (q j z) = J i k (q i z)) →
    let c := fun i j z => h3FibreRatioV5 Y x (label i) (label j) (A i) (A j) (J i j) (q i z)
    let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * c i j z = b j
    ∀ o, ∀ r : ℂ, r ≠ 0 → ∃ b : α → ℂ, b o = r ∧ (∀ i, b i ≠ 0) ∧ solves b ∧
      (∀ f, solves f → ∀ i, f i = (f o / r) * b i) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
        H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z) Q' (J i j) →
        let u := q i z
        let w := h3FibreMoveV5 Y (label i) (label j) u
        ∀ T S : Set H3ModQ, IsOpen T → u ∈ T → IsOpen S → w ∈ S →
          ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ T ∩ (A i).V ∧
            IsOpen W ∧ w ∈ W ∧ W ⊆ S ∩ (A j).V ∧
            let Wi := h1SymbolCone X
            let Wj := h1SymbolCone W
            OpModOvPair Y x (label i) (label j) Wj Wi ∧
            OpModOvPair Y x (label j) (label i) Wi Wj ∧
            (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
            ∀ d v, opModIsAnalytic d Wj v →
              opModEqOn Wi
                (opModSmul (b i) ((A i).read (Y.tauMod x (label i) (label j) ((A j).back v))))
                (Q' (opModSmul (b j) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
