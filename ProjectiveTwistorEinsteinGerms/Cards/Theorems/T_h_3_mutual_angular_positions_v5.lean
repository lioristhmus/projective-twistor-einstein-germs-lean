module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

/-- Transport along the very same sky angle. The normalized point of
the second cone and its (nonzero) scaling are read from the original
contact multiplier on the overlap. -/
def T_h_3_mutual_angular_positions_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (i j : ι)
    (a b : H3JointVertexV5 (D × MPt)) (p : D × MPt) (v w : H3ModQ),
    let X := O p.1
    let α := X.modPatch i
    let β := X.modPatch j
    let g := f1ContactSymplect (X.phiY i j) (X.cY i j)
    let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
    let x := a.f p (ax v)
    let y := b.f p (ax w)
    let scale := (b.r p (g x)).2 0
    IsHoloAtlas 5 X.UY X.OY X.phiY →
    IsHoloContact X.UY X.OY X.phiY X.alphaY X.cY →
    IsSkyChartCompatible X.OY X.phiY (X.Q p.2) →
    (∀ d : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart X.OY d i →
      AtlasInChart X.OY d j → f1ContactToPhase (atlasCoord X.phiY d i) t ∈ X.OOp i j) →
    H3VertexRealizesV5 O i a → H3VertexRealizesV5 O j b →
    p ∈ a.W → p ∈ b.W → v ∈ a.V → w ∈ b.V →
    ((v 0,v 1), (1 : ℂ)) ∈ X.modDom p.2 i →
    ((w 0,w 1), (1 : ℂ)) ∈ X.modDom p.2 j →
    P1P1Same α.1 α.2 (v 0,v 1) β.1 β.2 (w 0,w 1) →
    ((v 0,v 1), (1 : ℂ)) ∈ opModDomOv X p.2 i j ∧
    ax v ∈ h3Tube a.V a.z a.θ ∧ ax w ∈ h3Tube b.V b.z b.θ ∧
    x ∈ X.OOp i j ∩ a.old ∧ y ∈ b.old ∧ scale ≠ 0 ∧
    g x = (y.1,scale • y.2) ∧ g x ∈ b.old ∧
    b.r p (g x) = ((ax w).1,scale • (ax w).2)

end ProjectiveTwistorEinsteinGerms.Cards
end
