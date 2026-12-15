module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology Matrix

/-- The native conic domains form open families, including the quadruple
domains. Around an actual lifted edge, choose a common parameter window
and a single open cone in the old phase coordinates. -/
def T_h_1_relative_actual_cones_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} (A : Set (H1PassiveParameterV1 k))
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι),
    let F := H1PassiveParameterV1 k
    let X := fun s : F => O s.1 s.2
    let H := h1RelativeContactOverlapV1 A (fun s => opToCalibratedAffine (X s))
    let J := fun i j => {z : F × F1PhasePt | z.1 ∈ A ∧ z.2 ∈ (X z.1).OOp i j}
    let P := fun i j (z : F × F1PhasePt) =>
      f1ContactSymplect ((X z.1).phiY i j) ((X z.1).cY i j) z.2
    (∀ s ∈ A, let Q := X s
      IsHoloAtlas 5 Q.UY Q.OY Q.phiY ∧
      IsHoloContact Q.UY Q.OY Q.phiY Q.alphaY Q.cY ∧
      (∀ i j, Q.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q.OY i j}) ∧
      (∀ i j l, Q.O3Op i j l = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q.OY i j ∧
        Q.phiY i j (f1PhaseToContact q) ∈ Q.OY j l ∧ f1PhaseToContact q ∈ Q.OY i l}) ∧
      ∀ i j l m, Q.O4Op i j l m =
        {q ∈ Q.O3Op i j l | q ∈ Q.O3Op i l m ∧ q ∈ Q.O3Op i j m ∧
          f1ContactSymplect (Q.phiY i j) (Q.cY i j) q ∈ Q.O3Op j l m}) →
    (∀ i j, IsOpen (H i j)) →
    (∀ i j, AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).phiY i j z.2) (H i j)) →
    (∀ i j, AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).cY i j z.2) (H i j)) →
    (∀ i j, IsOpen (J i j) ∧ AnalyticOnNhd ℂ (P i j) (J i j)) ∧
    (∀ i j l, {z : F × F1PhasePt | z.1 ∈ A ∧ z.2 ∈ (X z.1).O3Op i j l} =
      J i j ∩ J i l) ∧
    (∀ i j l m, {z : F × F1PhasePt | z.1 ∈ A ∧ z.2 ∈ (X z.1).O4Op i j l m} =
      J i j ∩ J i l ∩ J i m) ∧
    (∀ i j l m, IsOpen {z : F × F1PhasePt | z.1 ∈ A ∧ z.2 ∈ (X z.1).O4Op i j l m}) ∧
    ∀ i j s q, (s,q) ∈ J i j →
      ∃ (W : Set F) (U : Set F1PhasePt),
        IsOpen W ∧ W ⊆ A ∧ s ∈ W ∧ IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧
        (∀ v ∈ W, U ⊆ (X v).OOp i j ∧ U ⊆ (X v).O3Op i j i ∧ U ⊆ (X v).O3Op i i i) ∧
        AnalyticOnNhd ℂ (P i j) (W ×ˢ U)

end ProjectiveTwistorEinsteinGerms.Cards
end
