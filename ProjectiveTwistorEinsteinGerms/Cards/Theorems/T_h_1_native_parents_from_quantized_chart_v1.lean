module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology Matrix

/-- All native corrected inverse windows are produced on actual angular overlaps
of the *same* family. Both lifts are taken at the very same point of the sky. -/
def T_h_1_native_parents_from_quantized_chart_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C : Type} [Fintype ι]
    {D : ConditionedDiagramData k V E U C}
    (Ω : Set (H1PassiveParameterV1 k))
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (K : ι → Set (H1PassivePointV1 k × H3ModQ))
    (σ : ι → P1P1Chart),
    let F := H1PassiveParameterV1 k
    let X := fun s : F => O s.1 s.2
    let H := h1RelativeContactOverlapV1 Ω (fun s => opToCalibratedAffine (X s))
    (∀ s ∈ Ω, let Q := X s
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
    (∀ i, IsCompact (K i)) →
    (∀ i p, p ∈ K i → let Q := X p.1.1
      p.1.1 ∈ Ω ∧ Q.modPatch i = σ i ∧
      IsSkyChartCompatible Q.OY Q.phiY (Q.Q p.1.2) ∧
      AtlasInChart Q.OY (Q.Q p.1.2 (σ i).1 (σ i).2 (p.2 0,p.2 1)) i) →
    (∀ i, ContinuousOn (fun p : H1PassivePointV1 k × H3ModQ =>
      atlasCoord (X p.1.1).phiY ((X p.1.1).Q p.1.2 (σ i).1 (σ i).2 (p.2 0,p.2 1)) i) (K i)) →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (M : Set Z) (u : F → Z)
      (V₀ : ι → Set F1PhasePt) (E₂ : ι → ι → Set F1PhasePt)
      (E₃ : ι → ι → ι → Set F1PhasePt)
      (t : ι → ι → Z → F1ZSym → F1ZSym) (c : ι → ι → ι → Z → F1ZSym),
    IsOpen M → AnalyticOnNhd ℂ u Ω → MapsTo u Ω M →
    (∀ i, IsOpen (V₀ i) ∧ f1IsConic (V₀ i)) →
    (∀ i j, H4JointAnalyticOpTransportV1 M (V₀ j) (E₂ i j) (t i j)) →
    (∀ i j l, f4FamilyIsAnalytic 0 M (E₃ i j l) (c i j l)) →
    (∀ s ∈ Ω, let Q := X s
      (∀ i j, Q.OOp i j ⊆ E₂ i j) ∧ (∀ i j l, Q.O3Op i j l ⊆ E₃ i j l) ∧
      (∀ i j, Q.phiOp i j = t i j (u s)) ∧ ∀ i j l, Q.COp i j l = c i j l (u s)) →
    (∀ i j l m, IsOpen {z : F × F1PhasePt | z.1 ∈ Ω ∧ z.2 ∈ (X z.1).O4Op i j l m}) ∧
    ∃ (n : ℕ) (P : Fin n → H1BufferedOriginalOverlapV1 Ω D O),
      ∀ i j (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ K i →
      let Q := O s.1.1 s.1.2
      let w := p1p1Coord (Q.modPatch i) (Q.modPatch j) (q 0,q 1)
      (s,(![w.1,w.2] : H3ModQ)) ∈ K j →
      ((Q.modPatch i).1 ≠ (Q.modPatch j).1 → q 0 ≠ 0) →
      ((Q.modPatch i).2 ≠ (Q.modPatch j).2 → q 1 ≠ 0) →
      ∃ b, (P b).i = i ∧ (P b).j = j ∧ s.1 ∈ (P b).param ∧
        h1SymbolSkyLift Q s.2 i ((q 0,q 1),1) ∈ (P b).core_i ∧
        h1SymbolSkyLift Q s.2 j (w,1) ∈ (P b).core_j

end ProjectiveTwistorEinsteinGerms.Cards
end
