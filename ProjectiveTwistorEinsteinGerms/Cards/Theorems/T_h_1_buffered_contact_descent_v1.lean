module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology Matrix

/-- For a fixed finite contact refinement, the fibrewise separated atlas
gives relative separation as soon as its transitions continue over the
closures of the fixed link windows. The same continuation supplies open
multiple domains and the degree minus one torsor throughout the family. -/
def T_h_1_buffered_contact_descent_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type}
    (param : Set (H1PassiveParameterV1 k)) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (U : ι → Set P9Pt) (L : ι → ι → Set P9Pt),
    let F := H1PassiveParameterV1 k
    let X := fun s : F => O s.1 s.2
    let C := fun s => opToCalibratedAffine (X s)
    let H := h1RelativeContactOverlapV1 param C
    let T := fun i j => {z : F × F1PhasePt | z.2 ∈ f1ConicSector ∧
        (z.1,f1PhaseToContact z.2) ∈ H i j}
    IsOpen param → (∀ i, IsOpen (U i)) → (∀ i j, IsOpen (L i j)) →
    (∀ s ∈ param, let B := X s
      IsHoloAtlas 5 B.UY B.OY B.phiY ∧ B.UY = U ∧
      (∀ i j, B.OY i j = {z ∈ U i | z ∈ L i j ∧ B.phiY i j z ∈ U j}) ∧
      (∀ i j, B.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.OY i j}) ∧
      ∀ i j, B.u1Torsor i j = f1UnitOfNeg1 (fun q =>
        B.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * B.u1Shift i j (f1PhaseToContact q))) →
    (∀ i j, let D := param ×ˢ closure (L i j)
      AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).phiY i j z.2) D ∧
      AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).cY i j z.2) D ∧
      AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).u1Shift i j z.2) D) →
    (∀ i j, IsOpen (H i j)) ∧
    (∀ i j l m, IsOpen (H i j ∩ H i l ∩ H i m)) ∧
    (∀ i j, AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).phiY i j z.2) (H i j)) ∧
    (∀ i j, IsOpen (T i j)) ∧
    (∀ i j, ∀ u ∈ T i j, u.1 ∈ param ∧ u.2 ∈ (X u.1).OOp i j) ∧
    (∀ i j s, f1IsConic {q | (s,q) ∈ T i j}) ∧
    (∀ i j, ∀ p ∈ H i j, ∃ t : ℂ, t ≠ 0 ∧ (p.1,f1ContactToPhase p.2 t) ∈ T i j) ∧
    (∀ i j, AnalyticOnNhd ℂ (fun u : F × F1PhasePt =>
      (X u.1).u1Torsor i j (-1) u.2.1 u.2.2) (T i j)) ∧
    ∀ {V E U' C' α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U'] [Fintype C'] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U' C'}
      {l : GenerationParam k → ℂ → ℂ} {sites : Set (H1PassivePointV1 k)}
      (G : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D l O sites),
        G.param = param → IsH1SeparatedAtRetainedIncidenceV1Projective G

end ProjectiveTwistorEinsteinGerms.Cards

end
