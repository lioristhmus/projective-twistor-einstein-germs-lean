module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_flat_scalar_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Amplitude Filter
open scoped Topology

/-- Central sky flatness of generated §5 transitions, physical readback,
raw amplitude-zero overlap germ, and the flat reference scalar family
(Section 5, `GeneratedCentralSky` .. `GeneratedFlatScalarFamily`). -/
def T_5_moser_generated_central_sky_v1 : Prop :=
  (∀ {k : ℕ} {a : GenerationInput k} {P : GenerationPresentation} {C : GenerationStages k},
    IsSec5SourceExecution P a C →
    ∀ (N : ℕ) (p : GenerationParam k), p ∈ a.base →
    ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z → ∀ (q : Fin 5),
      (C N p).point i j z q = algebraMap ℂ _ (k5Transition i j z q)) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ {N : ℕ} {p : GenerationParam k}, p ∈ a.base →
    ∀ {D : GenerationDomains} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow},
      L.toRawSourceOpticalLift = (E.readout N p).lift →
      IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) D L A (E.readout N p) →
      ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
      let z' := k5Transition i j z
      let w := L.chartToPhysical 0 i z
      let w' := L.chartToPhysical 0 j z'
      let τ := hitTransition (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius P.physicalChart
      let O := fun c d : K5Chart => hitOverlap (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius
        (P.physicalChart c) (P.physicalChart d)
      w ∈ canonChart A.chartRadius (P.physicalChart i) ∧ w' ∈ canonChart A.chartRadius (P.physicalChart j) ∧
      τ i j w = w' ∧ (AtlasSame O τ (i, w) (j, w') ↔ w ∈ O i j)) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ (N : ℕ) (p : GenerationParam k), p ∈ a.base →
    ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
      let ψ := fun x : P9Pt => match (E.readout N p).lift.raw 0 with
        | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j x
      ψ =ᶠ[𝓝 z] k5Transition i j) ∧
  (∀ (i : K5Chart) (x : MPt) (q : K5Dir),
    let a := x (p1Hat i.2, p1Hat i.1)
    let b := x (p1Other i.2, p1Hat i.1)
    let c := x (p1Hat i.2, p1Other i.1)
    let d := x (p1Other i.2, p1Other i.1)
    k5Jet1 (sourceFlatScalar i x) q = ![a + q 1 * c, b + q 1 * d, q 0, -(c + q 0 * d), q 1]) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ (N : ℕ) (p : GenerationParam k), p ∈ a.base →
    ∀ (i j : K5Chart) (q : K5Dir), CompactModelSkyOverlap i j ![0, 0, q 0, 0, q 1] →
      let ψ := fun x : P9Pt => match (E.readout N p).lift.raw 0 with
        | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j x
      (∀ x, generationEvaluation (sourceFlatScalar (false, false) x) = x) ∧
      ∀ᶠ u : MPt × K5Dir in 𝓝 (0, q),
        let z := ψ (k5Jet1 (sourceFlatScalar i u.1) u.2)
        z = k5Jet1 (sourceFlatScalar j u.1) (k5GraphQ z))

end ProjectiveTwistorEinsteinGerms.Cards
