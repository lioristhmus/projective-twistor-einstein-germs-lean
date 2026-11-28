module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Scalar residue uniqueness, four-evaluation compatibility, and restriction of
finite scalar evaluation and stage scalar actions (Section 5, `MoserShared15` part 3). -/
def T_5_moser_scalar_residue_v1 : Prop :=
  (∀ R : ℝ, IsOpen (finiteScalarDirectionDomain R)) ∧
  (∀ (σ τ : P1P1Chart) (z : P9Pt), z ∈ k5Overlap σ.swap τ.swap →
    let w := k5Transition σ.swap τ.swap z
    let p := (z 2, z 4)
    (w 2, w 4) = p1p1Coord σ τ p ∧
    p1p1Mult 1 1 σ τ p * k5GraphU w = k5GraphU z) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (x : MPt) (R : ℝ), 1 < R →
    (∀ i j, ∀ z ∈ C.overlap i j, stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt C σ τ x p) →
    IsP1P1Cocycle0 1 1 R (finiteScalarResidue C x)) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (x : MPt) (R : ℝ),
    (∀ σ : P1P1Chart, JetHolomorphicOn N (C.graph σ.swap x) (finiteScalarDirectionDomain R)) →
    IsP1P1Cochain0 R (finiteScalarResidue C x)) ∧
  (∀ {M N : ℕ} (C : GenerationStage M) (B : GenerationStage N) (x : MPt) (R : ℝ), 1 < R →
    (∀ σ : P1P1Chart, JetHolomorphicOn M (C.graph σ.swap x) (finiteScalarDirectionDomain R)) →
    (∀ σ : P1P1Chart, JetHolomorphicOn N (B.graph σ.swap x) (finiteScalarDirectionDomain R)) →
    (∀ i j, ∀ z ∈ C.overlap i j, stagePointJetBody M (C.point i j z) = k5Transition i j z) →
    (∀ i j, ∀ z ∈ B.overlap i j, stagePointJetBody N (B.point i j z) = k5Transition i j z) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt C σ τ x p) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt B σ τ x p) →
    generationEvaluation (fun q => residue M (C.graph (false, false) x q)) = x →
    generationEvaluation (fun q => residue N (B.graph (false, false) x q)) = x →
    ∀ σ p, p ∈ p1p1ChartDomain R → finiteScalarResidue C x σ p = finiteScalarResidue B x σ p) ∧
  (∀ (n : ℕ) (f : K5Dir → JetAlgebra (n + 1)),
    (fun i => restriction n (finiteScalarFourEvaluation f i)) =
      finiteScalarFourEvaluation (fun q => restriction n (f q))) ∧
  (∀ (N : ℕ) (f : K5Dir → JetAlgebra N),
    (fun i => residue N (finiteScalarFourEvaluation f i)) =
      generationEvaluation (fun q => residue N (f q))) ∧
  (∀ {N : ℕ} (f : K5Dir → JetAlgebra N) {U : Set K5Dir},
    IsOpen U → JetHolomorphicOn N f U → ∀ q ∈ U,
      AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, q)) ∧
  (∀ (n : ℕ) (f : K5Dir → JetAlgebra (n + 1)) {U : Set K5Dir},
    IsOpen U → JetHolomorphicOn (n + 1) f U → ∀ (α β : JetAlgebra (n + 1)),
      ![residue (n + 1) α, residue (n + 1) β] ∈ U →
      restriction n (finiteScalarEval f α β) =
        finiteScalarEval (fun q => restriction n (f q)) (restriction n α) (restriction n β)) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ (n : ℕ) (b : GenerationParam k), b ∈ a.base →
    ∀ (σ τ : P1P1Chart) (x : MPt) (p : ℂ × ℂ) {U V : Set K5Dir},
      IsOpen U → IsOpen V →
      let C := E.stage (n + 1) b
      let B := E.stage n b
      let i := σ.swap
      let j := τ.swap
      let Z := finiteFixedGraphPoint C i x p
      let W := stagePointJetEval (n + 1) (C.point i j) Z
      let f := fun s u => restriction n (C.graph s x u)
      let Z' := jetTruncVec n (fun ε => k5Jet1 (fun u => jetLift n (f i u) ε) ![p.1, p.2])
      let W' := stagePointJetEval n (B.point i j) Z'
      ![p.1, p.2] ∈ U →
      ![residue (n + 1) (W 2), residue (n + 1) (W 4)] ∈ V →
      JetHolomorphicOn (n + 1) (C.graph i x) U →
      JetHolomorphicOn (n + 1) (C.graph j x) V →
      FiniteScalarGraphActionAt C σ τ x p →
      stagePointJetBody n Z' ∈ B.overlap i j ∧
        finiteScalarEval (f j) (W' 2) (W' 4) = W' 0 + W' 2 * W' 1)

end ProjectiveTwistorEinsteinGerms.Cards
