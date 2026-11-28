module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Normalized finite scalar family properties: stored-to-family embedding,
angular domain helpers, first-jet angles and scalar recovery, overlap action
angles, and four-value equality (Section 5, `MoserShared15` part 4). -/
def T_5_moser_scalar_family_v1 : Prop :=
  (∀ {N : ℕ} (C : GenerationStage N) (x : MPt) (R : ℝ),
    (∀ i, JetHolomorphicOn N (C.graph i x) (finiteScalarDirectionDomain R)) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarGraphActionAt C σ τ x p) →
    finiteScalarFourEvaluation (C.graph (false, false) x) =
      (fun o => algebraMap ℂ (JetAlgebra N) (x o)) →
    IsNormalizedFiniteScalarFamilyOn C (fun i => C.graph i x) x R) ∧
  (∀ {R : ℝ} {p : ℂ × ℂ}, p ∈ p1p1ChartDomain R →
    (![p.1, p.2] : K5Dir) ∈ finiteScalarDirectionDomain R) ∧
  (∀ {R : ℝ} {σ τ : P1P1Chart} {p : ℂ × ℂ}, p ∈ p1p1Overlap R σ τ →
    (![p.1, p.2] : K5Dir) ∈ finiteScalarDirectionDomain R) ∧
  (∀ {N : ℕ} (f : K5Dir → JetAlgebra N) (p : ℂ × ℂ),
    finiteScalarFamilyGraphPoint f p 2 = algebraMap ℂ _ p.1 ∧
      finiteScalarFamilyGraphPoint f p 4 = algebraMap ℂ _ p.2) ∧
  (∀ {N : ℕ} (f : K5Dir → JetAlgebra N) (p : ℂ × ℂ),
    AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, ![p.1, p.2]) →
    let Z := finiteScalarFamilyGraphPoint f p
    Z 0 + Z 2 * Z 1 = f ![p.1, p.2]) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N) (R : ℝ), 1 < R →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    ∀ (σ τ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap R σ τ →
    FiniteScalarFamilyActionAt C f σ τ p →
    let Z := finiteScalarFamilyGraphPoint (f σ.swap) p
    let W := stagePointJetEval N (C.point σ.swap τ.swap) Z
    stagePointJetBody N Z ∈ k5Overlap σ.swap τ.swap ∧
    (stagePointJetBody N Z 2, stagePointJetBody N Z 4) = p ∧
    (residue N (W 2), residue N (W 4)) = p1p1Coord σ τ p ∧
    (![residue N (W 2), residue N (W 4)] : K5Dir) ∈ finiteScalarDirectionDomain R) ∧
  (∀ {N : ℕ} {f g : K5Dir → JetAlgebra N},
    finiteScalarFourEvaluation f = finiteScalarFourEvaluation g →
    ∀ a b : Bool, f ![(if a then 1 else 0), (if b then 1 else 0)] =
      g ![(if a then 1 else 0), (if b then 1 else 0)])

end ProjectiveTwistorEinsteinGerms.Cards
