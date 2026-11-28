module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_sky_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude Set
open scoped Topology

/-- The inverse metric read from the northern graph of the current stage
annihilates the spatial covector of every native direction through order N.
The spatial restriction is uniform over the entire four-chart sky.
Matches `GeneratedStageNullSky` and `FT14GeneratedStageNullSkySpec`. -/
def T_5_moser_generated_stage_null_sky_v1 : Prop :=
  ∀ {N : ℕ} (P : GenerationPresentation)
    (_oriented : ∀ i j : K5Chart, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (C : GenerationStage N) (_stage : IsFiniteContactStage C)
    (R δ : ℝ) (_big : 1 < R) (_pos : 0 < δ)
    (_flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (_logs : ∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (_point : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z)
    (_hol : ∀ i, JetHolomorphicOn N (fun y : MPt × K5Dir => C.graph i y.1 y.2)
      (ball (0 : MPt) δ ×ˢ finiteScalarDirectionDomain R))
    (_norm : ∀ x ∈ ball (0 : MPt) δ, IsNormalizedFiniteScalarFamilyOn C (fun i => C.graph i x) x R)
    (_fits : ∀ x ∈ ball (0 : MPt) δ, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      let A := finiteTrialScalarOfLower (fun i => C.graph i x)
      jetTruncVec N (fun e => finiteTrialScalarImage C A σ.swap τ.swap (e, trialDirection p)) =
        jetTruncVec N (fun e => finiteTrialScalarTarget C A σ.swap τ.swap (e, trialDirection p))),
    let F := fun (σ : P1P1Chart) (z : ℂ × (MPt × K5Dir)) => jetLift N (C.graph σ.swap z.2.1 z.2.2) z.1
    let f := fun e x q => jetLift N (C.graph (false, false) x q) e
    let G := fun e x => (trialMetricOfGraph f e x)⁻¹
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ x ∈ ball (0 : MPt) d, ∀ σ p, p ∈ p1p1ChartDomain R →
      nativeSkyQuadratic N F G x σ p = 0

end ProjectiveTwistorEinsteinGerms.Cards
