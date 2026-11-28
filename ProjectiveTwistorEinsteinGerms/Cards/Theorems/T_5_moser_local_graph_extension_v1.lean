module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set FixedTangent
open scoped Topology

/-- Local all-directions graph extension on two nested finite contact atlases
with retained independent logarithms (Section 5, `LocalTrialAllDirectionsStep`
= `LocalGraphExtensionOnGivenAtlases`, 1-line equivalent to
`FT14LocalGraphExtensionSpec`). -/
def T_5_moser_local_graph_extension_v1 : Prop :=
  ∀ (P : GenerationPresentation)
    (_orient : ∀ i j : K5Chart, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (n : ℕ) (B : GenerationStage n) (C : GenerationStage (n + 1))
    (_lowerStage : IsFiniteContactStage B) (_stage : IsFiniteContactStage C)
    (_nested : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (_newPoint : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z)
    (_oldPoint : ∀ i j, P.independent i j → ∀ z ∈ B.overlap i j,
      B.point i j z = generationPointFromLog n (B.logCoeff i j) i j z)
    (_logs : ∀ i j, P.independent i j → ∀ z ∈ C.overlap j i, ∀ t ≤ n, C.logCoeff i j t z = B.logCoeff i j t z)
    (_holLogs : ∀ i j, P.independent i j → ∀ m < n + 1, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (_flatB : ∀ i j z, z ∈ B.overlap i j → stagePointJetBody n (B.point i j z) = k5Transition i j z),
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧
      ∀ r R : ℝ, 1 < r → r < R → R ≤ R₀ →
        ∀ U : Set MPt, IsOpen U → U ⊆ ball (0 : MPt) δ →
        ∀ f : SpatialFiniteScalarFamily n,
          (∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
            (U ×ˢ finiteScalarDirectionDomain R)) →
          (∀ x ∈ U, IsNormalizedFiniteScalarFamilyOn B (fun i => f i x) x R) →
          (∀ x ∈ U, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
            jetTruncVec n (fun ε => finiteTrialScalarImage B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p)) =
            jetTruncVec n (fun ε => finiteTrialScalarTarget B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p))) →
          ∃ f' : SpatialFiniteScalarFamily (n + 1),
            (∀ i, JetHolomorphicOn (n + 1) (fun y : MPt × K5Dir => f' i y.1 y.2)
              (U ×ˢ finiteScalarDirectionDomain r)) ∧
            ∀ x ∈ U,
              IsNormalizedFiniteScalarFamilyOn C (fun i => f' i x) x r ∧
              (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
                f' (false, false) x q = jetCoeffLift n (f (false, false) x q)) ∧
              (∀ i q, restriction n (f' i x q) = f i x q) ∧
              ∀ σ τ p, p ∈ p1p1Overlap r σ τ →
                jetTruncVec (n + 1) (fun ε => finiteTrialScalarImage C
                  (finiteTrialScalarOfLower (fun i => f' i x)) σ.swap τ.swap (ε, trialDirection p)) =
                jetTruncVec (n + 1) (fun ε => finiteTrialScalarTarget C
                  (finiteTrialScalarOfLower (fun i => f' i x)) σ.swap τ.swap (ε, trialDirection p))

end ProjectiveTwistorEinsteinGerms.Cards
