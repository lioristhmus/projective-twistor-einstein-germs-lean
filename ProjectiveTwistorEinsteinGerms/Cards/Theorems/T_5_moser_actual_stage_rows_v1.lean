module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude Set
open scoped Topology

/-- Native chart regularity, the flat northern central germ, and the true moving
angle conormal law for the generated normalized graph of this stage. -/
def T_5_moser_actual_stage_rows_v1 : Prop :=
  ∀ {N : ℕ} (P : GenerationPresentation) (C : GenerationStage N) (_stage : IsFiniteContactStage C)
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
    (∀ x ∈ ball (0 : MPt) δ, ∀ σ p, p ∈ p1p1ChartDomain R →
      AnalyticAt ℂ (F σ) (0, x, trialDirection p)) ∧
    (∀ p ∈ p1p1ChartDomain R, ∀ᶠ y in 𝓝 (0 : MPt), F (false, false) (0, y, trialDirection p) =
      y (0, 0) + p.1 * y (1, 0) + p.2 * y (0, 1) + p.1 * p.2 * y (1, 1)) ∧
    ∀ x ∈ ball (0 : MPt) δ, ∀ σ τ, P.independent σ.swap τ.swap → ∀ p ∈ p1p1Overlap R σ τ,
      ∃ (z : P9Pt) (a : ℂ → ℂ × ℂ) (c : JetAlgebra N), (z 2, z 4) = p ∧
        z ∈ k5Overlap σ.swap τ.swap ∧ AnalyticAt ℂ a 0 ∧ a 0 = p1p1Coord σ τ p ∧
        a 0 ∈ p1p1ChartDomain R ∧ residue N c = k5Multiplier σ.swap τ.swap z ∧
        ∀ l : Index,
          jetTrunc N (fun e => fderiv ℂ (fun y => F τ (e, y, ![(a e).1, (a e).2])) x (Pi.single l 1)) =
            c * jetTrunc N (fun e => fderiv ℂ (fun y => F σ (e, y, ![p.1, p.2])) x (Pi.single l 1))

end ProjectiveTwistorEinsteinGerms.Cards
