module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Core finite moving-point evaluation, holomorphy of truncated jets, cocycle
and inverse laws on a finite contact stage (Section 5, `MoserShared15` part 1). -/
def T_5_moser_stage_moving_point_v1 : Prop :=
  (∀ (N : ℕ) (a : JetAlgebra N), jetLift N a 0 = residue N a) ∧
  (∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (N : ℕ) (F : ℂ × X → ℂ) {U : Set X},
    (∀ p ∈ U, AnalyticAt ℂ F (0, p)) →
    JetHolomorphicOn N (fun p => jetTrunc N (fun ε => F (ε, p))) U) ∧
  (∀ (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (Z : Fin 5 → JetAlgebra N),
    stagePointJetBody N (stagePointJetEval N f Z) = stagePointJetBody N (f (stagePointJetBody N Z))) ∧
  (∀ (N : ℕ) {f g : P9Pt → Fin 5 → JetAlgebra N} (Z : Fin 5 → JetAlgebra N),
    f =ᶠ[𝓝 (stagePointJetBody N Z)] g →
    stagePointJetEval N f Z = stagePointJetEval N g Z) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (i j k : K5Chart) (Z : Fin 5 → JetAlgebra N),
      stagePointJetBody N Z ∈ C.overlap i j →
      stagePointJetBody N (stagePointJetEval N (C.point i j) Z) ∈ C.overlap j k →
      stagePointJetBody N Z ∈ C.overlap i k ∧
        stagePointJetEval N (C.point j k) (stagePointJetEval N (C.point i j) Z) =
        stagePointJetEval N (C.point i k) Z) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (i j : K5Chart) (Z : Fin 5 → JetAlgebra N),
      stagePointJetBody N Z ∈ C.overlap i j →
      stagePointJetBody N (stagePointJetEval N (C.point i j) Z) ∈ C.overlap j i ∧
      stagePointJetEval N (C.point j i) (stagePointJetEval N (C.point i j) Z) = Z)

end ProjectiveTwistorEinsteinGerms.Cards
