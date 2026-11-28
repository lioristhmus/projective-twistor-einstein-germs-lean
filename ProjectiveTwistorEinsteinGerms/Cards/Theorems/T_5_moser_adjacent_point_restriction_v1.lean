module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Adjacent-stage restriction of log-flow point maps, moving-point evaluation,
corrected point residues, and moving scalar graph jet congruence (Section 5,
`MoserShared15` part 2). -/
def T_5_moser_adjacent_point_restriction_v1 : Prop :=
  (∀ (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (z : P9Pt),
    ((generationLogAction N h)^[N + 1]) f z = 0) ∧
  (∀ (n : ℕ) (h h' : ℕ → P9Pt → ℂ) {U : Set P9Pt}, IsOpen U →
    (∀ w ∈ U, ∀ k ≤ n, h k w = h' k w) →
    ∀ (i j : K5Chart) (z : P9Pt), k5Transition i j z ∈ U → ∀ (d : Fin 5),
      restriction n (generationPointFromLog (n + 1) h i j z d) =
        generationPointFromLog n h' i j z d) ∧
  (∀ (N : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (d : Fin 5),
    residue N (generationPointFromLog N h i j z d) = k5Transition i j z d) ∧
  (∀ (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (g : P9Pt → Fin 5 → JetAlgebra n)
    {U : Set P9Pt}, IsOpen U →
    (∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U) →
    (∀ d, JetHolomorphicOn n (fun z => g z d) U) →
    (∀ z ∈ U, ∀ d, restriction n (f z d) = g z d) →
    ∀ (W : Fin 5 → JetAlgebra (n + 1)), stagePointJetBody (n + 1) W ∈ U →
      (fun d => restriction n (stagePointJetEval (n + 1) f W d)) =
        stagePointJetEval n g (fun d => restriction n (W d))) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ (n : ℕ) (b : GenerationParam k), b ∈ a.base →
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ (E.stage (n + 1) b).overlap i j → ∀ (d : Fin 5),
      restriction n ((E.stage (n + 1) b).point i j z d) = (E.stage n b).point i j z d) ∧
  (∀ (n : ℕ) (a : JetAlgebra (n + 1)), residue n (restriction n a) = residue (n + 1) a) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ (N : ℕ) (b : GenerationParam k), b ∈ a.base →
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ (E.stage N b).overlap i j → ∀ (d : Fin 5),
      residue N ((E.stage N b).point i j z d) = k5Transition i j z d) ∧
  (∀ (H : ℂ × K5Dir → ℂ) {w : ℂ × K5Dir}, AnalyticAt ℂ H w →
    AnalyticAt ℂ (fun u : ℂ × K5Dir => k5Jet1 (fun p => H (u.1, p)) u.2) w) ∧
  (∀ (n : ℕ) (F G : ℂ × K5Dir → ℂ) (Y W : ℂ → K5Dir),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ W 0 →
    AnalyticAt ℂ F (0, Y 0) → AnalyticAt ℂ G (0, Y 0) →
    jetTruncVec n Y = jetTruncVec n W →
    (∀ᶠ p in 𝓝 (Y 0), jetTrunc n (fun ε => F (ε, p)) = jetTrunc n (fun ε => G (ε, p))) →
    jetTruncVec n (fun ε => k5Jet1 (fun p => F (ε, p)) (Y ε)) =
      jetTruncVec n (fun ε => k5Jet1 (fun p => G (ε, p)) (W ε)))

end ProjectiveTwistorEinsteinGerms.Cards
