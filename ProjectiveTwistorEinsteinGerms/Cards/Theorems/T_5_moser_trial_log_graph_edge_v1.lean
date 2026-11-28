module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set FixedTangent
open scoped Topology

/-- On an independent log-flow edge of a finite trial contact stage, the scalar
graph equation on a direction neighborhood recovers all five graph coordinates
through order `N` (Section 5, `TrialLogGraphEdge` / `FiveCoordinatesOfTrialLog`). -/
def T_5_moser_trial_log_graph_edge_v1 : Prop :=
  ∀ {N : ℕ} (C : GenerationStage N) (_st : IsFiniteContactStage C)
    (σ τ : P1P1Chart) (U : Set P9Pt) (_op : IsOpen U)
    (_hol : ∀ m < N, ∀ y ∈ U, AnalyticAt ℂ (C.logCoeff σ.swap τ.swap (m + 1)) y)
    (_pointLaw : ∀ y ∈ C.overlap σ.swap τ.swap, C.point σ.swap τ.swap y =
      generationPointFromLog N (C.logCoeff σ.swap τ.swap) σ.swap τ.swap y)
    (F K : ℂ × K5Dir → ℂ) (q : K5Dir),
    let S := fun u : ℂ × K5Dir => k5Jet1 (fun b => F (u.1, b)) u.2
    let T := finitePointPolynomial C σ.swap τ.swap
    let G := fun u : ℂ × K5Dir => T (u.1, S u)
    AnalyticAt ℂ F (0, q) → S (0, q) ∈ C.overlap σ.swap τ.swap → S (0, q) ∈ k5Overlap σ.swap τ.swap →
    k5Transition σ.swap τ.swap (S (0, q)) ∈ U → AnalyticAt ℂ K (0, k5GraphQ (G (0, q))) →
    (∀ᶠ b in 𝓝 q, jetTrunc N (fun t => K (t, k5GraphQ (G (t, b)))) = jetTrunc N (fun t => k5GraphU (G (t, b)))) →
    jetTruncVec N (fun t => G (t, q)) = jetTruncVec N (fun t => k5Jet1 (fun b => K (t, b)) (k5GraphQ (G (t, q))))

end ProjectiveTwistorEinsteinGerms.Cards
