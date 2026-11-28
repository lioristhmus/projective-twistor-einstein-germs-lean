module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

/-- Reversal of the full five-coordinate finite graph identity on the inverse
overlap of a finite contact stage (Section 5, `FiniteGraphReversalLaw` /
`FiniteGraphReversal`). -/
def T_5_moser_graph_reversal_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (_st : IsFiniteContactStage C)
    (σ τ : P1P1Chart) (S K : ℂ × K5Dir → P9Pt) (q : K5Dir),
    let i := σ.swap
    let j := τ.swap
    let T := finitePointPolynomial C i j
    let U := finitePointPolynomial C j i
    let A := fun z : ℂ × K5Dir => T (z.1, S z)
    let Q := fun z : ℂ × K5Dir => k5GraphQ (A z)
    let v := Q (0, q)
    let B := fun t => U (t, K (t, v))
    AnalyticAt ℂ S (0, q) → AnalyticAt ℂ K (0, v) → S (0, q) ∈ C.overlap i j →
    (∀ t b, k5GraphQ (S (t, b)) = b) →
    (σ.1 ≠ τ.1 → q 0 ≠ 0) → (σ.2 ≠ τ.2 → q 1 ≠ 0) →
    (∀ᶠ b in 𝓝 q, Q (0, b) 0 = p1FactorCoord σ.1 τ.1 (b 0) ∧
      Q (0, b) 1 = p1FactorCoord σ.2 τ.2 (b 1)) →
    (∀ᶠ b in 𝓝 q, jetTruncVec N (fun t => A (t, b)) = jetTruncVec N (fun t => K (t, Q (t, b)))) →
    jetTruncVec N B = jetTruncVec N (fun t => S (t, k5GraphQ (B t)))

end ProjectiveTwistorEinsteinGerms.Cards
