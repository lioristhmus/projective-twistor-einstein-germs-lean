module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Top-order angle stability, scalar multiplier transfer, and triple residual
telescoping for finite stage point maps (Section 5, `FinitePointTopDifference` ..
`FiniteScalarResidualTelescope`). -/
def T_5_moser_point_top_scalar_v1 : Prop :=
  (∀ (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1))
    (i j : K5Chart) (d : Fin 5), d = 2 ∨ d = 4 → ∀ {U : Set P9Pt}, IsOpen U →
    JetHolomorphicOn (n + 1) (fun z => f z d) U →
    (∀ z ∈ U, residue (n + 1) (f z d) = k5Transition i j z d) →
    ∀ (Z W : Fin 5 → JetAlgebra (n + 1)), stagePointJetBody (n + 1) Z ∈ U →
    (∀ s, restriction n (Z s) = restriction n (W s)) →
    Z 2 = W 2 → Z 4 = W 4 →
    stagePointJetEval (n + 1) f Z d = stagePointJetEval (n + 1) f W d) ∧
  (∀ (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (i j : K5Chart)
    {U : Set P9Pt}, IsOpen U →
    (∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U) →
    (∀ z ∈ U, stagePointJetBody (n + 1) (f z) = k5Transition i j z) →
    ∀ (Z W : Fin 5 → JetAlgebra (n + 1)),
    stagePointJetBody (n + 1) Z ∈ U →
    stagePointJetBody (n + 1) Z ∈ k5Overlap i j →
    (∀ s, restriction n (Z s) = restriction n (W s)) →
    Z 2 = W 2 → Z 4 = W 4 →
    let Y := stagePointJetEval (n + 1) f Z
    let Y' := stagePointJetEval (n + 1) f W
    (Y 0 + Y 2 * Y 1) - (Y' 0 + Y' 2 * Y' 1) =
      algebraMap ℂ (JetAlgebra (n + 1))
          (k5Multiplier i j (stagePointJetBody (n + 1) Z)) *
        ((Z 0 + Z 2 * Z 1) - (W 0 + W 2 * W 1))) ∧
  (∀ (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (i j : K5Chart)
    {U : Set P9Pt}, IsOpen U →
    (∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U) →
    (∀ z ∈ U, stagePointJetBody (n + 1) (f z) = k5Transition i j z) →
    ∀ (Z W : Fin 5 → JetAlgebra (n + 1)) (p : ℂ × ℂ),
    stagePointJetBody (n + 1) Z ∈ U →
    stagePointJetBody (n + 1) Z ∈ k5Overlap i j →
    (∀ s, restriction n (Z s) = restriction n (W s)) →
    (Z 2 = algebraMap ℂ _ p.1 ∧ Z 4 = algebraMap ℂ _ p.2) →
    (W 2 = algebraMap ℂ _ p.1 ∧ W 4 = algebraMap ℂ _ p.2) →
    let Y := stagePointJetEval (n + 1) f Z
    let Y' := stagePointJetEval (n + 1) f W
    (Y 0 + Y 2 * Y 1) - (Y' 0 + Y' 2 * Y' 1) =
      algebraMap ℂ (JetAlgebra (n + 1))
          (k5Multiplier i j (stagePointJetBody (n + 1) Z)) *
        ((Z 0 + Z 2 * Z 1) - (W 0 + W 2 * W 1))) ∧
  (∀ (n : ℕ) (C : GenerationStage (n + 1)), IsFiniteContactStage C →
    ∀ (i j l : K5Chart) (Z W T : Fin 5 → JetAlgebra (n + 1)),
    (∀ z ∈ C.overlap j l, stagePointJetBody (n + 1) (C.point j l z) = k5Transition j l z) →
    stagePointJetBody (n + 1) Z ∈ C.overlap i j →
    stagePointJetBody (n + 1) (stagePointJetEval (n + 1) (C.point i j) Z) ∈ C.overlap j l →
    stagePointJetBody (n + 1) (stagePointJetEval (n + 1) (C.point i j) Z) ∈ k5Overlap j l →
    (∀ d, restriction n (stagePointJetEval (n + 1) (C.point i j) Z d) = restriction n (W d)) →
    stagePointJetEval (n + 1) (C.point i j) Z 2 = W 2 →
    stagePointJetEval (n + 1) (C.point i j) Z 4 = W 4 →
    let B := stagePointJetEval (n + 1) (C.point i j) Z
    let A := stagePointJetEval (n + 1) (C.point i l) Z
    let K := stagePointJetEval (n + 1) (C.point j l) W
    A 2 = K 2 ∧ A 4 = K 4 ∧
    finitePointU A - finitePointU T =
      algebraMap ℂ (JetAlgebra (n + 1)) (k5Multiplier j l (stagePointJetBody (n + 1) B)) *
        (finitePointU B - finitePointU W) + (finitePointU K - finitePointU T))

end ProjectiveTwistorEinsteinGerms.Cards
