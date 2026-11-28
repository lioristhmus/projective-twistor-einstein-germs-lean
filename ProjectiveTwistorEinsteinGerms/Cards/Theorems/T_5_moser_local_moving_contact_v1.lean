module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

/-- Finite point polynomial presentation, moving-path inverse, and the local
moving contact law of a single generated logarithm through order `N`
(Section 5, `FinitePointPolynomialPresentation`, `FinitePointInverseAlongPath`,
`MovingContactLawOfSingleLog`). -/
def T_5_moser_local_moving_contact_v1 : Prop :=
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    let Φ := finitePointPolynomial C
    (∀ i j ε z, z ∈ C.overlap i j → AnalyticAt ℂ (Φ i j) (ε, z)) ∧
    (∀ i j z, z ∈ C.overlap i j →
      Φ i j (0, z) ∈ C.overlap j i ∧
      ∀ d, jetTrunc N (fun ε => Φ j i (ε, Φ i j (ε, z)) d) = algebraMap ℂ _ (z d)) ∧
    (∀ i j l z, z ∈ C.overlap i j → Φ i j (0, z) ∈ C.overlap j l →
      z ∈ C.overlap i l ∧ jetTruncVec N (fun ε => Φ j l (ε, Φ i j (ε, z))) =
        jetTruncVec N (fun ε => Φ i l (ε, z)))) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (i j : K5Chart) (Z : ℂ → P9Pt), AnalyticAt ℂ Z 0 → Z 0 ∈ C.overlap i j →
    let T := finitePointPolynomial C i j
    let U := finitePointPolynomial C j i
    jetTruncVec N (fun t => U (t, T (t, Z t))) = jetTruncVec N Z) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (i j : K5Chart) (U : Set P9Pt), IsOpen U →
    ∀ (Z : ℂ → P9Pt), AnalyticAt ℂ Z 0 → Z 0 ∈ C.overlap i j →
    Z 0 ∈ k5Overlap i j → k5Transition i j (Z 0) ∈ U →
    (∀ m < N, ∀ y ∈ U, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y) →
    (∀ y ∈ C.overlap i j, C.point i j y =
      generationPointFromLog N (C.logCoeff i j) i j y) →
    let T := finitePointPolynomial C i j
    let dst := fun (V : ℂ → P9Pt) => jetTrunc N (fun e => k5Alpha (T (e, Z e))
      (fderiv ℂ (fun y => T (e, y)) (Z e) (V e)))
    let c := dst (fun _ => Pi.single 0 1)
    IsUnit c ∧ residue N c = k5Multiplier i j (Z 0) ∧ ∀ (V : ℂ → P9Pt),
      AnalyticAt ℂ V 0 → dst V = c * jetTrunc N (fun t => k5Alpha (Z t) (V t)))

end ProjectiveTwistorEinsteinGerms.Cards
