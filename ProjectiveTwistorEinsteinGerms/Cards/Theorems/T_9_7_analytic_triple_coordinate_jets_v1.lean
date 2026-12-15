module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

/-- The actual analytic triple unit has normalized unitary jets, and its
adjoint action on the base coordinate operators is the jet of the
analytic three-edge action. The test is pulled back by the actual
reverse direct edge, so the direct forward action recovers the same
base coordinate at every parameter in the disk. -/
def T_9_7_analytic_triple_coordinate_jets_v1 : Prop :=
  ∀ (ι E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (R : ℝ) (Ω : Set E) (μ : E) (U : ι → Set F1PhasePt)
    (O_par O : ι → ι → Set F1PhasePt)
    (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (r : ι → ι → F1ZSym → F1ZSym)
    (φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym)
    (B : ι → ι → ℂ → E → F1ZSym) (C : ι → ι → ι → ℂ → E → F1ZSym)
    (E_cl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
    μ ∈ Ω → (∀ i, IsOpen (U i) ∧ f1IsConic (U i)) →
    (∀ i j l, O3 i j l ⊆ O i l) →
    f4IsAnalyticRelativeDescent R Ω U O_par O O3_par O3 O4 r φ B C E_cl →
    ∀ i j l, let C_N := f4ParamJet N 0 (fun a => C i j l a μ)
      (∀ n ≤ N, f1ZIsAnalytic 0 (O3 i j l) (f1JetCoeff N n C_N)) ∧
      f1JetIsNormalizedUnit N (O3 i j l) C_N ∧ f1JetIsUnitary N 0 (O3 i j l) C_N ∧
      ∀ s : Fin 3,
        let Y := f1ZCoordY s
        let Y_N := f1JetOfCoeffs N fun n => if n = 0 then Y else f1ZZero
        f1JetEqOn N (O3 i j l)
          (f4ParamJet N 0 (fun a => φ i j a μ 0 (φ j l a μ 0 (φ l i a μ 0 Y))))
          (f1JetAd N 0 0 C_N (f1JetAdjoint N 0 C_N) Y_N)

end ProjectiveTwistorEinsteinGerms.Cards

end
