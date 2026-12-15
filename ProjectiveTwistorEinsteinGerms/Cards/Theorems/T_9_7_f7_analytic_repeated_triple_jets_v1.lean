module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

/-- The same analytic descent has identity triple unit jets on each
repeated-index case, using the actual inverse comparisons. -/
def T_9_7_f7_analytic_repeated_triple_jets_v1 : Prop :=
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
    (∀ i j l, IsOpen (O3 i j l) ∧ f1IsConic (O3 i j l) ∧ O3 i j l ⊆ O i j) →
    (∀ i a m P, φ i i a μ m P = P) →
    ∀ i j l, i = j ∨ j = l ∨ i = l →
      f1JetEqOn N (O3 i j l) (f4ParamJet N 0 (fun a => C i j l a μ)) (f1JetOne N)

end ProjectiveTwistorEinsteinGerms.Cards

end
