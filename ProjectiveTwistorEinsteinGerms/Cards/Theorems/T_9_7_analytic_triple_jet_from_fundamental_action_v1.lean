module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

/-- On a common analytic triple overlap, a normalized order-zero
representative of the actual finite fundamental product is exactly the
Taylor jet of the same F.6 analytic triple unit. -/
def T_9_7_analytic_triple_jet_from_fundamental_action_v1 : Prop :=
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
    ∀ (i j l : ι) (W : Set F1PhasePt),
      let M := O3_par j l i
      let V := O l i
      let V' := O_par l i
      let b := fun i j n d y p =>
        ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => B i j a μ d y p) 0
      let A := fun i j => f4FiniteFundUnit N (b i j)
      let C_fund := f1JetProd N ((N : ℤ)+N) N
        (f1JetProd N N N (A i j) (f1JetExtend N (r i j) (A j l))) (f1JetAdjoint N N (A i l))
      IsOpen W → f1IsConic W →
      IsOpen M → f1IsConic M → IsOpen V → f1IsConic V → IsOpen V' → f1IsConic V' →
      W ⊆ f1ConicSector → M ⊆ f1ConicSector →
      W ⊆ O3 i j l → W ⊆ O_par i j → W ⊆ O_par i l → M ⊆ O_par j l → V ⊆ V' →
      (∀ i j, f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R) (O_par i j) (fun a => B i j a μ) ∧
        ∀ a ∈ Metric.ball (0 : ℂ) R,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B i j a μ)) (f1ZSmul (-1) (B i j a μ))) →
      ∀ (E_ij E_jl E_il : (F1PhasePt → ℂ) → F1PhasePt → ℂ),
        f1IsLocalOpMap M W (r i j) E_ij → f1IsLocalOpMap V M (r j l) E_jl →
        f1IsLocalOpMap V' W (r i l) E_il →
        (∀ P, f1ZIsAnalytic 0 V' P → f1ZEqOn W (r i j (r j l P)) (r i l P)) →
        ∀ K : F1JetSym N,
          (∀ n ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N n K)) →
          f1JetIsNormalizedUnit N W K → f1JetEqOn N W C_fund K →
          f1JetEqOn N W (f4ParamJet N 0 (fun a => C i j l a μ)) K

end ProjectiveTwistorEinsteinGerms.Cards

end
