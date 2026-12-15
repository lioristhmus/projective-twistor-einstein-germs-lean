module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Metric
open scoped Topology BigOperators

/-- The finite fundamental unit of an oriented F.6 edge is related to the
same old finite edge by the normalized F.7 unit. The three relative
coordinate tests follow from the equal absolute phase actions and the
fixed inverse reference. The same unit intertwines all analytic orders. -/
def T_9_7_analytic_old_edge_normalized_equivalence_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (R_a : ℝ) (Ω : Set E) (μ : E) (U V : Set F1PhasePt)
    (r s : F1ZSym → F1ZSym) (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (φ : ℂ → E → ℤ → F1ZSym → F1ZSym) (B : ℂ → E → F1ZSym)
    (E_cl : ℂ → E → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (A : ℂ → F1PhasePt → F1PhasePt) (X : F1JetSym N),
    let b := fun n d y p => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => B a μ d y p) 0
    let U_an := f4FiniteFundUnit N b
    let W := f4FiniteEquivUnit N U_an X
    let old := f1FiniteOverlapMap N r X
    0 < R_a → μ ∈ Ω →
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    f1IsLocalOpMap V U r R →
    (∀ l : Fin 3, f1ZIsAnalytic 0 V (s (f1ZCoordY l))) →
    (∀ l : Fin 3, f1ZEqOn U (r (s (f1ZCoordY l))) (f1ZCoordY l)) →
    f4IsEdgeTransportMap R_a Ω V U r φ B E_cl →
    f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) U (fun a => B a μ) →
    (∀ a ∈ Metric.ball (0 : ℂ) R_a,
      f1ZEqOn U (f1ZAdjoint 1 (B a μ)) (f1ZSmul (-1) (B a μ))) →
    (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ q ∈ U, ∀ f : F1PhasePt → ℂ, E_cl a μ f q = f (A a q)) →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X)) → f1JetInIdeal N U X →
    f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X) →
    (∀ (Q : F1ZSym), f1ZIsAnalytic 0 V Q → ∀ q ∈ U,
      f1JetPrincipal N 0 (old 0 (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero)) q =
        jetTrunc N (fun a => f1Principal 0 Q (A a q))) →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W)) ∧
    f1JetIsNormalizedUnit N U W ∧ f1JetIsUnitary N 0 U W ∧
    (f1JetEqOn N U (f1JetProd N 0 N W (f1JetExp N X)) U_an) ∧
    (f1JetEqOn N U (f1JetProd N N 0 (f1JetExp N (f1JetNeg N X)) (f1JetAdjoint N 0 W))
      (f1JetAdjoint N N U_an)) ∧
    ∀ m Q, f1ZIsAnalytic m V Q →
      f1JetEqOn N U (f4ParamJet N 0 (fun a => φ a μ m Q))
        (f1JetAd N 0 m W (f1JetAdjoint N 0 W) (old m (f1JetOfCoeffs N fun n =>
          if n = 0 then Q else f1ZZero)))

end ProjectiveTwistorEinsteinGerms.Cards

end
