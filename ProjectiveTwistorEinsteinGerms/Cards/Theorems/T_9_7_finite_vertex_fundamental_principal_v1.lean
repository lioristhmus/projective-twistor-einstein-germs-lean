module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set
open scoped Topology

/-- A scalar family satisfying the finite Hamiltonian transport equation
has the same jet as the degree-zero symbol of the actual finite
fundamental unit. Its generator uses the fixed skew section on each
retained Hamiltonian coefficient. -/
def T_9_7_finite_vertex_fundamental_principal_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (ρ : ℝ)
    (K A : ℂ × F1PhasePt → ℂ) (P0 : F1ZSym),
    let b := fun r => f1OfDrop 1 (f1SkewLift (fun q => ampTaylorCoeff (fun a => K (a,q)) r))
    let T := f4FiniteFundUnit N b
    0 < ρ → IsOpen U → f1IsConic U →
    AnalyticOnNhd ℂ K (ball (0 : ℂ) ρ ×ˢ U) → AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ ×ˢ U) →
    (∀ a ∈ ball (0 : ℂ) ρ, f1IsHomog 1 U (fun q => K (a,q))) →
    f1ZIsAnalytic 0 U P0 → (∀ q ∈ U, A (0,q) = f1Principal 0 P0 q) →
    (∀ q ∈ U,
      jetTrunc N (fun ε => ε * deriv (fun a => A (a,q)) ε) =
        jetTrunc N (fun ε => ε * f1Poisson (fun z => K (ε,z)) (fun z => A (ε,z)) q)) →
    ∀ q ∈ U,
      f1JetPrincipal N 0
        (f1JetAd N N 0 T (f1JetAdjoint N N T)
          (f1JetOfCoeffs N (fun r => if r = 0 then P0 else f1ZZero))) q =
        jetTrunc N (fun ε => A (ε,q))

end ProjectiveTwistorEinsteinGerms.Cards

end
