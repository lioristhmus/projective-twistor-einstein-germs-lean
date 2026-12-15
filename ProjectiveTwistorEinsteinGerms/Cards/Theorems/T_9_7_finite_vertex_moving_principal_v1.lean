module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped BigOperators

/-- The same finite vertex pullback acts coefficientwise on a moving
order-zero observation. The reference phase and the vertex unit are fixed
while the amplitude coefficients of the input are summed. -/
def T_9_7_finite_vertex_moving_principal_v1 : Prop :=
  ∀ (N : ℕ) (U W : Set F1PhasePt) (Ψ : ℂ → F1PhasePt → F1PhasePt) (V VInv : F1JetSym N),
    let act := f1JetAd N N 0 V VInv
    IsOpen U → f1IsConic U → U ⊆ W →
    (∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k V)) →
    (∀ P : F1ZSym, f1ZIsAnalytic 0 W P → ∀ q ∈ U,
      f1JetPrincipal N 0 (act (f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero)) q =
        jetTrunc N (fun ε => f1Principal 0 P (Ψ ε q))) →
    ∀ (P : ℕ → F1ZSym), (∀ k ≤ N, f1ZIsAnalytic 0 W (P k)) → ∀ q ∈ U,
      f1JetPrincipal N 0 (act (f1JetOfCoeffs N P)) q =
        ∑ l ∈ Finset.range (N+1), parameter N ^ l *
          jetTrunc N (fun ε => f1Principal 0 (P l) (Ψ ε q))

end ProjectiveTwistorEinsteinGerms.Cards

end
