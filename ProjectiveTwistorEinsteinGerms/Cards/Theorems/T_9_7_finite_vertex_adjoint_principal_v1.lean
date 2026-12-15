module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set Filter
open scoped Topology

/-- The adjoint of the same finite vertex unit reads the forward phase,
using the order-zero action of the unit on the smaller parent and the
actual inverse of its classical phase there. -/
def T_9_7_finite_vertex_adjoint_principal_v1 : Prop :=
  ∀ (N : ℕ) (U O : Set F1PhasePt) (r : ℝ)
    (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (V X : F1JetSym N),
    let VAdj := f1JetAdjoint N N V
    let const := fun P => f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
    0 < r → IsOpen U → f1IsConic U → IsOpen O → f1IsConic O → O ⊆ U →
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (ball (0 : ℂ) r ×ˢ O) →
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ x.1 x.2) (ball (0 : ℂ) r ×ˢ O) →
    (∀ w ∈ O, Φ 0 w = w ∧ Ψ 0 w = w) →
    (∀ a ∈ ball (0 : ℂ) r, ∀ w ∈ O, Ψ a (Φ a w) = w) →
    (∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k V)) →
    f1JetIsUnitary N N U V →
    (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k X)) →
    f1JetInIdeal N U X →
    f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X) →
    f1JetEqOn N U (f1JetExp N X) V →
    (∀ P : F1ZSym, f1ZIsAnalytic 0 U P → ∀ w ∈ O,
      f1JetPrincipal N 0 (f1JetAd N N 0 V VAdj (const P)) w =
        jetTrunc N (fun ε => f1Principal 0 P (Ψ ε w))) →
    ∀ P : F1ZSym, f1ZIsAnalytic 0 U P →
      let Q := f1JetAd N N 0 VAdj V (const P)
      (∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k Q)) ∧
      ∀ w ∈ O, f1JetPrincipal N 0 Q w =
        jetTrunc N (fun ε => f1Principal 0 P (Φ ε w))

end ProjectiveTwistorEinsteinGerms.Cards

end
