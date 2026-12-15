module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- The same actual contact vertex yields the joint inverse and a unitary
finite fundamental unit on one cone. Its skew logarithm and principal action
use the same negative Liouville clock. -/
def T_9_7_finite_vertex_unitary_pullback_v1 : Prop :=
  ∀ (N : ℕ) (U : Set P9Pt) (Z : ℂ → P9Pt → P9Pt) (c : ℂ → P9Pt → ℂ),
    let Φ := fun ε => f1ContactSymplect (Z ε) (c ε)
    IsOpen U →
    (∀ z ∈ U,
      AnalyticAt ℂ (fun x : ℂ × P9Pt => Z x.1 x.2) (0,z) ∧
      AnalyticAt ℂ (fun x : ℂ × P9Pt => c x.1 x.2) (0,z) ∧
      Z 0 =ᶠ[𝓝 z] id ∧ c 0 z = 1) →
    (∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q ∈ U →
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (0,q) ∧
      ∀ v : F1PhasePt,
        jetTrunc N (fun ε => ∑ i : Fin 3, (Φ ε q).2 i * (fderiv ℂ (Φ ε) q v).1 i) =
          algebraMap ℂ (JetAlgebra N) (∑ i : Fin 3, q.2 i * v.1 i)) →
    ∀ z ∈ U,
      ∃ I : ℂ × P9Pt → P9Pt,
        let Ψ := fun ε => f1ContactSymplect (fun w => I (ε,w)) (fun w => (c ε (I (ε,w)))⁻¹)
        let F := fun x : ℂ × F1PhasePt => Φ x.1 x.2
        let H := fun x : ℂ × F1PhasePt =>
          let w := Ψ x.1 x.2
          ∑ r : Fin 3, (Φ x.1 w).2 r * (fderiv ℂ F (x.1,w) (1,0)).1 r
        let b := fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H (a,w)) r))
        let V := f4FiniteFundUnit N b
        ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
          (∀ᶠ x in 𝓝 ((0 : ℂ),q), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x in 𝓝 ((0 : ℂ),q), Φ x.1 (Ψ x.1 x.2) = x.2) ∧
          ∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ f1ConicSector → q ∈ W →
            ∃ r > 0, ∃ O : Set F1PhasePt,
              IsOpen O ∧ f1IsConic O ∧ q ∈ O ∧ O ⊆ W ∧
              (∀ a ∈ ball (0 : ℂ) r, MapsTo (Ψ a) O W) ∧
              AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ O) ∧
              AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ x.1 x.2) (ball (0 : ℂ) r ×ˢ O) ∧
              (∀ a ∈ ball (0 : ℂ) r, ∀ w ∈ O, Ψ a (Φ a w) = w ∧ Φ a (Ψ a w) = w) ∧
              (∀ w ∈ O, Φ 0 w = w ∧ Ψ 0 w = w) ∧
              AnalyticOnNhd ℂ H (ball (0 : ℂ) r ×ˢ O) ∧
              (∀ a ∈ ball (0 : ℂ) r, f1IsHomog 1 O (fun w => H (a,w))) ∧
              (∀ k ≤ N, f1ZIsAnalytic N O (f1JetCoeff N k V)) ∧
              f1JetIsUnitary N N O V ∧
              (∃ L : F1JetSym N,
                (∀ k ≤ N, f1ZIsAnalytic 1 O (f1JetCoeff N k L)) ∧
                f1JetInIdeal N O L ∧
                f1JetEqOn N O (f1JetAdjoint N 1 L) (f1JetNeg N L) ∧
                f1JetEqOn N O (f1JetExp N L) V) ∧
              (∀ P : F1ZSym, f1ZIsAnalytic 0 W P → ∀ w ∈ O,
                f1JetPrincipal N 0
                  (f1JetAd N N 0 V (f1JetAdjoint N N V)
                    (f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero)) w =
                  jetTrunc N (fun ε => f1Principal 0 P (Ψ ε w)))

end ProjectiveTwistorEinsteinGerms.Cards

end
