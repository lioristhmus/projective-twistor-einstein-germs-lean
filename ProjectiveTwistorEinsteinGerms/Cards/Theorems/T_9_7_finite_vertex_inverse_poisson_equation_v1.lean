module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- At a fixed target point, the finite action along the actual inverse
has the negative target Hamiltonian in its scalar transport equation. -/
def T_9_7_finite_vertex_inverse_poisson_equation_v1 : Prop :=
  ∀ (N : ℕ) (Φ I : ℂ × F1PhasePt → F1PhasePt) (H : ℂ × F1PhasePt → ℂ)
    (P : F1PhasePt → ℂ) (q : F1PhasePt),
    let V := fun x : ℂ × F1PhasePt => fderiv ℂ Φ x (1,0)
    let X := fun x : ℂ × F1PhasePt =>
      let d := fderiv ℂ H x
      ((fun i : Fin 3 => d (0,0,Pi.single i 1)),(fun i : Fin 3 => -d (0,Pi.single i 1,0)))
    let A := fun x : ℂ × F1PhasePt => P (I x)
    Φ (0,q) = q → I (0,q) = q →
    AnalyticAt ℂ Φ (0,q) → AnalyticAt ℂ I (0,q) → AnalyticAt ℂ H (0,q) → AnalyticAt ℂ P q →
    (∀ᶠ x in 𝓝 ((0 : ℂ),q), I (x.1,Φ x) = x.2) →
    (∀ᶠ x in 𝓝 ((0 : ℂ),q), Φ (x.1,I x) = x.2) →
    (∀ᶠ w in 𝓝 q, ∀ i : Fin 3,
      jetTrunc N (fun ε => ε * (V (ε,w)).1 i) =
        jetTrunc N (fun ε => ε * (X (ε,Φ (ε,w))).1 i) ∧
      jetTrunc N (fun ε => ε * (V (ε,w)).2 i) =
        jetTrunc N (fun ε => ε * (X (ε,Φ (ε,w))).2 i)) →
    AnalyticAt ℂ A (0,q) ∧ A (0,q) = P q ∧
      jetTrunc N (fun ε => ε * deriv (fun a => A (a,q)) ε) =
        jetTrunc N (fun ε => ε * f1Poisson (fun w => -H (ε,w)) (fun w => A (ε,w)) q)

end ProjectiveTwistorEinsteinGerms.Cards

end
