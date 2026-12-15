module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped BigOperators Topology

/-- Finite spatial and mixed exterior derivatives of the pulled-back
Liouville form for a jointly analytic phase family. The mixed derivative
reads the source Hamiltonian with the sign for the convention dθ. -/
def T_9_7_finite_liouville_differentiation_v1 : Prop :=
  ∀ (N : ℕ) (Φ : ℂ × F1PhasePt → F1PhasePt) (q : F1PhasePt),
    let θ := fun (x v : F1PhasePt) => ∑ i : Fin 3, x.2 i * v.1 i
    let ω := fun (u v : F1PhasePt) => θ u v - θ v u
    let J := fun (x : ℂ × F1PhasePt) (v : F1PhasePt) => fderiv ℂ Φ x (0, v)
    let V := fun x : ℂ × F1PhasePt => fderiv ℂ Φ x (1, 0)
    let H := fun x : ℂ × F1PhasePt => θ (Φ x) (V x)
    AnalyticAt ℂ Φ (0, q) →
    (∀ᶠ r in 𝓝 q, ∀ v : F1PhasePt,
      jetTrunc (N + 1) (fun ε => θ (Φ (ε, r)) (J (ε, r) v)) =
        algebraMap ℂ (JetAlgebra (N + 1)) (θ r v)) →
    AnalyticAt ℂ H (0, q) ∧
    ∀ u v : F1PhasePt,
      jetTrunc (N + 1) (fun ε => ω (J (ε, q) u) (J (ε, q) v)) =
        algebraMap ℂ (JetAlgebra (N + 1)) (ω u v) ∧
      jetTrunc N (fun ε => ω (V (ε, q)) (J (ε, q) v)) =
        -jetTrunc N (fun ε => fderiv ℂ H (ε, q) (0, v))

end ProjectiveTwistorEinsteinGerms.Cards

end
