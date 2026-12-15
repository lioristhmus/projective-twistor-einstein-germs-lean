module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped BigOperators Topology

/-- A finite Liouville path has the actual moving-point Hamiltonian
velocity through the differentiated amplitude order. The Hamiltonian
is transported to the target chart by the same analytic inverse. -/
def T_9_7_finite_hamiltonian_velocity_v1 : Prop :=
  ∀ (N : ℕ) (Φ I : ℂ × F1PhasePt → F1PhasePt) (q : F1PhasePt),
    let θ := fun (x v : F1PhasePt) => ∑ i : Fin 3, x.2 i * v.1 i
    let Hsrc := fun x : ℂ × F1PhasePt => θ (Φ x) (fderiv ℂ Φ x (1, 0))
    let H := fun x : ℂ × F1PhasePt => Hsrc (x.1, I x)
    let V := fun ε : ℂ => fderiv ℂ Φ (ε, q) (1, 0)
    let X := fun ε : ℂ =>
      let u := fderiv ℂ H (ε, Φ (ε, q))
      ((fun i : Fin 3 => u (0, 0, Pi.single i 1)),
       (fun i : Fin 3 => -u (0, Pi.single i 1, 0)))
    AnalyticAt ℂ Φ (0, q) → AnalyticAt ℂ I (0, Φ (0, q)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), (fun w => I (ε, Φ (ε, w))) =ᶠ[𝓝 q] id) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), (fun w => Φ (ε, I (ε, w))) =ᶠ[𝓝 (Φ (ε, q))] id) →
    (∀ᶠ r in 𝓝 q, ∀ v : F1PhasePt,
      jetTrunc (N + 1) (fun ε => θ (Φ (ε, r)) (fderiv ℂ Φ (ε, r) (0, v))) =
        algebraMap ℂ (JetAlgebra (N + 1)) (θ r v)) →
    AnalyticAt ℂ H (0, Φ (0, q)) ∧
    ∀ i : Fin 3,
      jetTrunc N (fun ε => (V ε).1 i) = jetTrunc N (fun ε => (X ε).1 i) ∧
      jetTrunc N (fun ε => (V ε).2 i) = jetTrunc N (fun ε => (X ε).2 i)

end ProjectiveTwistorEinsteinGerms.Cards

end
