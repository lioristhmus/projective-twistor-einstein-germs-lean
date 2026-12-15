module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- At a finite contact square, equality of the two composite point-map
jets on the common spatial germ gives equality of both homogeneous phase
composites, including the moving multiplier and momentum. -/
def T_9_7_finite_contact_phase_square_v1 : Prop :=
  ∀ (N : ℕ) (A B : Bool → ℂ → P9Pt → P9Pt) (c d : Bool → ℂ → P9Pt → ℂ)
    (q : F1PhasePt), q ∈ f1ConicSector →
    let z := f1PhaseToContact q
    let C := fun k ε => B k ε ∘ A k ε
    (∀ k : Bool,
      let w := A k 0 z
      AnalyticAt ℂ (fun p : ℂ × P9Pt => A k p.1 p.2) (0, z) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => c k p.1 p.2) (0, z) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => B k p.1 p.2) (0, w) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => d k p.1 p.2) (0, w) ∧
      c k 0 z ≠ 0 ∧ d k 0 w ≠ 0 ∧
      (∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (A k ε z) (fderiv ℂ (A k ε) z v)) =
        jetTrunc N (fun ε => c k ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) ∧
      (∀ᶠ y in 𝓝 w, ∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (B k ε y) (fderiv ℂ (B k ε) y v)) =
        jetTrunc N (fun ε => d k ε y) * algebraMap ℂ (JetAlgebra N) (k5Alpha y v))) →
    (∀ᶠ y in 𝓝 z,
      jetTruncVec N (fun ε => C false ε y) = jetTruncVec N (fun ε => C true ε y)) →
    let Ψ := fun k ε =>
      f1ContactSymplect (B k ε) (d k ε) (f1ContactSymplect (A k ε) (c k ε) q)
    (∀ i : Fin 3, jetTrunc N (fun ε => (Ψ false ε).1 i) = jetTrunc N (fun ε => (Ψ true ε).1 i)) ∧
    (∀ i : Fin 3, jetTrunc N (fun ε => (Ψ false ε).2 i) = jetTrunc N (fun ε => (Ψ true ε).2 i))

end ProjectiveTwistorEinsteinGerms.Cards

end
