module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped BigOperators Topology

/-- Separate a finite phase tangent by its symplectic pairings with the
moving images of fixed tests under an analytically invertible differential. -/
def T_9_7_finite_liouville_separation_v1 : Prop :=
  ∀ (N : ℕ) (D : ℂ → F1PhasePt) (L R : ℂ → F1PhasePt →L[ℂ] F1PhasePt),
    let ω := fun (u v : F1PhasePt) => ∑ i : Fin 3, (u.2 i * v.1 i - v.2 i * u.1 i)
    AnalyticAt ℂ D 0 →
    AnalyticAt ℂ L 0 → AnalyticAt ℂ R 0 →
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ v : F1PhasePt, L ε (R ε v) = v) →
    (∀ v : F1PhasePt, jetTrunc N (fun ε => ω (D ε) (L ε v)) = 0) →
    ∀ i : Fin 3, jetTrunc N (fun ε => (D ε).1 i) = 0 ∧
      jetTrunc N (fun ε => (D ε).2 i) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
