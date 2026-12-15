module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

/-- The same nonsingular finite incidence equations determine the amplitude
jet of an actual moving point. The two analytic representatives of the
equations may differ above the compared order. -/
def T_9_7_finite_incidence_jet_uniqueness_v1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ℕ) (F G : ℂ × (ι → ℂ) → ι → ℂ)
    (X Y : ℂ → ι → ℂ) (x : ι → ℂ) (D : (ι → ℂ) ≃L[ℂ] (ι → ℂ)),
    AnalyticAt ℂ F (0, x) → AnalyticAt ℂ G (0, x) →
    HasFDerivAt (fun y => F (0, y)) (D : (ι → ℂ) →L[ℂ] (ι → ℂ)) x →
    AnalyticAt ℂ X 0 → AnalyticAt ℂ Y 0 → X 0 = x → Y 0 = x →
    (∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => F (ε, y)) = jetTruncVec N (fun ε => G (ε, y))) →
    jetTruncVec N (fun ε => F (ε, X ε)) = jetTruncVec N (fun ε => G (ε, Y ε)) →
    jetTruncVec N X = jetTruncVec N Y

end ProjectiveTwistorEinsteinGerms.Cards

end
