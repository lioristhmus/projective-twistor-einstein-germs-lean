module

public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace H3SkySup

open Filter Metric
open scoped Topology

/-- A jointly holomorphic family of sky cocycles in a fixed central
trivialization admits sections with any prescribed value in the marked
chart. The solution is holomorphic as a sup-norm valued function. In
particular its restrictions to the sky charts vary jointly and converge
uniformly to the constant sections. -/
def T_4_2_near_trivial_cocycle_v4 : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    (I : Type) (U : I → Opens SkySpinPoint) (d : ℕ)
    (i₀ : I) (x₀ : SkySpinPoint) (_ : x₀ ∈ U i₀)
    (_ : ∀ x, ∃ i, x ∈ U i)
    (G : P → I → I → SkySpinPoint → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)))
    (r M : ℝ), 0 < r → 0 ≤ M →
    (∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
       AnalyticAt ℂ (fun y => G y i j x) p ∧
       ‖G p i j x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖p‖) →
    (∀ p ∈ ball 0 r, ∀ i j a b z, skySpinChart a b z ∈ U i →
      skySpinChart a b z ∈ U j →
        DifferentiableAt ℂ (fun w => G p i j (skySpinChart a b w)) z) →
    (∀ p ∈ ball 0 r, ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ∀ u, G p j k x (G p i j x u) = G p i k x u) →
    ∀ v : Fin d → ℂ, ∃ s : P → H3SkySup U d,
      AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧
      ∀ᶠ p in 𝓝 0, AnalyticAt ℂ s p ∧ ev U d i₀ x₀ (s p) = 0 ∧
        (∀ i j x, x ∈ U i → x ∈ U j →
          G p i j x (v + ev U d i x (s p)) = v + ev U d j x (s p)) ∧
        ∀ i a b z, skySpinChart a b z ∈ U i →
          DifferentiableAt ℂ (fun y : P × (ℂ × ℂ) =>
            v + ev U d i (skySpinChart a b y.2) (s y.1)) (p,z)

end ProjectiveTwistorEinsteinGerms.Cards
