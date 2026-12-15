module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Joint representatives of an indexed collection of holomorphic germs on a
common ball. Local representatives need only agree as germs in each fibre. -/
def T_4_1_common_parameter_germ_gluing_v1 : Prop :=
  ∀ {k : ℕ} {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Ω : Set (GenerationParam k)}
    (g : GenerationParam k → X → ι → ℂ),
    (∀ p ∈ Ω, ∃ F : GenerationParam k × X → ι → ℂ,
      (∀ᶠ s in 𝓝 (p,(0 : X)), ∀ i, AnalyticAt ℂ (fun z => F z i) s) ∧
      (∀ᶠ q in 𝓝 p, q ∈ Ω ∧ (fun x => F (q,x)) =ᶠ[𝓝 (0 : X)] g q)) →
    ∀ K, IsCompact K → K ⊆ Ω →
    ∃ (U : Set (GenerationParam k)) (r : ℝ) (G : GenerationParam k × X → ι → ℂ),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ 0 < r ∧
      (∀ i, AnalyticOnNhd ℂ (fun z => G z i) (U ×ˢ ball (0 : X) r)) ∧
      ∀ p ∈ U, (fun x => G (p,x)) =ᶠ[𝓝 (0 : X)] g p

end ProjectiveTwistorEinsteinGerms.Cards
end
