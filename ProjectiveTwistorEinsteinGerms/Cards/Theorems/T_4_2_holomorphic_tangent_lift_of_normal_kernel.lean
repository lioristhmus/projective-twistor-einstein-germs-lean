module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- In an actual two-dimensional holomorphic parametrization in a five-dimensional
ambient chart, a holomorphic ambient field takes values tangent to the surface
near the marked point exactly when it is the derivative of the parametrization
applied to a local holomorphic tangent field. This is the local kernel statement
for the quotient description of the normal sheaf. -/
def T_4_2_holomorphic_tangent_lift_of_normal_kernel : Prop :=
  ∀ (f v : ℂ × ℂ → Fin 5 → ℂ) (q : ℂ × ℂ),
    AnalyticAt ℂ f q → Function.Injective (fderiv ℂ f q) →
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℂ v z) →
    ((∀ᶠ z in 𝓝 q, v z ∈ LinearMap.range (fderiv ℂ f z).toLinearMap) ↔
     ∃ t : ℂ × ℂ → ℂ × ℂ, ∀ᶠ z in 𝓝 q,
       DifferentiableAt ℂ t z ∧ fderiv ℂ f z (t z) = v z)
end ProjectiveTwistorEinsteinGerms.Cards
