module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_auxiliary_normal_tractor

/-!
# Normal Standard-Tractor Prolongation Definitions (Section 5, Prop 5.4, eqs. (30')–(30''))

Pure definition card (zero proof terms) for the normal tractor prolongation operators of
Proposition 5.4 (manuscript L974–996):
* `normalHessian`: covariant Hessian `∇_a ∇_b σ = ∂_a ∂_b σ - Γ^m_{ab} ∂_m σ`;
* `normalTraceFreeHessianSchouten`: `(∇²σ + P σ)_0 = ∇_a ∇_b σ + P_{ab} σ - ((Δσ + J_g σ)/4) g_{ab}`;
* `normalProlongationRho`: bottom slot `ρ = -(Δσ + J_g σ)/4`;
* `normalProlongationI`: canonical prolongation `I_σ = (σ, ∇σ, -(Δσ + J_g σ)/4)`;
* `normalProlongationLambda`: Einstein constant functional `λ_σ = -3 (2 σ ρ + g(∇σ, ∇σ))`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators

/-- The covariant Hessian `∇_a ∇_b σ = ∂_a ∂_b σ - Γ^m_{ab} ∂_m σ` of a scalar field `σ`. -/
def normalHessian (g : MetricField) (σ : Point → ℂ) (x : Point) (a b : Index) : ℂ :=
  coordPartial a (coordPartial b σ) x -
    ∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * coordPartial m σ x

/-- The trace-free Hessian-Schouten tensor `(∇²σ + P σ)_0 = ∇_a ∇_b σ + P_{ab} σ - ((Δσ + J_g σ)/4) g_{ab}`. -/
def normalTraceFreeHessianSchouten (g : MetricField) (σ : Point → ℂ) (x : Point) (a b : Index) : ℂ :=
  normalHessian g σ x a b + normalSchouten g x a b * σ x -
    ((normalLaplacian g σ x + normalSchoutenTrace g x * σ x) / 4) * g x a b

/-- The bottom slot `ρ = -(Δσ + J_g σ) / 4` of the canonical prolongation (eq. (30')). -/
def normalProlongationRho (g : MetricField) (σ : Point → ℂ) (x : Point) : ℂ :=
  -(normalLaplacian g σ x + normalSchoutenTrace g x * σ x) / 4

/-- The canonical normal tractor prolongation `I_σ = (σ, ∇σ, -(Δσ + J_g σ)/4)` (eq. (30')). -/
def normalProlongationI (g : MetricField) (σ : Point → ℂ) (x : Point) : Fin 6 → ℂ :=
  trVec (σ x) (normalGradient g σ x) (normalProlongationRho g σ x)

/-- The Einstein constant functional `λ_σ = -3 (2 σ ρ + g(μ, μ))` (eq. (30')). -/
def normalProlongationLambda (g : MetricField) (σ : Point → ℂ) (x : Point) : ℂ :=
  -3 * (2 * σ x * normalProlongationRho g σ x +
    metricPair (g x) (normalGradient g σ x) (normalGradient g σ x))

end ProjectiveTwistorEinsteinGerms.Cards

end
