module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_physical_affine_cauchy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Two physical affine solutions give the actual solutions in the
stored clock and density frame, once the native graph is identified. -/
def T_5_3_clocked_affine_optical_solution : Prop :=
  ∀ (S M : ℂ → Fin 2 → Fin 2 → ℂ) (time density : ℂ → ℂ) (m u a b : ℂ),
    (AnalyticAt ℂ M (time u)) →
    ((matDeriv 1 M (time u)).det ≠ 0) →
    (opticalPotential M (time u) = 0) →
    (S =ᶠ[𝓝 u] M ∘ time) →
    (AnalyticAt ℂ time u) →
    (AnalyticAt ℂ density u) →
    (density u ≠ 0) →
    (m ≠ 0) →
    (∀ᶠ s in 𝓝 u, HasDerivAt time ((m * (density s)^2)⁻¹) s) →
    (let y := fun s => density s * (a + b * time s)
    HasDerivAt y (deriv y u) u ∧ HasDerivAt (deriv y) (-(opticalPotential S u * y u)) u)

end ProjectiveTwistorEinsteinGerms.Cards
