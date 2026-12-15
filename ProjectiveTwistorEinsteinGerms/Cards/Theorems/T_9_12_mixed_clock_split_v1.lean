module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The degree minus one clock equation on the second projective line.
On the overlap of two discs of radius greater than one, a jointly holomorphic
inhomogeneous term has a jointly analytic splitting on the original discs.
For each fixed parameter, any holomorphic splitting agrees with it there.
The competing functions need no parameter regularity. -/
def T_9_12_mixed_clock_split_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (R : ℝ) (F : E × ℂ → ℂ),
    let U := {v : ℂ | ‖v‖ < R}
    let A := {v : ℂ | v ≠ 0 ∧ v ∈ U ∧ v⁻¹ ∈ U}
    IsOpen P → 1 < R → DifferentiableOn ℂ F (P ×ˢ A) →
    ∃ g : Bool → E × ℂ → ℂ,
      (∀ b, AnalyticOnNhd ℂ (g b) (P ×ˢ U)) ∧
      (∀ t ∈ P, ∀ v ∈ A, v⁻¹ * g true (t,v⁻¹) - g false (t,v) = F (t,v)) ∧
      ∀ t ∈ P, ∀ h : Bool → ℂ → ℂ,
        (∀ b, DifferentiableOn ℂ (h b) U) →
        (∀ v ∈ A, v⁻¹ * h true v⁻¹ - h false v = F (t,v)) →
        ∀ b, ∀ v ∈ U, h b v = g b (t,v)

end ProjectiveTwistorEinsteinGerms.Cards
