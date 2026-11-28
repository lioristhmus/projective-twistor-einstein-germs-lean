module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Invert the same map jointly near a compact embedded center (`compactParameterInverse`). -/
def T_6_2_compact_parameter_inverse : Prop :=
  ∀ {E X : Type}
    [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [CompleteSpace E]
    [NormedAddCommGroup X]
    [NormedSpace ℂ X]
    [FiniteDimensional ℂ X]
    [CompleteSpace X]
    (A : E × X → X)
    (C : Set (E × X))
    (_ : IsCompact C)
    (_ : InjOn (fun z => (z.1,A z)) C)
    (_ : ∀ z ∈ C, AnalyticAt ℂ A z)
    (_ : ∀ z ∈ C, ∃ L : X ≃L[ℂ] X,
      HasFDerivAt (fun x => A (z.1,x)) (L : X →L[ℂ] X) z.2),
    (let H := fun z : E × X => (z.1,A z)
    ∃ (U V : Set (E × X)) (J : E × X → X),
      IsOpen U ∧ C ⊆ U ∧ IsOpen V ∧ H '' C ⊆ V ∧
      MapsTo (fun z => (z.1,J z)) V U ∧
      (∀ z ∈ U, J (H z) = z.2) ∧
      (∀ z ∈ V, A (z.1,J z) = z.2) ∧ AnalyticOnNhd ℂ J V)

end ProjectiveTwistorEinsteinGerms.Cards
