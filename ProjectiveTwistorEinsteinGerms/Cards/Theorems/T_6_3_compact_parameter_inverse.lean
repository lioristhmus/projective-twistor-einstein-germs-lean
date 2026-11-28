module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology
open Set

/-- Internal auxiliary card (§6.3). Invert the same map jointly near a compact embedded center. It is
enough for the derivative in the variables being inverted to be a unit. -/
def T_6_3_compact_parameter_inverse : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [CompleteSpace X] (A : E × X → X) (C : Set (E × X)),
    (IsCompact C) →
    (InjOn (fun z => (z.1,A z)) C) →
    (∀ z ∈ C, AnalyticAt ℂ A z) →
    (∀ z ∈ C, ∃ L : X ≃L[ℂ] X,
      HasFDerivAt (fun x => A (z.1,x)) (L : X →L[ℂ] X) z.2) →
    (let H := fun z : E × X => (z.1,A z);
    ∃ (U V : Set (E × X)) (J : E × X → X),
      IsOpen U ∧ C ⊆ U ∧ IsOpen V ∧ H '' C ⊆ V ∧
      MapsTo (fun z => (z.1,J z)) V U ∧
      (∀ z ∈ U, J (H z) = z.2) ∧
      (∀ z ∈ V, A (z.1,J z) = z.2) ∧ AnalyticOnNhd ℂ J V)

end ProjectiveTwistorEinsteinGerms.Cards
