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

/-- Internal auxiliary card (§6.3). Local inverses of the same forward map glue to one analytic, two-sided
inverse over a neighborhood of its whole compact, embedded central image. -/
def T_6_3_compact_sky_analytic_inverse : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (M : E → F) (K : Set E),
    (IsCompact K) →
    (InjOn M K) →
    (∀ x ∈ K, AnalyticAt ℂ M x) →
    (∀ x ∈ K, ∃ L : E ≃L[ℂ] F, HasFDerivAt M (L : E →L[ℂ] F) x) →
    (∃ (U : Set E) (V : Set F) (G : F → E), IsOpen U ∧ K ⊆ U ∧
    IsOpen V ∧ M '' K ⊆ V ∧ V ⊆ M '' U ∧ MapsTo G V U ∧
    LeftInvOn G M U ∧ RightInvOn G M V ∧ AnalyticOnNhd ℂ G V)

end ProjectiveTwistorEinsteinGerms.Cards
