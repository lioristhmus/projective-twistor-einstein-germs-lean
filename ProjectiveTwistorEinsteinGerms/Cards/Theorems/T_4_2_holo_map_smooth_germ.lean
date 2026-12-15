module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- Joint complex differentiability near a point gives the derivatives used
by the contact normal sequence, including maps with values in one-forms. -/
def T_4_2_holo_map_smooth_germ : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (q : E → F) (z : E),
    (∀ᶠ y in 𝓝 z, DifferentiableAt ℂ q y) → ∀ n : ℕ, ContDiffAt ℂ n q z
end ProjectiveTwistorEinsteinGerms.Cards
