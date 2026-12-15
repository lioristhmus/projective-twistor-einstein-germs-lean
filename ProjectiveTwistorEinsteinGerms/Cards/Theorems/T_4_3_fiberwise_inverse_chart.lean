module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- In a family of phase coordinates over the fixed marked base, a
holomorphic left inverse on the central sky suffices for a full
two-sided inverse that also varies the marked base. -/
def T_4_3_fiberwise_inverse_chart : Prop :=
  ∀ (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (r : (ℂ × ℂ) → ℂ × ℂ) (z₀ : ℂ × ℂ),
    ContDiffAt ℂ 1 D (0,z₀) → DifferentiableAt ℂ r (D (0,z₀)) →
    (∀ᶠ z in 𝓝 z₀, r (D (0,z)) = z) →
    ∃ h : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) (MPt × (ℂ × ℂ)),
      (0,z₀) ∈ h.source ∧ (∀ u, h u = (u.1,D u)) ∧
      ContDiffAt ℂ 1 h.symm (0,D (0,z₀))

end ProjectiveTwistorEinsteinGerms.Cards
