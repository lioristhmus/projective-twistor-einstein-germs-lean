module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Near the marked plaque a single nonstationary coordinate of a
holomorphic family determines the affine time holomorphically on an
open neighbourhood in the ray parameters and coordinate together. -/
def T_4_3_plaque_transverse_time : Prop :=
  ∀ (y₀ : Fin 5 → ℂ) (H : (Fin 5 → ℂ) × ℂ → ℂ),
    ContDiffAt ℂ 1 H (y₀,0) → deriv (fun t : ℂ => H (y₀,t)) 0 ≠ 0 →
    ∃ e : OpenPartialHomeomorph ((Fin 5 → ℂ) × ℂ) ((Fin 5 → ℂ) × ℂ),
      (y₀,0) ∈ e.source ∧ (∀ u, e u = (u.1,H u)) ∧
      ContDiffAt ℂ 1 e.symm (y₀,H (y₀,0)) ∧
      ∀ᶠ w in 𝓝 (y₀,H (y₀,0)), (e.symm w).1 = w.1 ∧ H (w.1,(e.symm w).2) = w.2

end ProjectiveTwistorEinsteinGerms.Cards

