module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- Restrict an inverse chart over the same base to the actual
marked hyperplane defining a canonical hit. The five-dimensional source
and hit coordinates have two-sided holomorphic inverse germs. -/
def T_4_3_two_sided_ray_slice : Prop :=
  ∀ (c : Bool × Bool) (z₀ : ℂ × ℂ) (r : ℝ)
    (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
    (h : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) (MPt × (ℂ × ℂ))),
    let u₀ := ((0 : MPt),z₀)
    let p := (p1Hat c.1,p1Hat c.2)
    let y₀ := (e u₀).1
    0 < r → u₀ ∈ e.source → u₀ ∈ h.source →
    (∀ u, (e u).2 = u.1 p) → (∀ u, (h u).1 = u.1) →
    ContDiffAt ℂ 1 e u₀ → ContDiffAt ℂ 1 e.symm (e u₀) →
    ContDiffAt ℂ 1 h u₀ → ContDiffAt ℂ 1 h.symm (h u₀) →
    ‖(h u₀).2.1‖ ≤ 1 → ‖(h u₀).2.2‖ ≤ 1 →
    ∃ f f' : (Fin 5 → ℂ) → (Fin 5 → ℂ),
      (∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ f y ∧ f' (f y) = y ∧ f y ∈ canonChart r c ∧
        (hitBase c (f y),hitDir (f y)) = h (e.symm (y,0))) ∧
      (∀ᶠ w in 𝓝 (f y₀), DifferentiableAt ℂ f' w ∧ f (f' w) = w ∧ w ∈ canonChart r c ∧
        e.symm (f' w,0) = h.symm (hitBase c w,hitDir w))

end ProjectiveTwistorEinsteinGerms.Cards
