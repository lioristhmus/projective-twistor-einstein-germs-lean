module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- In a q-parallel evaluation frame, the ordinary derivative of the evaluated curve of coefficients is its evaluated covariant derivative. -/
def T_4_3_fiber_frame_velocity : Prop :=
  ∀ (e : Fin 6 → ℂ → Fin 6 → ℂ) (f : ℂ → Fin 6 → ℂ)
    (B : Fin 6 → Fin 6 → ℂ) (v : Fin 6 → ℂ) (s : ℂ),
    HasDerivAt f v s → (∀ k, HasDerivAt (e k) (∑ l, B l k • e l s) s) →
    HasDerivAt (fun r => ∑ k, f r k • e k r)
      (∑ l, (v l + ∑ k, B l k * f s k) • e l s) s

end ProjectiveTwistorEinsteinGerms.Cards
