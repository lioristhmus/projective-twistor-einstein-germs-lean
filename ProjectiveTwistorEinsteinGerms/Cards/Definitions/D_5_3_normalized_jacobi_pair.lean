module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Normalized Cauchy solutions of the actual 2-by-2 screen Jacobi system.
V and W are velocities witnessed by complex derivatives of every component. -/
def IsNormalizedScreenJacobiPair (T : ℝ) (R Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Y 0 = 1 ∧ V 0 = 0 ∧ Z 0 = 0 ∧ W 0 = 1 ∧
  ∀ t : ℂ, ‖t‖ < T → ∀ i j,
    HasDerivAt (fun s => Y s i j) (V t i j) t ∧
    HasDerivAt (fun s => V s i j) (-(R t * Y t) i j) t ∧
    HasDerivAt (fun s => Z s i j) (W t i j) t ∧
    HasDerivAt (fun s => W s i j) (-(R t * Z t) i j) t

end ProjectiveTwistorEinsteinGerms.Cards
