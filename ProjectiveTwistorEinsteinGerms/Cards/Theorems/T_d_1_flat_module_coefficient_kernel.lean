module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A surjection with flat codomain has no extra kernel on reduction modulo a coefficient
ideal. The intersection formula expresses injectivity of the reduced kernel in the
reduced source module. -/
def T_d_1_flat_module_coefficient_kernel : Prop :=
  ∀ {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    (_ : Function.Surjective f) (_ : Module.Flat A N) (m : Ideal A),
    LinearMap.ker f ⊓ m • (⊤ : Submodule A M) = m • LinearMap.ker f

end ProjectiveTwistorEinsteinGerms.Cards
