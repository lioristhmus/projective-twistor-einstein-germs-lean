module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_chart_extension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

/-- The positive coefficient ideal is extended from the coefficient ring. -/
def T_d_1_artin_chart_augmentation_kernel : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (residue : A →ₐ[ℂ] ℂ),
    RingHom.ker (d1_chart_augmentation (B := B) residue).toRingHom =
      Ideal.map (algebraMap A (A ⊗[ℂ] B)) (RingHom.ker residue.toRingHom)

end ProjectiveTwistorEinsteinGerms.Cards
