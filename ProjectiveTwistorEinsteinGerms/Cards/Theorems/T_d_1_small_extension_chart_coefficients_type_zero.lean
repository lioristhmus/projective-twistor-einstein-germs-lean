module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_chart_extension
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

/-- Tensoring an Artin coefficient reduction with a chart ring preserves its kernel and
surjectivity, commutes with central restriction, and preserves the small-extension
annihilation equation. The thickened chart ring is free over the source coefficient ring. -/
def T_d_1_small_extension_chart_coefficients_type_zero : Prop :=
  ∀ {K A A' B : Type} [Field K] [CommRing A] [CommRing A'] [CommRing B]
    [Algebra K A] [Algebra K A'] [Algebra K B] (residue : A →ₐ[K] K) (reduce : A' →ₐ[K] A),
    Function.Surjective reduce →
    (Function.Injective ((LinearMap.ker reduce.toLinearMap).subtype.rTensor B) ∧
      Function.Exact ((LinearMap.ker reduce.toLinearMap).subtype.rTensor B)
        (Algebra.TensorProduct.map reduce (AlgHom.id K B)) ∧
      Function.Surjective (Algebra.TensorProduct.map reduce (AlgHom.id K B))) ∧
    (∀ x : A' ⊗[K] B,
      d1_chart_augmentation residue (Algebra.TensorProduct.map reduce (AlgHom.id K B) x) =
        d1_chart_augmentation (residue.comp reduce) x) ∧
    ((∀ a b : A', residue (reduce a) = 0 → reduce b = 0 → a * b = 0) →
      ∀ x y : A' ⊗[K] B,
        d1_chart_augmentation (residue.comp reduce) x = 0 →
        Algebra.TensorProduct.map reduce (AlgHom.id K B) y = 0 → x * y = 0) ∧
    Module.Free A' (A' ⊗[K] B)

end ProjectiveTwistorEinsteinGerms.Cards
