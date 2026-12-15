module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct BigOperators

noncomputable section

variable {A κ : Type} [CommRing A] [Algebra ℂ A]

/-- A coefficient coordinate of a section or germ tensored with the Artin algebra. -/
def d1_tensorCoordinate (b : Module.Basis κ ℂ A) (k : κ) (B : Type)
    [CommRing B] [Algebra ℂ B] : A ⊗[ℂ] B →ₗ[ℂ] B :=
  (TensorProduct.lid ℂ B).toLinearMap.comp ((b.coord k).rTensor B)

variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]

theorem d1_tensorCoordinate_tmul (b : Module.Basis κ ℂ A) (k : κ) (a : A) (v : B) :
    d1_tensorCoordinate b k B (a ⊗ₜ[ℂ] v) = b.repr a k • v := rfl

theorem d1_tensorCoordinate_map (b : Module.Basis κ ℂ A) (k : κ) (f : B →ₐ[ℂ] C)
    (x : A ⊗[ℂ] B) :
    d1_tensorCoordinate b k C (Algebra.TensorProduct.map (AlgHom.id A A) f x) =
      f (d1_tensorCoordinate b k B x) := by
  refine x.inductionOn (fun a v => ?_) (fun x y hx hy => ?_)
  · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      d1_tensorCoordinate_tmul, map_smul]
  · simp only [map_add, hx, hy]

theorem d1_tensorCoordinate_sum [Fintype κ] (b : Module.Basis κ ℂ A) (x : A ⊗[ℂ] B) :
    (∑ k, b k ⊗ₜ[ℂ] d1_tensorCoordinate b k B x) = x := by
  refine x.inductionOn (fun a v => ?_) (fun x y hx hy => ?_)
  · simp only [d1_tensorCoordinate_tmul, TensorProduct.tmul_smul]
    exact (TensorProduct.sum_tmul (R := ℂ) Finset.univ (fun k => b.repr a k • b k) v).symm.trans
      (congrArg (fun m : A => m ⊗ₜ[ℂ] v) (b.sum_repr a))
  · simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

end

end ProjectiveTwistorEinsteinGerms.Cards
