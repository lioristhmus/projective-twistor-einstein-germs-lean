module

public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

noncomputable section

open scoped TensorProduct

variable {K A' B C : Type*} [Field K] [CommRing A'] [CommRing B] [CommRing C]
  [Algebra K A'] [Algebra K B] [Algebra K C]

/-- Central restriction of the chart ring after extension of the Artin coefficients. -/
def d1_chart_augmentation (residue : A' →ₐ[K] K) : A' ⊗[K] B →ₐ[K] B :=
  (Algebra.TensorProduct.lid K B).toAlgHom.comp
    (Algebra.TensorProduct.map residue (AlgHom.id K B))

/-- Tangential coordinates of a graph define the reparameterization by extending its
pullback on central-coordinate functions and fixing the Artin coefficients. -/
def d1_chart_parameter_extension (coordinates : B →ₐ[K] A' ⊗[K] C) :
    A' ⊗[K] B →ₐ[A'] A' ⊗[K] C :=
  Algebra.TensorProduct.lift (Algebra.ofId A' (A' ⊗[K] C)) coordinates (fun _ _ => Commute.all _ _)

end

end ProjectiveTwistorEinsteinGerms.Cards
