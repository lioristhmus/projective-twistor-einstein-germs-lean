module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_raw_sky_adapted_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_graph_patch_ideal
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# D.1 Pure Definitions: Fixed-Atlas Embedded Sky Deformations and Douady Germ Representations
(`D_d_1_complete_family_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) packaging the
fixed-atlas Artin embedded deformation predicate, stalkwise coefficient base change, and
minimal analytic presentation representability interface for Lemma D.1
(the v1.1 manuscript, L3358–3391).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

/-- A flat, locally finitely generated embedded Artin deformation of the central sky `Q` inside
a fixed adapted ambient `(X, H, P)` over a finite-dimensional complex coefficient algebra `A`
with residue homomorphism `residue : A →ₐ[ℂ] ℂ`. -/
def D1EmbeddedSkyArtinDeform {I X A : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q)
    (residue : A →ₐ[ℂ] ℂ)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x)) : Prop :=
  H.ArtinLocallySpanned A J ∧
  (∀ x ∈ Q, Module.Flat A (H.ArtinQuotientStalk A J x)) ∧
  (∀ x ∉ Q, J x = ⊤) ∧
  (∀ i (y : P.patch i) (hy : y.1 ∈ Q),
    let C := d1_adaptedGraphPoint (H := H) i y.1
    ((J y.1).comap (d1_adaptedArtinStalkEquiv A P i y hy).symm.toRingHom).map
        (d1_chart_augmentation residue).toRingHom =
      RingHom.ker C.restrict.toRingHom)

/-- Stalkwise base change of an embedded Artin ideal along a coefficient homomorphism
`reduce : A' →ₐ[ℂ] A` on the same fixed ambient atlas `H`. -/
def D1ArtinDeformBaseChange {I X A A' : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A']
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I)
    (reduce : A' →ₐ[ℂ] A)
    (J : ∀ x : X, Ideal (H.ArtinStalk A' x)) :
    ∀ x : X, Ideal (H.ArtinStalk A x) :=
  fun x => (J x).map (d1_graphCoefficientReduce reduce (H.Stalk x)).toRingHom

/-- Douady representability of the embedded sky deformation functor on finite local Artin
complex algebras by a minimal analytic presentation `ℂ{x₁,…,xₙ} / rel` (`rel ≤ m²`),
without assuming smoothness (`rel = ⊥`) or small-extension lifting. -/
structure D1DouadyGermRepresentation {I X : Type} [TopologicalSpace X]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (n : ℕ)
    (rel : Ideal (D1AnalyticGerm (0 : Fin n → ℂ))) where
  minimal : rel ≤ RingHom.ker (d1_analyticGerm_center (0 : Fin n → ℂ)) ^ 2
  classify : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsLocalRing A] [IsArtinianRing A]
    (ε : A →ₐ[ℂ] ℂ), Function.Surjective ε → IsNilpotent (RingHom.ker ε.toRingHom) →
    (point : (D1AnalyticGerm (0 : Fin n → ℂ) ⧸ rel) →ₐ[ℂ] A) →
    (∀ f, ε (point (Ideal.Quotient.mk rel f)) = d1_analyticGerm_center (0 : Fin n → ℂ) f) →
    ∀ x : X, Ideal (H.ArtinStalk A x)
  isDeform : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsLocalRing A] [IsArtinianRing A]
    (ε : A →ₐ[ℂ] ℂ) (hε : Function.Surjective ε) (hnil : IsNilpotent (RingHom.ker ε.toRingHom))
    (point : (D1AnalyticGerm (0 : Fin n → ℂ) ⧸ rel) →ₐ[ℂ] A)
    (hpt : ∀ f, ε (point (Ideal.Quotient.mk rel f)) = d1_analyticGerm_center (0 : Fin n → ℂ) f),
    D1EmbeddedSkyArtinDeform H P ε (classify A ε hε hnil point hpt)
  natural : ∀ (A A' : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsLocalRing A] [IsArtinianRing A]
    [CommRing A'] [Algebra ℂ A'] [Module.Finite ℂ A']
    [IsLocalRing A'] [IsArtinianRing A']
    (ε : A →ₐ[ℂ] ℂ) (hε : Function.Surjective ε) (hnil : IsNilpotent (RingHom.ker ε.toRingHom))
    (p : A' →ₐ[ℂ] A) (hp : Function.Surjective p)
    (hnil' : IsNilpotent (RingHom.ker (ε.comp p).toRingHom))
    (point' : (D1AnalyticGerm (0 : Fin n → ℂ) ⧸ rel) →ₐ[ℂ] A')
    (hpt' : ∀ f, (ε.comp p) (point' (Ideal.Quotient.mk rel f)) =
      d1_analyticGerm_center (0 : Fin n → ℂ) f),
    D1ArtinDeformBaseChange H p (classify A' (ε.comp p) (hε.comp hp) hnil' point' hpt') =
      classify A ε hε hnil (p.comp point') hpt'
  surjective : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsLocalRing A] [IsArtinianRing A]
    (ε : A →ₐ[ℂ] ℂ) (hε : Function.Surjective ε) (hnil : IsNilpotent (RingHom.ker ε.toRingHom))
    (J : ∀ x : X, Ideal (H.ArtinStalk A x)),
    D1EmbeddedSkyArtinDeform H P ε J →
    ∃ (point : (D1AnalyticGerm (0 : Fin n → ℂ) ⧸ rel) →ₐ[ℂ] A)
      (hpt : ∀ f, ε (point (Ideal.Quotient.mk rel f)) =
        d1_analyticGerm_center (0 : Fin n → ℂ) f),
      classify A ε hε hnil point hpt = J
  injective : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsLocalRing A] [IsArtinianRing A]
    (ε : A →ₐ[ℂ] ℂ) (hε : Function.Surjective ε) (hnil : IsNilpotent (RingHom.ker ε.toRingHom))
    (pt₁ pt₂ : (D1AnalyticGerm (0 : Fin n → ℂ) ⧸ rel) →ₐ[ℂ] A)
    (hpt₁ : ∀ f, ε (pt₁ (Ideal.Quotient.mk rel f)) = d1_analyticGerm_center (0 : Fin n → ℂ) f)
    (hpt₂ : ∀ f, ε (pt₂ (Ideal.Quotient.mk rel f)) = d1_analyticGerm_center (0 : Fin n → ℂ) f),
    classify A ε hε hnil pt₁ hpt₁ = classify A ε hε hnil pt₂ hpt₂ → pt₁ = pt₂

end ProjectiveTwistorEinsteinGerms.Cards
end
