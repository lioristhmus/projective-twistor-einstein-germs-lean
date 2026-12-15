module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_complete_family_v1

/-!
# H.3 / D.1 Bridge: Infinitesimal Artin Global-Section Constancy and Natural Passive-Coordinate
Descent on Compact Skies (`T_d_1_artin_sky_constancy_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving the nonreduced-base fiber
constancy of Proposition H.3 (the v1.1 manuscript, L4665):

1. **Artin global-section constancy (`A ≃+* Γ(Q_A, 𝒪_{Q_A})`)**: for every `RawCentralContactSeed`,
   adapted ambient comparison `(H, P, K)`, finite-dimensional local Artin complex algebra `(A, residue)`
   with nilpotent `ker residue`, and flat embedded Artin deformation `J` of the central sky `Q`
   (`D1EmbeddedSkyArtinDeform H P residue J`), the constant-section ring homomorphism
   `a ↦ (x ↦ Ideal.Quotient.mk (J x) (a ⊗ₜ[ℂ] 1))` is a ring isomorphism
   `A ≃+* H.ArtinQuotientSections A J isOpen_univ`.
2. **Functorial passive-coordinate constancy on nonreduced Artin bases**: any `d` global holomorphic
   ambient functions `b : Fin d → H.Representatives Set.univ` (such as coordinates of a passive
   base projection `Y_tot → ℂ^d`) restrict on `Q_A` to a unique constant Artin vector `b_A : Fin d → A`
   whose residue equals the constant value of `b` on `Q` and which commutes strictly with every
   coefficient base change `reduce : A' →ₐ[ℂ] A`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped TensorProduct

def T_d_1_artin_sky_constancy_v1 : Prop :=
  -- (1) Ring isomorphism `A ≃+* H.ArtinQuotientSections A J isOpen_univ`
  (∀ {ι I X A : Type} [TopologicalSpace X]
      [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
      (seed : RawCentralContactSeed ι)
      (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
      (P : D1AdaptedGraphCharts H Q),
      D1RawSkyAdaptedComparison seed P →
      ∀ (residue : A →ₐ[ℂ] ℂ),
        IsNilpotent (RingHom.ker residue.toRingHom) →
        ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
          D1EmbeddedSkyArtinDeform H P residue J →
          ∃ e : A ≃+* H.ArtinQuotientSections A J isOpen_univ,
            ∀ (a : A) (x : (Set.univ : Set X)),
              (e a).val x = Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] (1 : H.Stalk x.1))) ∧
  -- (2) Unique functorial constant Artin passive vector for global holomorphic functions on `X`
  (∀ {ι I X : Type} [TopologicalSpace X]
      (seed : RawCentralContactSeed ι)
      (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
      (P : D1AdaptedGraphCharts H Q),
      D1RawSkyAdaptedComparison seed P →
      ∀ (d : ℕ) (b : Fin d → H.Representatives Set.univ),
        (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
            (residue : A →ₐ[ℂ] ℂ),
            IsNilpotent (RingHom.ker residue.toRingHom) →
            ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
              D1EmbeddedSkyArtinDeform H P residue J →
              ∃! bA : Fin d → A,
                ∀ (k : Fin d) (x : X),
                  Ideal.Quotient.mk (J x)
                      ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                    Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) ∧
        (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
            (residue : A →ₐ[ℂ] ℂ),
            IsNilpotent (RingHom.ker residue.toRingHom) →
            ∀ (J : ∀ x : X, Ideal (H.ArtinStalk A x)) (bA : Fin d → A),
              D1EmbeddedSkyArtinDeform H P residue J →
              (∀ (k : Fin d) (x : X),
                Ideal.Quotient.mk (J x)
                    ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                  Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
              ∀ (k : Fin d) (x : X), x ∈ Q → residue (bA k) = (b k).val x) ∧
        (∀ (A A' : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
            [CommRing A'] [Algebra ℂ A'] [Module.Finite ℂ A']
            (residue : A →ₐ[ℂ] ℂ) (reduce : A' →ₐ[ℂ] A),
            IsNilpotent (RingHom.ker residue.toRingHom) →
            IsNilpotent (RingHom.ker (residue.comp reduce).toRingHom) →
            ∀ (J₀ : ∀ x : X, Ideal (H.ArtinStalk A x))
              (J₁ : ∀ x : X, Ideal (H.ArtinStalk A' x))
              (bA : Fin d → A) (bA' : Fin d → A'),
              D1EmbeddedSkyArtinDeform H P residue J₀ →
              D1EmbeddedSkyArtinDeform H P (residue.comp reduce) J₁ →
              D1ArtinDeformBaseChange H reduce J₁ = J₀ →
              (∀ (k : Fin d) (x : X),
                Ideal.Quotient.mk (J₀ x)
                    ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                  Ideal.Quotient.mk (J₀ x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
              (∀ (k : Fin d) (x : X),
                Ideal.Quotient.mk (J₁ x)
                    ((1 : A') ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                  Ideal.Quotient.mk (J₁ x) (bA' k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
              ∀ k : Fin d, reduce (bA' k) = bA k))

end ProjectiveTwistorEinsteinGerms.Cards
end
