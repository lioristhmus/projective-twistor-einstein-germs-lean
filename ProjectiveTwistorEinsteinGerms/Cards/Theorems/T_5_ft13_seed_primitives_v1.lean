module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

/-!
# Explicit Polynomial Primitives for the `N = 0` Original Input Seed (M4 Part 1, FT13)

Statement card for `ft13_seed_primitives_of_originalInput`:
constructs a `d5SymTF (m + 2)` representative and entire polynomial primitives `(u00, u10, u01)`
realizing `generationInitialPlus` and `generationInitialMinus` on every weight `m`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude MvPolynomial
open scoped BigOperators

def T_5_ft13_seed_primitives_v1 : Prop :=
  ∀ {a : OriginalInputRep}, IsOriginalInput a → ∀ (m : ℕ),
    ∃ (h : d5SymTF (m + 2)) (u00 u10 u01 : K5Dir → D5Poly),
      (Submodule.Quotient.mk h : D5C (m + 2)) =
        d5Iota (m + 2) (generationPlus a m, generationMinus a m) ∧
      (∀ q : K5Dir, u00 q ∈ d5Hom (m + 3) ∧ u10 q ∈ d5Hom (m + 3) ∧ u01 q ∈ d5Hom (m + 3)) ∧
      (∀ e : Index →₀ ℕ,
        AnalyticOnNhd ℂ (fun q => (u00 q).coeff e) Set.univ ∧
        AnalyticOnNhd ℂ (fun q => (u10 q).coeff e) Set.univ ∧
        AnalyticOnNhd ℂ (fun q => (u01 q).coeff e) Set.univ) ∧
      (∀ q : K5Dir,
        let k : MPt := fun u =>
          if u = (0, 0) then q 0 * q 1 else
          if u = (1, 0) then -q 1 else
          if u = (0, 1) then -q 0 else 1
        wRayD k (u00 q) = (1 / 2 : ℂ) • wTensorValue h.1 k) ∧
      (∀ x : MPt, ∀ ϱ ζ : ℂ, (2 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 2 →
        ζ * MvPolynomial.eval x (u10 ![ϱ, ζ⁻¹]) - MvPolynomial.eval x (u00 ![ϱ, ζ]) =
          ampTaylorCoeff (fun t : ℂ =>
            generationInitialPlus a
              ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
                -(t * (x (0, 1) + ϱ * x (1, 1))), ζ]) (m + 3)) ∧
      (∀ x : MPt, ∀ ϱ ζ : ℂ, (2 : ℝ)⁻¹ < ‖ϱ‖ → ‖ϱ‖ < 2 →
        ϱ * MvPolynomial.eval x (u01 ![ϱ⁻¹, ζ]) - MvPolynomial.eval x (u00 ![ϱ, ζ]) =
          ampTaylorCoeff (fun t : ℂ =>
            generationInitialMinus a
              ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
                -(t * (x (0, 1) + ϱ * x (1, 1))), ζ]) (m + 3))

end ProjectiveTwistorEinsteinGerms.Cards
