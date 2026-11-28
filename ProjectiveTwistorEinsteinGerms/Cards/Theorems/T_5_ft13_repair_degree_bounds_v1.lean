module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1

/-!
# Degree-`n` C.1 contour repair specification, linearity, zero, and geometric bounds (FT13)

Statement card bundling the degree-`n` C.1 contour repair specification and atomic contour
linearity (`FT13RepairDegree`) together with its vanishing at zero and uniform geometric
coefficient/evaluation bound (`FT13RepairBounds`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

def T_5_ft13_repair_degree_bounds_v1 : Prop :=
  (∀ (n : ℕ) (r s R : ℝ), 1 < r → r < s → s < R →
    ∀ (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly),
    (∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e)) →
    (∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e)) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n + 1)) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) →
    (∀ i j z, z ∈ p1p1Overlap r i j →
      ft13RepairDegree n r s D i j z ∈ d5Hom (n + 1) ∧
        contactPolynomialSymbol n i z (ft13RepairDegree n r s D i j z) = 0) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 r i j k →
      p1p1Mult 1 1 i j z • ft13RepairDegree n r s D j k (p1p1Coord i j z) -
        ft13RepairDegree n r s D i k z + ft13RepairDegree n r s D i j z = D i j k z) ∧
  (∀ (r : ℝ) (F G : ℂ → ℂ) (ζ c : ℂ),
    CircleIntegrable (fun w => (w - ζ)⁻¹ * F w) 0 r →
    CircleIntegrable (fun w => (w - ζ)⁻¹ * G w) 0 r →
    p1LaurentNorth r (fun w => c * F w + G w) ζ =
      c * p1LaurentNorth r F ζ + p1LaurentNorth r G ζ) ∧
  (∀ (r : ℝ) (F G : ℂ → ℂ) (ξ c : ℂ),
    CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * F w) 0 r⁻¹ →
    CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * G w) 0 r⁻¹ →
    p1LaurentSouth r (fun w => c * F w + G w) ξ =
      c * p1LaurentSouth r F ξ + p1LaurentSouth r G ξ) ∧
  (∀ (n : ℕ) (r s : ℝ), ft13RepairDegree n r s 0 = 0) ∧
  (∀ (r s R : ℝ), 1 < r → r < s → s < R →
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (n : ℕ) (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (M : ℝ),
        0 ≤ M →
        (∀ e i j k z, z ∈ p1p1Overlap3 R i j k → ‖(D i j k z).coeff e‖ ≤ M) →
        ∀ i j z, z ∈ p1p1Overlap r i j → ∀ x : Index → ℂ, ‖x‖ ≤ 1 →
          ‖eval x (ft13RepairDegree n r s D i j z)‖ ≤
            C₀ * ((n : ℝ) + 1) * C₁ ^ n * M)

end ProjectiveTwistorEinsteinGerms.Cards
