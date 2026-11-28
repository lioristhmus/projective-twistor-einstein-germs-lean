module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1

/-!
# Convergent C.1 contour repair series, cubic gauge, coboundary, and linearity (FT13)

Statement card bundling the overlap-tube geometry, convergent series `ft13RepairRaw`,
analyticity, cubic gauge membership, exact K5 coboundary identity, and finite-radius
linearity (`FT13RepairSeries`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set

def T_5_ft13_repair_series_v1 : Prop :=
  (∀ (δ r : ℝ) (i j : K5Chart), IsOpen (ft13OverlapTube δ r i j)) ∧
  (∀ {δ r : ℝ}, 1 < r → ∀ (i j : K5Chart), ft13OverlapTube δ r i j ⊆ k5Overlap i j) ∧
  (∀ {r : ℝ}, 0 < r → ∀ {σ τ : P1P1Chart} {p : ℂ × ℂ},
    p ∈ p1p1Overlap r σ τ → p1p1Coord σ τ p ∈ p1p1Overlap r τ σ) ∧
  (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → ∀ {σ τ : P1P1Chart} {p : ℂ × ℂ},
    p ∈ p1p1Overlap r₁ σ τ → p ∈ p1p1Overlap r₂ σ τ) ∧
  (∀ {δ₁ δ₂ r₁ r₂ : ℝ}, δ₁ ≤ δ₂ → 0 < r₁ → r₁ ≤ r₂ → ∀ (i j : K5Chart),
    ft13OverlapTube δ₁ r₁ i j ⊆ ft13OverlapTube δ₂ r₂ i j) ∧
  (∀ {i j : K5Chart} {z : P9Pt}, z ∈ k5Overlap i j →
    ((k5Transition i j z) 2, (k5Transition i j z) 4) = p1p1Coord i.swap j.swap (z 2, z 4)) ∧
  (∀ {δ₁ δ₂ r : ℝ}, 0 < δ₁ → 1 < r → (1 + r) ^ 2 * δ₁ < δ₂ →
    ∀ {i j : K5Chart} {z : P9Pt}, z ∈ ft13OverlapTube δ₁ r i j →
    k5Transition i j z ∈ ft13OverlapTube δ₂ r j i) ∧
  (∀ {r₁ r_mid : ℝ}, 1 < r₁ → r₁ < r_mid →
    ∀ {c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ},
    IsP1P1Cochain1 r_mid (fun i j p => c i j 0 p) → ∀ (σ : P1P1Chart),
    DifferentiableOn ℂ (fun p => contactRepairFactor1 (E := ℂ) 2 r₁ c σ 0 p)
      {p : ℂ × ℂ | ‖p.1‖ < r₁ ∧ ‖p.2‖ < r_mid}) ∧
  (∀ (n : ℕ) {r_mid s : ℝ}, 0 < r_mid → r_mid ≤ s → ∀ {a : WChart1},
    (∀ e, IsP1P1Cochain1 s (fun u v p => (a u v p).coeff e)) → ∀ (e : Index →₀ ℕ),
    IsP1P1Cochain1 r_mid (fun u v p => (contactPolynomialSymbol n u p (a u v p)).coeff e)) ∧
  (∀ {δ₁ δ₂ R₁ R₂ : ℝ}, δ₁ ≤ δ₂ → 0 < R₁ → R₁ ≤ R₂ →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    ft13IsK5CocycleOn δ₂ R₂ h → ft13IsK5CocycleOn δ₁ R₁ h) ∧
  (∀ (r s : ℝ) (i j : K5Chart) (w : P9Pt), ft13RepairRaw r s 0 i j w = 0) ∧
  (∀ {r s R₀ δ M : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M) →
    ft13IsK5CocycleOn δ R₀ h →
    (∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R₀ i j k)) →
    ∃ δ'' : ℝ, 0 < δ'' ∧
      let U := ft13OverlapTube δ'' r
      (∀ i j, AnalyticOnNhd ℂ (ft13RepairRaw r s h i j) (U j i)) ∧
      (∀ i j, ft13RepairRaw r s h i j ∈ k5CubicGauge (U j i)) ∧
      (∀ i j k, ∀ z ∈ U i j, z ∈ U i k → k5Transition i j z ∈ U j k →
        ft13RepairRaw r s h j k (k5Transition i k z) +
            k5Multiplier j k (k5Transition i j z) *
              ft13RepairRaw r s h i j (k5Transition i j z) -
          ft13RepairRaw r s h i k (k5Transition i k z) =
            h i j k (k5Transition i k z))) ∧
  (∀ {r s R₀ δ M₁ M₂ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → 0 ≤ M₁ → 0 ≤ M₂ →
    ∀ {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ),
    (∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R₀ i j k)) →
    (∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R₀ i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₁ i j k w‖ ≤ M₁) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₂ i j k w‖ ≤ M₂) →
    ft13IsK5CocycleOn δ R₀ h₁ → ft13IsK5CocycleOn δ R₀ h₂ →
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ i j : K5Chart, ∀ w ∈ ft13OverlapTube δ' r j i,
      ft13RepairRaw r s (fun a b d z => h₁ a b d z + c * h₂ a b d z) i j w =
        ft13RepairRaw r s h₁ i j w + c * ft13RepairRaw r s h₂ i j w)

end ProjectiveTwistorEinsteinGerms.Cards
