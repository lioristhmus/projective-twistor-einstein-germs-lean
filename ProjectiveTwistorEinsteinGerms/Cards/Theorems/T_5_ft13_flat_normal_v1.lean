module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Flat-contact coordinate bridge and 4-variable normal Taylor extraction (FT13)

Statement card bundling the flat-contact transition/ray bridge (`FT13FlatBridge`) and
the 4-variable normal Taylor/Cauchy extraction (`FT13NormalExtract`) used to decompose
bounded holomorphic K5 2-cocycles into degree-`m` homogeneous normal polynomial 2-cocycles.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set

def T_5_ft13_flat_normal_v1 : Prop :=
  -- Part 1: Flat-contact bridge (`FT13FlatBridge`)
  (∀ {δ R : ℝ}, 0 < δ → 1 ≤ R → ∀ (σ : P1P1Chart) (z : P9Pt),
    z ∈ k5Tube δ R → ‖ft13CutPoint σ z‖ ≤ (1 + R) * δ) ∧
  (∀ (σ : P1P1Chart) (z : P9Pt), ft13FlatPt σ (z 2, z 4) (ft13CutPoint σ z) = z) ∧
  (∀ (σ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) (t : ℂ),
    ft13FlatPt σ q (y + t • wNullFrame σ q) = ft13FlatPt σ q y) ∧
  (∀ (σ τ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ),
    (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
    k5Transition σ.swap τ.swap (ft13FlatPt σ q y) = ft13FlatPt τ (p1p1Coord σ τ q) y) ∧
  (∀ (σ τ : P1P1Chart) (z : P9Pt), z ∈ k5Overlap σ.swap τ.swap →
    ∃ t : ℂ, ft13CutPoint τ (k5Transition σ.swap τ.swap z) =
      ft13CutPoint σ z + t • wNullFrame σ (z 2, z 4)) ∧
  (∀ (σ τ : P1P1Chart) (q : ℂ × ℂ),
    (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
    wNullFrame σ q = p1p1Mult 1 1 σ τ q • wNullFrame τ (p1p1Coord σ τ q)) ∧
  (∀ (i j : K5Chart) (z : P9Pt),
    (k5Multiplier i j z)⁻¹ = p1p1Mult 1 1 i.swap j.swap (z 2, z 4)) ∧
  (∀ (k : Index → ℂ) (p : D5Poly), wRayD k p = 0 → ∀ (y : Index → ℂ) (t : ℂ),
    eval (y + t • k) p = eval y p) ∧
  (∀ {δ R ρ : ℝ}, (1 + R) * ρ ≤ δ → ∀ (σ : P1P1Chart) (q : ℂ × ℂ),
    ‖q.1‖ < R → ‖q.2‖ < R → ∀ (y : Index → ℂ), ‖y‖ < ρ →
    ft13FlatPt σ q y ∈ k5Tube δ R) ∧
  (∀ (σ : P1P1Chart), Differentiable ℂ (fun z : P9Pt => ft13CutPoint σ z)) ∧
  (∀ (δ R : ℝ), IsOpen (k5Tube δ R)) ∧
  (∀ {i j : K5Chart} {z : P9Pt}, z ∈ k5Overlap i j → k5Multiplier i j z ≠ 0) ∧
  -- Part 2: 4-variable normal Taylor extraction (`FT13NormalExtract`)
  (∀ {ρ ρ₁ : ℝ}, 0 < ρ → ρ < ρ₁ → ∀ {F : (Index → ℂ) → ℂ},
    DifferentiableOn ℂ F (Metric.ball 0 ρ₁) → ∀ (e : Index →₀ ℕ),
    ft13TaylorCoeff4 F e = ft13CauchyCoeff4 ρ F e) ∧
  (∀ {ρ M : ℝ}, 0 < ρ → ∀ (F : (Index → ℂ) → ℂ) (e : Index →₀ ℕ),
    (∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖F y‖ ≤ M) →
    ‖ft13CauchyCoeff4 ρ F e‖ ≤ M * (ρ⁻¹) ^ e.degree) ∧
  (∀ (p : D5Poly) (e : Index →₀ ℕ),
    ft13TaylorCoeff4 (fun y => eval y p) e = p.coeff e) ∧
  (∀ (δ R : ℝ) (i j k : K5Chart), IsOpen (ft13TripleTube δ R i j k)) ∧
  (∀ {δ₁ δ₂ R₁ R₂ : ℝ}, δ₁ ≤ δ₂ → 0 < R₁ → R₁ ≤ R₂ → ∀ (i j k : K5Chart),
    ft13TripleTube δ₁ R₁ i j k ⊆ ft13TripleTube δ₂ R₂ i j k) ∧
  (∀ (m : ℕ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (σ τ υ : P1P1Chart) (q : ℂ × ℂ),
    ft13NormalPart m h σ τ υ q ∈ d5Hom m) ∧
  (∀ {δ R ρ M : ℝ}, 1 < R → 0 < ρ → (1 + R) * ρ < δ → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) → ∀ (m : ℕ),
    (∀ e, IsP1P1Cochain2 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
    (∀ e σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      ‖(ft13NormalPart m h σ τ υ q).coeff e‖ ≤ (R ^ 2 * M) * (ρ⁻¹) ^ m) ∧
    (∀ σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      wRayD (wNullFrame σ q) (ft13NormalPart m h σ τ υ q) = 0)) ∧
  (∀ {δ R ρ M : ℝ}, 1 < R → 0 < ρ → (1 + R) * ρ < δ → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) →
    ∀ (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ →
    ∀ {y : Index → ℂ}, ‖y‖ < ρ →
    HasSum (fun m : ℕ => eval y (ft13NormalPart m h σ τ υ q)) (ft13SourceDefect h σ τ υ q y)) ∧
  (∀ {δ R : ℝ}, 0 < δ → 1 < R →
    ∀ {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ),
    (∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R i j k)) →
    ∀ (m : ℕ) (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ →
    ft13NormalPart m (fun i j k w => h₁ i j k w + c * h₂ i j k w) σ τ υ q =
      ft13NormalPart m h₁ σ τ υ q + c • ft13NormalPart m h₂ σ τ υ q) ∧
  (∀ {δ R : ℝ}, 0 < δ → 1 < R →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    ft13IsK5CocycleOn δ R h →
    ∀ (m : ℕ) (e : Index →₀ ℕ),
    IsP1P1Cocycle2 1 1 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
  (∀ {δ R M : ℝ}, 0 < δ → 1 < R → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) →
    (∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R i j k)) →
    ∀ (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ → ∀ {m : ℕ}, m < 3 →
    ft13NormalPart m h σ τ υ q = 0)

end ProjectiveTwistorEinsteinGerms.Cards
