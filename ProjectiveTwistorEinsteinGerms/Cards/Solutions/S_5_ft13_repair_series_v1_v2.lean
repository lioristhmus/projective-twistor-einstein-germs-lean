module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_series_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_first_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_second_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_degree_bounds_v1

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Filter MeasureTheory
open scoped Topology Interval

private class FT13RepairSeriesHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_contact_repair_polynomial_first_spec [FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec] : T_5_contact_repair_polynomial_first_spec := FT13RepairSeriesHyp.out
private abbrev C_5_contact_repair_polynomial_second_spec [FT13RepairSeriesHyp T_5_contact_repair_polynomial_second_spec] : T_5_contact_repair_polynomial_second_spec := FT13RepairSeriesHyp.out
private abbrev C_holo_series_differentiable [FT13RepairSeriesHyp T_holo_series_differentiable] : T_holo_series_differentiable := FT13RepairSeriesHyp.out
private abbrev C_holo_osgood [FT13RepairSeriesHyp T_holo_osgood] : T_holo_osgood := FT13RepairSeriesHyp.out
private abbrev C_holo_circle_integral_differentiable [FT13RepairSeriesHyp T_holo_circle_integral_differentiable] : T_holo_circle_integral_differentiable := FT13RepairSeriesHyp.out
private abbrev C_5_flat_charts_cocycle [FT13RepairSeriesHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13RepairSeriesHyp.out
private theorem ft13_cutPoint_norm_le [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R : ℝ}, 0 < δ → 1 ≤ R → ∀ (σ : P1P1Chart) (z : P9Pt),
    z ∈ k5Tube δ R → ‖ft13CutPoint σ z‖ ≤ (1 + R) * δ :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).1
private theorem ft13_flatPt_cutPoint [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (σ : P1P1Chart) (z : P9Pt), ft13FlatPt σ (z 2, z 4) (ft13CutPoint σ z) = z :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.1
private theorem ft13_flatPt_transition [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (σ τ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ),
    (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
    k5Transition σ.swap τ.swap (ft13FlatPt σ q y) = ft13FlatPt τ (p1p1Coord σ τ q) y :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.1
private theorem ft13_cutPoint_transition [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (σ τ : P1P1Chart) (z : P9Pt), z ∈ k5Overlap σ.swap τ.swap →
    ∃ t : ℂ, ft13CutPoint τ (k5Transition σ.swap τ.swap z) =
      ft13CutPoint σ z + t • wNullFrame σ (z 2, z 4) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.1
private theorem ft13_wNullFrame_transition [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (σ τ : P1P1Chart) (q : ℂ × ℂ),
    (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
    wNullFrame σ q = p1p1Mult 1 1 σ τ q • wNullFrame τ (p1p1Coord σ τ q) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.1
private theorem ft13_k5Multiplier_inv_eq_p1p1Mult [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (i j : K5Chart) (z : P9Pt),
    (k5Multiplier i j z)⁻¹ = p1p1Mult 1 1 i.swap j.swap (z 2, z 4) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.1
private theorem ft13_eval_rayInvariant_shift [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (k : Index → ℂ) (p : D5Poly), wRayD k p = 0 → ∀ (y : Index → ℂ) (t : ℂ),
    eval (y + t • k) p = eval y p :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.1
private theorem ft13_flatPt_mem_tube [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R ρ : ℝ}, (1 + R) * ρ ≤ δ → ∀ (σ : P1P1Chart) (q : ℂ × ℂ),
    ‖q.1‖ < R → ‖q.2‖ < R → ∀ (y : Index → ℂ), ‖y‖ < ρ →
    ft13FlatPt σ q y ∈ k5Tube δ R :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.1
private theorem ft13_cutPoint_differentiable [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (σ : P1P1Chart), Differentiable ℂ (fun z : P9Pt => ft13CutPoint σ z) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.1
private theorem ft13_isOpen_k5Tube [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (δ R : ℝ), IsOpen (k5Tube δ R) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_k5Multiplier_ne_zero [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {i j : K5Chart} {z : P9Pt}, z ∈ k5Overlap i j → k5Multiplier i j z ≠ 0 :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_taylorCoeff4_eq_cauchyCoeff4 [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {ρ ρ₁ : ℝ}, 0 < ρ → ρ < ρ₁ → ∀ {F : (Index → ℂ) → ℂ},
    DifferentiableOn ℂ F (Metric.ball 0 ρ₁) → ∀ (e : Index →₀ ℕ),
    ft13TaylorCoeff4 F e = ft13CauchyCoeff4 ρ F e :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_cauchyCoeff4_norm_le [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {ρ M : ℝ}, 0 < ρ → ∀ (F : (Index → ℂ) → ℂ) (e : Index →₀ ℕ),
    (∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖F y‖ ≤ M) →
    ‖ft13CauchyCoeff4 ρ F e‖ ≤ M * (ρ⁻¹) ^ e.degree :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_taylorCoeff4_eval_poly [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (p : D5Poly) (e : Index →₀ ℕ),
    ft13TaylorCoeff4 (fun y => eval y p) e = p.coeff e :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_tripleTube_mono [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ₁ δ₂ R₁ R₂ : ℝ}, δ₁ ≤ δ₂ → 0 < R₁ → R₁ ≤ R₂ → ∀ (i j k : K5Chart),
    ft13TripleTube δ₁ R₁ i j k ⊆ ft13TripleTube δ₂ R₂ i j k :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_hom [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ (m : ℕ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (σ τ υ : P1P1Chart) (q : ℂ × ℂ),
    ft13NormalPart m h σ τ υ q ∈ d5Hom m :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_props [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R ρ M : ℝ}, 1 < R → 0 < ρ → (1 + R) * ρ < δ → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) → ∀ (m : ℕ),
    (∀ e, IsP1P1Cochain2 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
    (∀ e σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      ‖(ft13NormalPart m h σ τ υ q).coeff e‖ ≤ (R ^ 2 * M) * (ρ⁻¹) ^ m) ∧
    (∀ σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      wRayD (wNullFrame σ q) (ft13NormalPart m h σ τ υ q) = 0) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_hasSum [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R ρ M : ℝ}, 1 < R → 0 < ρ → (1 + R) * ρ < δ → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) →
    ∀ (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ →
    ∀ {y : Index → ℂ}, ‖y‖ < ρ →
    HasSum (fun m : ℕ => eval y (ft13NormalPart m h σ τ υ q)) (ft13SourceDefect h σ τ υ q y) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_combine [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R : ℝ}, 0 < δ → 1 < R →
    ∀ {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ),
    (∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R i j k)) →
    ∀ (m : ℕ) (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ →
    ft13NormalPart m (fun i j k w => h₁ i j k w + c * h₂ i j k w) σ τ υ q =
      ft13NormalPart m h₁ σ τ υ q + c • ft13NormalPart m h₂ σ τ υ q :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_cocycle [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R : ℝ}, 0 < δ → 1 < R →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    ft13IsK5CocycleOn δ R h →
    ∀ (m : ℕ) (e : Index →₀ ℕ),
    IsP1P1Cocycle2 1 1 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e) :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_vanish_low [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R M : ℝ}, 0 < δ → 1 < R → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) →
    (∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R i j k)) →
    ∀ (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ → ∀ {m : ℕ}, m < 3 →
    ft13NormalPart m h σ τ υ q = 0 :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem ft13_repairDegree_spec [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] :
    ∀ (n : ℕ) (r s R : ℝ), 1 < r → r < s → s < R →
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
        ft13RepairDegree n r s D i k z + ft13RepairDegree n r s D i j z = D i j k z :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_repair_degree_bounds_v1)).1
private theorem ft13_laurentNorth_combine [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] :
    ∀ (r : ℝ) (F G : ℂ → ℂ) (ζ c : ℂ),
    CircleIntegrable (fun w => (w - ζ)⁻¹ * F w) 0 r →
    CircleIntegrable (fun w => (w - ζ)⁻¹ * G w) 0 r →
    p1LaurentNorth r (fun w => c * F w + G w) ζ =
      c * p1LaurentNorth r F ζ + p1LaurentNorth r G ζ :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_repair_degree_bounds_v1)).2.1
private theorem ft13_laurentSouth_combine [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] :
    ∀ (r : ℝ) (F G : ℂ → ℂ) (ξ c : ℂ),
    CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * F w) 0 r⁻¹ →
    CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * G w) 0 r⁻¹ →
    p1LaurentSouth r (fun w => c * F w + G w) ξ =
      c * p1LaurentSouth r F ξ + p1LaurentSouth r G ξ :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_repair_degree_bounds_v1)).2.2.1
private theorem ft13_repairDegree_zero [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] :
    ∀ (n : ℕ) (r s : ℝ), ft13RepairDegree n r s 0 = 0 :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_repair_degree_bounds_v1)).2.2.2.1
private theorem ft13_repairDegree_bound_unit [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] :
    ∀ (r s R : ℝ), 1 < r → r < s → s < R →
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (n : ℕ) (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (M : ℝ),
        0 ≤ M →
        (∀ e i j k z, z ∈ p1p1Overlap3 R i j k → ‖(D i j k z).coeff e‖ ≤ M) →
        ∀ i j z, z ∈ p1p1Overlap r i j → ∀ x : Index → ℂ, ‖x‖ ≤ 1 →
          ‖eval x (ft13RepairDegree n r s D i j z)‖ ≤
            C₀ * ((n : ℝ) + 1) * C₁ ^ n * M :=
  (FT13RepairSeriesHyp.out (P := T_5_ft13_repair_degree_bounds_v1)).2.2.2.2

private theorem ft13_isOpen_p1p1Overlap (r : ℝ) (σ τ : P1P1Chart) : IsOpen (p1p1Overlap r σ τ) := by
  have factor : ∀ (proj : ℂ × ℂ → ℂ), Continuous proj → ∀ (cut : Prop),
      IsOpen {p : ℂ × ℂ | ‖proj p‖ < r ∧ (cut → r⁻¹ < ‖proj p‖)} := by
    intro proj hproj cut
    by_cases h : cut
    · simpa [h, Set.ofPred_and] using
        (isOpen_lt hproj.norm continuous_const).inter (isOpen_lt continuous_const hproj.norm)
    · simpa [h] using isOpen_lt hproj.norm (continuous_const (y := r))
  exact (factor Prod.fst continuous_fst _).inter (factor Prod.snd continuous_snd _)


private theorem ft13_isOpen_overlapTube [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] (δ r : ℝ) (i j : K5Chart) :
    IsOpen (ft13OverlapTube δ r i j) := by
  have hcont : Continuous (fun z : P9Pt => (z 2, z 4)) :=
    (continuous_apply 2).prodMk (continuous_apply 4)
  exact (ft13_isOpen_k5Tube δ r).inter
    ((ft13_isOpen_p1p1Overlap r i.swap j.swap).preimage hcont)


private theorem ft13_overlapTube_subset_k5Overlap {δ r : ℝ} (hr : 1 < r) (i j : K5Chart) :
    ft13OverlapTube δ r i j ⊆ k5Overlap i j := by
  intro z hz
  have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
  exact ⟨fun h1 => norm_pos_iff.mp (hpos.trans (hz.2.2.2 h1)),
         fun h2 => norm_pos_iff.mp (hpos.trans (hz.2.1.2 h2))⟩


private theorem ft13_p1p1Overlap_swap {r : ℝ} (hr : 0 < r) {σ τ : P1P1Chart} {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap r σ τ) : p1p1Coord σ τ p ∈ p1p1Overlap r τ σ := by
  have fac : ∀ (a b : Bool) (z : ℂ), ‖z‖ < r ∧ (a ≠ b → r⁻¹ < ‖z‖) →
      ‖p1FactorCoord a b z‖ < r ∧ (b ≠ a → r⁻¹ < ‖p1FactorCoord a b z‖) := by
    intro a b z ⟨h1, h2⟩
    by_cases hab : a = b
    · subst hab; simp only [p1FactorCoord, ↓reduceIte]; exact ⟨h1, fun h => absurd rfl h⟩
    · have hz1 : r⁻¹ < ‖z‖ := h2 hab
      have hz0 : 0 < ‖z‖ := (inv_pos.mpr hr).trans hz1
      have hmul : 1 < ‖z‖ * r := by
        have := mul_lt_mul_of_pos_right hz1 hr
        rwa [inv_mul_cancel₀ hr.ne'] at this
      simp only [p1FactorCoord, hab, ↓reduceIte, norm_inv]
      refine ⟨by rw [inv_eq_one_div, div_lt_iff₀ hz0]; linarith, fun _ => ?_⟩
      rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hr hz0]; linarith
  exact ⟨fac σ.1 τ.1 p.1 hp.1, fac σ.2 τ.2 p.2 hp.2⟩


private theorem ft13_p1p1Overlap_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂)
    {σ τ : P1P1Chart} {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap r₁ σ τ) : p ∈ p1p1Overlap r₂ σ τ :=
  ⟨⟨hp.1.1.trans_le h, fun hc => (inv_anti₀ hr₁ h).trans_lt (hp.1.2 hc)⟩,
   ⟨hp.2.1.trans_le h, fun hc => (inv_anti₀ hr₁ h).trans_lt (hp.2.2 hc)⟩⟩


private theorem ft13_overlapTube_mono {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    ft13OverlapTube δ₁ r₁ i j ⊆ ft13OverlapTube δ₂ r₂ i j := by
  intro z hz
  exact ⟨⟨hz.1.1.trans_le hδ, hz.1.2.1.trans_le hδ, hz.1.2.2.1.trans_le hδ,
      hz.1.2.2.2.1.trans_le hr, hz.1.2.2.2.2.trans_le hr⟩,
    ft13_p1p1Overlap_mono hr₁ hr hz.2⟩


private theorem p1p1Overlap3_mono_local {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂)
    {σ τ υ : P1P1Chart} {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap3 r₁ σ τ υ) :
    p ∈ p1p1Overlap3 r₂ σ τ υ :=
  ⟨⟨hp.1.1.trans_le h, fun hc => (inv_anti₀ hr₁ h).trans_lt (hp.1.2 hc)⟩,
   ⟨hp.2.1.trans_le h, fun hc => (inv_anti₀ hr₁ h).trans_lt (hp.2.2 hc)⟩⟩


private theorem ft13_p1p1Coord_invol (σ τ : P1P1Chart) (p : ℂ × ℂ) :
    p1p1Coord τ σ (p1p1Coord σ τ p) = p := by
  have fac : ∀ (a b : Bool) (z : ℂ), p1FactorCoord b a (p1FactorCoord a b z) = z := by
    intro a b z
    by_cases hab : a = b
    · subst hab; simp [p1FactorCoord]
    · have hba : b ≠ a := Ne.symm hab
      simp [p1FactorCoord, hab, hba]
  exact Prod.ext (fac σ.1 τ.1 p.1) (fac σ.2 τ.2 p.2)


private theorem ft13_k5Transition_coords [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] {i j : K5Chart} {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    ((k5Transition i j z) 2, (k5Transition i j z) 4) = p1p1Coord i.swap j.swap (z 2, z 4) := by
  have htr := ft13_flatPt_transition i.swap j.swap (z 2, z 4) (ft13CutPoint i.swap z) hz.2 hz.1
  rw [Prod.swap_swap, Prod.swap_swap, ft13_flatPt_cutPoint] at htr
  rw [htr]
  rfl


private theorem ft13_transition_mem_overlapTube [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] {δ₁ δ₂ r : ℝ} (hδ₁ : 0 < δ₁) (hr : 1 < r)
    (hstep : (1 + r) ^ 2 * δ₁ < δ₂) {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ ft13OverlapTube δ₁ r i j) :
    k5Transition i j z ∈ ft13OverlapTube δ₂ r j i := by
  have hov : z ∈ k5Overlap i j := ft13_overlapTube_subset_k5Overlap hr i j hz
  have htr := ft13_flatPt_transition i.swap j.swap (z 2, z 4) (ft13CutPoint i.swap z) hov.2 hov.1
  rw [Prod.swap_swap, Prod.swap_swap, ft13_flatPt_cutPoint] at htr
  have hcov : p1p1Coord i.swap j.swap (z 2, z 4) ∈ p1p1Overlap r j.swap i.swap :=
    ft13_p1p1Overlap_swap (zero_lt_one.trans hr) hz.2
  have hcut : ‖ft13CutPoint i.swap z‖ ≤ (1 + r) * δ₁ :=
    ft13_cutPoint_norm_le hδ₁ hr.le i.swap z hz.1
  let ρ : ℝ := δ₂ / (1 + r)
  have hρ_eq : (1 + r) * ρ = δ₂ := mul_div_cancel₀ δ₂ (by positivity)
  have hcut_lt : ‖ft13CutPoint i.swap z‖ < ρ := by
    have hlt : (1 + r) * δ₁ < ρ := by
      dsimp [ρ]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    exact hcut.trans_lt hlt
  refine ⟨?_, ?_⟩
  · rw [htr]
    exact ft13_flatPt_mem_tube hρ_eq.le j.swap _ hcov.1.1 hcov.2.1 _ hcut_lt
  · rw [ft13_k5Transition_coords hov]
    exact hcov


private theorem finsupp_degree_eq_sum_local (e : Index →₀ ℕ) : e.degree = ∑ α : Index, e α :=
  Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)


private theorem finsupp_weight_one_eq_degree (e : Index →₀ ℕ) :
    (Finsupp.weight (R := ℕ) 1) e = e.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype e (fun i c => c • (1 : Index → ℕ) i) (fun _ => by simp),
    finsupp_degree_eq_sum_local]
  simp


private theorem finsupp_single_one_ne (α β : Index) (h : β ≠ α) :
    (Finsupp.single α (1 : ℕ)) β = 0 := by
  rw [Finsupp.single_apply]
  split_ifs with heq
  · subst heq; exact absurd rfl h
  · rfl


private theorem d5_coeff_add (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P + Q).coeff e = P.coeff e + Q.coeff e :=
  map_add ((Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap) P Q


private theorem d5_coeff_sub (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P - Q).coeff e = P.coeff e - Q.coeff e :=
  map_sub ((Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap) P Q


private theorem poly_coeff_diff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x + Q x).coeff e) U := by
  intro e
  have heq : (fun x => (P x + Q x).coeff e) = fun x => (P x).coeff e + (Q x).coeff e :=
    funext fun x => d5_coeff_add (P x) (Q x) e
  rw [heq]
  exact (hP e).fun_add (hQ e)


private theorem poly_coeff_diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x - Q x).coeff e) U := by
  intro e
  have heq : (fun x => (P x - Q x).coeff e) = fun x => (P x).coeff e - (Q x).coeff e :=
    funext fun x => d5_coeff_sub (P x) (Q x) e
  rw [heq]
  exact (hP e).fun_sub (hQ e)


private theorem poly_coeff_diff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → ℂ} {P : E → D5Poly}
    (hf : DifferentiableOn ℂ f U)
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (f x • P x).coeff e) U := by
  intro e
  have heq : (fun x => (f x • P x).coeff e) = fun x => f x * (P x).coeff e :=
    funext fun x => by simp only [coeff_smul, smul_eq_mul]
  rw [heq]
  exact hf.fun_mul (hP e)


private theorem poly_coeff_diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x * Q x).coeff e) U := by
  intro e
  have heq : (fun x => (P x * Q x).coeff e) =
      fun x => ∑ d ∈ Finset.antidiagonal e, (P x).coeff d.1 * (Q x).coeff d.2 :=
    funext fun x => MvPolynomial.coeff_mul (P x) (Q x) e
  rw [heq]
  exact DifferentiableOn.fun_sum fun d _ => (hP d.1).fun_mul (hQ d.2)


private theorem poly_coeff_diff_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) (k : ℕ) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x ^ k).coeff e) U := by
  induction k with
  | zero =>
    intro e
    simpa only [pow_zero] using differentiableOn_const ((1 : D5Poly).coeff e)
  | succ k ih =>
    simpa only [pow_succ] using poly_coeff_diff_mul ih hP


private theorem poly_coeff_diff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {U : Set E} {P : ι → E → D5Poly}
    (hP : ∀ i ∈ s, ∀ e, DifferentiableOn ℂ (fun x => (P i x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (∏ i ∈ s, P i x).coeff e) U := by
  induction s using Finset.induction_on with
  | empty =>
    intro e
    simpa only [Finset.prod_empty] using differentiableOn_const ((1 : D5Poly).coeff e)
  | @insert a s ha ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hmul := poly_coeff_diff_mul h1 h2
    intro e
    simpa only [Finset.prod_insert ha] using hmul e


private theorem pderiv_coeff_eq (α : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (pderiv α P).coeff d = ((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h0 : e α = 0
    · have hne : e ≠ d + Finsupp.single α 1 := by
        intro h
        have := congrArg (fun f : Index →₀ ℕ => f α) h
        simp [h0] at this
      simp [h0, hne]
    · have hiff : e - Finsupp.single α 1 = d ↔ e = d + Finsupp.single α 1 := by
        constructor
        · intro h
          ext β
          have hβ := congrArg (fun f : Index →₀ ℕ => f β) h
          by_cases hβα : β = α
          · subst hβα
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hβ ⊢
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, finsupp_single_one_ne α β hβα,
              tsub_zero, add_zero] at hβ ⊢
            exact hβ
        · intro h
          rw [h]
          ext β
          by_cases hβα : β = α
          · subst hβα; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, finsupp_single_one_ne α β hβα,
              add_zero, tsub_zero]
      by_cases he : e = d + Finsupp.single α 1
      · have hsub : e - Finsupp.single α 1 = d := hiff.mpr he
        have hea : e α = d α + 1 := by rw [he]; simp
        rw [hsub, hea, he]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hsub : e - Finsupp.single α 1 ≠ d := fun h => he (hiff.mp h)
        simp [he, hsub]
  | add P Q ihP ihQ =>
    rw [map_add, d5_coeff_add, d5_coeff_add, ihP, ihQ]
    ring


private theorem wRayD_coeff_eq (k : Index → ℂ) (P : D5Poly) (d : Index →₀ ℕ) :
    (wRayD k P).coeff d =
      ∑ α : Index, k α * (((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1)) := by
  change (∑ α : Index, k α • pderiv α P).coeff d = _
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul, pderiv_coeff_eq]


private theorem wRayD_smul (k : Index → ℂ) (c : ℂ) (P : D5Poly) :
    wRayD k (c • P) = c • wRayD k P := by
  ext d
  rw [wRayD_coeff_eq, coeff_smul, smul_eq_mul, wRayD_coeff_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul]
  ring


private theorem wSliceI_coeff_eq (a : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (wSliceI a P).coeff d =
      if d a = 0 then 0 else ((d a : ℂ)⁻¹) * P.coeff (d - Finsupp.single a 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : wSliceI a (monomial e c) =
        (((e a : ℂ) + 1)⁻¹) • monomial (e + Finsupp.single a 1) c := by
      unfold wSliceI
      change (Finsupp.lsum ℂ fun f : Index →₀ ℕ =>
        (((f a : ℂ) + 1)⁻¹) • monomial (f + Finsupp.single a 1)) (Finsupp.single e c) = _
      rw [Finsupp.lsum_single]
      rfl
    rw [hmon, coeff_smul, coeff_monomial, coeff_monomial, smul_eq_mul]
    by_cases hda : d a = 0
    · have hne : e + Finsupp.single a 1 ≠ d := by
        intro h
        have := congrArg (fun f : Index →₀ ℕ => f a) h
        simp [hda] at this
      simp [hda, hne]
    · have hiff : e + Finsupp.single a 1 = d ↔ e = d - Finsupp.single a 1 := by
        constructor
        · intro h
          rw [← h]
          ext β
          by_cases hβa : β = a
          · subst hβa; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, finsupp_single_one_ne a β hβa,
              add_zero, tsub_zero]
        · intro h
          rw [h]
          ext β
          by_cases hβa : β = a
          · subst hβa
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, finsupp_single_one_ne a β hβa,
              tsub_zero, add_zero]
      by_cases he : e = d - Finsupp.single a 1
      · have hadd : e + Finsupp.single a 1 = d := hiff.mpr he
        have hea : (e a : ℂ) + 1 = (d a : ℂ) := by
          have : e a + 1 = d a := by rw [← hadd]; simp
          exact_mod_cast this
        rw [hadd, hea, he]
        simp only [hda, ↓reduceIte]
      · have hadd : e + Finsupp.single a 1 ≠ d := fun h => he (hiff.mp h)
        simp [hda, hadd, he]
  | add P Q ihP ihQ =>
    rw [map_add, d5_coeff_add, d5_coeff_add, ihP, ihQ]
    split_ifs <;> ring


private theorem wShear_hom {m : ℕ} (a : Index) (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wShear a k P ∈ d5Hom m := by
  have heq : P = ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
      P.coeff e • monomial e 1 := by
    ext d
    rw [coeff_sum]
    by_cases hd : d.degree = m
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [coeff_monomial, hed]
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd) hnot
    · rw [hP.coeff_eq_zero hd]
      symm
      refine Finset.sum_eq_zero fun e he => ?_
      have hed : e ≠ d := fun h => hd (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he)
      simp [coeff_monomial, hed]
  rw [heq, map_sum]
  refine (d5Hom m).sum_mem fun e he => ?_
  rw [map_smul]
  refine (d5Hom m).smul_mem _ ?_
  have hmon : monomial e (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ e α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_prod]
  have hdeg : ∑ α : Index, e α = m := by
    rw [← finsupp_degree_eq_sum_local e]
    exact (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
  rw [← hdeg]
  have hlin : ∀ α : Index, (wShear a k (X α : D5Poly)) ∈ d5Hom 1 := by
    intro α
    simp only [wShear, aeval_X]
    split_ifs
    · exact isHomogeneous_X ℂ a
    · exact (isHomogeneous_X ℂ α).add
        (by simpa [zero_add] using (isHomogeneous_C _ (k α)).mul (isHomogeneous_X ℂ a))
  have hprod_hom : ∀ (s : Finset Index),
      (∏ α ∈ s, (wShear a k (X α : D5Poly)) ^ e α) ∈ d5Hom (∑ α ∈ s, e α) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact isHomogeneous_one Index ℂ
    | @insert α s hα ih =>
      rw [Finset.prod_insert hα, Finset.sum_insert hα]
      have hpow : (wShear a k (X α : D5Poly)) ^ e α ∈ d5Hom (e α) := by
        change ((wShear a k (X α : D5Poly)) ^ e α).IsHomogeneous (e α)
        simpa [one_mul] using (hlin α).pow (e α)
      exact hpow.mul ih
  simpa only [map_pow] using hprod_hom Finset.univ


private theorem wSliceI_hom {m : ℕ} (a : Index) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wSliceI a P ∈ d5Hom (m + 1) := by
  intro d hd
  rw [wSliceI_coeff_eq] at hd
  split_ifs at hd with hda
  · exact absurd rfl hd
  · have hcoeff : P.coeff (d - Finsupp.single a 1) ≠ 0 := right_ne_zero_of_mul hd
    have hdeg : (d - Finsupp.single a 1).degree = m :=
      finsupp_weight_one_eq_degree (d - Finsupp.single a 1) ▸ hP hcoeff
    have hd_deg : d.degree = (d - Finsupp.single a 1).degree + 1 := by
      rw [finsupp_degree_eq_sum_local d, finsupp_degree_eq_sum_local (d - Finsupp.single a 1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ β ∈ Finset.univ.erase a, d β =
          ∑ β ∈ Finset.univ.erase a, ((d - Finsupp.single a 1 : Index →₀ ℕ) β) :=
        Finset.sum_congr rfl fun β hβ => by
          simp only [Finsupp.tsub_apply, finsupp_single_one_ne a β (Finset.ne_of_mem_erase hβ),
            tsub_zero]
      rw [hrest]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [finsupp_weight_one_eq_degree]
    omega


private theorem wRayD_hom {m : ℕ} (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom (m + 1)) :
    wRayD k P ∈ d5Hom m := by
  intro d hd
  rw [wRayD_coeff_eq] at hd
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hcoeff : P.coeff (d + Finsupp.single α 1) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hα)
  have hdeg : (d + Finsupp.single α 1).degree = m + 1 :=
    finsupp_weight_one_eq_degree (d + Finsupp.single α 1) ▸ hP hcoeff
  have hadd : (d + Finsupp.single α 1).degree = d.degree + 1 := by
    rw [finsupp_degree_eq_sum_local d, finsupp_degree_eq_sum_local (d + Finsupp.single α 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have hrest : ∑ β ∈ Finset.univ.erase α, ((d + Finsupp.single α 1 : Index →₀ ℕ) β) =
        ∑ β ∈ Finset.univ.erase α, d β :=
      Finset.sum_congr rfl fun β hβ => by
        simp only [Finsupp.add_apply, finsupp_single_one_ne α β (Finset.ne_of_mem_erase hβ),
          add_zero]
    rw [hrest]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  rw [finsupp_weight_one_eq_degree]
  omega


private theorem poly_aeval_hom_coeff_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {m : ℕ} {P : E → D5Poly} {g : E → Index → D5Poly}
    (hP_hom : ∀ x ∈ U, P x ∈ d5Hom m)
    (hP_diff : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hg_diff : ∀ α e, DifferentiableOn ℂ (fun x => (g x α).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (aeval (g x) (P x)).coeff e) U := by
  intro e
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hfun : DifferentiableOn ℂ (fun x => ∑ d ∈ S, (P x).coeff d *
      (∏ α : Index, g x α ^ d α).coeff e) U := by
    refine DifferentiableOn.fun_sum fun d _ => (hP_diff d).mul ?_
    exact poly_coeff_diff_finset_prod Finset.univ (fun α _ => poly_coeff_diff_pow (hg_diff α) (d α)) e
  refine hfun.congr fun x hx => ?_
  have hPx : P x = ∑ d ∈ S, (P x).coeff d • monomial d (1 : ℂ) := by
    ext d'
    rw [coeff_sum]
    by_cases hd' : d'.degree = m
    · rw [Finset.sum_eq_single d']
      · simp
      · intro d _ hdd'; simp [coeff_monomial, hdd']
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd') hnot
    · rw [(hP_hom x hx).coeff_eq_zero hd']
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ d' := fun h =>
        hd' (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp hd)
      simp [coeff_monomial, hne]
  conv_lhs => rw [hPx]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hmon : monomial d (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ d α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [map_smul, coeff_smul, smul_eq_mul, hmon, map_prod]
  simp only [map_pow, aeval_X]


private theorem wNullFrame_differentiable (σ : P1P1Chart) (α : Index) :
    Differentiable ℂ (fun p : ℂ × ℂ => wNullFrame σ p α) := by
  have hspin : ∀ (s : Bool) (i : Fin 2) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => wSpin s (f p) i) := by
    intro s i f hf
    unfold wSpin
    split_ifs
    · exact differentiable_const 1
    · exact hf
  exact (hspin σ.1 α.1 Prod.fst differentiable_fst).mul
    (hspin σ.2 α.2 Prod.snd differentiable_snd)


private theorem contactPolynomialLift_coeff_diff {r : ℝ} {n : ℕ} {b : WChart0}
    (hb : WScalar0 r n b) (σ : P1P1Chart) (e : Index →₀ ℕ) :
    DifferentiableOn ℂ (fun p => (contactPolynomialLift n b σ p).coeff e) (p1p1ChartDomain r) := by
  let U := p1p1ChartDomain r
  let a := wPivot σ
  let k : ℂ × ℂ → Index → ℂ := fun p => wNullFrame σ p
  have hk_diff : ∀ α, DifferentiableOn ℂ (fun p => k p α) U := fun α =>
    (wNullFrame_differentiable σ α).differentiableOn
  have hshear_g : ∀ (s : ℂ), ∀ α d, DifferentiableOn ℂ (fun p =>
      ((if α = a then (X a : D5Poly) else X α + C (s * k p α) * X a)).coeff d) U := by
    intro s α d
    split_ifs
    · exact differentiableOn_const _
    · refine poly_coeff_diff_add (fun _ => differentiableOn_const _)
        (poly_coeff_diff_mul (fun e' => ?_) (fun _ => differentiableOn_const _)) d
      by_cases he0 : e' = 0
      · subst he0
        simpa only [coeff_zero_C] using (hk_diff α).const_mul s
      · simp only [coeff_C, Ne.symm he0, ↓reduceIte]
        exact differentiableOn_const (0 : ℂ)
  have h1_hom : ∀ p ∈ U, wShear a (k p) (b σ p) ∈ d5Hom n := fun p hp =>
    wShear_hom a (k p) (hb.2 σ p hp)
  have h1_diff : ∀ d, DifferentiableOn ℂ (fun p => (wShear a (k p) (b σ p)).coeff d) U :=
    poly_aeval_hom_coeff_diff (fun p hp => hb.2 σ p hp) (fun d => hb.1 d σ)
      (by simpa [one_mul] using hshear_g 1)
  have h2_hom : ∀ p ∈ U, wSliceI a (wShear a (k p) (b σ p)) ∈ d5Hom (n + 1) := fun p hp =>
    wSliceI_hom a (h1_hom p hp)
  have h2_diff : ∀ d, DifferentiableOn ℂ (fun p => (wSliceI a (wShear a (k p) (b σ p))).coeff d) U := by
    intro d
    have heq : (fun p => (wSliceI a (wShear a (k p) (b σ p))).coeff d) =
        fun p => if d a = 0 then 0 else ((d a : ℂ)⁻¹) * (wShear a (k p) (b σ p)).coeff (d - Finsupp.single a 1) :=
      funext fun p => wSliceI_coeff_eq a _ d
    rw [heq]
    by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h1_diff _).const_mul ((d a : ℂ)⁻¹)
  have h3_hom : ∀ p ∈ U, wSliceI a (wSliceI a (wShear a (k p) (b σ p))) ∈ d5Hom (n + 2) :=
    fun p hp => wSliceI_hom a (h2_hom p hp)
  have h3_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (wSliceI a (wSliceI a (wShear a (k p) (b σ p)))).coeff d) U := by
    intro d
    have heq : (fun p => (wSliceI a (wSliceI a (wShear a (k p) (b σ p)))).coeff d) =
        fun p => if d a = 0 then 0 else
          ((d a : ℂ)⁻¹) * (wSliceI a (wShear a (k p) (b σ p))).coeff (d - Finsupp.single a 1) :=
      funext fun p => wSliceI_coeff_eq a _ d
    rw [heq]
    by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h2_diff _).const_mul ((d a : ℂ)⁻¹)
  have h4_hom : ∀ p ∈ U, wRayI2 a (k p) (b σ p) ∈ d5Hom (n + 2) := fun p hp =>
    wShear_hom a (-k p) (h3_hom p hp)
  have h4_diff : ∀ d, DifferentiableOn ℂ (fun p => (wRayI2 a (k p) (b σ p)).coeff d) U :=
    poly_aeval_hom_coeff_diff h3_hom h3_diff (by
      intro α d
      have hneg := hshear_g (-1) α d
      simpa only [Pi.neg_apply, neg_one_mul] using hneg)
  have h5_hom : ∀ p ∈ U, wRayD (k p) (wRayI2 a (k p) (b σ p)) ∈ d5Hom (n + 1) := fun p hp =>
    wRayD_hom (k p) (h4_hom p hp)
  have h5_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (wRayD (k p) (wRayI2 a (k p) (b σ p))).coeff d) U := by
    intro d
    simp_rw [wRayD_coeff_eq]
    exact DifferentiableOn.fun_sum fun α _ => (hk_diff α).mul ((h4_diff _).const_mul ((d α : ℂ) + 1))
  have hret_g : ∀ α d, DifferentiableOn ℂ
      (fun p => ((X α : D5Poly) - k p α • X a).coeff d) U := fun α d =>
    poly_coeff_diff_sub (fun _ => differentiableOn_const _)
      (poly_coeff_diff_smul (hk_diff α) (fun _ => differentiableOn_const _)) d
  have h6_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (c1ReturnToSlice (k p) (X a) (wRayD (k p) (wRayI2 a (k p) (b σ p)))).coeff d) U :=
    poly_aeval_hom_coeff_diff h5_hom h5_diff hret_g
  exact poly_coeff_diff_smul (differentiableOn_const ((n : ℂ) + 1))
    (poly_coeff_diff_sub h5_diff h6_diff) e


private theorem p1p1Coord_differentiableOn {r : ℝ} (hr : 1 < r) (σ τ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Coord σ τ) (p1p1Overlap r σ τ) := by
  have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
  refine DifferentiableOn.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableOn_fst
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableOn_fst.inv fun p hp => norm_pos_iff.mp (hpos.trans (hp.1.2 h))
  · by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableOn_snd
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableOn_snd.inv fun p hp => norm_pos_iff.mp (hpos.trans (hp.2.2 h))


private theorem p1p1Mult_one_differentiable (σ τ : P1P1Chart) :
    Differentiable ℂ (p1p1Mult 1 1 σ τ) := by
  have fac : ∀ (a b : Bool) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => p1FactorMult 1 a b (f p)) := by
    intro a b f hf
    by_cases h : a = b
    · simp [p1FactorMult, h]
    · simp [p1FactorMult, h]; exact hf
  exact (fac σ.1 τ.1 Prod.fst differentiable_fst).mul (fac σ.2 τ.2 Prod.snd differentiable_snd)

private theorem ft13_repairDegree_holo [FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairSeriesHyp T_5_contact_repair_polynomial_second_spec] (n : ℕ) {r s R : ℝ} (h1 : 1 < r) (h2 : r < s) (h3 : s < R)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (hco : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (hcoc : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (hhom : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n + 1))
    (hray : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) :
    ∀ e, IsP1P1Cochain1 r (fun i j z => (ft13RepairDegree n r s D i j z).coeff e) := by
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hs0 : 0 < s := hr0.trans h2
  obtain ⟨ha_co, ha_hom, ha_cob⟩ :=
    C_5_contact_repair_polynomial_first_spec (n + 1) s R (h1.trans h2) h3 D hco hcoc hhom
  obtain ⟨hb_sc, _⟩ :=
    C_5_contact_repair_polynomial_second_spec n s r h1 h2 (contactRepairPolynomialFirst (n + 1) s D)
      ha_co (fun i j z _ => ha_hom i j z) (fun i j k z hz => by
        rw [← ha_cob i j k z hz]
        exact hray i j k z (p1p1Overlap3_mono_local hs0 h3.le hz))
  intro e i j
  have hsub := poly_coeff_diff_sub
    (fun d => (ha_co d i j).mono fun _ hz => ft13_p1p1Overlap_mono hr0 h2.le hz)
    (poly_coeff_diff_sub
      (poly_coeff_diff_smul (p1p1Mult_one_differentiable i j).differentiableOn
        (fun d => (contactPolynomialLift_coeff_diff hb_sc j d).comp
          (p1p1Coord_differentiableOn h1 i j) fun z hz => by
            have hsw := ft13_p1p1Overlap_swap hr0 hz
            exact ⟨⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩))
      (fun d => (contactPolynomialLift_coeff_diff hb_sc i d).mono fun _ hz =>
        ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩))
  exact hsub e

private theorem circleIntegrable_north {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} {ζ : ℂ}
    (hζ : ‖ζ‖ < r) (hF : ContinuousOn F (Metric.sphere 0 r)) :
    CircleIntegrable (fun w => (w - ζ)⁻¹ * F w) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_).mul hF
  intro w hw
  have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
  intro heq
  have : w = ζ := sub_eq_zero.mp heq
  linarith [this ▸ hwn]


private theorem circleIntegrable_south {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} {ξ : ℂ}
    (hξ : ‖ξ‖ < r) (hF : ContinuousOn F (Metric.sphere 0 r⁻¹)) :
    CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * F w) 0 r⁻¹ := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  apply ContinuousOn.circleIntegrable hr_inv.le
  refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) ?_).mul hF
  intro w hw
  have hwn : ‖w‖ = r⁻¹ := mem_sphere_zero_iff_norm.mp hw
  have hprod : ‖w * ξ‖ < 1 := by
    rw [norm_mul, hwn]
    have := mul_lt_mul_of_pos_left hξ hr_inv
    rwa [inv_mul_cancel₀ hr.ne'] at this
  intro heq
  have h1 : w * ξ = 1 := (sub_eq_zero.mp heq).symm
  rw [h1, norm_one] at hprod
  linarith


private theorem contactRepairContourCochain_combine [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] {r_mid s R : ℝ} (h1 : 1 < r_mid)
    (h2 : r_mid < s) (h3 : s < R)
    {e₁ e₂ : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (c : ℂ)
    (he₁ : IsP1P1Cochain2 R e₁) (he₂ : IsP1P1Cochain2 R e₂)
    (i j : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap r_mid i j) :
    contactRepairContourCochain s (fun a b d q => c * e₂ a b d q + e₁ a b d q) i j p =
      c * contactRepairContourCochain s e₂ i j p + contactRepairContourCochain s e₁ i j p := by
  have hrm0 : 0 < r_mid := zero_lt_one.trans h1
  have hs0 : 0 < s := hrm0.trans h2
  have hs_inv_lt : s⁻¹ < R := (inv_lt_one_of_one_lt₀ (h1.trans h2)).trans ((h1.trans h2).trans h3)
  have hR_inv_lt_s : R⁻¹ < s := (inv_lt_one_of_one_lt₀ ((h1.trans h2).trans h3)).trans (h1.trans h2)
  have hR_inv_lt_sinv : R⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 h3
  have hF_cont : ∀ (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ), IsP1P1Cochain2 R e →
      ∀ (x : ℂ), R⁻¹ < ‖x‖ → ‖x‖ < R → ∀ (ρ : ℝ), R⁻¹ < ρ → ρ < R →
        ContinuousOn (fun w => e contactRepairNN contactRepairNS contactRepairSS (x, w) -
          e contactRepairNN contactRepairSN contactRepairSS (x, w)) (Metric.sphere 0 ρ) := by
    intro e he x hx1 hx2 ρ hρ1 hρ2
    have hmaps1 : Set.MapsTo (fun w => (x, w)) (Metric.sphere 0 ρ)
        (p1p1Overlap3 R contactRepairNN contactRepairNS contactRepairSS) := fun w hw => by
      have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
    have hmaps2 : Set.MapsTo (fun w => (x, w)) (Metric.sphere 0 ρ)
        (p1p1Overlap3 R contactRepairNN contactRepairSN contactRepairSS) := fun w hw => by
      have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
    exact ((he _ _ _).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmaps1).sub
      ((he _ _ _).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmaps2)
  have hnative : ∀ (a b : P1P1Chart) (q : ℂ × ℂ), q ∈ p1p1Overlap r_mid a b →
      contactRepairNativeEdges s (fun u v w z => c * e₂ u v w z + e₁ u v w z) a b q =
        c * contactRepairNativeEdges s e₂ a b q + contactRepairNativeEdges s e₁ a b q := by
    intro a b q hq
    have hF_rew : ∀ x : ℂ,
        (fun w => (c * e₂ contactRepairNN contactRepairNS contactRepairSS (x, w) +
            e₁ contactRepairNN contactRepairNS contactRepairSS (x, w)) -
          (c * e₂ contactRepairNN contactRepairSN contactRepairSS (x, w) +
            e₁ contactRepairNN contactRepairSN contactRepairSS (x, w))) =
        fun w => c * (e₂ contactRepairNN contactRepairNS contactRepairSS (x, w) -
            e₂ contactRepairNN contactRepairSN contactRepairSS (x, w)) +
          (e₁ contactRepairNN contactRepairNS contactRepairSS (x, w) -
            e₁ contactRepairNN contactRepairSN contactRepairSS (x, w)) :=
      fun _ => funext fun _ => by ring
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · have hx1 : R⁻¹ < ‖q.1‖ := (inv_strictAnti₀ hrm0 (h2.trans h3)).trans (hq.1.2 (by decide))
      have hx2 : ‖q.1‖ < R := hq.1.1.trans (h2.trans h3)
      have hy : ‖q.2‖ < s := hq.2.1.trans h2
      dsimp only [contactRepairNativeEdges]
      rw [hF_rew q.1]
      exact ft13_laurentNorth_combine s _ _ q.2 c
        (circleIntegrable_north hs0 hy (hF_cont e₂ he₂ q.1 hx1 hx2 s hR_inv_lt_s h3))
        (circleIntegrable_north hs0 hy (hF_cont e₁ he₁ q.1 hx1 hx2 s hR_inv_lt_s h3))
    · have hx1 : R⁻¹ < ‖q.1‖ := (inv_strictAnti₀ hrm0 (h2.trans h3)).trans (hq.1.2 (by decide))
      have hx2 : ‖q.1‖ < R := hq.1.1.trans (h2.trans h3)
      have hy : ‖q.2‖ < s := hq.2.1.trans h2
      dsimp only [contactRepairNativeEdges]
      rw [hF_rew q.1, ft13_laurentNorth_combine s _ _ q.2 c
        (circleIntegrable_north hs0 hy (hF_cont e₂ he₂ q.1 hx1 hx2 s hR_inv_lt_s h3))
        (circleIntegrable_north hs0 hy (hF_cont e₁ he₁ q.1 hx1 hx2 s hR_inv_lt_s h3))]
      ring
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · have hx1 : R⁻¹ < ‖q.1‖ := (inv_strictAnti₀ hrm0 (h2.trans h3)).trans (hq.1.2 (by decide))
      have hx2 : ‖q.1‖ < R := hq.1.1.trans (h2.trans h3)
      have hy : ‖q.2‖ < s := hq.2.1.trans h2
      dsimp only [contactRepairNativeEdges]
      rw [hF_rew q.1, ft13_laurentSouth_combine s _ _ q.2 c
        (circleIntegrable_south hs0 hy (hF_cont e₂ he₂ q.1 hx1 hx2 s⁻¹ hR_inv_lt_sinv hs_inv_lt))
        (circleIntegrable_south hs0 hy (hF_cont e₁ he₁ q.1 hx1 hx2 s⁻¹ hR_inv_lt_sinv hs_inv_lt))]
      ring
    · simp [contactRepairNativeEdges]
    · have hsw := ft13_p1p1Overlap_swap hrm0 hq
      have hq1_inv : (p1p1Coord (true, false) (false, true) q).1 = q.1⁻¹ := by
        simp [p1p1Coord, p1FactorCoord]
      have hx1 : R⁻¹ < ‖q.1⁻¹‖ :=
        (inv_strictAnti₀ hrm0 (h2.trans h3)).trans (hq1_inv ▸ hsw.1.2 (by decide))
      have hx2 : ‖q.1⁻¹‖ < R := (hq1_inv ▸ hsw.1.1).trans (h2.trans h3)
      have hy : ‖q.2‖ < s := hq.2.1.trans h2
      dsimp only [contactRepairNativeEdges]
      rw [hF_rew q.1⁻¹, ft13_laurentNorth_combine s _ _ q.2 c
        (circleIntegrable_north hs0 hy (hF_cont e₂ he₂ q.1⁻¹ hx1 hx2 s hR_inv_lt_s h3))
        (circleIntegrable_north hs0 hy (hF_cont e₁ he₁ q.1⁻¹ hx1 hx2 s hR_inv_lt_s h3))]
      ring
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
    · simp [contactRepairNativeEdges]
  unfold contactRepairContourCochain
  split_ifs
  · rfl
  · exact hnative i j p hp
  · simp only [p1p1Read]
    rw [hnative j i (p1p1Coord i j p) (ft13_p1p1Overlap_swap hrm0 hp)]
    ring

private theorem ft13_contactRepairFactor1_diff [FT13RepairSeriesHyp T_holo_circle_integral_differentiable] {r₁ r_mid : ℝ} (h1 : 1 < r₁) (h2 : r₁ < r_mid)
    {c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ}
    (hc : IsP1P1Cochain1 r_mid (fun i j p => c i j 0 p)) (σ : P1P1Chart) :
    DifferentiableOn ℂ (fun p => contactRepairFactor1 (E := ℂ) 2 r₁ c σ 0 p)
      {p : ℂ × ℂ | ‖p.1‖ < r₁ ∧ ‖p.2‖ < r_mid} := by
  have hr₁ : 0 < r₁ := zero_lt_one.trans h1
  have hrm_inv_r₁ : r_mid⁻¹ < r₁ := (inv_lt_one_of_one_lt₀ (h1.trans h2)).trans h1
  have hrm_inv_r₁inv : r_mid⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁ h2
  have hr₁inv_lt_rm : r₁⁻¹ < r_mid := (inv_lt_one_of_one_lt₀ h1).trans (h1.trans h2)
  let U := {p : ℂ × ℂ | ‖p.1‖ < r₁ ∧ ‖p.2‖ < r_mid}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hcd : DifferentiableOn ℂ (fun p => c (false, σ.2) (true, σ.2) 0 p)
      (p1p1Overlap r_mid (false, σ.2) (true, σ.2)) := hc (false, σ.2) (true, σ.2)
  unfold contactRepairFactor1
  split_ifs
  · unfold p1LaurentSouth
    have hmaps : Set.MapsTo (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))
        (U ×ˢ Metric.sphere (0 : ℂ) |r₁⁻¹|) (p1p1Overlap r_mid (false, σ.2) (true, σ.2)) := by
      intro q hq
      have hwn : ‖q.2‖ = r₁⁻¹ := by
        have := mem_sphere_zero_iff_norm.mp hq.2
        rwa [abs_of_pos (inv_pos.mpr hr₁)] at this
      exact ⟨⟨hwn ▸ hr₁inv_lt_rm, fun _ => hwn ▸ hrm_inv_r₁inv⟩, ⟨hq.1.2, fun h => absurd rfl h⟩⟩
    have hcont : ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
        (1 - q.2 * q.1.1)⁻¹ * c (false, σ.2) (true, σ.2) 0 (q.2, q.1.2))
        (U ×ˢ Metric.sphere (0 : ℂ) |r₁⁻¹|) := by
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_snd.mul (continuous_fst.comp continuous_fst).continuousOn)) ?_).mul
        (hcd.continuousOn.comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn hmaps)
      intro q hq
      have hwn : ‖q.2‖ = r₁⁻¹ := by
        have := mem_sphere_zero_iff_norm.mp hq.2
        rwa [abs_of_pos (inv_pos.mpr hr₁)] at this
      have hlt : ‖q.2 * q.1.1‖ < 1 := by
        rw [norm_mul, hwn]
        have := mul_lt_mul_of_pos_left hq.1.1 (inv_pos.mpr hr₁)
        rwa [inv_mul_cancel₀ hr₁.ne'] at this
      intro heq
      have h1' : q.2 * q.1.1 = 1 := (sub_eq_zero.mp heq).symm
      rw [h1', norm_one] at hlt
      linarith
    have hslice : ∀ w ∈ Metric.sphere (0 : ℂ) |r₁⁻¹|,
        DifferentiableOn ℂ (fun p : ℂ × ℂ =>
          (1 - w * p.1)⁻¹ * c (false, σ.2) (true, σ.2) 0 (w, p.2)) U := by
      intro w hw
      have hwn : ‖w‖ = r₁⁻¹ := by
        have := mem_sphere_zero_iff_norm.mp hw
        rwa [abs_of_pos (inv_pos.mpr hr₁)] at this
      refine (DifferentiableOn.inv ((differentiableOn_const 1).sub
        ((differentiableOn_const w).mul differentiableOn_fst)) ?_).mul
        (hcd.comp ((differentiableOn_const w).prodMk differentiableOn_snd) fun p hp =>
          ⟨⟨hwn ▸ hr₁inv_lt_rm, fun _ => hwn ▸ hrm_inv_r₁inv⟩, ⟨hp.2, fun h => absurd rfl h⟩⟩)
      intro p hp
      have hlt : ‖w * p.1‖ < 1 := by
        rw [norm_mul, hwn]
        have := mul_lt_mul_of_pos_left hp.1 (inv_pos.mpr hr₁)
        rwa [inv_mul_cancel₀ hr₁.ne'] at this
      intro heq
      have h1' : w * p.1 = 1 := (sub_eq_zero.mp heq).symm
      rw [h1', norm_one] at hlt
      linarith
    have hci := C_holo_circle_integral_differentiable (ℂ × ℂ) U
      (fun p w => (1 - w * p.1)⁻¹ * c (false, σ.2) (true, σ.2) 0 (w, p.2)) 0 r₁⁻¹
      hU_open hcont hslice
    exact (differentiableOn_fst.pow ((2 : ℤ) + 1).toNat).mul
      (hci.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹))
  · unfold p1LaurentNorth
    have hmaps : Set.MapsTo (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))
        (U ×ˢ Metric.sphere (0 : ℂ) |r₁|) (p1p1Overlap r_mid (false, σ.2) (true, σ.2)) := by
      intro q hq
      have hwn : ‖q.2‖ = r₁ := by
        have := mem_sphere_zero_iff_norm.mp hq.2
        rwa [abs_of_pos hr₁] at this
      exact ⟨⟨hwn ▸ h2, fun _ => hwn ▸ hrm_inv_r₁⟩, ⟨hq.1.2, fun h => absurd rfl h⟩⟩
    have hcont : ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
        (q.2 - q.1.1)⁻¹ * c (false, σ.2) (true, σ.2) 0 (q.2, q.1.2))
        (U ×ˢ Metric.sphere (0 : ℂ) |r₁|) := by
      refine (ContinuousOn.inv₀ (continuousOn_snd.sub
        (continuous_fst.comp continuous_fst).continuousOn) ?_).mul
        (hcd.continuousOn.comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn hmaps)
      intro q hq
      have hwn : ‖q.2‖ = r₁ := by
        have := mem_sphere_zero_iff_norm.mp hq.2
        rwa [abs_of_pos hr₁] at this
      intro heq
      have : q.2 = q.1.1 := sub_eq_zero.mp heq
      linarith [this ▸ hwn, hq.1.1]
    have hslice : ∀ w ∈ Metric.sphere (0 : ℂ) |r₁|,
        DifferentiableOn ℂ (fun p : ℂ × ℂ =>
          (w - p.1)⁻¹ * c (false, σ.2) (true, σ.2) 0 (w, p.2)) U := by
      intro w hw
      have hwn : ‖w‖ = r₁ := by
        have := mem_sphere_zero_iff_norm.mp hw
        rwa [abs_of_pos hr₁] at this
      refine (DifferentiableOn.inv ((differentiableOn_const w).sub differentiableOn_fst) ?_).mul
        (hcd.comp ((differentiableOn_const w).prodMk differentiableOn_snd) fun p hp =>
          ⟨⟨hwn ▸ h2, fun _ => hwn ▸ hrm_inv_r₁⟩, ⟨hp.2, fun h => absurd rfl h⟩⟩)
      intro p hp heq
      have : w = p.1 := sub_eq_zero.mp heq
      linarith [this ▸ hwn, hp.1]
    have hci := C_holo_circle_integral_differentiable (ℂ × ℂ) U
      (fun p w => (w - p.1)⁻¹ * c (false, σ.2) (true, σ.2) 0 (w, p.2)) 0 r₁
      hU_open hcont hslice
    exact (hci.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)).neg


private theorem contactRepairFactor1_diff_and_combine [FT13RepairSeriesHyp T_holo_circle_integral_differentiable] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] {r₁ r_mid : ℝ} (h1 : 1 < r₁) (h2 : r₁ < r_mid)
    {c₁ c₂ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ} (α : ℂ)
    (hc₁ : IsP1P1Cochain1 r_mid (fun i j p => c₁ i j 0 p))
    (hc₂ : IsP1P1Cochain1 r_mid (fun i j p => c₂ i j 0 p)) :
    let U := {p : ℂ × ℂ | ‖p.1‖ < r₁ ∧ ‖p.2‖ < r_mid}
    (∀ σ, DifferentiableOn ℂ (fun p => contactRepairFactor1 (E := ℂ) 2 r₁ c₁ σ 0 p) U) ∧
    (∀ σ, DifferentiableOn ℂ (fun p => contactRepairFactor1 (E := ℂ) 2 r₁ c₂ σ 0 p) U) ∧
    (∀ σ, ∀ p ∈ U,
      contactRepairFactor1 (E := ℂ) 2 r₁ (fun i j t q => α * c₂ i j t q + c₁ i j t q) σ 0 p =
        α * contactRepairFactor1 (E := ℂ) 2 r₁ c₂ σ 0 p +
          contactRepairFactor1 (E := ℂ) 2 r₁ c₁ σ 0 p) := by
  have hr₁ : 0 < r₁ := zero_lt_one.trans h1
  have hrm_inv_r₁ : r_mid⁻¹ < r₁ := (inv_lt_one_of_one_lt₀ (h1.trans h2)).trans h1
  have hrm_inv_r₁inv : r_mid⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁ h2
  have hr₁inv_lt_rm : r₁⁻¹ < r_mid := (inv_lt_one_of_one_lt₀ h1).trans (h1.trans h2)
  refine ⟨ft13_contactRepairFactor1_diff h1 h2 hc₁, ft13_contactRepairFactor1_diff h1 h2 hc₂, ?_⟩
  intro σ p hp
  have hcont_c : ∀ (c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ),
      IsP1P1Cochain1 r_mid (fun i j q => c i j 0 q) →
      ∀ (ρ : ℝ), r_mid⁻¹ < ρ → ρ < r_mid →
        ContinuousOn (fun w => c (false, σ.2) (true, σ.2) 0 (w, p.2)) (Metric.sphere 0 ρ) := by
    intro c hc ρ hρ1 hρ2
    exact (hc (false, σ.2) (true, σ.2)).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun w hw => by
        have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
        exact ⟨⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩, ⟨hp.2, fun h => absurd rfl h⟩⟩
  unfold contactRepairFactor1
  split_ifs
  · rw [ft13_laurentSouth_combine r₁ _ _ p.1 α
      (circleIntegrable_south hr₁ hp.1 (hcont_c c₂ hc₂ r₁⁻¹ hrm_inv_r₁inv hr₁inv_lt_rm))
      (circleIntegrable_south hr₁ hp.1 (hcont_c c₁ hc₁ r₁⁻¹ hrm_inv_r₁inv hr₁inv_lt_rm))]
    ring
  · exact ft13_laurentNorth_combine r₁ _ _ p.1 α
      (circleIntegrable_north hr₁ hp.1 (hcont_c c₂ hc₂ r₁ hrm_inv_r₁ h2))
      (circleIntegrable_north hr₁ hp.1 (hcont_c c₁ hc₁ r₁ hrm_inv_r₁ h2))


private theorem contactRepairLinePrimitive_combine [FT13RepairSeriesHyp T_holo_circle_integral_differentiable] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] {r r_mid s : ℝ} (h1 : 1 < r)
    (h2 : r < s) (hrm : (r + s) / 2 < r_mid)
    {c₁ c₂ c₁₂ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ} (α : ℂ)
    (hc₁ : IsP1P1Cochain1 r_mid (fun i j p => c₁ i j 0 p))
    (hc₂ : IsP1P1Cochain1 r_mid (fun i j p => c₂ i j 0 p))
    (heq : ∀ i j, ∀ p ∈ p1p1Overlap r_mid i j, c₁₂ i j 0 p = α * c₂ i j 0 p + c₁ i j 0 p)
    (σ : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1ChartDomain r) :
    contactRepairLinePrimitive (E := ℂ) 2 2 s r c₁₂ σ 0 p =
      α * contactRepairLinePrimitive (E := ℂ) 2 2 s r c₂ σ 0 p +
        contactRepairLinePrimitive (E := ℂ) 2 2 s r c₁ σ 0 p := by
  let r₁ := (r + s) / 2
  let r₂ := (r + r₁) / 2
  have hr_r₁ : r < r₁ := by dsimp [r₁]; linarith
  have h1_r₁ : 1 < r₁ := h1.trans hr_r₁
  have hr₁0 : 0 < r₁ := zero_lt_one.trans h1_r₁
  have hr_r₂ : r < r₂ := by dsimp [r₂]; linarith
  have hr₂_r₁ : r₂ < r₁ := by dsimp [r₂]; linarith
  have h1_r₂ : 1 < r₂ := h1.trans hr_r₂
  have hr₂0 : 0 < r₂ := zero_lt_one.trans h1_r₂
  have hr₂_rm : r₂ < r_mid := hr₂_r₁.trans hrm
  have hrm0 : 0 < r_mid := hr₁0.trans hrm
  have hrm_inv_r₂ : r_mid⁻¹ < r₂ := (inv_lt_one_of_one_lt₀ (h1_r₁.trans hrm)).trans h1_r₂
  have hrm_inv_r₂inv : r_mid⁻¹ < r₂⁻¹ := inv_strictAnti₀ hr₂0 hr₂_rm
  have hr₂inv_lt_rm : r₂⁻¹ < r_mid := (inv_lt_one_of_one_lt₀ h1_r₂).trans (h1_r₁.trans hrm)
  have hrm_inv_r₁ : r_mid⁻¹ < r₁ := (inv_lt_one_of_one_lt₀ (h1_r₁.trans hrm)).trans h1_r₁
  have hrm_inv_r₁inv : r_mid⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁0 hrm
  have hr₁inv_lt_rm : r₁⁻¹ < r_mid := (inv_lt_one_of_one_lt₀ h1_r₁).trans (h1_r₁.trans hrm)
  obtain ⟨hf1_diff, hf2_diff, hf_comb⟩ :=
    contactRepairFactor1_diff_and_combine h1_r₁ hrm α hc₁ hc₂
  let U := {q : ℂ × ℂ | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r_mid}
  have hf12_eq : ∀ τ, ∀ q ∈ U,
      contactRepairFactor1 (E := ℂ) 2 r₁ c₁₂ τ 0 q =
        α * contactRepairFactor1 (E := ℂ) 2 r₁ c₂ τ 0 q +
          contactRepairFactor1 (E := ℂ) 2 r₁ c₁ τ 0 q := by
    intro τ q hq
    have hcongr : contactRepairFactor1 (E := ℂ) 2 r₁ c₁₂ τ 0 q =
        contactRepairFactor1 (E := ℂ) 2 r₁ (fun i j t z => α * c₂ i j t z + c₁ i j t z) τ 0 q := by
      unfold contactRepairFactor1
      split_ifs
      · congr 1
        unfold p1LaurentSouth
        congr 1
        refine circleIntegral.integral_congr (inv_pos.mpr hr₁0).le fun w hw => ?_
        have hwn : ‖w‖ = r₁⁻¹ := mem_sphere_zero_iff_norm.mp hw
        congr 1
        exact heq _ _ (w, q.2)
          ⟨⟨hwn ▸ hr₁inv_lt_rm, fun _ => hwn ▸ hrm_inv_r₁inv⟩, ⟨hq.2, fun h => absurd rfl h⟩⟩
      · unfold p1LaurentNorth
        congr 2
        refine circleIntegral.integral_congr hr₁0.le fun w hw => ?_
        have hwn : ‖w‖ = r₁ := mem_sphere_zero_iff_norm.mp hw
        congr 1
        exact heq _ _ (w, q.2)
          ⟨⟨hwn ▸ hrm, fun _ => hwn ▸ hrm_inv_r₁⟩, ⟨hq.2, fun h => absurd rfl h⟩⟩
    rw [hcongr]
    exact hf_comb τ q hq
  let f₁ := contactRepairFactor1 (E := ℂ) 2 r₁ c₁
  let f₂ := contactRepairFactor1 (E := ℂ) 2 r₁ c₂
  let f₁₂ := contactRepairFactor1 (E := ℂ) 2 r₁ c₁₂
  let v₁ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun i j t q =>
    c₁ i j t q - p1p1CechDelta0 2 2 (fun l => f₁ l t) i j q
  let v₂ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun i j t q =>
    c₂ i j t q - p1p1CechDelta0 2 2 (fun l => f₂ l t) i j q
  let v₁₂ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun i j t q =>
    c₁₂ i j t q - p1p1CechDelta0 2 2 (fun l => f₁₂ l t) i j q
  have hpU : p ∈ U := ⟨hp.1.1.trans hr_r₁, hp.2.1.trans (hr_r₁.trans hrm)⟩
  have hv_cont : ∀ (c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ),
      IsP1P1Cochain1 r_mid (fun i j q => c i j 0 q) →
      (∀ τ, DifferentiableOn ℂ (fun q => contactRepairFactor1 (E := ℂ) 2 r₁ c τ 0 q) U) →
      ∀ (ρ : ℝ), r_mid⁻¹ < ρ → ρ < r_mid → ρ⁻¹ < r_mid →
        ContinuousOn (fun w =>
          c (σ.1, false) (σ.1, true) 0 (p.1, w) -
            p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ c l 0)
              (σ.1, false) (σ.1, true) (p.1, w)) (Metric.sphere 0 ρ) := by
    intro c hc hf_d ρ hρ1 hρ2 hρinv
    have hρ0 : 0 < ρ := (inv_pos.mpr hrm0).trans hρ1
    have hc_c : ContinuousOn (fun w => c (σ.1, false) (σ.1, true) 0 (p.1, w)) (Metric.sphere 0 ρ) :=
      (hc _ _).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => by
        have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
        exact ⟨⟨hp.1.1.trans (hr_r₁.trans hrm), fun h => absurd rfl h⟩,
          ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
    have hf_t : ContinuousOn (fun w =>
        contactRepairFactor1 (E := ℂ) 2 r₁ c (σ.1, true) 0 (p.1, w⁻¹)) (Metric.sphere 0 ρ) :=
      (hf_d _).continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_id.inv₀ fun w hw =>
          norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hρ0))) fun w hw => by
        have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
        exact ⟨hp.1.1.trans hr_r₁, by rw [norm_inv, hwn]; exact hρinv⟩
    have hf_f : ContinuousOn (fun w =>
        contactRepairFactor1 (E := ℂ) 2 r₁ c (σ.1, false) 0 (p.1, w)) (Metric.sphere 0 ρ) :=
      (hf_d _).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => by
        have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
        exact ⟨hp.1.1.trans hr_r₁, hwn ▸ hρ2⟩
    have hmult : ContinuousOn (fun w : ℂ =>
        p1p1Mult 2 2 (σ.1, false) (σ.1, true) (p.1, w)) (Metric.sphere 0 ρ) := by
      simp only [p1p1Mult, p1FactorMult, ↓reduceIte, Bool.false_eq_true, one_mul, zpow_two]
      exact continuousOn_id.mul continuousOn_id
    have hdelta : ∀ w : ℂ, p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ c l 0)
        (σ.1, false) (σ.1, true) (p.1, w) =
        p1p1Mult 2 2 (σ.1, false) (σ.1, true) (p.1, w) *
          contactRepairFactor1 (E := ℂ) 2 r₁ c (σ.1, true) 0 (p.1, w⁻¹) -
          contactRepairFactor1 (E := ℂ) 2 r₁ c (σ.1, false) 0 (p.1, w) := fun w => by
      simp [p1p1CechDelta0, p1p1Read, p1p1Coord, p1FactorCoord]
    simp_rw [hdelta]
    exact hc_c.sub ((hmult.mul hf_t).sub hf_f)
  have hv_eq_on : ∀ (ρ : ℝ), r_mid⁻¹ < ρ → ρ < r_mid → ρ⁻¹ < r_mid →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
        v₁₂ (σ.1, false) (σ.1, true) 0 (p.1, w) =
          α * v₂ (σ.1, false) (σ.1, true) 0 (p.1, w) + v₁ (σ.1, false) (σ.1, true) 0 (p.1, w) := by
    intro ρ hρ1 hρ2 hρinv w hw
    have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
    have hc_eq := heq (σ.1, false) (σ.1, true) (p.1, w)
      ⟨⟨hp.1.1.trans (hr_r₁.trans hrm), fun h => absurd rfl h⟩, ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
    have hf_t := hf12_eq (σ.1, true) (p.1, w⁻¹)
      ⟨hp.1.1.trans hr_r₁, by rw [norm_inv, hwn]; exact hρinv⟩
    have hf_f := hf12_eq (σ.1, false) (p.1, w) ⟨hp.1.1.trans hr_r₁, hwn ▸ hρ2⟩
    dsimp only [v₁₂, v₁, v₂, f₁₂, f₁, f₂, p1p1CechDelta0, p1p1Read, p1p1Coord, p1FactorCoord]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hc_eq, hf_t, hf_f]
    ring
  have hf2_comb : contactRepairFactor2 (E := ℂ) 2 r₂ v₁₂ σ 0 p =
      α * contactRepairFactor2 (E := ℂ) 2 r₂ v₂ σ 0 p +
        contactRepairFactor2 (E := ℂ) 2 r₂ v₁ σ 0 p := by
    unfold contactRepairFactor2
    split_ifs
    · have hcongr : p1LaurentSouth r₂ (fun w => v₁₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 =
          p1LaurentSouth r₂ (fun w => α * v₂ (σ.1, false) (σ.1, true) 0 (p.1, w) +
            v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 := by
        unfold p1LaurentSouth
        congr 1
        refine circleIntegral.integral_congr (inv_pos.mpr hr₂0).le fun w hw => ?_
        dsimp only
        rw [hv_eq_on r₂⁻¹ hrm_inv_r₂inv hr₂inv_lt_rm (by rw [inv_inv]; exact hr₂_rm) w hw]
      rw [hcongr, ft13_laurentSouth_combine r₂ _ _ p.2 α
        (circleIntegrable_south hr₂0 (hp.2.1.trans hr_r₂)
          (hv_cont c₂ hc₂ hf2_diff r₂⁻¹ hrm_inv_r₂inv hr₂inv_lt_rm (by rw [inv_inv]; exact hr₂_rm)))
        (circleIntegrable_south hr₂0 (hp.2.1.trans hr_r₂)
          (hv_cont c₁ hc₁ hf1_diff r₂⁻¹ hrm_inv_r₂inv hr₂inv_lt_rm (by rw [inv_inv]; exact hr₂_rm)))]
      ring
    · have hcongr : p1LaurentNorth r₂ (fun w => v₁₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 =
          p1LaurentNorth r₂ (fun w => α * v₂ (σ.1, false) (σ.1, true) 0 (p.1, w) +
            v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 := by
        unfold p1LaurentNorth
        congr 2
        refine circleIntegral.integral_congr hr₂0.le fun w hw => ?_
        dsimp only
        rw [hv_eq_on r₂ hrm_inv_r₂ hr₂_rm hr₂inv_lt_rm w hw]
      rw [hcongr]
      exact ft13_laurentNorth_combine r₂ _ _ p.2 α
        (circleIntegrable_north hr₂0 (hp.2.1.trans hr_r₂)
          (hv_cont c₂ hc₂ hf2_diff r₂ hrm_inv_r₂ hr₂_rm hr₂inv_lt_rm))
        (circleIntegrable_north hr₂0 (hp.2.1.trans hr_r₂)
          (hv_cont c₁ hc₁ hf1_diff r₂ hrm_inv_r₂ hr₂_rm hr₂inv_lt_rm))
  change f₁₂ σ 0 p + contactRepairFactor2 (E := ℂ) 2 r₂ v₁₂ σ 0 p =
    α * (f₂ σ 0 p + contactRepairFactor2 (E := ℂ) 2 r₂ v₂ σ 0 p) +
      (f₁ σ 0 p + contactRepairFactor2 (E := ℂ) 2 r₂ v₁ σ 0 p)
  dsimp only [f₁₂, f₁, f₂]
  rw [hf12_eq σ p hpU, hf2_comb]
  ring


private theorem c1FixedPrimitive_combine (n : ℕ) (a : Index) (k : Index → ℂ) (L q₁ q₂ : D5Poly)
    (c : ℂ) :
    c1FixedPrimitive n a k L (q₁ + c • q₂) =
      c1FixedPrimitive n a k L q₁ + c • c1FixedPrimitive n a k L q₂ := by
  simp only [c1FixedPrimitive, wRayI2, map_add, map_smul, wRayD_smul, smul_add, sub_eq_add_neg,
    neg_add, smul_neg]
  module

private theorem ft13_contactPolynomialSymbol_cochain1 (n : ℕ) {r_mid s : ℝ} (h1 : 0 < r_mid) (hle : r_mid ≤ s)
    {a : WChart1} (ha : ∀ e, IsP1P1Cochain1 s (fun u v p => (a u v p).coeff e)) (e : Index →₀ ℕ) :
    IsP1P1Cochain1 r_mid (fun u v p => (contactPolynomialSymbol n u p (a u v p)).coeff e) := by
  intro u v
  have hrew : (fun p => (contactPolynomialSymbol n u p (a u v p)).coeff e) =
      fun p => ((n : ℂ) + 1)⁻¹ * ∑ α : Index, wNullFrame u p α *
        (((e α : ℂ) + 1) * (a u v p).coeff (e + Finsupp.single α 1)) := by
    funext p
    simp only [contactPolynomialSymbol, coeff_smul, smul_eq_mul, wRayD_coeff_eq]
  dsimp only
  rw [hrew]
  refine (DifferentiableOn.fun_sum fun α _ => ?_).const_mul (((n : ℂ) + 1)⁻¹)
  exact (wNullFrame_differentiable u α).differentiableOn.mul
    (((ha _ u v).mono fun _ hp => ft13_p1p1Overlap_mono h1 hle hp).const_mul ((e α : ℂ) + 1))

private theorem ft13_repairDegree_combine [FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairSeriesHyp T_holo_circle_integral_differentiable] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] (n : ℕ) {r s R : ℝ} (h1 : 1 < r) (h2 : r < s) (h3 : s < R)
    {D₁ D₂ : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly} (c : ℂ)
    (hco₁ : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D₁ i j k z).coeff e))
    (hco₂ : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D₂ i j k z).coeff e))
    (hcoc₁ : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D₁ i j k z).coeff e))
    (hcoc₂ : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D₂ i j k z).coeff e))
    (hhom₁ : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D₁ i j k z ∈ d5Hom (n + 1))
    (hhom₂ : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D₂ i j k z ∈ d5Hom (n + 1))
    (i j : P1P1Chart) {z : ℂ × ℂ} (hz : z ∈ p1p1Overlap r i j) :
    ft13RepairDegree n r s (fun a b d q => D₁ a b d q + c • D₂ a b d q) i j z =
      ft13RepairDegree n r s D₁ i j z + c • ft13RepairDegree n r s D₂ i j z := by
  let r_mid := (r + 3 * s) / 4
  have h1_rm : 1 < r_mid := by dsimp [r_mid]; linarith
  have hrm_s : r_mid < s := by dsimp [r_mid]; linarith
  have hhalf_rm : (r + s) / 2 < r_mid := by dsimp [r_mid]; linarith
  have hr_rm : r ≤ r_mid := by dsimp [r_mid]; linarith
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hrm0 : 0 < r_mid := zero_lt_one.trans h1_rm
  let D₁₂ : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly :=
    fun a b d q => D₁ a b d q + c • D₂ a b d q
  let a₁ := contactRepairPolynomialFirst (n + 1) s D₁
  let a₂ := contactRepairPolynomialFirst (n + 1) s D₂
  let a₁₂ := contactRepairPolynomialFirst (n + 1) s D₁₂
  have ha₁_co := (C_5_contact_repair_polynomial_first_spec (n + 1) s R (h1.trans h2) h3 D₁
    hco₁ hcoc₁ hhom₁).1
  have ha₂_co := (C_5_contact_repair_polynomial_first_spec (n + 1) s R (h1.trans h2) h3 D₂
    hco₂ hcoc₂ hhom₂).1
  have ha_eq : ∀ u v, ∀ p ∈ p1p1Overlap r_mid u v, a₁₂ u v p = a₁ u v p + c • a₂ u v p := by
    intro u v p hp
    unfold a₁₂ a₁ a₂ contactRepairPolynomialFirst
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcoeff_rew : (fun x y w q => (D₁₂ x y w q).coeff e) =
        fun x y w q => c * (D₂ x y w q).coeff e + (D₁ x y w q).coeff e := by
      funext x y w q
      simp only [D₁₂, d5_coeff_add, coeff_smul, smul_eq_mul]
      ring
    rw [hcoeff_rew, contactRepairContourCochain_combine h1_rm hrm_s h3 c (hco₁ e) (hco₂ e) u v hp,
      smul_monomial, smul_eq_mul, add_comm, ← map_add]
  let b₁ := contactRepairPolynomialSecond n s r a₁
  let b₂ := contactRepairPolynomialSecond n s r a₂
  let b₁₂ := contactRepairPolynomialSecond n s r a₁₂
  have hb_eq : ∀ σ, ∀ p ∈ p1p1ChartDomain r, b₁₂ σ p = b₁ σ p + c • b₂ σ p := by
    intro σ p hp
    unfold b₁₂ b₁ b₂ contactRepairPolynomialSecond
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have heq_sym : ∀ u v, ∀ q ∈ p1p1Overlap r_mid u v,
        (contactPolynomialSymbol n u q (a₁₂ u v q)).coeff e =
          c * (contactPolynomialSymbol n u q (a₂ u v q)).coeff e +
            (contactPolynomialSymbol n u q (a₁ u v q)).coeff e := by
      intro u v q hq
      rw [ha_eq u v q hq]
      simp only [contactPolynomialSymbol, map_add, wRayD_smul, smul_add, d5_coeff_add, coeff_smul,
        smul_eq_mul]
      ring
    rw [contactRepairLinePrimitive_combine
        (c₁ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₁ u v q)).coeff e)
        (c₂ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₂ u v q)).coeff e)
        (c₁₂ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₁₂ u v q)).coeff e)
        h1 h2 hhalf_rm c
        (ft13_contactPolynomialSymbol_cochain1 n hrm0 hrm_s.le ha₁_co e)
        (ft13_contactPolynomialSymbol_cochain1 n hrm0 hrm_s.le ha₂_co e)
        heq_sym σ hp,
      smul_monomial, smul_eq_mul, add_comm, ← map_add]
  have hz_rm : z ∈ p1p1Overlap r_mid i j := ft13_p1p1Overlap_mono hr0 hr_rm hz
  have hz_dom : z ∈ p1p1ChartDomain r := ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩
  have hzc_dom : p1p1Coord i j z ∈ p1p1ChartDomain r := by
    have hsw := ft13_p1p1Overlap_swap hr0 hz
    exact ⟨⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩
  change a₁₂ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n b₁₂ j (p1p1Coord i j z) -
      contactPolynomialLift n b₁₂ i z) =
    (a₁ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n b₁ j (p1p1Coord i j z) -
      contactPolynomialLift n b₁ i z)) +
    c • (a₂ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n b₂ j (p1p1Coord i j z) -
      contactPolynomialLift n b₂ i z))
  have hui : contactPolynomialLift n b₁₂ i z =
      contactPolynomialLift n b₁ i z + c • contactPolynomialLift n b₂ i z := by
    unfold contactPolynomialLift
    rw [hb_eq i z hz_dom, c1FixedPrimitive_combine]
  have huj : contactPolynomialLift n b₁₂ j (p1p1Coord i j z) =
      contactPolynomialLift n b₁ j (p1p1Coord i j z) +
        c • contactPolynomialLift n b₂ j (p1p1Coord i j z) := by
    unfold contactPolynomialLift
    rw [hb_eq j (p1p1Coord i j z) hzc_dom, c1FixedPrimitive_combine]
  rw [ha_eq i j z hz_rm, hui, huj]
  module

private def ft13CutLinear (σ : P1P1Chart) (α : Index) (a : Fin 5) (w : P9Pt) : ℂ :=
  let s : ℂ := if α.1 = α.2 then 1 else -1
  let d : Index := (α.1 + 1, α.2 + 1)
  if d.1 = (if σ.1 then 1 else 0) then
    if d.2 = (if σ.2 then 1 else 0) then
      if a = 0 then s else if a = 3 then s * w 4 else 0
    else if a = 3 then -s else 0
  else if d.2 = (if σ.2 then 1 else 0) then
    if a = 1 then s else 0
  else 0


private theorem ft13_cutPoint_eq_sum_normal (σ : P1P1Chart) (α : Index) (w : P9Pt) :
    ft13CutPoint σ w α = ∑ a ∈ k5NormalIdx, w a * ft13CutLinear σ α a w := by
  have hsum : ∑ a ∈ k5NormalIdx, w a * ft13CutLinear σ α a w =
      w 0 * ft13CutLinear σ α 0 w + w 1 * ft13CutLinear σ α 1 w + w 3 * ft13CutLinear σ α 3 w := by
    simp [k5NormalIdx, add_assoc]
  rw [hsum]
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases α with ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [ft13CutPoint, ft13SympFlip, ft13AmbientLabel, ft13CutLinear] <;> ring


private theorem ft13_cutLinear_differentiable (σ : P1P1Chart) (α : Index) (a : Fin 5) :
    Differentiable ℂ (ft13CutLinear σ α a) := by
  unfold ft13CutLinear
  dsimp only
  by_cases h1 : α.1 + 1 = (if σ.1 then 1 else 0)
  · by_cases h2 : α.2 + 1 = (if σ.2 then 1 else 0)
    · by_cases ha0 : a = 0
      · simp only [h1, h2, ha0, ↓reduceIte]; exact differentiable_const _
      · by_cases ha3 : a = 3
        · simp only [h1, h2, ha0, ↓reduceIte]
          rw [ha3]
          simp only [↓reduceIte]
          exact (differentiable_const _).mul (differentiable_apply 4)
        · simp only [h1, h2, ha0, ha3, ↓reduceIte]; exact differentiable_const _
    · by_cases ha3 : a = 3
      · simp only [h1, h2, ha3, ↓reduceIte]; exact differentiable_const _
      · simp only [h1, h2, ha3, ↓reduceIte]; exact differentiable_const _
  · by_cases h2 : α.2 + 1 = (if σ.2 then 1 else 0)
    · by_cases ha1 : a = 1
      · simp only [h1, h2, ha1, ↓reduceIte]; exact differentiable_const _
      · simp only [h1, h2, ha1, ↓reduceIte]; exact differentiable_const _
    · simp only [h1, h2, ↓reduceIte]; exact differentiable_const _


private theorem ft13_cutLinear_norm_le {δ r : ℝ} (hr : 1 ≤ r) (σ : P1P1Chart) (α : Index)
    (a : Fin 5) {w : P9Pt} (hw : w ∈ k5Tube δ r) :
    ‖ft13CutLinear σ α a w‖ ≤ r := by
  have hs : ‖(if α.1 = α.2 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
  have h0r : (0 : ℝ) ≤ r := zero_le_one.trans hr
  have hw4 : ‖w 4‖ ≤ r := hw.2.2.2.2.le
  unfold ft13CutLinear
  dsimp only
  by_cases h1 : α.1 + 1 = (if σ.1 then 1 else 0)
  · by_cases h2 : α.2 + 1 = (if σ.2 then 1 else 0)
    · by_cases ha0 : a = 0
      · simp only [h1, h2, ha0, ↓reduceIte, hs]; exact hr
      · by_cases ha3 : a = 3
        · simp only [h1, h2, ha0, ↓reduceIte]
          rw [ha3]
          simp only [↓reduceIte, norm_mul, hs, one_mul]
          exact hw4
        · simp only [h1, h2, ha0, ha3, ↓reduceIte, norm_zero]; exact h0r
    · by_cases ha3 : a = 3
      · simp only [h1, h2, ha3, ↓reduceIte, norm_neg, hs]; exact hr
      · simp only [h1, h2, ha3, ↓reduceIte, norm_zero]; exact h0r
  · by_cases h2 : α.2 + 1 = (if σ.2 then 1 else 0)
    · by_cases ha1 : a = 1
      · simp only [h1, h2, ha1, ↓reduceIte, hs]; exact hr
      · simp only [h1, h2, ha1, ↓reduceIte, norm_zero]; exact h0r
    · simp only [h1, h2, ↓reduceIte, norm_zero]; exact h0r


private def firstNonzeroIdx (e : Index →₀ ℕ) : Index :=
  if e (0, 0) ≠ 0 then (0, 0)
  else if e (0, 1) ≠ 0 then (0, 1)
  else if e (1, 0) ≠ 0 then (1, 0)
  else (1, 1)


private theorem firstNonzeroIdx_pos {e : Index →₀ ℕ} (h : 0 < e.degree) :
    0 < e (firstNonzeroIdx e) := by
  have hsum : e.degree = e (0, 0) + e (0, 1) + e (1, 0) + e (1, 1) := by
    rw [finsupp_degree_eq_sum_local e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    ring
  unfold firstNonzeroIdx
  split_ifs <;> omega


private theorem degree_sub_single_pos {e : Index →₀ ℕ} {α : Index} (h : 0 < e α) :
    (e - Finsupp.single α 1).degree + 1 = e.degree := by
  rw [finsupp_degree_eq_sum_local e, finsupp_degree_eq_sum_local (e - Finsupp.single α 1),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
  have hrest : ∑ β ∈ Finset.univ.erase α, ((e - Finsupp.single α 1 : Index →₀ ℕ) β) =
      ∑ β ∈ Finset.univ.erase α, e β :=
    Finset.sum_congr rfl fun β hβ => by
      simp only [Finsupp.tsub_apply, finsupp_single_one_ne α β (Finset.ne_of_mem_erase hβ),
        tsub_zero]
  rw [hrest]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  omega


private def strip3Idx (e : Index →₀ ℕ) : Index × Index × Index :=
  let α₁ := firstNonzeroIdx e
  let e₁ := e - Finsupp.single α₁ 1
  let α₂ := firstNonzeroIdx e₁
  let e₂ := e₁ - Finsupp.single α₂ 1
  let α₃ := firstNonzeroIdx e₂
  (α₁, α₂, α₃)


private def strip3Rem (e : Index →₀ ℕ) : Index →₀ ℕ :=
  let α₁ := firstNonzeroIdx e
  let e₁ := e - Finsupp.single α₁ 1
  let α₂ := firstNonzeroIdx e₁
  let e₂ := e₁ - Finsupp.single α₂ 1
  let α₃ := firstNonzeroIdx e₂
  e₂ - Finsupp.single α₃ 1


private theorem strip3_spec {n : ℕ} {e : Index →₀ ℕ} (he : e.degree = n + 3) :
    (strip3Rem e).degree = n ∧
      e = Finsupp.single (strip3Idx e).1 1 + Finsupp.single (strip3Idx e).2.1 1 +
        Finsupp.single (strip3Idx e).2.2 1 + strip3Rem e := by
  let α₁ := firstNonzeroIdx e
  let e₁ := e - Finsupp.single α₁ 1
  have h1 : 0 < e α₁ := firstNonzeroIdx_pos (by omega)
  have hd1 : e₁.degree = n + 2 := by
    have := degree_sub_single_pos h1
    dsimp only [e₁]
    omega
  let α₂ := firstNonzeroIdx e₁
  let e₂ := e₁ - Finsupp.single α₂ 1
  have h2 : 0 < e₁ α₂ := firstNonzeroIdx_pos (by omega)
  have hd2 : e₂.degree = n + 1 := by
    have := degree_sub_single_pos h2
    dsimp only [e₂]
    omega
  let α₃ := firstNonzeroIdx e₂
  let e₃ := e₂ - Finsupp.single α₃ 1
  have h3 : 0 < e₂ α₃ := firstNonzeroIdx_pos (by omega)
  have hd3 : e₃.degree = n := by
    have := degree_sub_single_pos h3
    dsimp only [e₃]
    omega
  have hadd_sub : ∀ (f : Index →₀ ℕ) (α : Index), 0 < f α →
      f = Finsupp.single α 1 + (f - Finsupp.single α 1) := by
    intro f α hα
    ext β
    by_cases hβα : β = α
    · subst hβα
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, finsupp_single_one_ne α β hβα,
        tsub_zero, zero_add]
  refine ⟨hd3, ?_⟩
  change e = Finsupp.single α₁ 1 + Finsupp.single α₂ 1 + Finsupp.single α₃ 1 + e₃
  have ha1 : e = Finsupp.single α₁ 1 + e₁ := hadd_sub e α₁ h1
  have ha2 : e₁ = Finsupp.single α₂ 1 + e₂ := hadd_sub e₁ α₂ h2
  have ha3 : e₂ = Finsupp.single α₃ 1 + e₃ := hadd_sub e₂ α₃ h3
  rw [ha1, ha2, ha3]
  abel

private def ft13CubicSplit (n : ℕ) (P : D5Poly) (α₁ α₂ α₃ : Index) : D5Poly :=
  ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset,
    if strip3Idx e = (α₁, α₂, α₃) then monomial (strip3Rem e) (P.coeff e) else 0


private theorem ft13_cubicSplit_eval {n : ℕ} {P : D5Poly} (hP : P ∈ d5Hom (n + 3)) (y : Index → ℂ) :
    eval y P = ∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index,
      y α₁ * y α₂ * y α₃ * eval y (ft13CubicSplit n P α₁ α₂ α₃) := by
  let S := (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset
  have hPeq : P = ∑ e ∈ S, monomial e (P.coeff e) := by
    ext d
    rw [coeff_sum]
    by_cases hd : d.degree = n + 3
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [coeff_monomial, hed]
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mpr hd) hnot
    · rw [hP.coeff_eq_zero hd]
      symm
      refine Finset.sum_eq_zero fun e he => ?_
      have hne : e ≠ d := fun h =>
        hd (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mp he)
      simp [coeff_monomial, hne]
  have hsingle : ∀ γ : Index, ((Finsupp.single γ 1).prod fun x k => y x ^ k) = y γ :=
    fun γ => by simp [Finsupp.prod_single_index]
  have hterm : ∀ e ∈ S, eval y (monomial e (P.coeff e)) =
      ∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index,
        y α₁ * y α₂ * y α₃ *
          eval y (if strip3Idx e = (α₁, α₂, α₃) then monomial (strip3Rem e) (P.coeff e) else 0) := by
    intro e he
    have hdeg : e.degree = n + 3 :=
      (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mp he
    obtain ⟨_, hdecomp⟩ := strip3_spec hdeg
    rcases hidx : strip3Idx e with ⟨β₁, β₂, β₃⟩
    rw [hidx] at hdecomp
    rw [Finset.sum_eq_single β₁]
    · rw [Finset.sum_eq_single β₂]
      · rw [Finset.sum_eq_single β₃]
        · simp only [↓reduceIte, eval_monomial]
          have hprod : (e.prod fun i k => y i ^ k) =
              y β₁ * y β₂ * y β₃ * ((strip3Rem e).prod fun i k => y i ^ k) := by
            conv_lhs => rw [hdecomp]
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            change ((Finsupp.single β₁ 1).prod fun x k => y x ^ k) *
                ((Finsupp.single β₂ 1).prod fun x k => y x ^ k) *
                ((Finsupp.single β₃ 1).prod fun x k => y x ^ k) *
                ((strip3Rem e).prod fun x k => y x ^ k) = _
            rw [hsingle β₁, hsingle β₂, hsingle β₃]
          rw [hprod]
          ring
        · intro γ _ hγ
          have hne : ¬((β₁, β₂, β₃) = (β₁, β₂, γ)) := fun h => hγ (Prod.mk.inj (Prod.mk.inj h).2).2.symm
          simp [hne]
        · simp
      · intro γ _ hγ
        refine Finset.sum_eq_zero fun δ _ => ?_
        have hne : ¬((β₁, β₂, β₃) = (β₁, γ, δ)) := fun h => hγ (Prod.mk.inj (Prod.mk.inj h).2).1.symm
        simp [hne]
      · simp
    · intro γ _ hγ
      refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun ε _ => ?_
      have hne : ¬((β₁, β₂, β₃) = (γ, δ, ε)) := fun h => hγ (Prod.mk.inj h).1.symm
      simp [hne]
    · simp
  conv_lhs => rw [hPeq, map_sum]
  rw [Finset.sum_congr rfl hterm]
  simp only [ft13CubicSplit, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α₂ _ => ?_
  rw [Finset.sum_comm]

private theorem ft13_poly_coeff_norm_le_of_eval_unit [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] (P : D5Poly) {M : ℝ}
    (hbd : ∀ y : Index → ℂ, ‖y‖ ≤ 1 → ‖eval y P‖ ≤ M) (e : Index →₀ ℕ) :
    ‖P.coeff e‖ ≤ M := by
  have hdiff : DifferentiableOn ℂ (fun y : Index → ℂ => eval y P) (Metric.ball 0 2) := by
    have heq : (fun y : Index → ℂ => eval y P) =
        fun y => ∑ d ∈ P.support, P.coeff d *
          (y (0, 0) ^ d (0, 0) * y (0, 1) ^ d (0, 1) * y (1, 0) ^ d (1, 0) * y (1, 1) ^ d (1, 1)) := by
      funext y
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      ring
    rw [heq]
    exact (Differentiable.fun_sum fun d _ => (differentiable_const _).mul
      (((((differentiable_apply (0, 0)).pow (d (0, 0))).mul
        ((differentiable_apply (0, 1)).pow (d (0, 1)))).mul
        ((differentiable_apply (1, 0)).pow (d (1, 0)))).mul
        ((differentiable_apply (1, 1)).pow (d (1, 1))))).differentiableOn
  have htorus : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = 1) → ‖eval y P‖ ≤ M := fun y hy =>
    hbd y ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun α => (hy α).le)
  rw [← ft13_taylorCoeff4_eval_poly P e,
    ft13_taylorCoeff4_eq_cauchyCoeff4 zero_lt_one (by norm_num : (1 : ℝ) < 2) hdiff]
  simpa [inv_one, one_pow] using ft13_cauchyCoeff4_norm_le zero_lt_one (fun y => eval y P) e htorus


private theorem card_degree_eq_le (m : ℕ) :
    ((Finsupp.finite_of_degree_eq (σ := Index) m).toFinset.card : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := by
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  let φ : (Index →₀ ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun e => ((e (0, 0), e (0, 1)), (e (1, 0), e (1, 1)))
  have hφ_inj : Set.InjOn φ (S : Set (Index →₀ ℕ)) := by
    intro e₁ _ e₂ _ heq
    ext ⟨a, b⟩
    have h1 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) heq
    have h2 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) heq
    have h3 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) heq
    have h4 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) heq
    fin_cases a <;> fin_cases b <;> assumption
  let B := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1))
  have hsub : S.image φ ⊆ B := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    have hd : e.degree = m :=
      (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
    have hle : ∀ α : Index, e α < m + 1 := fun α => by
      have h1 : e α ≤ e.degree := by
        rw [finsupp_degree_eq_sum_local e]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
      omega
    simp only [B, φ, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hle (0, 0), hle (0, 1)⟩, ⟨hle (1, 0), hle (1, 1)⟩⟩
  have hcard : S.card ≤ (m + 1) ^ 4 := by
    calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ B.card := Finset.card_le_card hsub
      _ = (m + 1) ^ 4 := by simp [B, Finset.card_product]; ring
  exact_mod_cast hcard


private theorem ft13_cubicSplit_eval_norm_le {n : ℕ} {P : D5Poly} {M : ℝ} (hM : 0 ≤ M)
    (hP_coeff : ∀ e, ‖P.coeff e‖ ≤ M) (α₁ α₂ α₃ : Index) (y : Index → ℂ) :
    ‖eval y (ft13CubicSplit n P α₁ α₂ α₃)‖ ≤ ((n : ℝ) + 4) ^ 4 * M * ‖y‖ ^ n := by
  unfold ft13CubicSplit
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset,
      ‖eval y (if strip3Idx e = (α₁, α₂, α₃) then monomial (strip3Rem e) (P.coeff e) else 0)‖ ≤
        M * ‖y‖ ^ n := by
    intro e he
    split_ifs
    · have hdeg : e.degree = n + 3 :=
        (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mp he
      have hrem : (strip3Rem e).degree = n := (strip3_spec hdeg).1
      rw [eval_monomial, norm_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_prod]
      have hprod : ∏ α : Index, ‖y α ^ strip3Rem e α‖ ≤ ‖y‖ ^ n := by
        calc ∏ α : Index, ‖y α ^ strip3Rem e α‖
            = ∏ α : Index, ‖y α‖ ^ strip3Rem e α := Finset.prod_congr rfl fun _ _ => norm_pow _ _
          _ ≤ ∏ α : Index, ‖y‖ ^ strip3Rem e α :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun α _ =>
                pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y α) _
          _ = ‖y‖ ^ (∑ α : Index, strip3Rem e α) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = ‖y‖ ^ n := by rw [← finsupp_degree_eq_sum_local (strip3Rem e), hrem]
      exact mul_le_mul (hP_coeff e) hprod (by positivity) hM
    · rw [map_zero, norm_zero]
      positivity
  calc ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset,
          ‖eval y (if strip3Idx e = (α₁, α₂, α₃) then monomial (strip3Rem e) (P.coeff e) else 0)‖
      ≤ ∑ _e ∈ (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset, (M * ‖y‖ ^ n) :=
        Finset.sum_le_sum hterm
    _ = ((Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset.card : ℝ) * (M * ‖y‖ ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n + 3 : ℕ) : ℝ) + 1) ^ 4 * (M * ‖y‖ ^ n) :=
        mul_le_mul_of_nonneg_right (card_degree_eq_le (n + 3)) (by positivity)
    _ = ((n : ℝ) + 4) ^ 4 * M * ‖y‖ ^ n := by push_cast; ring

private theorem ft13_isK5CocycleOn_mono [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (hcoc : ft13IsK5CocycleOn δ₂ R₂ h) :
    ft13IsK5CocycleOn δ₁ R₁ h :=
  fun i j k l z h1 h2 h3 t1 t2 t3 t4 =>
    hcoc i j k l z h1 h2 h3
      (ft13_tripleTube_mono hδ hR₁ hR j k l t1)
      (ft13_tripleTube_mono hδ hR₁ hR i k l t2)
      (ft13_tripleTube_mono hδ hR₁ hR i j l t3)
      (ft13_tripleTube_mono hδ hR₁ hR i j k t4)


private theorem ft13_repairRaw_zero [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] (r s : ℝ) (i j : K5Chart) (w : P9Pt) :
    ft13RepairRaw r s 0 i j w = 0 := by
  unfold ft13RepairRaw
  have hterm0 : ∀ n : ℕ,
      ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) 0)) i j w = 0 := by
    intro n
    have hnp0 : ft13NormalPart (n + 3) 0 = 0 := by
      funext σ τ υ q
      unfold ft13NormalPart ft13TaylorPoly4
      refine Finset.sum_eq_zero fun e _ => ?_
      have htc0 : ft13TaylorCoeff4 (ft13SourceDefect 0 σ τ υ q) e = 0 := by
        have hsd0 : ft13SourceDefect 0 σ τ υ q = fun _ => 0 := by
          funext _; simp [ft13SourceDefect]
        rw [hsd0, ft13_taylorCoeff4_eq_cauchyCoeff4 (ρ := 1) (ρ₁ := 2) zero_lt_one (by norm_num)
          (differentiableOn_const 0)]
        have hle := ft13_cauchyCoeff4_norm_le (M := 0) zero_lt_one (fun _ => (0 : ℂ)) e
          fun _ _ => by simp
        rw [zero_mul] at hle
        exact norm_le_zero_iff.mp hle
      rw [htc0, map_zero]
    rw [hnp0, ft13_repairDegree_zero]
    simp [ft13ReadBack]
  simp [hterm0]


private theorem nat_add_four_pow_five_le (n : ℕ) :
    ((n : ℝ) + 4) ^ 4 * ((n : ℝ) + 3) ≤ (32 : ℝ) ^ 4 * (32 : ℝ) ^ n := by
  have h2 : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  have hle : (n : ℝ) + 4 ≤ (2 : ℝ) ^ (n + 4) := by
    simpa [Nat.cast_add] using h2 (n + 4)
  have h3le : (n : ℝ) + 3 ≤ (n : ℝ) + 4 := by linarith
  calc ((n : ℝ) + 4) ^ 4 * ((n : ℝ) + 3)
      ≤ ((n : ℝ) + 4) ^ 4 * ((n : ℝ) + 4) :=
        mul_le_mul_of_nonneg_left h3le (by positivity)
    _ = ((n : ℝ) + 4) ^ 5 := by ring
    _ ≤ ((2 : ℝ) ^ (n + 4)) ^ 5 := pow_le_pow_left₀ (by positivity) hle 5
    _ = (32 : ℝ) ^ 4 * (32 : ℝ) ^ n := by
        rw [← pow_mul, show (n + 4) * 5 = 5 * 4 + 5 * n by ring, pow_add, pow_mul, pow_mul]
        norm_num


private theorem k5Multiplier_inv_diff_and_norm [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] {r : ℝ} (hr : 1 < r) (i j : K5Chart) :
    Differentiable ℂ (fun w : P9Pt => (k5Multiplier j i w)⁻¹) ∧
    ∀ {δ : ℝ} {w : P9Pt}, w ∈ ft13OverlapTube δ r j i → ‖(k5Multiplier j i w)⁻¹‖ ≤ r ^ 2 := by
  have hrew : (fun w : P9Pt => (k5Multiplier j i w)⁻¹) =
      fun w => p1p1Mult 1 1 j.swap i.swap (w 2, w 4) :=
    funext fun w => ft13_k5Multiplier_inv_eq_p1p1Mult j i w
  refine ⟨?_, ?_⟩
  · rw [hrew]
    exact (p1p1Mult_one_differentiable j.swap i.swap).comp
      ((differentiable_apply 2).prodMk (differentiable_apply 4))
  · intro δ w hw
    rw [ft13_k5Multiplier_inv_eq_p1p1Mult]
    have fac : ∀ (a b : Bool) (z : ℂ), ‖z‖ < r → ‖p1FactorMult 1 a b z‖ ≤ r := by
      intro a b z hz
      by_cases hab : a = b
      · simp [p1FactorMult, hab, hr.le]
      · simp [p1FactorMult, hab, hz.le]
    rw [p1p1Mult, norm_mul, sq]
    exact mul_le_mul (fac j.swap.1 i.swap.1 (w 2) hw.2.1.1)
      (fac j.swap.2 i.swap.2 (w 4) hw.2.2.1) (norm_nonneg _) (zero_lt_one.trans hr).le


private theorem eval_poly_family_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {m : ℕ} {P : E → D5Poly} {y : E → Index → ℂ}
    (hP_hom : ∀ x ∈ U, P x ∈ d5Hom m)
    (hP_diff : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hy_diff : DifferentiableOn ℂ y U) :
    DifferentiableOn ℂ (fun x => eval (y x) (P x)) U := by
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hy_c : ∀ α : Index, DifferentiableOn ℂ (fun x => y x α) U := fun α =>
    Differentiable.comp_differentiableOn (g := fun f : Index → ℂ => f α)
      (differentiable_apply α) hy_diff
  have hsum_diff : DifferentiableOn ℂ
      (fun x => ∑ e ∈ S, (P x).coeff e *
        (y x (0, 0) ^ e (0, 0) * y x (0, 1) ^ e (0, 1) *
          y x (1, 0) ^ e (1, 0) * y x (1, 1) ^ e (1, 1))) U :=
    DifferentiableOn.fun_sum fun e _ => (hP_diff e).mul
      (((((hy_c (0, 0)).pow (e (0, 0))).mul ((hy_c (0, 1)).pow (e (0, 1)))).mul
        ((hy_c (1, 0)).pow (e (1, 0)))).mul ((hy_c (1, 1)).pow (e (1, 1))))
  refine hsum_diff.congr fun x hx => ?_
  rw [MvPolynomial.eval_eq']
  have hsub : (P x).support ⊆ S := fun e he =>
    (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr
      (by
        change e.degree = m
        rw [← finsupp_weight_one_eq_degree e]
        exact (hP_hom x hx) (MvPolynomial.mem_support_iff.mp he))
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  · intro e _ hnot
    have hc0 : (P x).coeff e = 0 := by
      by_contra hne
      exact hnot (MvPolynomial.mem_support_iff.mpr hne)
    simp [hc0]

private theorem ft13_repairRaw_convergent_and_cubicGauge [FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairSeriesHyp T_5_contact_repair_polynomial_second_spec] [FT13RepairSeriesHyp T_holo_series_differentiable] [FT13RepairSeriesHyp T_holo_osgood] [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] {r s R₀ δ M : ℝ}
    (h1 : 1 < r) (h2 : r < s) (h3 : s < R₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M)
    (hcoc : ft13IsK5CocycleOn δ R₀ h) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (∀ i j, ∀ w ∈ ft13OverlapTube δ' r j i,
        Summable (fun n : ℕ =>
          ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w)) ∧
      (∀ i j, AnalyticOnNhd ℂ (ft13RepairRaw r s h i j) (ft13OverlapTube δ' r j i)) ∧
      (∀ i j, ft13RepairRaw r s h i j ∈ k5CubicGauge (ft13OverlapTube δ' r j i)) := by
  have hR₀ : 1 < R₀ := (h1.trans h2).trans h3
  have hr0 : 0 < r := zero_lt_one.trans h1
  obtain ⟨C₀, C₁, hC₀, hC₁, hB4⟩ := ft13_repairDegree_bound_unit r s R₀ h1 h2 h3
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hden : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hden]
    linarith
  let Kscale : ℝ := (C₁ + 1) * (1 + r)
  let δ' : ℝ := ρ / (64 * Kscale)
  have hδ' : 0 < δ' := by dsimp [δ', Kscale]; positivity
  have hratio : (C₁ + 1) * ((1 + r) * δ') * ρ⁻¹ ≤ 1 / 64 := by
    dsimp [δ', Kscale]
    have h1' : (C₁ + 1) * ((1 + r) * (ρ / (64 * ((C₁ + 1) * (1 + r))))) * ρ⁻¹ = 1 / 64 := by
      field_simp [hρ.ne', show (C₁ + 1) ≠ 0 by positivity, show (1 + r) ≠ 0 by positivity]
    linarith
  have hD_props : ∀ m : ℕ,
      (∀ e, IsP1P1Cochain2 R₀ (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
      (∀ e σ τ υ q, q ∈ p1p1Overlap3 R₀ σ τ υ →
        ‖(ft13NormalPart m h σ τ υ q).coeff e‖ ≤ (R₀ ^ 2 * M) * (ρ⁻¹) ^ m) ∧
      (∀ σ τ υ q, q ∈ p1p1Overlap3 R₀ σ τ υ →
        wRayD (wNullFrame σ q) (ft13NormalPart m h σ τ υ q) = 0) :=
    fun m => ft13_normalPart_props hR₀ hρ hρ_lt hM hh hb m
  have hD_coc : ∀ m e, IsP1P1Cocycle2 1 1 R₀ (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e) :=
    fun m e => ft13_normalPart_cocycle hδ hR₀ hh hcoc m e
  let S : ℕ → WChart1 := fun n => ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)
  have hS_hom : ∀ n σ τ q, q ∈ p1p1Overlap r σ τ → S n σ τ q ∈ d5Hom (n + 3) := by
    intro n σ τ q hq
    exact ((ft13_repairDegree_spec (n + 2) r s R₀ h1 h2 h3 (ft13NormalPart (n + 3) h)
      (hD_props (n + 3)).1 (hD_coc (n + 3))
      (fun a b d p _ => ft13_normalPart_hom (n + 3) h a b d p) (hD_props (n + 3)).2.2).1 σ τ q hq).1
  have hS_holo : ∀ n e, IsP1P1Cochain1 r (fun σ τ q => (S n σ τ q).coeff e) := fun n e =>
    ft13_repairDegree_holo (n + 2) h1 h2 h3 (ft13NormalPart (n + 3) h)
      (hD_props (n + 3)).1 (hD_coc (n + 3))
      (fun a b d p _ => ft13_normalPart_hom (n + 3) h a b d p) (hD_props (n + 3)).2.2 e
  have hS_coeff_bd : ∀ n σ τ q, q ∈ p1p1Overlap r σ τ → ∀ e,
      ‖(S n σ τ q).coeff e‖ ≤
        C₀ * ((n : ℝ) + 3) * (C₁ + 1) ^ (n + 2) * (R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3)) := by
    intro n σ τ q hq e
    have hM_n : 0 ≤ R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3) := by positivity
    have hunit : ∀ x : Index → ℂ, ‖x‖ ≤ 1 →
        ‖eval x (S n σ τ q)‖ ≤
          C₀ * ((n : ℝ) + 3) * (C₁ + 1) ^ (n + 2) * (R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3)) := by
      intro x hx
      have hraw := hB4 (n + 2) (ft13NormalPart (n + 3) h) (R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3)) hM_n
        (hD_props (n + 3)).2.1 σ τ q hq x hx
      have hpow : C₁ ^ (n + 2) ≤ (C₁ + 1) ^ (n + 2) :=
        pow_le_pow_left₀ hC₁ (by linarith) (n + 2)
      have hcast : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
      rw [hcast] at hraw
      exact hraw.trans (by gcongr)
    exact ft13_poly_coeff_norm_le_of_eval_unit (S n σ τ q) hunit e
  let C_piece : ℝ :=
    r ^ 2 * (64 * r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))))
  let termPiece : K5Chart → K5Chart → Fin 5 → Fin 5 → Fin 5 → ℕ → P9Pt → ℂ :=
    fun i j a₁ a₂ a₃ n w =>
      (k5Multiplier j i w)⁻¹ *
        ∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index,
          ft13CutLinear j.swap α₁ a₁ w * ft13CutLinear j.swap α₂ a₂ w * ft13CutLinear j.swap α₃ a₃ w *
            eval (ft13CutPoint j.swap w)
              (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃)
  have hpiece_bd : ∀ i j a₁ a₂ a₃ n, ∀ w ∈ ft13OverlapTube δ' r j i,
      ‖termPiece i j a₁ a₂ a₃ n w‖ ≤ C_piece * (1 / 2 : ℝ) ^ n := by
    intro i j a₁ a₂ a₃ n w hw
    have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap :=
      ft13_p1p1Overlap_swap hr0 hw.2
    have hcut : ‖ft13CutPoint j.swap w‖ ≤ (1 + r) * δ' :=
      ft13_cutPoint_norm_le hδ' h1.le j.swap w hw.1
    have hmult : ‖(k5Multiplier j i w)⁻¹‖ ≤ r ^ 2 :=
      (k5Multiplier_inv_diff_and_norm h1 i j).2 hw
    have hM_coef : 0 ≤ C₀ * ((n : ℝ) + 3) * (C₁ + 1) ^ (n + 2) * (R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3)) := by
      positivity
    have hinner : ∀ α₁ α₂ α₃ : Index,
        ‖ft13CutLinear j.swap α₁ a₁ w * ft13CutLinear j.swap α₂ a₂ w * ft13CutLinear j.swap α₃ a₃ w *
          eval (ft13CutPoint j.swap w)
            (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃)‖ ≤
          r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))) * (1 / 2 : ℝ) ^ n := by
      intro α₁ α₂ α₃
      have hL1 := ft13_cutLinear_norm_le h1.le j.swap α₁ a₁ hw.1
      have hL2 := ft13_cutLinear_norm_le h1.le j.swap α₂ a₂ hw.1
      have hL3 := ft13_cutLinear_norm_le h1.le j.swap α₃ a₃ hw.1
      have hLprod : ‖ft13CutLinear j.swap α₁ a₁ w * ft13CutLinear j.swap α₂ a₂ w *
          ft13CutLinear j.swap α₃ a₃ w‖ ≤ r ^ 3 := by
        rw [norm_mul, norm_mul, pow_succ, pow_two]
        exact mul_le_mul (mul_le_mul hL1 hL2 (norm_nonneg _) hr0.le) hL3 (norm_nonneg _) (by positivity)
      have hev := ft13_cubicSplit_eval_norm_le (n := n) hM_coef
        (hS_coeff_bd n i.swap j.swap _ hq) α₁ α₂ α₃ (ft13CutPoint j.swap w)
      have hpow_y : ‖ft13CutPoint j.swap w‖ ^ n ≤ ((1 + r) * δ') ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) hcut n
      have hpow_comb : ((C₁ + 1) * ((1 + r) * δ') * ρ⁻¹) ^ n ≤ (1 / 64 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) hratio n
      have hev2 : ‖eval (ft13CutPoint j.swap w)
          (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃)‖ ≤
          (32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3)) * (1 / 2 : ℝ) ^ n := by
        calc ‖eval (ft13CutPoint j.swap w)
                (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃)‖
            ≤ ((n : ℝ) + 4) ^ 4 *
                (C₀ * ((n : ℝ) + 3) * (C₁ + 1) ^ (n + 2) * (R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3))) *
                ‖ft13CutPoint j.swap w‖ ^ n := hev
          _ ≤ ((n : ℝ) + 4) ^ 4 *
                (C₀ * ((n : ℝ) + 3) * (C₁ + 1) ^ (n + 2) * (R₀ ^ 2 * M * (ρ⁻¹) ^ (n + 3))) *
                ((1 + r) * δ') ^ n := mul_le_mul_of_nonneg_left hpow_y (by positivity)
          _ = (((n : ℝ) + 4) ^ 4 * ((n : ℝ) + 3)) *
                (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3)) *
                ((C₁ + 1) * ((1 + r) * δ') * ρ⁻¹) ^ n := by
              rw [pow_add (C₁ + 1) n 2, pow_add (ρ⁻¹) n 3,
                mul_pow ((C₁ + 1) * ((1 + r) * δ')) (ρ⁻¹) n,
                mul_pow (C₁ + 1) ((1 + r) * δ') n]
              ring
          _ ≤ ((32 : ℝ) ^ 4 * (32 : ℝ) ^ n) *
                (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3)) * (1 / 64 : ℝ) ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_right (nat_add_four_pow_five_le n) (by positivity))
                hpow_comb (by positivity) (by positivity)
          _ = (32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3)) *
                ((32 : ℝ) * (1 / 64 : ℝ)) ^ n := by rw [mul_pow]; ring
          _ = (32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3)) * (1 / 2 : ℝ) ^ n := by
              norm_num
      rw [norm_mul]
      calc ‖ft13CutLinear j.swap α₁ a₁ w * ft13CutLinear j.swap α₂ a₂ w * ft13CutLinear j.swap α₃ a₃ w‖ *
            ‖eval (ft13CutPoint j.swap w)
              (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃)‖
          ≤ r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3)) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul hLprod hev2 (norm_nonneg _) (by positivity)
        _ = r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))) * (1 / 2 : ℝ) ^ n := by
            ring
    have hsum64 : ‖∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index,
        ft13CutLinear j.swap α₁ a₁ w * ft13CutLinear j.swap α₂ a₂ w * ft13CutLinear j.swap α₃ a₃ w *
          eval (ft13CutPoint j.swap w)
            (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃)‖ ≤
        64 * (r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))) * (1 / 2 : ℝ) ^ n) := by
      have hcard : (Fintype.card Index : ℝ) = 4 := by simp [Fintype.card_prod]
      calc ‖∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index, _‖
          ≤ ∑ α₁ : Index, ‖∑ α₂ : Index, ∑ α₃ : Index, _‖ := norm_sum_le _ _
        _ ≤ ∑ _α₁ : Index, ∑ α₂ : Index, ‖∑ α₃ : Index, _‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ _α₁ : Index, ∑ _α₂ : Index, ∑ α₃ : Index, ‖_‖ :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ _α₁ : Index, ∑ _α₂ : Index, ∑ _α₃ : Index,
              (r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))) *
                (1 / 2 : ℝ) ^ n) :=
            Finset.sum_le_sum fun α₁ _ => Finset.sum_le_sum fun α₂ _ =>
              Finset.sum_le_sum fun α₃ _ => hinner α₁ α₂ α₃
        _ = 64 * (r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))) *
              (1 / 2 : ℝ) ^ n) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            ring
    dsimp only [termPiece]
    rw [norm_mul]
    calc ‖(k5Multiplier j i w)⁻¹‖ * ‖∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index, _‖
        ≤ r ^ 2 * (64 * (r ^ 3 * ((32 : ℝ) ^ 4 * (C₀ * (C₁ + 1) ^ 2 * (R₀ ^ 2 * M * (ρ⁻¹) ^ 3))) *
            (1 / 2 : ℝ) ^ n)) := mul_le_mul hmult hsum64 (norm_nonneg _) (by positivity)
      _ = C_piece * (1 / 2 : ℝ) ^ n := by dsimp [C_piece]; ring
  have hpiece_diff : ∀ i j a₁ a₂ a₃ n,
      DifferentiableOn ℂ (termPiece i j a₁ a₂ a₃ n) (ft13OverlapTube δ' r j i) := by
    intro i j a₁ a₂ a₃ n
    let U := ft13OverlapTube δ' r j i
    have hq_diff : DifferentiableOn ℂ (fun w : P9Pt => p1p1Coord j.swap i.swap (w 2, w 4)) U :=
      (p1p1Coord_differentiableOn h1 j.swap i.swap).comp
        ((differentiable_apply 2).prodMk (differentiable_apply 4)).differentiableOn
        fun _ hw => hw.2
    have hq_maps : Set.MapsTo (fun w : P9Pt => p1p1Coord j.swap i.swap (w 2, w 4)) U
        (p1p1Overlap r i.swap j.swap) := fun _ hw => ft13_p1p1Overlap_swap hr0 hw.2
    refine (k5Multiplier_inv_diff_and_norm h1 i j).1.differentiableOn.mul
      (DifferentiableOn.fun_sum fun α₁ _ => DifferentiableOn.fun_sum fun α₂ _ =>
        DifferentiableOn.fun_sum fun α₃ _ => ?_)
    have hL : DifferentiableOn ℂ (fun w =>
        ft13CutLinear j.swap α₁ a₁ w * ft13CutLinear j.swap α₂ a₂ w * ft13CutLinear j.swap α₃ a₃ w) U :=
      (((ft13_cutLinear_differentiable j.swap α₁ a₁).mul
        (ft13_cutLinear_differentiable j.swap α₂ a₂)).mul
        (ft13_cutLinear_differentiable j.swap α₃ a₃)).differentiableOn
    have hcs_hom : ∀ w ∈ U,
        ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃ ∈
          d5Hom n := by
      intro w _
      refine (d5Hom n).sum_mem fun e he => ?_
      split_ifs
      · exact isHomogeneous_monomial _
          (strip3_spec ((Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mp he)).1
      · exact (d5Hom n).zero_mem
    have hcs_diff : ∀ d, DifferentiableOn ℂ (fun w =>
        (ft13CubicSplit n (S n i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))) α₁ α₂ α₃).coeff d) U := by
      intro d
      simp_rw [ft13CubicSplit, coeff_sum]
      refine DifferentiableOn.fun_sum fun e _ => ?_
      split_ifs
      · simp_rw [coeff_monomial]
        split_ifs
        · exact (hS_holo n e i.swap j.swap).comp hq_diff hq_maps
        · exact differentiableOn_const 0
      · exact differentiableOn_const 0
    exact hL.mul (eval_poly_family_diff hcs_hom hcs_diff
      (ft13_cutPoint_differentiable j.swap).differentiableOn)
  have hpiece_series : ∀ i j a₁ a₂ a₃,
      DifferentiableOn ℂ (fun w => ∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w) (ft13OverlapTube δ' r j i) ∧
      ∀ w ∈ ft13OverlapTube δ' r j i,
        HasSum (fun n : ℕ => termPiece i j a₁ a₂ a₃ n w) (∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w) := by
    intro i j a₁ a₂ a₃
    have hopen := ft13_isOpen_overlapTube δ' r j i
    have hgeom : Summable (fun n : ℕ => C_piece * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_piece
    refine C_holo_series_differentiable P9Pt ℕ (ft13OverlapTube δ' r j i)
      (termPiece i j a₁ a₂ a₃) hopen (hpiece_diff i j a₁ a₂ a₃) ?_
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    exact ⟨ε, hε, hball, fun n => C_piece * (1 / 2 : ℝ) ^ n, hgeom,
      fun n y hy => hpiece_bd i j a₁ a₂ a₃ n y (hball hy)⟩
  have hterm_eq : ∀ i j n, ∀ w ∈ ft13OverlapTube δ' r j i,
      ft13ReadBack (S n) i j w =
        ∑ a₁ ∈ k5NormalIdx, w a₁ *
          (∑ a₂ ∈ k5NormalIdx, w a₂ *
            (∑ a₃ ∈ k5NormalIdx, w a₃ * termPiece i j a₁ a₂ a₃ n w)) := by
    intro i j n w hw
    have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap :=
      ft13_p1p1Overlap_swap hr0 hw.2
    have hswap3 : ∀ (F : Index → Index → Index → Fin 5 → Fin 5 → Fin 5 → ℂ),
        (∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index,
          ∑ a₃ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₁ ∈ k5NormalIdx, F α₁ α₂ α₃ a₃ a₂ a₁) =
        (∑ a₁ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₃ ∈ k5NormalIdx,
          ∑ α₁ : Index, ∑ α₂ : Index, ∑ α₃ : Index, F α₁ α₂ α₃ a₃ a₂ a₁) := by
      intro F
      have h1_sw : ∀ (G : Index → Fin 5 → Fin 5 → Fin 5 → ℂ),
          (∑ α : Index, ∑ a₃ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₁ ∈ k5NormalIdx, G α a₃ a₂ a₁) =
          (∑ a₃ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₁ ∈ k5NormalIdx, ∑ α : Index, G α a₃ a₂ a₁) := by
        intro G
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₃ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
      have hrev3 : ∀ (H : Fin 5 → Fin 5 → Fin 5 → ℂ),
          (∑ a₃ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₁ ∈ k5NormalIdx, H a₃ a₂ a₁) =
          (∑ a₁ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₃ ∈ k5NormalIdx, H a₃ a₂ a₁) := by
        intro H
        calc ∑ a₃ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₁ ∈ k5NormalIdx, H a₃ a₂ a₁
            = ∑ a₃ ∈ k5NormalIdx, ∑ a₁ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, H a₃ a₂ a₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁ ∈ k5NormalIdx, ∑ a₃ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, H a₃ a₂ a₁ :=
                Finset.sum_comm
          _ = ∑ a₁ ∈ k5NormalIdx, ∑ a₂ ∈ k5NormalIdx, ∑ a₃ ∈ k5NormalIdx, H a₃ a₂ a₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1_sw]
      exact hrev3 _
    unfold ft13ReadBack
    rw [ft13_cubicSplit_eval (hS_hom n i.swap j.swap _ hq) (ft13CutPoint j.swap w)]
    simp_rw [ft13_cutPoint_eq_sum_normal j.swap _ w]
    simp only [Finset.sum_mul, Finset.mul_sum, termPiece]
    rw [hswap3]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun α₁ _ =>
        Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun α₃ _ => by ring
  have hraw_factor : ∀ i j, ∀ w ∈ ft13OverlapTube δ' r j i,
      HasSum (fun n : ℕ => ft13ReadBack (S n) i j w)
        (∑ a₁ ∈ k5NormalIdx, w a₁ *
          (∑ a₂ ∈ k5NormalIdx, w a₂ *
            (∑ a₃ ∈ k5NormalIdx, w a₃ * (∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w)))) := by
    intro i j w hw
    have hsum_all : HasSum (fun n : ℕ =>
        ∑ a₁ ∈ k5NormalIdx, w a₁ *
          (∑ a₂ ∈ k5NormalIdx, w a₂ *
            (∑ a₃ ∈ k5NormalIdx, w a₃ * termPiece i j a₁ a₂ a₃ n w)))
        (∑ a₁ ∈ k5NormalIdx, w a₁ *
          (∑ a₂ ∈ k5NormalIdx, w a₂ *
            (∑ a₃ ∈ k5NormalIdx, w a₃ * (∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w)))) := by
      refine hasSum_sum fun a₁ _ => ?_
      refine (hasSum_sum fun a₂ _ => ?_).mul_left (w a₁)
      refine (hasSum_sum fun a₃ _ => ?_).mul_left (w a₂)
      exact ((hpiece_series i j a₁ a₂ a₃).2 w hw).mul_left (w a₃)
    exact hsum_all.congr_fun fun n => hterm_eq i j n w hw
  refine ⟨δ', hδ', ?_, ?_, ?_⟩
  · intro i j w hw
    exact (hraw_factor i j w hw).summable
  · intro i j
    have hdiff : DifferentiableOn ℂ (ft13RepairRaw r s h i j) (ft13OverlapTube δ' r j i) := by
      have hfac_diff : DifferentiableOn ℂ
          (fun w : P9Pt => ∑ a₁ ∈ k5NormalIdx, w a₁ *
            (∑ a₂ ∈ k5NormalIdx, w a₂ *
              (∑ a₃ ∈ k5NormalIdx, w a₃ * (∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w))))
          (ft13OverlapTube δ' r j i) :=
        DifferentiableOn.fun_sum fun a₁ _ => (differentiable_apply a₁).differentiableOn.mul
          (DifferentiableOn.fun_sum fun a₂ _ => (differentiable_apply a₂).differentiableOn.mul
            (DifferentiableOn.fun_sum fun a₃ _ => (differentiable_apply a₃).differentiableOn.mul
              (hpiece_series i j a₁ a₂ a₃).1))
      exact hfac_diff.congr fun w hw => (hraw_factor i j w hw).tsum_eq
    exact C_holo_osgood P9Pt (ft13OverlapTube δ' r j i) (ft13RepairRaw r s h i j)
      (ft13_isOpen_overlapTube δ' r j i) hdiff
  · intro i j x hx
    refine ⟨ft13OverlapTube δ' r j i, ft13_isOpen_overlapTube δ' r j i, hx, Set.Subset.rfl, ?_⟩
    refine ⟨fun a₁ w => ∑ a₂ ∈ k5NormalIdx, w a₂ *
        (∑ a₃ ∈ k5NormalIdx, w a₃ * (∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w)), ?_, ?_⟩
    · intro a₁ _
      refine ⟨fun a₂ w => ∑ a₃ ∈ k5NormalIdx, w a₃ * (∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w),
        ?_, fun _ _ => rfl⟩
      intro a₂ _
      refine ⟨fun a₃ w => ∑' n : ℕ, termPiece i j a₁ a₂ a₃ n w, ?_, fun _ _ => rfl⟩
      intro a₃ _
      exact C_holo_osgood P9Pt (ft13OverlapTube δ' r j i) _
        (ft13_isOpen_overlapTube δ' r j i) (hpiece_series i j a₁ a₂ a₃).1
    · intro w hw
      exact (hraw_factor i j w hw).tsum_eq


private theorem ft13_readBack_coboundary [FT13RepairSeriesHyp T_5_flat_charts_cocycle] [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] {n : ℕ} {r : ℝ} (_hr : 1 < r)
    {S : WChart1} {D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly}
    (hray : ∀ σ τ q, q ∈ p1p1Overlap r σ τ → contactPolynomialSymbol n σ q (S σ τ q) = 0)
    (hcob : ∀ σ τ υ q, q ∈ p1p1Overlap3 r σ τ υ →
      p1p1Mult 1 1 σ τ q • S τ υ (p1p1Coord σ τ q) - S σ υ q + S σ τ q = D σ τ υ q)
    {i j k : K5Chart} {z : P9Pt}
    (hz_ij : z ∈ k5Overlap i j) (hz_ik : z ∈ k5Overlap i k)
    (hz_jk : k5Transition i j z ∈ k5Overlap j k)
    (hq_ij : (z 2, z 4) ∈ p1p1Overlap r i.swap j.swap)
    (hq_ik : (z 2, z 4) ∈ p1p1Overlap r i.swap k.swap)
    (hq_jk : ((k5Transition i j z) 2, (k5Transition i j z) 4) ∈ p1p1Overlap r j.swap k.swap) :
    let w := k5Transition i j z
    let y := k5Transition i k z
    ft13ReadBack S j k y + k5Multiplier j k w * ft13ReadBack S i j w - ft13ReadBack S i k y =
      k5Multiplier i k z * eval (ft13CutPoint i.swap z) (D i.swap j.swap k.swap (z 2, z 4)) := by
  have hray_D : ∀ σ τ q, q ∈ p1p1Overlap r σ τ → wRayD (wNullFrame σ q) (S σ τ q) = 0 := by
    intro σ τ q hq
    have h0 := hray σ τ q hq
    unfold contactPolynomialSymbol at h0
    have hne : (((n : ℂ) + 1)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_add_one_ne_zero n)
    exact (smul_eq_zero.mp h0).resolve_left hne
  let w := k5Transition i j z
  let y := k5Transition i k z
  let q := (z 2, z 4)
  have hcoc_ijk := C_5_flat_charts_cocycle.2.2.1 i j k z hz_ij hz_jk
  have hy_eq : k5Transition j k w = y := hcoc_ijk.2.1
  have hmult_coc : k5Multiplier j k w * k5Multiplier i j z = k5Multiplier i k z := hcoc_ijk.2.2
  have hinv_ij : (k5Multiplier j i w)⁻¹ = k5Multiplier i j z := by
    have h1 := (C_5_flat_charts_cocycle.2.2.1 i j i z hz_ij
      (C_5_flat_charts_cocycle.2.1 i j z hz_ij).1).2.2
    rw [(C_5_flat_charts_cocycle.1 i z).2.2] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hinv_ik : (k5Multiplier k i y)⁻¹ = k5Multiplier i k z := by
    have h1 := (C_5_flat_charts_cocycle.2.2.1 i k i z hz_ik
      (C_5_flat_charts_cocycle.2.1 i k z hz_ik).1).2.2
    rw [(C_5_flat_charts_cocycle.1 i z).2.2] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hinv_jk : (k5Multiplier k j y)⁻¹ = k5Multiplier j k w := by
    have h1 := (C_5_flat_charts_cocycle.2.2.1 j k j w hz_jk
      (C_5_flat_charts_cocycle.2.1 j k w hz_jk).1).2.2
    rw [(C_5_flat_charts_cocycle.1 j w).2.2, hy_eq] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hq_w : (w 2, w 4) = p1p1Coord i.swap j.swap q := ft13_k5Transition_coords hz_ij
  have hq_y_ik : (y 2, y 4) = p1p1Coord i.swap k.swap q := ft13_k5Transition_coords hz_ik
  have hq_y_jk : (y 2, y 4) = p1p1Coord j.swap k.swap (w 2, w 4) := by
    rw [← hy_eq]; exact ft13_k5Transition_coords hz_jk
  have hc_ji : p1p1Coord j.swap i.swap (w 2, w 4) = q := by
    rw [hq_w]; exact ft13_p1p1Coord_invol i.swap j.swap q
  have hc_ki : p1p1Coord k.swap i.swap (y 2, y 4) = q := by
    rw [hq_y_ik]; exact ft13_p1p1Coord_invol i.swap k.swap q
  have hc_kj : p1p1Coord k.swap j.swap (y 2, y 4) = p1p1Coord i.swap j.swap q := by
    rw [hq_y_jk, ft13_p1p1Coord_invol j.swap k.swap (w 2, w 4), hq_w]
  obtain ⟨t₁, ht₁⟩ := ft13_cutPoint_transition i.swap j.swap z (by simpa using hz_ij)
  obtain ⟨t₂, ht₂⟩ := ft13_cutPoint_transition i.swap k.swap z (by simpa using hz_ik)
  obtain ⟨t₃, ht₃⟩ := ft13_cutPoint_transition j.swap k.swap w (by simpa using hz_jk)
  simp only [Prod.swap_swap] at ht₁ ht₂ ht₃
  rw [hy_eq] at ht₃
  have hev_ij : eval (ft13CutPoint j.swap w) (S i.swap j.swap q) =
      eval (ft13CutPoint i.swap z) (S i.swap j.swap q) := by
    rw [ht₁]
    exact ft13_eval_rayInvariant_shift _ _ (hray_D _ _ _ hq_ij) _ _
  have hev_ik : eval (ft13CutPoint k.swap y) (S i.swap k.swap q) =
      eval (ft13CutPoint i.swap z) (S i.swap k.swap q) := by
    rw [ht₂]
    exact ft13_eval_rayInvariant_shift _ _ (hray_D _ _ _ hq_ik) _ _
  have hev_jk : eval (ft13CutPoint k.swap y) (S j.swap k.swap (p1p1Coord i.swap j.swap q)) =
      eval (ft13CutPoint i.swap z) (S j.swap k.swap (p1p1Coord i.swap j.swap q)) := by
    have hq_jk' : p1p1Coord i.swap j.swap q ∈ p1p1Overlap r j.swap k.swap := hq_w ▸ hq_jk
    rw [ht₃, hq_w]
    rw [ft13_eval_rayInvariant_shift _ _ (hray_D _ _ _ hq_jk') _ _]
    rw [ht₁, ft13_wNullFrame_transition i.swap j.swap q hz_ij.2 hz_ij.1, smul_smul]
    exact ft13_eval_rayInvariant_shift _ _ (hray_D _ _ _ hq_jk') _ _
  have hq_3 : q ∈ p1p1Overlap3 r i.swap j.swap k.swap :=
    ⟨⟨hq_ij.1.1, fun hc => hc.elim hq_ij.1.2 hq_ik.1.2⟩,
     ⟨hq_ij.2.1, fun hc => hc.elim hq_ij.2.2 hq_ik.2.2⟩⟩
  have hmult_jk : k5Multiplier j k w = k5Multiplier i k z * p1p1Mult 1 1 i.swap j.swap q := by
    rw [← ft13_k5Multiplier_inv_eq_p1p1Mult i j z, ← hmult_coc, mul_assoc,
      mul_inv_cancel₀ (ft13_k5Multiplier_ne_zero hz_ij), mul_one]
  dsimp only [ft13ReadBack]
  rw [hinv_jk, hinv_ij, hinv_ik, hc_kj, hc_ji, hc_ki, hev_jk, hev_ij, hev_ik]
  have hcob_eval := congrArg (eval (ft13CutPoint i.swap z)) (hcob i.swap j.swap k.swap q hq_3)
  rw [map_add, map_sub, smul_eq_C_mul, map_mul, eval_C] at hcob_eval
  rw [← hcob_eval]
  linear_combination
    (eval (ft13CutPoint i.swap z) (S j.swap k.swap (p1p1Coord i.swap j.swap q))) * hmult_jk +
      (eval (ft13CutPoint i.swap z) (S i.swap j.swap q)) * hmult_coc

private theorem ft13_repairRaw_coboundary [FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairSeriesHyp T_5_contact_repair_polynomial_second_spec] [FT13RepairSeriesHyp T_holo_series_differentiable] [FT13RepairSeriesHyp T_holo_osgood] [FT13RepairSeriesHyp T_5_flat_charts_cocycle] [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] {r s R₀ δ M : ℝ}
    (h1 : 1 < r) (h2 : r < s) (h3 : s < R₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M)
    (hcoc : ft13IsK5CocycleOn δ R₀ h)
    (hcubic : ∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R₀ i j k)) :
    ∃ δ'' : ℝ, 0 < δ'' ∧
      let U := ft13OverlapTube δ'' r
      (∀ i j, AnalyticOnNhd ℂ (ft13RepairRaw r s h i j) (U j i)) ∧
      (∀ i j, ft13RepairRaw r s h i j ∈ k5CubicGauge (U j i)) ∧
      (∀ i j k, ∀ z ∈ U i j, z ∈ U i k → k5Transition i j z ∈ U j k →
        ft13RepairRaw r s h j k (k5Transition i k z) +
            k5Multiplier j k (k5Transition i j z) *
              ft13RepairRaw r s h i j (k5Transition i j z) -
          ft13RepairRaw r s h i k (k5Transition i k z) =
            h i j k (k5Transition i k z)) := by
  have hR₀ : 1 < R₀ := (h1.trans h2).trans h3
  have hr0 : 0 < r := zero_lt_one.trans h1
  obtain ⟨δ', hδ', hsum, hana', hgauge'⟩ :=
    ft13_repairRaw_convergent_and_cubicGauge h1 h2 h3 hδ hM hh hb hcoc
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hden : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hden]
    linarith
  let δ'' : ℝ := min (δ' / (2 * (1 + r) ^ 2)) (ρ / (2 * (1 + r)))
  have hδ'' : 0 < δ'' := lt_min (by positivity) (by positivity)
  have hδ''_le_δ' : δ'' ≤ δ' := (min_le_left _ _).trans (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg r])
  have hstep : (1 + r) ^ 2 * δ'' < δ' := by
    have hle : δ'' ≤ δ' / (2 * (1 + r) ^ 2) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 + r) ^ 2 by positivity)
    have heq : (1 + r) ^ 2 * (δ' / (2 * (1 + r) ^ 2)) = δ' / 2 := by
      field_simp [show (1 + r) ^ 2 ≠ 0 by positivity]
    linarith
  have hcut_lt_ρ : (1 + r) * δ'' < ρ := by
    have hle : δ'' ≤ ρ / (2 * (1 + r)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 + r) by positivity)
    have heq : (1 + r) * (ρ / (2 * (1 + r))) = ρ / 2 := by
      field_simp [show (1 + r) ≠ 0 by positivity]
    linarith
  have hD_props := fun m => ft13_normalPart_props hR₀ hρ hρ_lt hM hh hb m
  have hD_coc := fun m e => ft13_normalPart_cocycle hδ hR₀ hh hcoc m e
  refine ⟨δ'', hδ'', ?_, ?_, ?_⟩
  · intro i j x hx
    exact hana' i j x (ft13_overlapTube_mono hδ''_le_δ' hr0 le_rfl j i hx)
  · intro i j x hx
    obtain ⟨W, hW_open, hxW, _, hgen⟩ :=
      hgauge' i j x (ft13_overlapTube_mono hδ''_le_δ' hr0 le_rfl j i hx)
    refine ⟨W ∩ ft13OverlapTube δ'' r j i, hW_open.inter (ft13_isOpen_overlapTube δ'' r j i),
      ⟨hxW, hx⟩, Set.inter_subset_right, ?_⟩
    have hmono : ∀ (n : ℕ) (f : P9Pt → ℂ),
        f ∈ k5GenIdeal k5NormalIdx W n →
        f ∈ k5GenIdeal k5NormalIdx (W ∩ ft13OverlapTube δ'' r j i) n := by
      intro n
      induction n with
      | zero => intro f hf y hy; exact hf y hy.1
      | succ n ih =>
        intro f ⟨g, hg, heq⟩
        exact ⟨g, fun a ha => ih (g a) (hg a ha), heq.mono Set.inter_subset_left⟩
    exact hmono 3 _ hgen
  · intro i j k z hz_ij hz_ik hz_jk
    let w := k5Transition i j z
    let y := k5Transition i k z
    have hov_ij : z ∈ k5Overlap i j := ft13_overlapTube_subset_k5Overlap h1 i j hz_ij
    have hov_ik : z ∈ k5Overlap i k := ft13_overlapTube_subset_k5Overlap h1 i k hz_ik
    have hov_jk : w ∈ k5Overlap j k := ft13_overlapTube_subset_k5Overlap h1 j k hz_jk
    have hw_in : w ∈ ft13OverlapTube δ' r j i := ft13_transition_mem_overlapTube hδ'' h1 hstep hz_ij
    have hy_in_ki : y ∈ ft13OverlapTube δ' r k i := ft13_transition_mem_overlapTube hδ'' h1 hstep hz_ik
    have hy_in_kj : y ∈ ft13OverlapTube δ' r k j := by
      have h1' := ft13_transition_mem_overlapTube hδ'' h1 hstep hz_jk
      rwa [(C_5_flat_charts_cocycle.2.2.1 i j k z hov_ij hov_jk).2.1] at h1'
    have hsum_jk := (hsum j k y hy_in_kj).hasSum
    have hsum_ij := (hsum i j w hw_in).hasSum.mul_left (k5Multiplier j k w)
    have hsum_ik := (hsum i k y hy_in_ki).hasSum
    have hsum_lhs := (hsum_jk.add hsum_ij).sub hsum_ik
    have hq_3_r : (z 2, z 4) ∈ p1p1Overlap3 r i.swap j.swap k.swap :=
      ⟨⟨hz_ij.2.1.1, fun hc => hc.elim hz_ij.2.1.2 hz_ik.2.1.2⟩,
       ⟨hz_ij.2.2.1, fun hc => hc.elim hz_ij.2.2.2 hz_ik.2.2.2⟩⟩
    have hq_3_R : (z 2, z 4) ∈ p1p1Overlap3 R₀ i.swap j.swap k.swap :=
      p1p1Overlap3_mono_local hr0 (h2.trans h3).le hq_3_r
    have hcut_n : ‖ft13CutPoint i.swap z‖ < ρ :=
      (ft13_cutPoint_norm_le hδ'' h1.le i.swap z hz_ij.1).trans_lt hcut_lt_ρ
    have hterm_cob : ∀ n : ℕ,
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) j k y +
          k5Multiplier j k w *
            ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w -
          ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i k y =
        k5Multiplier i k z *
          eval (ft13CutPoint i.swap z) (ft13NormalPart (n + 3) h i.swap j.swap k.swap (z 2, z 4)) := by
      intro n
      have hspec := ft13_repairDegree_spec (n + 2) r s R₀ h1 h2 h3 (ft13NormalPart (n + 3) h)
        (hD_props (n + 3)).1 (hD_coc (n + 3))
        (fun a b d q _ => ft13_normalPart_hom (n + 3) h a b d q) (hD_props (n + 3)).2.2
      exact ft13_readBack_coboundary h1 (fun σ τ q hq => (hspec.1 σ τ q hq).2) hspec.2
        hov_ij hov_ik hov_jk hz_ij.2 hz_ik.2 hz_jk.2
    have hsum_all := ft13_normalPart_hasSum hR₀ hρ hρ_lt hM hh hb i.swap j.swap k.swap hq_3_R hcut_n
    have hpref : ∑ m ∈ Finset.range 3,
        eval (ft13CutPoint i.swap z) (ft13NormalPart m h i.swap j.swap k.swap (z 2, z 4)) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [ft13_normalPart_vanish_low hδ hR₀ hM hh hb hcubic i.swap j.swap k.swap hq_3_R
          (Finset.mem_range.mp hm), map_zero]
    have hsum_shift : HasSum (fun n : ℕ =>
        eval (ft13CutPoint i.swap z) (ft13NormalPart (n + 3) h i.swap j.swap k.swap (z 2, z 4)))
        (ft13SourceDefect h i.swap j.swap k.swap (z 2, z 4) (ft13CutPoint i.swap z)) := by
      simpa [hpref] using (hasSum_nat_add_iff' 3).mpr hsum_all
    have hsum_rhs := hsum_shift.mul_left (k5Multiplier i k z)
    have hrhs_val : k5Multiplier i k z *
        ft13SourceDefect h i.swap j.swap k.swap (z 2, z 4) (ft13CutPoint i.swap z) = h i j k y := by
      unfold ft13SourceDefect
      simp only [Prod.swap_swap, ft13_flatPt_cutPoint]
      rw [← mul_assoc, mul_inv_cancel₀ (ft13_k5Multiplier_ne_zero hov_ik), one_mul]
    rw [hrhs_val] at hsum_rhs
    exact (hsum_lhs.congr_fun fun n => (hterm_cob n).symm).unique hsum_rhs

private theorem ft13_repairRaw_combine_fixed [FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairSeriesHyp T_5_contact_repair_polynomial_second_spec] [FT13RepairSeriesHyp T_holo_series_differentiable] [FT13RepairSeriesHyp T_holo_osgood] [FT13RepairSeriesHyp T_holo_circle_integral_differentiable] [FT13RepairSeriesHyp T_5_ft13_flat_normal_v1] [FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1] {r s R₀ δ M₁ M₂ : ℝ} (h1 : 1 < r) (h2 : r < s) (h3 : s < R₀)
    (hδ : 0 < δ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ)
    (hd₁ : ∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R₀ i j k))
    (hd₂ : ∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R₀ i j k))
    (hb₁ : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₁ i j k w‖ ≤ M₁)
    (hb₂ : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₂ i j k w‖ ≤ M₂)
    (hc₁ : ft13IsK5CocycleOn δ R₀ h₁) (hc₂ : ft13IsK5CocycleOn δ R₀ h₂) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ i j : K5Chart, ∀ w ∈ ft13OverlapTube δ' r j i,
      ft13RepairRaw r s (fun a b d z => h₁ a b d z + c * h₂ a b d z) i j w =
        ft13RepairRaw r s h₁ i j w + c * ft13RepairRaw r s h₂ i j w := by
  have hR₀ : 1 < R₀ := (h1.trans h2).trans h3
  have hr0 : 0 < r := zero_lt_one.trans h1
  obtain ⟨δ₁', hδ₁', hsum₁, _, _⟩ :=
    ft13_repairRaw_convergent_and_cubicGauge h1 h2 h3 hδ hM₁ hd₁ hb₁ hc₁
  obtain ⟨δ₂', hδ₂', hsum₂, _, _⟩ :=
    ft13_repairRaw_convergent_and_cubicGauge h1 h2 h3 hδ hM₂ hd₂ hb₂ hc₂
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hden : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hden]
    linarith
  let δ' := min δ₁' δ₂'
  refine ⟨δ', lt_min hδ₁' hδ₂', fun i j w hw => ?_⟩
  have hw₁ : w ∈ ft13OverlapTube δ₁' r j i := ft13_overlapTube_mono (min_le_left _ _) hr0 le_rfl j i hw
  have hw₂ : w ∈ ft13OverlapTube δ₂' r j i := ft13_overlapTube_mono (min_le_right _ _) hr0 le_rfl j i hw
  have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap :=
    ft13_p1p1Overlap_swap hr0 hw.2
  have hterm : ∀ n : ℕ,
      ft13ReadBack (ft13RepairDegree (n + 2) r s
          (ft13NormalPart (n + 3) (fun a b d z => h₁ a b d z + c * h₂ a b d z))) i j w =
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h₁)) i j w +
          c * ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h₂)) i j w := by
    intro n
    have hcongr_deg :
        ft13RepairDegree (n + 2) r s
            (ft13NormalPart (n + 3) (fun a b d z => h₁ a b d z + c * h₂ a b d z))
            i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4)) =
          ft13RepairDegree (n + 2) r s
            (fun a b d q => ft13NormalPart (n + 3) h₁ a b d q +
              c • ft13NormalPart (n + 3) h₂ a b d q)
            i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4)) := by
      let D_lhs := ft13NormalPart (n + 3) (fun a b d z => h₁ a b d z + c * h₂ a b d z)
      let D_rhs : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly :=
        fun a b d q => ft13NormalPart (n + 3) h₁ a b d q + c • ft13NormalPart (n + 3) h₂ a b d q
      have hD_eq : ∀ a b d, ∀ q ∈ p1p1Overlap3 R₀ a b d, D_lhs a b d q = D_rhs a b d q :=
        fun a b d q hq3 => ft13_normalPart_combine hδ hR₀ c hd₁ hd₂ (n + 3) a b d hq3
      have hfirst : ∀ u v, ∀ p ∈ p1p1Overlap ((r + 3 * s) / 4) u v,
          contactRepairPolynomialFirst (n + 3) s D_lhs u v p =
            contactRepairPolynomialFirst (n + 3) s D_rhs u v p := by
        intro u v p hp
        let rm := (r + 3 * s) / 4
        have h1_rm : 1 < rm := by dsimp [rm]; linarith
        have hrm_s : rm < s := by dsimp [rm]; linarith
        have hrm0 : 0 < rm := zero_lt_one.trans h1_rm
        have hs0 : 0 < s := hrm0.trans hrm_s
        have hR_inv_s : R₀⁻¹ < s := (inv_lt_one_of_one_lt₀ hR₀).trans (h1.trans h2)
        have hR_inv_sinv : R₀⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 h3
        have hsinv_R : s⁻¹ < R₀ := (inv_lt_one_of_one_lt₀ (h1.trans h2)).trans hR₀
        unfold contactRepairPolynomialFirst
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        have hnat : ∀ a b, ∀ q' ∈ p1p1Overlap rm a b,
            contactRepairNativeEdges s (fun x y t z' => (D_lhs x y t z').coeff e) a b q' =
              contactRepairNativeEdges s (fun x y t z' => (D_rhs x y t z').coeff e) a b q' := by
          intro a b q' hq'
          have hF_congr : ∀ (x : ℂ) (ρ_c : ℝ), R₀⁻¹ < ‖x‖ → ‖x‖ < R₀ → R₀⁻¹ < ρ_c → ρ_c < R₀ →
              ∀ u_w ∈ Metric.sphere (0 : ℂ) ρ_c,
                ((D_lhs contactRepairNN contactRepairNS contactRepairSS (x, u_w)).coeff e -
                  (D_lhs contactRepairNN contactRepairSN contactRepairSS (x, u_w)).coeff e) =
                ((D_rhs contactRepairNN contactRepairNS contactRepairSS (x, u_w)).coeff e -
                  (D_rhs contactRepairNN contactRepairSN contactRepairSS (x, u_w)).coeff e) := by
            intro x ρ_c hx1 hx2 hρ1 hρ2 u_w hu_w
            have hwn : ‖u_w‖ = ρ_c := mem_sphere_zero_iff_norm.mp hu_w
            have h1' := hD_eq contactRepairNN contactRepairNS contactRepairSS (x, u_w)
              ⟨⟨hx2, fun _ => hx1⟩, ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
            have h2' := hD_eq contactRepairNN contactRepairSN contactRepairSS (x, u_w)
              ⟨⟨hx2, fun _ => hx1⟩, ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
            rw [h1', h2']
          have hN_eq : ∀ (x y : ℂ), R₀⁻¹ < ‖x‖ → ‖x‖ < R₀ →
              p1LaurentNorth s (fun u_w =>
                (D_lhs contactRepairNN contactRepairNS contactRepairSS (x, u_w)).coeff e -
                  (D_lhs contactRepairNN contactRepairSN contactRepairSS (x, u_w)).coeff e) y =
              p1LaurentNorth s (fun u_w =>
                (D_rhs contactRepairNN contactRepairNS contactRepairSS (x, u_w)).coeff e -
                  (D_rhs contactRepairNN contactRepairSN contactRepairSS (x, u_w)).coeff e) y := by
            intro x y hx1 hx2
            unfold p1LaurentNorth
            congr 2
            refine circleIntegral.integral_congr hs0.le fun u_w hu_w => ?_
            dsimp only
            rw [hF_congr x s hx1 hx2 hR_inv_s h3 u_w hu_w]
          have hS_eq : ∀ (x y : ℂ), R₀⁻¹ < ‖x‖ → ‖x‖ < R₀ →
              p1LaurentSouth s (fun u_w =>
                (D_lhs contactRepairNN contactRepairNS contactRepairSS (x, u_w)).coeff e -
                  (D_lhs contactRepairNN contactRepairSN contactRepairSS (x, u_w)).coeff e) y =
              p1LaurentSouth s (fun u_w =>
                (D_rhs contactRepairNN contactRepairNS contactRepairSS (x, u_w)).coeff e -
                  (D_rhs contactRepairNN contactRepairSN contactRepairSS (x, u_w)).coeff e) y := by
            intro x y hx1 hx2
            unfold p1LaurentSouth
            congr 1
            refine circleIntegral.integral_congr (inv_pos.mpr hs0).le fun u_w hu_w => ?_
            dsimp only
            rw [hF_congr x s⁻¹ hx1 hx2 hR_inv_sinv hsinv_R u_w hu_w]
          rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩
          · rfl
          · rfl
          · have hx1 : R₀⁻¹ < ‖q'.1‖ := (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hq'.1.2 (by decide))
            have hx2 : ‖q'.1‖ < R₀ := hq'.1.1.trans (hrm_s.trans h3)
            dsimp only [contactRepairNativeEdges]
            exact hN_eq q'.1 q'.2 hx1 hx2
          · have hx1 : R₀⁻¹ < ‖q'.1‖ := (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hq'.1.2 (by decide))
            have hx2 : ‖q'.1‖ < R₀ := hq'.1.1.trans (hrm_s.trans h3)
            have hmem : q' ∈ p1p1Overlap3 R₀ contactRepairNN contactRepairSN contactRepairSS :=
              ⟨⟨hx2, fun _ => hx1⟩, ⟨hq'.2.1.trans (hrm_s.trans h3),
                fun _ => (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hq'.2.2 (by decide))⟩⟩
            dsimp only [contactRepairNativeEdges]
            rw [hN_eq q'.1 q'.2 hx1 hx2, hD_eq _ _ _ q' hmem]
          · rfl
          · rfl
          · rfl
          · have hx1 : R₀⁻¹ < ‖q'.1‖ := (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hq'.1.2 (by decide))
            have hx2 : ‖q'.1‖ < R₀ := hq'.1.1.trans (hrm_s.trans h3)
            dsimp only [contactRepairNativeEdges]
            rw [hS_eq q'.1 q'.2 hx1 hx2]
          · rfl
          · have hsw := ft13_p1p1Overlap_swap hrm0 hq'
            have hq1_inv : (p1p1Coord (true, false) (false, true) q').1 = q'.1⁻¹ := by
              simp [p1p1Coord, p1FactorCoord]
            have hx1 : R₀⁻¹ < ‖q'.1⁻¹‖ :=
              (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hq1_inv ▸ hsw.1.2 (by decide))
            have hx2 : ‖q'.1⁻¹‖ < R₀ := (hq1_inv ▸ hsw.1.1).trans (hrm_s.trans h3)
            have hmem : (q'.1⁻¹, q'.2) ∈ p1p1Overlap3 R₀ contactRepairNN contactRepairSN contactRepairNS :=
              ⟨⟨hx2, fun _ => hx1⟩, ⟨hq'.2.1.trans (hrm_s.trans h3),
                fun _ => (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hq'.2.2 (by decide))⟩⟩
            dsimp only [contactRepairNativeEdges]
            rw [hD_eq _ _ _ (q'.1⁻¹, q'.2) hmem, hN_eq q'.1⁻¹ q'.2 hx1 hx2]
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
        unfold contactRepairContourCochain
        split_ifs with hequv
        · subst hequv
          have hmem : p ∈ p1p1Overlap3 R₀ u u u :=
            ⟨⟨hp.1.1.trans (hrm_s.trans h3), fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩,
             ⟨hp.2.1.trans (hrm_s.trans h3), fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩⟩
          dsimp only
          rw [hD_eq u u u p hmem]
        · exact hnat u v p hp
        · have hmem1 : p ∈ p1p1Overlap3 R₀ u v u :=
            ⟨⟨hp.1.1.trans (hrm_s.trans h3), fun hc =>
                (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hp.1.2 (hc.elim id (fun h => absurd rfl h)))⟩,
             ⟨hp.2.1.trans (hrm_s.trans h3), fun hc =>
                (inv_strictAnti₀ hrm0 (hrm_s.trans h3)).trans (hp.2.2 (hc.elim id (fun h => absurd rfl h)))⟩⟩
          have hmem2 : p ∈ p1p1Overlap3 R₀ u u u :=
            ⟨⟨hp.1.1.trans (hrm_s.trans h3), fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩,
             ⟨hp.2.1.trans (hrm_s.trans h3), fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩⟩
          simp only [p1p1Read]
          rw [hD_eq u v u p hmem1, hD_eq u u u p hmem2,
            hnat v u (p1p1Coord u v p) (ft13_p1p1Overlap_swap hrm0 hp)]
      have hsecond : ∀ σ, ∀ p ∈ p1p1ChartDomain r,
          contactRepairPolynomialSecond (n + 2) s r (contactRepairPolynomialFirst (n + 3) s D_lhs) σ p =
            contactRepairPolynomialSecond (n + 2) s r (contactRepairPolynomialFirst (n + 3) s D_rhs) σ p := by
        intro σ p hp
        let rm := (r + 3 * s) / 4
        let r₁ := (r + s) / 2
        let r₂ := (r + r₁) / 2
        have hr_r₁ : r < r₁ := by dsimp [r₁]; linarith
        have h1_r₁ : 1 < r₁ := h1.trans hr_r₁
        have hr₁0 : 0 < r₁ := zero_lt_one.trans h1_r₁
        have hr₁_rm : r₁ < rm := by dsimp [r₁, rm]; linarith
        have hr₂_r₁ : r₂ < r₁ := by dsimp [r₂]; linarith
        have h1_r₂ : 1 < r₂ := by dsimp [r₂]; linarith
        have hr₂0 : 0 < r₂ := zero_lt_one.trans h1_r₂
        have hr₂_rm : r₂ < rm := hr₂_r₁.trans hr₁_rm
        have hrm_inv_r₁ : rm⁻¹ < r₁ := (inv_lt_one_of_one_lt₀ (h1_r₁.trans hr₁_rm)).trans h1_r₁
        have hrm_inv_r₁inv : rm⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁0 hr₁_rm
        have hr₁inv_rm : r₁⁻¹ < rm := (inv_lt_one_of_one_lt₀ h1_r₁).trans (h1_r₁.trans hr₁_rm)
        have hrm_inv_r₂ : rm⁻¹ < r₂ := (inv_lt_one_of_one_lt₀ (h1_r₁.trans hr₁_rm)).trans h1_r₂
        have hrm_inv_r₂inv : rm⁻¹ < r₂⁻¹ := inv_strictAnti₀ hr₂0 hr₂_rm
        have hr₂inv_rm : r₂⁻¹ < rm := (inv_lt_one_of_one_lt₀ h1_r₂).trans (h1_r₁.trans hr₁_rm)
        unfold contactRepairPolynomialSecond
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        let cL : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun a b _ q' =>
          (contactPolynomialSymbol (n + 2) a q' (contactRepairPolynomialFirst (n + 3) s D_lhs a b q')).coeff e
        let cR : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun a b _ q' =>
          (contactPolynomialSymbol (n + 2) a q' (contactRepairPolynomialFirst (n + 3) s D_rhs a b q')).coeff e
        have hc_eq : ∀ a b, ∀ q' ∈ p1p1Overlap rm a b, cL a b 0 q' = cR a b 0 q' := by
          intro a b q' hq'; dsimp only [cL, cR]; rw [hfirst a b q' hq']
        have hf1_eq : ∀ τ, ∀ q' : ℂ × ℂ, ‖q'.2‖ < rm →
            contactRepairFactor1 (E := ℂ) 2 r₁ cL τ 0 q' =
              contactRepairFactor1 (E := ℂ) 2 r₁ cR τ 0 q' := by
          intro τ q' hq2
          unfold contactRepairFactor1
          split_ifs
          · congr 1
            unfold p1LaurentSouth
            congr 1
            refine circleIntegral.integral_congr (inv_pos.mpr hr₁0).le fun u_w hu_w => ?_
            have hwn : ‖u_w‖ = r₁⁻¹ := mem_sphere_zero_iff_norm.mp hu_w
            congr 1
            exact hc_eq _ _ (u_w, q'.2)
              ⟨⟨hwn ▸ hr₁inv_rm, fun _ => hwn ▸ hrm_inv_r₁inv⟩, ⟨hq2, fun h => absurd rfl h⟩⟩
          · unfold p1LaurentNorth
            congr 2
            refine circleIntegral.integral_congr hr₁0.le fun u_w hu_w => ?_
            have hwn : ‖u_w‖ = r₁ := mem_sphere_zero_iff_norm.mp hu_w
            congr 1
            exact hc_eq _ _ (u_w, q'.2)
              ⟨⟨hwn ▸ hr₁_rm, fun _ => hwn ▸ hrm_inv_r₁⟩, ⟨hq2, fun h => absurd rfl h⟩⟩
        have hv_eq : ∀ (ρ_c : ℝ), rm⁻¹ < ρ_c → ρ_c < rm → ρ_c⁻¹ < rm →
            ∀ u_w ∈ Metric.sphere (0 : ℂ) ρ_c,
              (cL (σ.1, false) (σ.1, true) 0 (p.1, u_w) -
                p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ cL l 0)
                  (σ.1, false) (σ.1, true) (p.1, u_w)) =
              (cR (σ.1, false) (σ.1, true) 0 (p.1, u_w) -
                p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ cR l 0)
                  (σ.1, false) (σ.1, true) (p.1, u_w)) := by
          intro ρ_c hρ1 hρ2 hρinv u_w hu_w
          have hwn : ‖u_w‖ = ρ_c := mem_sphere_zero_iff_norm.mp hu_w
          have h1' := hc_eq (σ.1, false) (σ.1, true) (p.1, u_w)
            ⟨⟨hp.1.1.trans (hr_r₁.trans hr₁_rm), fun h => absurd rfl h⟩,
              ⟨hwn ▸ hρ2, fun _ => hwn ▸ hρ1⟩⟩
          have h2' := hf1_eq (σ.1, true) (p.1, u_w⁻¹) (by rw [norm_inv, hwn]; exact hρinv)
          have h3' := hf1_eq (σ.1, false) (p.1, u_w) (hwn ▸ hρ2)
          simp only [p1p1CechDelta0, p1p1Read, p1p1Coord, p1FactorCoord, ↓reduceIte,
            Bool.false_eq_true]
          rw [h1', h2', h3']
        change contactRepairFactor1 (E := ℂ) 2 r₁ cL σ 0 p +
            contactRepairFactor2 (E := ℂ) 2 r₂
              (fun a b t q' => cL a b t q' -
                p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ cL l t) a b q')
              σ 0 p =
          contactRepairFactor1 (E := ℂ) 2 r₁ cR σ 0 p +
            contactRepairFactor2 (E := ℂ) 2 r₂
              (fun a b t q' => cR a b t q' -
                p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ cR l t) a b q')
              σ 0 p
        rw [hf1_eq σ p (hp.2.1.trans (hr_r₁.trans hr₁_rm))]
        congr 1
        unfold contactRepairFactor2
        split_ifs
        · congr 1
          unfold p1LaurentSouth
          congr 1
          refine circleIntegral.integral_congr (inv_pos.mpr hr₂0).le fun u_w hu_w => ?_
          dsimp only
          rw [hv_eq r₂⁻¹ hrm_inv_r₂inv hr₂inv_rm (by rw [inv_inv]; exact hr₂_rm) u_w hu_w]
        · unfold p1LaurentNorth
          congr 2
          refine circleIntegral.integral_congr hr₂0.le fun u_w hu_w => ?_
          dsimp only
          rw [hv_eq r₂ hrm_inv_r₂ hr₂_rm hr₂inv_rm u_w hu_w]
      have hq_rm : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap ((r + 3 * s) / 4) i.swap j.swap :=
        ft13_p1p1Overlap_mono hr0 (by linarith) hq
      have hq_dom : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1ChartDomain r :=
        ⟨⟨hq.1.1, False.elim⟩, ⟨hq.2.1, False.elim⟩⟩
      have hqc_dom : p1p1Coord i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4)) ∈ p1p1ChartDomain r := by
        rw [ft13_p1p1Coord_invol j.swap i.swap]
        exact ⟨⟨hw.2.1.1, False.elim⟩, ⟨hw.2.2.1, False.elim⟩⟩
      unfold ft13RepairDegree
      rw [hfirst _ _ _ hq_rm]
      unfold contactPolynomialLift
      rw [hsecond _ _ hq_dom, hsecond _ _ hqc_dom]
    unfold ft13ReadBack
    rw [hcongr_deg, ft13_repairDegree_combine (n + 2) h1 h2 h3 c
      (ft13_normalPart_props hR₀ hρ hρ_lt hM₁ hd₁ hb₁ (n + 3)).1
      (ft13_normalPart_props hR₀ hρ hρ_lt hM₂ hd₂ hb₂ (n + 3)).1
      (ft13_normalPart_cocycle hδ hR₀ hd₁ hc₁ (n + 3))
      (ft13_normalPart_cocycle hδ hR₀ hd₂ hc₂ (n + 3))
      (fun a b d q _ => ft13_normalPart_hom (n + 3) h₁ a b d q)
      (fun a b d q _ => ft13_normalPart_hom (n + 3) h₂ a b d q)
      i.swap j.swap hq, map_add, smul_eq_C_mul, map_mul, eval_C]
    ring
  have hs1 := (hsum₁ i j w hw₁).hasSum
  have hs2 := (hsum₂ i j w hw₂).hasSum.mul_left c
  exact ((hs1.add hs2).congr_fun hterm).tsum_eq

@[expose] public section

theorem S_5_ft13_repair_series_v1_v2
    (h_1 : T_5_contact_repair_polynomial_first_spec)
    (h_2 : T_5_contact_repair_polynomial_second_spec)
    (h_3 : T_holo_series_differentiable)
    (h_4 : T_holo_osgood)
    (h_5 : T_holo_circle_integral_differentiable)
    (h_6 : T_5_flat_charts_cocycle)
    (h_7 : T_5_ft13_flat_normal_v1)
    (h_8 : T_5_ft13_repair_degree_bounds_v1) :
    T_5_ft13_repair_series_v1 := by
  have : FT13RepairSeriesHyp T_5_contact_repair_polynomial_first_spec := ⟨h_1⟩
  have : FT13RepairSeriesHyp T_5_contact_repair_polynomial_second_spec := ⟨h_2⟩
  have : FT13RepairSeriesHyp T_holo_series_differentiable := ⟨h_3⟩
  have : FT13RepairSeriesHyp T_holo_osgood := ⟨h_4⟩
  have : FT13RepairSeriesHyp T_holo_circle_integral_differentiable := ⟨h_5⟩
  have : FT13RepairSeriesHyp T_5_flat_charts_cocycle := ⟨h_6⟩
  have : FT13RepairSeriesHyp T_5_ft13_flat_normal_v1 := ⟨h_7⟩
  have : FT13RepairSeriesHyp T_5_ft13_repair_degree_bounds_v1 := ⟨h_8⟩
  exact ⟨
    ft13_isOpen_overlapTube,
    ft13_overlapTube_subset_k5Overlap,
    ft13_p1p1Overlap_swap,
    ft13_p1p1Overlap_mono,
    ft13_overlapTube_mono,
    ft13_k5Transition_coords,
    ft13_transition_mem_overlapTube,
    ft13_contactRepairFactor1_diff,
    ft13_contactPolynomialSymbol_cochain1,
    ft13_isK5CocycleOn_mono,
    ft13_repairRaw_zero,
    ft13_repairRaw_coboundary,
    ft13_repairRaw_combine_fixed⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
