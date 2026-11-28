module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_first_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_series_v1
public import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Filter MeasureTheory
open scoped Topology Interval

private class FT13RepairOpHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_contact_repair_polynomial_first_spec [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] : T_5_contact_repair_polynomial_first_spec := FT13RepairOpHyp.out
private abbrev C_5_flat_charts_cocycle [FT13RepairOpHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13RepairOpHyp.out
private theorem ft13_isOpen_tripleTube [FT13RepairOpHyp T_5_ft13_flat_normal_v1] :
    ∀ (δ R : ℝ) (i j k : K5Chart), IsOpen (ft13TripleTube δ R i j k) :=
  (FT13RepairOpHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_tripleTube_mono [FT13RepairOpHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ₁ δ₂ R₁ R₂ : ℝ}, δ₁ ≤ δ₂ → 0 < R₁ → R₁ ≤ R₂ → ∀ (i j k : K5Chart),
    ft13TripleTube δ₁ R₁ i j k ⊆ ft13TripleTube δ₂ R₂ i j k :=
  (FT13RepairOpHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_hom [FT13RepairOpHyp T_5_ft13_flat_normal_v1] :
    ∀ (m : ℕ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (σ τ υ : P1P1Chart) (q : ℂ × ℂ),
    ft13NormalPart m h σ τ υ q ∈ d5Hom m :=
  (FT13RepairOpHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_props [FT13RepairOpHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R ρ M : ℝ}, 1 < R → 0 < ρ → (1 + R) * ρ < δ → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) → ∀ (m : ℕ),
    (∀ e, IsP1P1Cochain2 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
    (∀ e σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      ‖(ft13NormalPart m h σ τ υ q).coeff e‖ ≤ (R ^ 2 * M) * (ρ⁻¹) ^ m) ∧
    (∀ σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      wRayD (wNullFrame σ q) (ft13NormalPart m h σ τ υ q) = 0) :=
  (FT13RepairOpHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_normalPart_cocycle [FT13RepairOpHyp T_5_ft13_flat_normal_v1] :
    ∀ {δ R : ℝ}, 0 < δ → 1 < R →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    ft13IsK5CocycleOn δ R h →
    ∀ (m : ℕ) (e : Index →₀ ℕ),
    IsP1P1Cocycle2 1 1 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e) :=
  (FT13RepairOpHyp.out (P := T_5_ft13_flat_normal_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_isOpen_overlapTube [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ (δ r : ℝ) (i j : K5Chart), IsOpen (ft13OverlapTube δ r i j) :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).1
private theorem ft13_overlapTube_subset_k5Overlap [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {δ r : ℝ}, 1 < r → ∀ (i j : K5Chart), ft13OverlapTube δ r i j ⊆ k5Overlap i j :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.1
private theorem ft13_p1p1Overlap_swap [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {r : ℝ}, 0 < r → ∀ {σ τ : P1P1Chart} {p : ℂ × ℂ},
    p ∈ p1p1Overlap r σ τ → p1p1Coord σ τ p ∈ p1p1Overlap r τ σ :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.1
private theorem ft13_p1p1Overlap_mono [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → ∀ {σ τ : P1P1Chart} {p : ℂ × ℂ},
    p ∈ p1p1Overlap r₁ σ τ → p ∈ p1p1Overlap r₂ σ τ :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.1
private theorem ft13_overlapTube_mono [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {δ₁ δ₂ r₁ r₂ : ℝ}, δ₁ ≤ δ₂ → 0 < r₁ → r₁ ≤ r₂ → ∀ (i j : K5Chart),
    ft13OverlapTube δ₁ r₁ i j ⊆ ft13OverlapTube δ₂ r₂ i j :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.1
private theorem ft13_transition_mem_overlapTube [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {δ₁ δ₂ r : ℝ}, 0 < δ₁ → 1 < r → (1 + r) ^ 2 * δ₁ < δ₂ →
    ∀ {i j : K5Chart} {z : P9Pt}, z ∈ ft13OverlapTube δ₁ r i j →
    k5Transition i j z ∈ ft13OverlapTube δ₂ r j i :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.1
private theorem ft13_contactRepairFactor1_diff [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {r₁ r_mid : ℝ}, 1 < r₁ → r₁ < r_mid →
    ∀ {c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ},
    IsP1P1Cochain1 r_mid (fun i j p => c i j 0 p) → ∀ (σ : P1P1Chart),
    DifferentiableOn ℂ (fun p => contactRepairFactor1 (E := ℂ) 2 r₁ c σ 0 p)
      {p : ℂ × ℂ | ‖p.1‖ < r₁ ∧ ‖p.2‖ < r_mid} :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.2.1
private theorem ft13_contactPolynomialSymbol_cochain1 [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ (n : ℕ) {r_mid s : ℝ}, 0 < r_mid → r_mid ≤ s → ∀ {a : WChart1},
    (∀ e, IsP1P1Cochain1 s (fun u v p => (a u v p).coeff e)) → ∀ (e : Index →₀ ℕ),
    IsP1P1Cochain1 r_mid (fun u v p => (contactPolynomialSymbol n u p (a u v p)).coeff e) :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.2.2.1
private theorem ft13_isK5CocycleOn_mono [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {δ₁ δ₂ R₁ R₂ : ℝ}, δ₁ ≤ δ₂ → 0 < R₁ → R₁ ≤ R₂ →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    ft13IsK5CocycleOn δ₂ R₂ h → ft13IsK5CocycleOn δ₁ R₁ h :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.2.2.2.1
private theorem ft13_repairRaw_zero [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ (r s : ℝ) (i j : K5Chart) (w : P9Pt), ft13RepairRaw r s 0 i j w = 0 :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_repairRaw_coboundary [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {r s R₀ δ M : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → 0 ≤ M →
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
            h i j k (k5Transition i k z)) :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_repairRaw_combine_fixed [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ∀ {r s R₀ δ M₁ M₂ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → 0 ≤ M₁ → 0 ≤ M₂ →
    ∀ {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ),
    (∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R₀ i j k)) →
    (∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R₀ i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₁ i j k w‖ ≤ M₁) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₂ i j k w‖ ≤ M₂) →
    ft13IsK5CocycleOn δ R₀ h₁ → ft13IsK5CocycleOn δ R₀ h₂ →
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ i j : K5Chart, ∀ w ∈ ft13OverlapTube δ' r j i,
      ft13RepairRaw r s (fun a b d z => h₁ a b d z + c * h₂ a b d z) i j w =
        ft13RepairRaw r s h₁ i j w + c * ft13RepairRaw r s h₂ i j w :=
  (FT13RepairOpHyp.out (P := T_5_ft13_repair_series_v1)).2.2.2.2.2.2.2.2.2.2.2.2

private theorem ft13_succ_k5Transition_coords {i j : K5Chart} {z : P9Pt} :
    ((k5Transition i j z) 2, (k5Transition i j z) 4) = p1p1Coord i.swap j.swap (z 2, z 4) := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [k5Transition, k5FlipKappa, k5FlipPi, p1p1Coord, p1FactorCoord]


private theorem ft13_isOpen_succTripleTube (δ R : ℝ) (i j k : K5Chart) :
    IsOpen (ft13SuccTripleTube δ R i j k) := by
  have hlt : ∀ (d : Fin 5) (c : ℝ), IsOpen {x : P9Pt | ‖x d‖ < c} := fun d c =>
    isOpen_lt (continuous_apply d).norm continuous_const
  have htube : IsOpen (k5Tube δ R) :=
    (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))
  have factor : ∀ (proj : ℂ × ℂ → ℂ), Continuous proj → ∀ (cut : Prop),
      IsOpen {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} := by
    intro proj hproj cut
    by_cases h : cut
    · have heq : {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} =
          {p : ℂ × ℂ | ‖proj p‖ < R} ∩ {p : ℂ × ℂ | R⁻¹ < ‖proj p‖} := by
        ext p; simp [h]
      rw [heq]
      exact (isOpen_lt hproj.norm continuous_const).inter (isOpen_lt continuous_const hproj.norm)
    · have heq : {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} =
          {p : ℂ × ℂ | ‖proj p‖ < R} := by
        ext p; simp [h]
      rw [heq]
      exact isOpen_lt hproj.norm continuous_const
  have hov3 : IsOpen (p1p1Overlap3 R k.swap j.swap i.swap) :=
    (factor Prod.fst continuous_fst _).inter (factor Prod.snd continuous_snd _)
  have hcont : Continuous (fun w : P9Pt => (w 2, w 4)) :=
    (continuous_apply 2).prodMk (continuous_apply 4)
  exact htube.inter (hov3.preimage hcont)


private theorem ft13_succOverlapTube_mono {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    ft13SuccOverlapTube δ₁ r₁ i j ⊆ ft13SuccOverlapTube δ₂ r₂ i j := by
  intro z hz
  exact ⟨⟨hz.1.1.trans_le hδ, hz.1.2.1.trans_le hδ, hz.1.2.2.1.trans_le hδ,
      hz.1.2.2.2.1.trans_le hr, hz.1.2.2.2.2.trans_le hr⟩,
    ⟨⟨hz.2.1.1.trans_le hr, fun hc => (inv_anti₀ hr₁ hr).trans_lt (hz.2.1.2 hc)⟩,
     ⟨hz.2.2.1.trans_le hr, fun hc => (inv_anti₀ hr₁ hr).trans_lt (hz.2.2.2 hc)⟩⟩⟩

private theorem ft13_pairedTubeOverlap_subset_succOverlapTube {δ r : ℝ} (hr : 1 < r) (i j : K5Chart) :
    {z : P9Pt | z ∈ k5Tube δ r ∧ z ∈ k5Overlap i j ∧ k5Transition i j z ∈ k5Tube δ r} ⊆
      ft13SuccOverlapTube δ r i j := by
  intro z ⟨hz_tube, hz_ov, htr_tube⟩
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hcoords : ((k5Transition i j z) 2, (k5Transition i j z) 4) = p1p1Coord i.swap j.swap (z 2, z 4) :=
    ft13_succ_k5Transition_coords
  have h2_lt : ‖(p1p1Coord i.swap j.swap (z 2, z 4)).1‖ < r := by
    have h2 := congrArg Prod.fst hcoords
    dsimp only at h2
    rw [← h2]
    exact htr_tube.2.2.2.1
  have h4_lt : ‖(p1p1Coord i.swap j.swap (z 2, z 4)).2‖ < r := by
    have h4 := congrArg Prod.snd hcoords
    dsimp only at h4
    rw [← h4]
    exact htr_tube.2.2.2.2
  refine ⟨hz_tube, ⟨hz_tube.2.2.2.1, fun hne => ?_⟩, ⟨hz_tube.2.2.2.2, fun hne => ?_⟩⟩
  · have hne' : i.2 ≠ j.2 := hne
    have hinv : ‖(z 2)⁻¹‖ < r := by
      dsimp only [p1p1Coord, p1FactorCoord] at h2_lt
      simp only [Prod.fst_swap, hne', ↓reduceIte] at h2_lt
      exact h2_lt
    have hz2_pos : 0 < ‖z 2‖ := norm_pos_iff.mpr (hz_ov.2 hne')
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz2_pos] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]
    linarith
  · have hne' : i.1 ≠ j.1 := hne
    have hinv : ‖(z 4)⁻¹‖ < r := by
      dsimp only [p1p1Coord, p1FactorCoord] at h4_lt
      simp only [Prod.snd_swap, hne', ↓reduceIte] at h4_lt
      exact h4_lt
    have hz4_pos : 0 < ‖z 4‖ := norm_pos_iff.mpr (hz_ov.1 hne')
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz4_pos] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]
    linarith

private theorem p1LaurentNorth_radius_indep_le {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ζ : ℂ} (hζ : ‖ζ‖ < s₁) :
    p1LaurentNorth s₁ F ζ = p1LaurentNorth s₂ F ζ := by
  have hs₁0 : 0 < s₁ := zero_lt_one.trans hs₁
  have hR1 : 1 < R := (hs₁.trans_le hs₁₂).trans hs₂R
  have hRinv1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  let A : Set ℂ := {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : Metric.closedBall (0 : ℂ) s₂ \ Metric.ball 0 s₁ ⊆ A := by
    intro z hz
    have h1 : s₁ ≤ ‖z‖ := not_lt.mp fun h => hz.2 (by rw [Metric.mem_ball, dist_zero_right]; exact h)
    have h2 : ‖z‖ ≤ s₂ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
    exact ⟨hRinv1.trans (hs₁.trans_le h1), h2.trans_lt hs₂R⟩
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) s₂ \ Metric.ball 0 s₁, z - ζ ≠ 0 := by
    intro z hz heq
    have h1 : s₁ ≤ ‖z‖ := not_lt.mp fun h => hz.2 (by rw [Metric.mem_ball, dist_zero_right]; exact h)
    have : z = ζ := sub_eq_zero.mp heq
    linarith [this ▸ h1]
  have hcont : ContinuousOn (fun w : ℂ => (w - ζ)⁻¹ * F w)
      (Metric.closedBall 0 s₂ \ Metric.ball 0 s₁) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hne).mul (hF.continuousOn.mono hsub)
  have hdiff : ∀ z ∈ (Metric.ball (0 : ℂ) s₂ \ Metric.closedBall 0 s₁) \ ∅,
      DifferentiableAt ℂ (fun w : ℂ => (w - ζ)⁻¹ * F w) z := by
    intro z hz
    have hz_mem : z ∈ Metric.closedBall (0 : ℂ) s₂ \ Metric.ball 0 s₁ :=
      ⟨Metric.ball_subset_closedBall hz.1.1, fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩
    exact ((differentiableAt_id.sub_const ζ).inv (hne z hz_mem)).mul
      (hF.differentiableAt (hA_open.mem_nhds (hsub hz_mem)))
  have heq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hs₁0 hs₁₂ Set.countable_empty hcont hdiff
  unfold p1LaurentNorth
  rw [heq]


private theorem p1LaurentNorth_radius_eq {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁R : s₁ < R)
    (hs₂ : 1 < s₂) (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ζ : ℂ} (hζ₁ : ‖ζ‖ < s₁) (hζ₂ : ‖ζ‖ < s₂) :
    p1LaurentNorth s₁ F ζ = p1LaurentNorth s₂ F ζ := by
  rcases le_total s₁ s₂ with h | h
  · exact p1LaurentNorth_radius_indep_le hs₁ h hs₂R hF hζ₁
  · exact (p1LaurentNorth_radius_indep_le hs₂ h hs₁R hF hζ₂).symm


private theorem p1LaurentSouth_radius_indep_le {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ξ : ℂ} (hξ : ‖ξ‖ < s₁) :
    p1LaurentSouth s₁ F ξ = p1LaurentSouth s₂ F ξ := by
  have hs₁0 : 0 < s₁ := zero_lt_one.trans hs₁
  have hs₂0 : 0 < s₂ := hs₁0.trans_le hs₁₂
  have hR1 : 1 < R := (hs₁.trans_le hs₁₂).trans hs₂R
  have hRinv_lt : R⁻¹ < s₂⁻¹ := inv_strictAnti₀ hs₂0 hs₂R
  have hs₁inv_lt : s₁⁻¹ < R := (inv_lt_one_of_one_lt₀ hs₁).trans hR1
  let A : Set ℂ := {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : Metric.closedBall (0 : ℂ) s₁⁻¹ \ Metric.ball 0 s₂⁻¹ ⊆ A := by
    intro z hz
    have h1 : s₂⁻¹ ≤ ‖z‖ := not_lt.mp fun h => hz.2 (by rw [Metric.mem_ball, dist_zero_right]; exact h)
    have h2 : ‖z‖ ≤ s₁⁻¹ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
    exact ⟨hRinv_lt.trans_le h1, h2.trans_lt hs₁inv_lt⟩
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) s₁⁻¹ \ Metric.ball 0 s₂⁻¹, 1 - z * ξ ≠ 0 := by
    intro z hz heq
    have h2 : ‖z‖ ≤ s₁⁻¹ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hlt : ‖z * ξ‖ < 1 := by
      rw [norm_mul]
      calc ‖z‖ * ‖ξ‖ ≤ s₁⁻¹ * ‖ξ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < s₁⁻¹ * s₁ := mul_lt_mul_of_pos_left hξ (inv_pos.mpr hs₁0)
        _ = 1 := inv_mul_cancel₀ hs₁0.ne'
    have h1 : z * ξ = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hlt
    linarith
  have hcont : ContinuousOn (fun w : ℂ => (1 - w * ξ)⁻¹ * F w)
      (Metric.closedBall 0 s₁⁻¹ \ Metric.ball 0 s₂⁻¹) :=
    ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀ hne).mul
      (hF.continuousOn.mono hsub)
  have hdiff : ∀ z ∈ (Metric.ball (0 : ℂ) s₁⁻¹ \ Metric.closedBall 0 s₂⁻¹) \ ∅,
      DifferentiableAt ℂ (fun w : ℂ => (1 - w * ξ)⁻¹ * F w) z := by
    intro z hz
    have hz_mem : z ∈ Metric.closedBall (0 : ℂ) s₁⁻¹ \ Metric.ball 0 s₂⁻¹ :=
      ⟨Metric.ball_subset_closedBall hz.1.1, fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩
    exact (((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.mul (differentiableAt_const ξ))).inv (hne z hz_mem)).mul
      (hF.differentiableAt (hA_open.mem_nhds (hsub hz_mem)))
  have heq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (inv_pos.mpr hs₂0) (inv_anti₀ hs₁0 hs₁₂) Set.countable_empty hcont hdiff
  unfold p1LaurentSouth
  rw [heq]


private theorem p1LaurentSouth_radius_eq {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁R : s₁ < R)
    (hs₂ : 1 < s₂) (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ξ : ℂ} (hξ₁ : ‖ξ‖ < s₁) (hξ₂ : ‖ξ‖ < s₂) :
    p1LaurentSouth s₁ F ξ = p1LaurentSouth s₂ F ξ := by
  rcases le_total s₁ s₂ with h | h
  · exact p1LaurentSouth_radius_indep_le hs₁ h hs₂R hF hξ₁
  · exact (p1LaurentSouth_radius_indep_le hs₂ h hs₁R hF hξ₂).symm


private theorem contactRepairContourCochain_radius_eq [FT13RepairOpHyp T_5_ft13_repair_series_v1] {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁R : s₁ < R)
    (hs₂ : 1 < s₂) (hs₂R : s₂ < R)
    {e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (he : IsP1P1Cochain2 R e)
    (i j : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap (min s₁ s₂) i j) :
    contactRepairContourCochain s₁ e i j p = contactRepairContourCochain s₂ e i j p := by
  let s' := min s₁ s₂
  have hs'1 : 1 < s' := lt_min hs₁ hs₂
  have hs'0 : 0 < s' := zero_lt_one.trans hs'1
  have hs'R : s' < R := (min_le_left s₁ s₂).trans_lt hs₁R
  have hF_diff : ∀ x : ℂ, R⁻¹ < ‖x‖ → ‖x‖ < R →
      DifferentiableOn ℂ (fun w =>
        e contactRepairNN contactRepairNS contactRepairSS (x, w) -
          e contactRepairNN contactRepairSN contactRepairSS (x, w))
        {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} := by
    intro x hx1 hx2
    have hmaps1 : Set.MapsTo (fun w : ℂ => (x, w)) {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}
        (p1p1Overlap3 R contactRepairNN contactRepairNS contactRepairSS) := fun w hw =>
      ⟨⟨hx2, fun _ => hx1⟩, ⟨hw.2, fun _ => hw.1⟩⟩
    have hmaps2 : Set.MapsTo (fun w : ℂ => (x, w)) {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}
        (p1p1Overlap3 R contactRepairNN contactRepairSN contactRepairSS) := fun w hw =>
      ⟨⟨hx2, fun _ => hx1⟩, ⟨hw.2, fun _ => hw.1⟩⟩
    exact ((he _ _ _).comp ((differentiableOn_const x).prodMk differentiableOn_id) hmaps1).sub
      ((he _ _ _).comp ((differentiableOn_const x).prodMk differentiableOn_id) hmaps2)
  have hnat : ∀ (a b : P1P1Chart) (q : ℂ × ℂ), q ∈ p1p1Overlap s' a b →
      contactRepairNativeEdges s₁ e a b q = contactRepairNativeEdges s₂ e a b q := by
    intro a b q hq
    have hq2_1 : ‖q.2‖ < s₁ := hq.2.1.trans_le (min_le_left _ _)
    have hq2_2 : ‖q.2‖ < s₂ := hq.2.1.trans_le (min_le_right _ _)
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩
    · rfl
    · rfl
    · have hx1 : R⁻¹ < ‖q.1‖ := (inv_strictAnti₀ hs'0 hs'R).trans (hq.1.2 (by decide))
      have hx2 : ‖q.1‖ < R := hq.1.1.trans hs'R
      exact p1LaurentNorth_radius_eq hs₁ hs₁R hs₂ hs₂R (hF_diff q.1 hx1 hx2) hq2_1 hq2_2
    · have hx1 : R⁻¹ < ‖q.1‖ := (inv_strictAnti₀ hs'0 hs'R).trans (hq.1.2 (by decide))
      have hx2 : ‖q.1‖ < R := hq.1.1.trans hs'R
      dsimp only [contactRepairNativeEdges]
      rw [p1LaurentNorth_radius_eq hs₁ hs₁R hs₂ hs₂R (hF_diff q.1 hx1 hx2) hq2_1 hq2_2]
    · rfl
    · rfl
    · rfl
    · have hx1 : R⁻¹ < ‖q.1‖ := (inv_strictAnti₀ hs'0 hs'R).trans (hq.1.2 (by decide))
      have hx2 : ‖q.1‖ < R := hq.1.1.trans hs'R
      dsimp only [contactRepairNativeEdges]
      rw [p1LaurentSouth_radius_eq hs₁ hs₁R hs₂ hs₂R (hF_diff q.1 hx1 hx2) hq2_1 hq2_2]
    · rfl
    · have hsw := ft13_p1p1Overlap_swap hs'0 hq
      have hq1_inv : (p1p1Coord (true, false) (false, true) q).1 = q.1⁻¹ := by
        simp [p1p1Coord, p1FactorCoord]
      have hx1 : R⁻¹ < ‖q.1⁻¹‖ := (inv_strictAnti₀ hs'0 hs'R).trans (hq1_inv ▸ hsw.1.2 (by decide))
      have hx2 : ‖q.1⁻¹‖ < R := (hq1_inv ▸ hsw.1.1).trans hs'R
      dsimp only [contactRepairNativeEdges]
      rw [p1LaurentNorth_radius_eq hs₁ hs₁R hs₂ hs₂R (hF_diff q.1⁻¹ hx1 hx2) hq2_1 hq2_2]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  unfold contactRepairContourCochain
  split_ifs
  · rfl
  · exact hnat i j p hp
  · simp only [p1p1Read]
    rw [hnat j i (p1p1Coord i j p) (ft13_p1p1Overlap_swap hs'0 hp)]


private theorem contactRepairLinePrimitive_radius_eq [FT13RepairOpHyp T_5_ft13_repair_series_v1] {r₁ s₁ r₂ s₂ : ℝ}
    (hr₁ : 1 < r₁) (hrs₁ : r₁ < s₁) (hr₂ : 1 < r₂) (hrs₂ : r₂ < s₂)
    {c₁ c₂ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ}
    (hc₁ : IsP1P1Cochain1 s₁ (fun i j p => c₁ i j 0 p))
    (hc₂ : IsP1P1Cochain1 s₂ (fun i j p => c₂ i j 0 p))
    (heq : ∀ i j, ∀ p ∈ p1p1Overlap (min s₁ s₂) i j, c₁ i j 0 p = c₂ i j 0 p)
    (σ : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1ChartDomain (min r₁ r₂)) :
    contactRepairLinePrimitive (E := ℂ) 2 2 s₁ r₁ c₁ σ 0 p =
      contactRepairLinePrimitive (E := ℂ) 2 2 s₂ r₂ c₂ σ 0 p := by
  let r' := min r₁ r₂
  let s' := min s₁ s₂
  have hr'1 : 1 < r' := lt_min hr₁ hr₂
  have hr's' : r' < s' := lt_min ((min_le_left _ _).trans_lt hrs₁) ((min_le_right _ _).trans_lt hrs₂)
  have hs'1 : 1 < s' := hr'1.trans hr's'
  have hs'0 : 0 < s' := zero_lt_one.trans hs'1
  let ρ₁ := (r₁ + s₁) / 2
  let ρ₂ := (r₂ + s₂) / 2
  let ρ₀ := (r' + s') / 2
  let τ₁ := (r₁ + ρ₁) / 2
  let τ₂ := (r₂ + ρ₂) / 2
  have hr₁_ρ₁ : r₁ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_s₁ : ρ₁ < s₁ := by dsimp [ρ₁]; linarith
  have h1_ρ₁ : 1 < ρ₁ := hr₁.trans hr₁_ρ₁
  have hr₂_ρ₂ : r₂ < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ₂_s₂ : ρ₂ < s₂ := by dsimp [ρ₂]; linarith
  have h1_ρ₂ : 1 < ρ₂ := hr₂.trans hr₂_ρ₂
  have hr'_ρ₀ : r' < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀_s' : ρ₀ < s' := by dsimp [ρ₀]; linarith
  have h1_ρ₀ : 1 < ρ₀ := hr'1.trans hr'_ρ₀
  have hρ₀0 : 0 < ρ₀ := zero_lt_one.trans h1_ρ₀
  have hρ₀_s₁ : ρ₀ < s₁ := hρ₀_s'.trans_le (min_le_left _ _)
  have hρ₀_s₂ : ρ₀ < s₂ := hρ₀_s'.trans_le (min_le_right _ _)
  have hs'inv_ρ₀ : s'⁻¹ < ρ₀ := (inv_lt_one_of_one_lt₀ hs'1).trans h1_ρ₀
  have hs'inv_ρ₀inv : s'⁻¹ < ρ₀⁻¹ := inv_strictAnti₀ hρ₀0 hρ₀_s'
  have hρ₀inv_s' : ρ₀⁻¹ < s' := (inv_lt_one_of_one_lt₀ h1_ρ₀).trans hs'1
  have hr₁_τ₁ : r₁ < τ₁ := by dsimp [τ₁]; linarith
  have hτ₁_ρ₁ : τ₁ < ρ₁ := by dsimp [τ₁]; linarith
  have h1_τ₁ : 1 < τ₁ := hr₁.trans hr₁_τ₁
  have hτ₁_s₁ : τ₁ < s₁ := hτ₁_ρ₁.trans hρ₁_s₁
  have hr₂_τ₂ : r₂ < τ₂ := by dsimp [τ₂]; linarith
  have hτ₂_ρ₂ : τ₂ < ρ₂ := by dsimp [τ₂]; linarith
  have h1_τ₂ : 1 < τ₂ := hr₂.trans hr₂_τ₂
  have hτ₂_s₂ : τ₂ < s₂ := hτ₂_ρ₂.trans hρ₂_s₂
  have hf1_eq : ∀ τ : P1P1Chart, ∀ q : ℂ × ℂ, ‖q.1‖ < r' → ‖q.2‖ < s' →
      contactRepairFactor1 (E := ℂ) 2 ρ₁ c₁ τ 0 q =
        contactRepairFactor1 (E := ℂ) 2 ρ₂ c₂ τ 0 q := by
    intro τ q hq1 hq2
    have hc1_slice : DifferentiableOn ℂ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2))
        {w : ℂ | s₁⁻¹ < ‖w‖ ∧ ‖w‖ < s₁} :=
      (hc₁ _ _).comp (differentiableOn_id.prodMk (differentiableOn_const q.2)) fun w hw =>
        ⟨⟨hw.2, fun _ => hw.1⟩, ⟨hq2.trans_le (min_le_left _ _), fun h => absurd rfl h⟩⟩
    have hc2_slice : DifferentiableOn ℂ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2))
        {w : ℂ | s₂⁻¹ < ‖w‖ ∧ ‖w‖ < s₂} :=
      (hc₂ _ _).comp (differentiableOn_id.prodMk (differentiableOn_const q.2)) fun w hw =>
        ⟨⟨hw.2, fun _ => hw.1⟩, ⟨hq2.trans_le (min_le_right _ _), fun h => absurd rfl h⟩⟩
    have hq1_ρ₁ : ‖q.1‖ < ρ₁ := hq1.trans ((min_le_left _ _).trans_lt hr₁_ρ₁)
    have hq1_ρ₂ : ‖q.1‖ < ρ₂ := hq1.trans ((min_le_right _ _).trans_lt hr₂_ρ₂)
    have hq1_ρ₀ : ‖q.1‖ < ρ₀ := hq1.trans hr'_ρ₀
    unfold contactRepairFactor1
    split_ifs
    · congr 1
      calc p1LaurentSouth ρ₁ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1
          = p1LaurentSouth ρ₀ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p1LaurentSouth_radius_eq h1_ρ₁ hρ₁_s₁ h1_ρ₀ hρ₀_s₁ hc1_slice hq1_ρ₁ hq1_ρ₀
        _ = p1LaurentSouth ρ₀ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 := by
            unfold p1LaurentSouth
            congr 1
            refine circleIntegral.integral_congr (inv_pos.mpr hρ₀0).le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀⁻¹ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact heq _ _ (w, q.2)
              ⟨⟨hwn ▸ hρ₀inv_s', fun _ => hwn ▸ hs'inv_ρ₀inv⟩, ⟨hq2, fun h => absurd rfl h⟩⟩
        _ = p1LaurentSouth ρ₂ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p1LaurentSouth_radius_eq h1_ρ₀ hρ₀_s₂ h1_ρ₂ hρ₂_s₂ hc2_slice hq1_ρ₀ hq1_ρ₂
    · calc p1LaurentNorth ρ₁ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1
          = p1LaurentNorth ρ₀ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p1LaurentNorth_radius_eq h1_ρ₁ hρ₁_s₁ h1_ρ₀ hρ₀_s₁ hc1_slice hq1_ρ₁ hq1_ρ₀
        _ = p1LaurentNorth ρ₀ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 := by
            unfold p1LaurentNorth
            congr 2
            refine circleIntegral.integral_congr hρ₀0.le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact heq _ _ (w, q.2)
              ⟨⟨hwn ▸ hρ₀_s', fun _ => hwn ▸ hs'inv_ρ₀⟩, ⟨hq2, fun h => absurd rfl h⟩⟩
        _ = p1LaurentNorth ρ₂ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p1LaurentNorth_radius_eq h1_ρ₀ hρ₀_s₂ h1_ρ₂ hρ₂_s₂ hc2_slice hq1_ρ₀ hq1_ρ₂
  let f₁ := contactRepairFactor1 (E := ℂ) 2 ρ₁ c₁
  let f₂ := contactRepairFactor1 (E := ℂ) 2 ρ₂ c₂
  let v₁ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun i j t q =>
    c₁ i j t q - p1p1CechDelta0 2 2 (fun l => f₁ l t) i j q
  let v₂ : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun i j t q =>
    c₂ i j t q - p1p1CechDelta0 2 2 (fun l => f₂ l t) i j q
  have hv_diff : ∀ {ρ s : ℝ} (h1ρ : 1 < ρ) (hρs : ρ < s) (hp1 : ‖p.1‖ < ρ)
      {c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ}
      (hc : IsP1P1Cochain1 s (fun i j q => c i j 0 q)),
      DifferentiableOn ℂ (fun w =>
        c (σ.1, false) (σ.1, true) 0 (p.1, w) -
          p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 ρ c l 0)
            (σ.1, false) (σ.1, true) (p.1, w))
        {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s} := by
    intro ρ s h1ρ hρs hp1 c hc
    have hs0 : 0 < s := (zero_lt_one.trans h1ρ).trans hρs
    have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs0
    have hfd := ft13_contactRepairFactor1_diff h1ρ hρs hc
    have hdelta : ∀ w : ℂ,
        p1p1CechDelta0 2 2 (fun l => contactRepairFactor1 (E := ℂ) 2 ρ c l 0)
          (σ.1, false) (σ.1, true) (p.1, w) =
        w ^ 2 * contactRepairFactor1 (E := ℂ) 2 ρ c (σ.1, true) 0 (p.1, w⁻¹) -
          contactRepairFactor1 (E := ℂ) 2 ρ c (σ.1, false) 0 (p.1, w) := fun w => by
      simp [p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]
    simp_rw [hdelta]
    have hc_d : DifferentiableOn ℂ (fun w => c (σ.1, false) (σ.1, true) 0 (p.1, w))
        {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s} :=
      (hc _ _).comp ((differentiableOn_const p.1).prodMk differentiableOn_id) fun w hw =>
        ⟨⟨hp1.trans hρs, fun h => absurd rfl h⟩, ⟨hw.2, fun _ => hw.1⟩⟩
    have hf_t : DifferentiableOn ℂ
        (fun w => contactRepairFactor1 (E := ℂ) 2 ρ c (σ.1, true) 0 (p.1, w⁻¹))
        {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s} := by
      refine (hfd _).comp ((differentiableOn_const p.1).prodMk
        (differentiableOn_id.inv fun w hw => norm_pos_iff.mp (hs_inv_pos.trans hw.1))) fun w hw => ?_
      refine ⟨hp1, ?_⟩
      have hw0 : 0 < ‖w‖ := hs_inv_pos.trans hw.1
      have hmul : 1 < ‖w‖ * s := by
        have := mul_lt_mul_of_pos_right hw.1 hs0
        rwa [inv_mul_cancel₀ hs0.ne'] at this
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hw0]
      linarith
    have hf_f : DifferentiableOn ℂ
        (fun w => contactRepairFactor1 (E := ℂ) 2 ρ c (σ.1, false) 0 (p.1, w))
        {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s} :=
      (hfd _).comp ((differentiableOn_const p.1).prodMk differentiableOn_id) fun w hw =>
        ⟨hp1, hw.2⟩
    exact hc_d.sub (((differentiableOn_id.pow 2).mul hf_t).sub hf_f)
  have hv1_diff := hv_diff h1_ρ₁ hρ₁_s₁ (hp.1.1.trans ((min_le_left _ _).trans_lt hr₁_ρ₁)) hc₁
  have hv2_diff := hv_diff h1_ρ₂ hρ₂_s₂ (hp.1.1.trans ((min_le_right _ _).trans_lt hr₂_ρ₂)) hc₂
  have hv_eq : ∀ w : ℂ, s'⁻¹ < ‖w‖ → ‖w‖ < s' →
      v₁ (σ.1, false) (σ.1, true) 0 (p.1, w) = v₂ (σ.1, false) (σ.1, true) 0 (p.1, w) := by
    intro w hw1 hw2
    have hwinv : ‖w⁻¹‖ < s' := by
      have hw0 : 0 < ‖w‖ := (inv_pos.mpr hs'0).trans hw1
      have hmul : 1 < ‖w‖ * s' := by
        have := mul_lt_mul_of_pos_right hw1 hs'0
        rwa [inv_mul_cancel₀ hs'0.ne'] at this
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hw0]
      linarith
    have hc_w := heq (σ.1, false) (σ.1, true) (p.1, w)
      ⟨⟨hp.1.1.trans hr's', fun h => absurd rfl h⟩, ⟨hw2, fun _ => hw1⟩⟩
    have hft := hf1_eq (σ.1, true) (p.1, w⁻¹) hp.1.1 hwinv
    have hff := hf1_eq (σ.1, false) (p.1, w) hp.1.1 hw2
    dsimp only [v₁, v₂, f₁, f₂, p1p1CechDelta0, p1p1Read, p1p1Coord, p1FactorCoord]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hc_w, hft, hff]
  have hp2_τ₁ : ‖p.2‖ < τ₁ := hp.2.1.trans ((min_le_left _ _).trans_lt hr₁_τ₁)
  have hp2_τ₂ : ‖p.2‖ < τ₂ := hp.2.1.trans ((min_le_right _ _).trans_lt hr₂_τ₂)
  have hp2_ρ₀ : ‖p.2‖ < ρ₀ := hp.2.1.trans hr'_ρ₀
  have hf2_eq : contactRepairFactor2 (E := ℂ) 2 τ₁ v₁ σ 0 p =
      contactRepairFactor2 (E := ℂ) 2 τ₂ v₂ σ 0 p := by
    unfold contactRepairFactor2
    split_ifs
    · congr 1
      calc p1LaurentSouth τ₁ (fun w => v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2
          = p1LaurentSouth ρ₀ (fun w => v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p1LaurentSouth_radius_eq h1_τ₁ hτ₁_s₁ h1_ρ₀ hρ₀_s₁ hv1_diff hp2_τ₁ hp2_ρ₀
        _ = p1LaurentSouth ρ₀ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 := by
            unfold p1LaurentSouth
            congr 1
            refine circleIntegral.integral_congr (inv_pos.mpr hρ₀0).le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀⁻¹ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact hv_eq w (hwn ▸ hs'inv_ρ₀inv) (hwn ▸ hρ₀inv_s')
        _ = p1LaurentSouth τ₂ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p1LaurentSouth_radius_eq h1_ρ₀ hρ₀_s₂ h1_τ₂ hτ₂_s₂ hv2_diff hp2_ρ₀ hp2_τ₂
    · calc p1LaurentNorth τ₁ (fun w => v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2
          = p1LaurentNorth ρ₀ (fun w => v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p1LaurentNorth_radius_eq h1_τ₁ hτ₁_s₁ h1_ρ₀ hρ₀_s₁ hv1_diff hp2_τ₁ hp2_ρ₀
        _ = p1LaurentNorth ρ₀ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 := by
            unfold p1LaurentNorth
            congr 2
            refine circleIntegral.integral_congr hρ₀0.le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact hv_eq w (hwn ▸ hs'inv_ρ₀) (hwn ▸ hρ₀_s')
        _ = p1LaurentNorth τ₂ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p1LaurentNorth_radius_eq h1_ρ₀ hρ₀_s₂ h1_τ₂ hτ₂_s₂ hv2_diff hp2_ρ₀ hp2_τ₂
  change f₁ σ 0 p + contactRepairFactor2 (E := ℂ) 2 τ₁ v₁ σ 0 p =
    f₂ σ 0 p + contactRepairFactor2 (E := ℂ) 2 τ₂ v₂ σ 0 p
  dsimp only [f₁, f₂]
  rw [hf1_eq σ p hp.1.1 (hp.2.1.trans hr's'), hf2_eq]

private theorem ft13_repairDegree_radius_eq [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_ft13_repair_series_v1] (n : ℕ) {r₁ s₁ r₂ s₂ R : ℝ}
    (hr₁ : 1 < r₁) (hrs₁ : r₁ < s₁) (hs₁R : s₁ < R)
    (hr₂ : 1 < r₂) (hrs₂ : r₂ < s₂) (hs₂R : s₂ < R)
    {D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly}
    (hco : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (hcoc : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (hhom : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n + 1))
    (i j : P1P1Chart) {z : ℂ × ℂ} (hz : z ∈ p1p1Overlap (min r₁ r₂) i j) :
    ft13RepairDegree n r₁ s₁ D i j z = ft13RepairDegree n r₂ s₂ D i j z := by
  let r' := min r₁ r₂
  let s' := min s₁ s₂
  have hr'1 : 1 < r' := lt_min hr₁ hr₂
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hr's' : r' < s' := lt_min ((min_le_left _ _).trans_lt hrs₁) ((min_le_right _ _).trans_lt hrs₂)
  have hs₁1 : 1 < s₁ := hr₁.trans hrs₁
  have hs₂1 : 1 < s₂ := hr₂.trans hrs₂
  have hs₁0 : 0 < s₁ := zero_lt_one.trans hs₁1
  have hs₂0 : 0 < s₂ := zero_lt_one.trans hs₂1
  let a₁ := contactRepairPolynomialFirst (n + 1) s₁ D
  let a₂ := contactRepairPolynomialFirst (n + 1) s₂ D
  have ha₁_co := (C_5_contact_repair_polynomial_first_spec (n + 1) s₁ R hs₁1 hs₁R D hco hcoc hhom).1
  have ha₂_co := (C_5_contact_repair_polynomial_first_spec (n + 1) s₂ R hs₂1 hs₂R D hco hcoc hhom).1
  have ha_eq : ∀ u v, ∀ p ∈ p1p1Overlap s' u v, a₁ u v p = a₂ u v p := by
    intro u v p hp
    unfold a₁ a₂ contactRepairPolynomialFirst
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    exact contactRepairContourCochain_radius_eq hs₁1 hs₁R hs₂1 hs₂R (hco e) u v hp
  have hb_eq : ∀ σ, ∀ p ∈ p1p1ChartDomain r',
      contactRepairPolynomialSecond n s₁ r₁ a₁ σ p =
        contactRepairPolynomialSecond n s₂ r₂ a₂ σ p := by
    intro σ p hp
    unfold contactRepairPolynomialSecond
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    exact contactRepairLinePrimitive_radius_eq hr₁ hrs₁ hr₂ hrs₂
      (c₁ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₁ u v q)).coeff e)
      (c₂ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₂ u v q)).coeff e)
      (ft13_contactPolynomialSymbol_cochain1 n hs₁0 le_rfl ha₁_co e)
      (ft13_contactPolynomialSymbol_cochain1 n hs₂0 le_rfl ha₂_co e)
      (fun u v q hq => by rw [ha_eq u v q hq]) σ hp
  have hz_s' : z ∈ p1p1Overlap s' i j := ft13_p1p1Overlap_mono hr'0 hr's'.le hz
  have hz_dom : z ∈ p1p1ChartDomain r' := ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩
  have hzc_dom : p1p1Coord i j z ∈ p1p1ChartDomain r' := by
    have hsw := ft13_p1p1Overlap_swap hr'0 hz
    exact ⟨⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩
  unfold ft13RepairDegree
  change a₁ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n (contactRepairPolynomialSecond n s₁ r₁ a₁) j (p1p1Coord i j z) -
      contactPolynomialLift n (contactRepairPolynomialSecond n s₁ r₁ a₁) i z) =
    a₂ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n (contactRepairPolynomialSecond n s₂ r₂ a₂) j (p1p1Coord i j z) -
      contactPolynomialLift n (contactRepairPolynomialSecond n s₂ r₂ a₂) i z)
  rw [ha_eq i j z hz_s']
  unfold contactPolynomialLift
  rw [hb_eq i z hz_dom, hb_eq j (p1p1Coord i j z) hzc_dom]

set_option maxHeartbeats 400000 in
private theorem ft13_repairRaw_radius_eq [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_ft13_flat_normal_v1] [FT13RepairOpHyp T_5_ft13_repair_series_v1] {r₁ s₁ r₂ s₂ R δ M : ℝ}
    (hr₁ : 1 < r₁) (hrs₁ : r₁ < s₁) (hs₁R : s₁ < R)
    (hr₂ : 1 < r₂) (hrs₂ : r₂ < s₂) (hs₂R : s₂ < R)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (hcoc : ft13IsK5CocycleOn δ R h)
    {δ' : ℝ} {i j : K5Chart} {w : P9Pt} (hw : w ∈ ft13OverlapTube δ' (min r₁ r₂) j i) :
    ft13RepairRaw r₁ s₁ h i j w = ft13RepairRaw r₂ s₂ h i j w := by
  have hR1 : 1 < R := (hr₁.trans hrs₁).trans hs₁R
  have hr'0 : 0 < min r₁ r₂ := zero_lt_one.trans (lt_min hr₁ hr₂)
  let ρ : ℝ := δ / (2 * (1 + R))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : (1 + R) * ρ < δ := by
    dsimp [ρ]
    have hden : (1 + R) ≠ 0 := by positivity
    have : (1 + R) * (δ / (2 * (1 + R))) = δ / 2 := by field_simp [hden]
    linarith
  have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap (min r₁ r₂) i.swap j.swap :=
    ft13_p1p1Overlap_swap hr'0 hw.2
  unfold ft13RepairRaw
  refine tsum_congr fun n => ?_
  unfold ft13ReadBack
  have hdeg := ft13_repairDegree_radius_eq (n + 2) hr₁ hrs₁ hs₁R hr₂ hrs₂ hs₂R
    (ft13_normalPart_props hR1 hρ hρ_lt hM hh hb (n + 3)).1
    (ft13_normalPart_cocycle hδ hR1 hh hcoc (n + 3))
    (fun a b d q _ => ft13_normalPart_hom (n + 3) h a b d q) i.swap j.swap hq
  rw [hdeg]

private theorem ft13_germSection_mk_sub_mem (v : K5Chart → K5Chart → P9Pt → ℂ) :
    ft13GermSection (Submodule.Quotient.mk v) - v ∈ ft13GermZero := by
  rw [← Submodule.Quotient.eq]
  let G := ft13GermZero
  let C := Classical.choose G.exists_isCompl
  have hC : IsCompl G C := Classical.choose_spec G.exists_isCompl
  let qC : C →ₗ[ℂ] ((K5Chart → K5Chart → P9Pt → ℂ) ⧸ G) := (Submodule.mkQ G).comp C.subtype
  have hbij : Function.Bijective qC := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ G :=
        (Submodule.Quotient.eq (p := G)).mp (by simpa [qC] using hxy)
      have hmem : x.1 - y.1 ∈ G ⊓ C := ⟨hsub, C.sub_mem x.2 y.2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · intro q
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective G q
      have hu : u ∈ G ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨g, hg, c, hc, rfl⟩ := Submodule.mem_sup.mp hu
      refine ⟨⟨c, hc⟩, ?_⟩
      change Submodule.Quotient.mk c = Submodule.Quotient.mk (g + c)
      rw [Submodule.Quotient.eq]
      have : c - (g + c) = -g := by abel
      rw [this]
      exact G.neg_mem hg
  change qC ((LinearEquiv.ofBijective qC hbij).symm (Submodule.Quotient.mk v)) =
    Submodule.Quotient.mk v
  exact (LinearEquiv.ofBijective qC hbij).apply_symm_apply (Submodule.Quotient.mk v)

private theorem ft13_chosen_spec (h : ft13RepairSubspace) :
    let R := ft13ChosenR h
    let s := ft13ChosenS h
    let r := ft13ChosenInner h
    1 < r ∧ r < s ∧ s < R ∧
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧
      (∀ i j k, DifferentiableOn ℂ (h.1 i j k) (ft13TripleTube δ R i j k)) ∧
      (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h.1 i j k w‖ ≤ M) ∧
      ft13IsK5CocycleOn δ R h.1 := by
  obtain ⟨δ, M, hR, hδ, hM, hd, hb, hc⟩ := Classical.choose_spec h.2
  refine ⟨?_, ?_, ?_, δ, M, hδ, hM, hd, hb, hc⟩
  · dsimp [ft13ChosenInner, ft13ChosenS, ft13ChosenR]; linarith
  · dsimp [ft13ChosenInner, ft13ChosenS, ft13ChosenR]; linarith
  · dsimp [ft13ChosenS, ft13ChosenR]; linarith


private theorem ft13_repairOpGerm_combine [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_ft13_flat_normal_v1] [FT13RepairOpHyp T_5_ft13_repair_series_v1] (h₁ h₂ : ft13RepairSubspace) (c : ℂ) :
    (Submodule.Quotient.mk (ft13RepairRaw (ft13ChosenInner (h₁ + c • h₂))
        (ft13ChosenS (h₁ + c • h₂)) (h₁ + c • h₂).1) :
      (K5Chart → K5Chart → P9Pt → ℂ) ⧸ ft13GermZero) =
    Submodule.Quotient.mk (ft13RepairRaw (ft13ChosenInner h₁) (ft13ChosenS h₁) h₁.1 +
      c • ft13RepairRaw (ft13ChosenInner h₂) (ft13ChosenS h₂) h₂.1) := by
  rw [Submodule.Quotient.eq]
  let h₁₂ := h₁ + c • h₂
  obtain ⟨hr₁, hrs₁, hs₁R, δ₁, M₁, hδ₁, hM₁, hd₁, hb₁, hc₁⟩ := ft13_chosen_spec h₁
  obtain ⟨hr₂, hrs₂, hs₂R, δ₂, M₂, hδ₂, hM₂, hd₂, hb₂, hc₂⟩ := ft13_chosen_spec h₂
  obtain ⟨hr₁₂, hrs₁₂, hs₁₂R, δ₁₂, M₁₂, hδ₁₂, hM₁₂, hd₁₂, hb₁₂, hc₁₂⟩ := ft13_chosen_spec h₁₂
  let R₀ := min (min (ft13ChosenR h₁) (ft13ChosenR h₂)) (ft13ChosenR h₁₂)
  have hR₀1 : 1 < R₀ := lt_min (lt_min ((hr₁.trans hrs₁).trans hs₁R) ((hr₂.trans hrs₂).trans hs₂R))
    ((hr₁₂.trans hrs₁₂).trans hs₁₂R)
  have hR₀0 : 0 < R₀ := zero_lt_one.trans hR₀1
  have hR₀_le1 : R₀ ≤ ft13ChosenR h₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR₀_le2 : R₀ ≤ ft13ChosenR h₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hR₀_le12 : R₀ ≤ ft13ChosenR h₁₂ := min_le_right _ _
  let s₀ := (1 + R₀) / 2
  let r₀ := (1 + s₀) / 2
  have hr₀ : 1 < r₀ := by dsimp [r₀, s₀]; linarith
  have hrs₀ : r₀ < s₀ := by dsimp [r₀, s₀]; linarith
  have hs₀R₀ : s₀ < R₀ := by dsimp [s₀]; linarith
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hd₁' : ∀ i j k, DifferentiableOn ℂ (h₁.1 i j k) (ft13TripleTube δ R₀ i j k) := fun i j k =>
    (hd₁ i j k).mono (ft13_tripleTube_mono (min_le_left _ _) hR₀0 hR₀_le1 i j k)
  have hd₂' : ∀ i j k, DifferentiableOn ℂ (h₂.1 i j k) (ft13TripleTube δ R₀ i j k) := fun i j k =>
    (hd₂ i j k).mono (ft13_tripleTube_mono (min_le_right _ _) hR₀0 hR₀_le2 i j k)
  have hb₁' : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₁.1 i j k w‖ ≤ M₁ := fun i j k w hw =>
    hb₁ i j k w (ft13_tripleTube_mono (min_le_left _ _) hR₀0 hR₀_le1 i j k hw)
  have hb₂' : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₂.1 i j k w‖ ≤ M₂ := fun i j k w hw =>
    hb₂ i j k w (ft13_tripleTube_mono (min_le_right _ _) hR₀0 hR₀_le2 i j k hw)
  have hc₁' : ft13IsK5CocycleOn δ R₀ h₁.1 :=
    ft13_isK5CocycleOn_mono (min_le_left _ _) hR₀0 hR₀_le1 hc₁
  have hc₂' : ft13IsK5CocycleOn δ R₀ h₂.1 :=
    ft13_isK5CocycleOn_mono (min_le_right _ _) hR₀0 hR₀_le2 hc₂
  obtain ⟨δ_c, hδ_c, hcomb⟩ :=
    ft13_repairRaw_combine_fixed hr₀ hrs₀ hs₀R₀ hδ hM₁ hM₂ c hd₁' hd₂' hb₁' hb₂' hc₁' hc₂'
  let r_all := min (min r₀ (ft13ChosenInner h₁)) (min (ft13ChosenInner h₂) (ft13ChosenInner h₁₂))
  have hr_all1 : 1 < r_all := lt_min (lt_min hr₀ hr₁) (lt_min hr₂ hr₁₂)
  have hr_all0 : 0 < r_all := zero_lt_one.trans hr_all1
  refine ⟨r_all, δ_c, hr_all1, hδ_c, fun i j w hw => ?_⟩
  have hw_r₀ : w ∈ ft13OverlapTube δ_c r₀ j i :=
    ft13_overlapTube_mono le_rfl hr_all0 ((min_le_left _ _).trans (min_le_left _ _)) j i hw
  have hw_1 : w ∈ ft13OverlapTube δ_c (min (ft13ChosenInner h₁) r₀) j i :=
    ft13_overlapTube_mono le_rfl hr_all0
      (le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_left _ _).trans (min_le_left _ _))) j i hw
  have hw_2 : w ∈ ft13OverlapTube δ_c (min (ft13ChosenInner h₂) r₀) j i :=
    ft13_overlapTube_mono le_rfl hr_all0
      (le_min ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_left _ _))) j i hw
  have hw_12 : w ∈ ft13OverlapTube δ_c (min (ft13ChosenInner h₁₂) r₀) j i :=
    ft13_overlapTube_mono le_rfl hr_all0
      (le_min ((min_le_right _ _).trans (min_le_right _ _))
        ((min_le_left _ _).trans (min_le_left _ _))) j i hw
  have heq1 := ft13_repairRaw_radius_eq hr₁ hrs₁ hs₁R hr₀ hrs₀ (hs₀R₀.trans_le hR₀_le1)
    hδ₁ hM₁ hd₁ hb₁ hc₁ hw_1
  have heq2 := ft13_repairRaw_radius_eq hr₂ hrs₂ hs₂R hr₀ hrs₀ (hs₀R₀.trans_le hR₀_le2)
    hδ₂ hM₂ hd₂ hb₂ hc₂ hw_2
  have heq12 := ft13_repairRaw_radius_eq hr₁₂ hrs₁₂ hs₁₂R hr₀ hrs₀ (hs₀R₀.trans_le hR₀_le12)
    hδ₁₂ hM₁₂ hd₁₂ hb₁₂ hc₁₂ hw_12
  change ft13RepairRaw (ft13ChosenInner h₁₂) (ft13ChosenS h₁₂) h₁₂.1 i j w -
    (ft13RepairRaw (ft13ChosenInner h₁) (ft13ChosenS h₁) h₁.1 i j w +
      c * ft13RepairRaw (ft13ChosenInner h₂) (ft13ChosenS h₂) h₂.1 i j w) = 0
  rw [heq12, heq1, heq2]
  have hval := hcomb i j w hw_r₀
  change ft13RepairRaw r₀ s₀ (fun a b d z => h₁.1 a b d z + c * h₂.1 a b d z) i j w -
    (ft13RepairRaw r₀ s₀ h₁.1 i j w + c * ft13RepairRaw r₀ s₀ h₂.1 i j w) = 0
  rw [hval, sub_self]

private def ft13RepairOpGerm [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_ft13_flat_normal_v1] [FT13RepairOpHyp T_5_ft13_repair_series_v1] :
    ft13RepairSubspace →ₗ[ℂ] ((K5Chart → K5Chart → P9Pt → ℂ) ⧸ ft13GermZero) where
  toFun h := Submodule.mkQ ft13GermZero (ft13RepairRaw (ft13ChosenInner h) (ft13ChosenS h) h.1)
  map_add' h₁ h₂ := by
    have h := ft13_repairOpGerm_combine h₁ h₂ 1
    simp only [one_smul] at h
    exact h.trans ((Submodule.mkQ ft13GermZero).map_add _ _)
  map_smul' c h := by
    have hcomb := ft13_repairOpGerm_combine 0 h c
    simp only [zero_add] at hcomb
    have h0 : ft13RepairRaw (ft13ChosenInner 0) (ft13ChosenS 0) (0 : ft13RepairSubspace).1 = 0 := by
      funext i j w
      exact ft13_repairRaw_zero _ _ i j w
    rw [h0, zero_add] at hcomb
    exact hcomb.trans ((Submodule.mkQ ft13GermZero).map_smul c _)

private def ft13RepairOp [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_ft13_flat_normal_v1] [FT13RepairOpHyp T_5_ft13_repair_series_v1] : ft13RepairSubspace →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ) :=
  ft13GermSection.comp ft13RepairOpGerm

private theorem ft13_repairOp_eq_raw_eventually [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_ft13_flat_normal_v1] [FT13RepairOpHyp T_5_ft13_repair_series_v1] (h : ft13RepairSubspace) :
    ∃ r_g δ_g : ℝ, 1 < r_g ∧ 0 < δ_g ∧ ∀ i j : K5Chart, ∀ w ∈ ft13OverlapTube δ_g r_g j i,
      ft13RepairOp h i j w = ft13RepairRaw (ft13ChosenInner h) (ft13ChosenS h) h.1 i j w := by
  obtain ⟨r_g, δ_g, hr_g, hδ_g, hzero⟩ :=
    ft13_germSection_mk_sub_mem (ft13RepairRaw (ft13ChosenInner h) (ft13ChosenS h) h.1)
  refine ⟨r_g, δ_g, hr_g, hδ_g, fun i j w hw => ?_⟩
  exact sub_eq_zero.mp (hzero i j w hw)

set_option maxHeartbeats 400000 in
private theorem ft13_repairOp_clauses [FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec] [FT13RepairOpHyp T_5_flat_charts_cocycle] [FT13RepairOpHyp T_5_ft13_flat_normal_v1] [FT13RepairOpHyp T_5_ft13_repair_series_v1] (h : ft13RepairSubspace) {R_cap : ℝ} (hR_cap : 1 < R_cap)
    (hcubic : ∃ R₀ δ₀ : ℝ, 1 < R₀ ∧ 0 < δ₀ ∧
      ∀ i j k, h.1 i j k ∈ k5CubicGauge (ft13TripleTube δ₀ R₀ i j k)) :
    ∃ r δ : ℝ, 1 < r ∧ r < R_cap ∧ 0 < δ ∧
      let U := ft13OverlapTube δ r
      (∀ i j, IsOpen (U i j)) ∧
      (∀ i j, U i j ⊆ k5Overlap i j) ∧
      (∀ i j, AnalyticOnNhd ℂ (ft13RepairOp h i j) (U j i)) ∧
      (∀ i j, ft13RepairOp h i j ∈ k5CubicGauge (U j i)) ∧
      (∀ i j k, ∀ z ∈ U i j, z ∈ U i k → k5Transition i j z ∈ U j k →
        ft13RepairOp h j k (k5Transition i k z) +
            k5Multiplier j k (k5Transition i j z) * ft13RepairOp h i j (k5Transition i j z) -
          ft13RepairOp h i k (k5Transition i k z) =
            h.1 i j k (k5Transition i k z)) := by
  obtain ⟨hr_c, hrs_c, hs_cR, δ₁, M, hδ₁, hM, hd₁, hb₁, hc₁⟩ := ft13_chosen_spec h
  obtain ⟨R₀, δ₀, hR₀, hδ₀, hcub₀⟩ := hcubic
  let R_in := min (min (ft13ChosenR h) R₀) R_cap
  have hR_in1 : 1 < R_in := lt_min (lt_min ((hr_c.trans hrs_c).trans hs_cR) hR₀) hR_cap
  have hR_in0 : 0 < R_in := zero_lt_one.trans hR_in1
  have hR_in_le_c : R_in ≤ ft13ChosenR h := (min_le_left _ _).trans (min_le_left _ _)
  have hR_in_le_0 : R_in ≤ R₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hR_in_le_cap : R_in ≤ R_cap := min_le_right _ _
  let s_in := (1 + R_in) / 2
  let r_in := (1 + s_in) / 2
  have hr_in1 : 1 < r_in := by dsimp [r_in, s_in]; linarith
  have hrs_in : r_in < s_in := by dsimp [r_in, s_in]; linarith
  have hs_inR : s_in < R_in := by dsimp [s_in]; linarith
  let δ_in := min δ₁ δ₀
  have hδ_in : 0 < δ_in := lt_min hδ₁ hδ₀
  have hcub_in : ∀ i j k, h.1 i j k ∈ k5CubicGauge (ft13TripleTube δ_in R_in i j k) := by
    intro i j k x hx
    obtain ⟨W, hW_open, hxW, _, hgen⟩ :=
      hcub₀ i j k x (ft13_tripleTube_mono (min_le_right _ _) hR_in0 hR_in_le_0 i j k hx)
    refine ⟨W ∩ ft13TripleTube δ_in R_in i j k,
      hW_open.inter (ft13_isOpen_tripleTube δ_in R_in i j k), ⟨hxW, hx⟩, Set.inter_subset_right, ?_⟩
    have hmono : ∀ (n : ℕ) (f : P9Pt → ℂ),
        f ∈ k5GenIdeal k5NormalIdx W n →
        f ∈ k5GenIdeal k5NormalIdx (W ∩ ft13TripleTube δ_in R_in i j k) n := by
      intro n
      induction n with
      | zero => intro f hf y hy; exact hf y hy.1
      | succ n ih =>
        intro f ⟨g, hg, heq⟩
        exact ⟨g, fun a ha => ih (g a) (hg a ha), heq.mono Set.inter_subset_left⟩
    exact hmono 3 _ hgen
  obtain ⟨δ_raw, hδ_raw, hana_raw, hgauge_raw, hcoc_raw⟩ :=
    ft13_repairRaw_coboundary hr_in1 hrs_in hs_inR hδ_in hM
      (fun i j k => (hd₁ i j k).mono (ft13_tripleTube_mono (min_le_left _ _) hR_in0 hR_in_le_c i j k))
      (fun i j k w hw => hb₁ i j k w (ft13_tripleTube_mono (min_le_left _ _) hR_in0 hR_in_le_c i j k hw))
      (ft13_isK5CocycleOn_mono (min_le_left _ _) hR_in0 hR_in_le_c hc₁)
      hcub_in
  obtain ⟨r_g, δ_g, hr_g, hδ_g, heq_g⟩ := ft13_repairOp_eq_raw_eventually h
  let r_out := min (min r_in (ft13ChosenInner h)) r_g
  have hr_out1 : 1 < r_out := lt_min (lt_min hr_in1 hr_c) hr_g
  have hr_out0 : 0 < r_out := zero_lt_one.trans hr_out1
  have hr_out_lt_cap : r_out < R_cap :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt ((hrs_in.trans hs_inR).trans_le hR_in_le_cap)
  let δ_out := min δ_raw (δ_g / (2 * (1 + r_out) ^ 2))
  have hδ_out : 0 < δ_out := lt_min hδ_raw (by positivity)
  have hδ_out_le_raw : δ_out ≤ δ_raw := min_le_left _ _
  have hδ_out_le_g : δ_out ≤ δ_g := (min_le_right _ _).trans (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg r_out])
  have hstep_g : (1 + r_out) ^ 2 * δ_out < δ_g := by
    have hle : δ_out ≤ δ_g / (2 * (1 + r_out) ^ 2) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 + r_out) ^ 2 by positivity)
    have heq : (1 + r_out) ^ 2 * (δ_g / (2 * (1 + r_out) ^ 2)) = δ_g / 2 := by
      field_simp [show (1 + r_out) ^ 2 ≠ 0 by positivity]
    linarith
  have heq_out : ∀ i j, ∀ w ∈ ft13OverlapTube δ_g r_out j i,
      ft13RepairOp h i j w = ft13RepairRaw r_in s_in h.1 i j w := by
    intro i j w hw
    have hw_g : w ∈ ft13OverlapTube δ_g r_g j i :=
      ft13_overlapTube_mono le_rfl hr_out0 (min_le_right _ _) j i hw
    have hw_min : w ∈ ft13OverlapTube δ_g (min (ft13ChosenInner h) r_in) j i :=
      ft13_overlapTube_mono le_rfl hr_out0
        (le_min ((min_le_left _ _).trans (min_le_right _ _))
          ((min_le_left _ _).trans (min_le_left _ _))) j i hw
    rw [heq_g i j w hw_g]
    exact ft13_repairRaw_radius_eq hr_c hrs_c hs_cR hr_in1 hrs_in (hs_inR.trans_le hR_in_le_c)
      hδ₁ hM hd₁ hb₁ hc₁ hw_min
  refine ⟨r_out, δ_out, hr_out1, hr_out_lt_cap, hδ_out,
    fun i j => ft13_isOpen_overlapTube δ_out r_out i j,
    fun i j => ft13_overlapTube_subset_k5Overlap hr_out1 i j, ?_, ?_, ?_⟩
  · intro i j x hx
    have hana := hana_raw i j x (ft13_overlapTube_mono hδ_out_le_raw hr_out0
      ((min_le_left _ _).trans (min_le_left _ _)) j i hx)
    refine hana.congr ?_
    filter_upwards [(ft13_isOpen_overlapTube δ_out r_out j i).mem_nhds hx] with w hw
    exact (heq_out i j w (ft13_overlapTube_mono hδ_out_le_g hr_out0 le_rfl j i hw)).symm
  · intro i j x hx
    obtain ⟨W, hW_open, hxW, _, hgen⟩ := hgauge_raw i j x
      (ft13_overlapTube_mono hδ_out_le_raw hr_out0 ((min_le_left _ _).trans (min_le_left _ _)) j i hx)
    refine ⟨W ∩ ft13OverlapTube δ_out r_out j i, hW_open.inter (ft13_isOpen_overlapTube δ_out r_out j i),
      ⟨hxW, hx⟩, Set.inter_subset_right, ?_⟩
    have hmono : ∀ (n : ℕ) (f : P9Pt → ℂ),
        f ∈ k5GenIdeal k5NormalIdx W n →
        f ∈ k5GenIdeal k5NormalIdx (W ∩ ft13OverlapTube δ_out r_out j i) n := by
      intro n
      induction n with
      | zero => intro f hf y hy; exact hf y hy.1
      | succ n ih =>
        intro f ⟨g, hg, heq⟩
        exact ⟨g, fun a ha => ih (g a) (hg a ha), heq.mono Set.inter_subset_left⟩
    obtain ⟨g, hg, heq_gen⟩ := hmono 3 _ hgen
    refine ⟨g, hg, fun w hw => ?_⟩
    rw [heq_out i j w (ft13_overlapTube_mono hδ_out_le_g hr_out0 le_rfl j i hw.2)]
    exact heq_gen hw
  · intro i j k z hz_ij hz_ik hz_jk
    have hov_ij := ft13_overlapTube_subset_k5Overlap hr_out1 i j hz_ij
    have hov_jk := ft13_overlapTube_subset_k5Overlap hr_out1 j k hz_jk
    have hw_g : k5Transition i j z ∈ ft13OverlapTube δ_g r_out j i :=
      ft13_transition_mem_overlapTube hδ_out hr_out1 hstep_g hz_ij
    have hy_ki_g : k5Transition i k z ∈ ft13OverlapTube δ_g r_out k i :=
      ft13_transition_mem_overlapTube hδ_out hr_out1 hstep_g hz_ik
    have hy_kj_g : k5Transition i k z ∈ ft13OverlapTube δ_g r_out k j := by
      have h1' := ft13_transition_mem_overlapTube hδ_out hr_out1 hstep_g hz_jk
      rwa [(C_5_flat_charts_cocycle.2.2.1 i j k z hov_ij hov_jk).2.1] at h1'
    rw [heq_out j k _ hy_kj_g, heq_out i j _ hw_g, heq_out i k _ hy_ki_g]
    have hsub := fun a b => ft13_overlapTube_mono hδ_out_le_raw hr_out0
      ((min_le_left _ _).trans (min_le_left _ _)) a b
    exact hcoc_raw i j k z (hsub i j hz_ij) (hsub i k hz_ik) (hsub j k hz_jk)

@[expose] public section

theorem S_5_ft13_repair_op_v1_v2
    (h_1 : T_5_contact_repair_polynomial_first_spec)
    (h_2 : T_5_flat_charts_cocycle)
    (h_3 : T_5_ft13_flat_normal_v1)
    (h_4 : T_5_ft13_repair_series_v1) :
    T_5_ft13_repair_op_v1 := by
  have : FT13RepairOpHyp T_5_contact_repair_polynomial_first_spec := ⟨h_1⟩
  have : FT13RepairOpHyp T_5_flat_charts_cocycle := ⟨h_2⟩
  have : FT13RepairOpHyp T_5_ft13_flat_normal_v1 := ⟨h_3⟩
  have : FT13RepairOpHyp T_5_ft13_repair_series_v1 := ⟨h_4⟩
  refine ⟨ft13_succ_k5Transition_coords, ft13_isOpen_succTripleTube,
    ft13_succOverlapTube_mono, ft13_pairedTubeOverlap_subset_succOverlapTube,
    ft13RepairOp, fun _ => rfl, fun _ h => h,
    fun h {_} hR_cap hcubic => ft13_repairOp_clauses h hR_cap hcubic⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
