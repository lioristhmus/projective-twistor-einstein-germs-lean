module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_repair_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_first_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_second_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_degree_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_series_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_fixed_flat_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Filter MeasureTheory
open scoped Topology Interval NNReal Classical

private class P59RepHyp (P : Prop) : Prop where
  out : P

private abbrev hFirst [h : P59RepHyp T_5_contact_repair_polynomial_first_spec] :
    T_5_contact_repair_polynomial_first_spec := h.out
private abbrev hSecond [h : P59RepHyp T_5_contact_repair_polynomial_second_spec] :
    T_5_contact_repair_polynomial_second_spec := h.out
private abbrev hCoc [h : P59RepHyp T_5_flat_charts_cocycle] :
    T_5_flat_charts_cocycle := h.out
private abbrev hFN [h : P59RepHyp T_5_ft13_flat_normal_v1] :
    T_5_ft13_flat_normal_v1 := h.out
private abbrev hDeg [h : P59RepHyp T_5_ft13_repair_degree_bounds_v1] :
    T_5_ft13_repair_degree_bounds_v1 := h.out
private abbrev hSer [h : P59RepHyp T_5_ft13_repair_series_v1] :
    T_5_ft13_repair_series_v1 := h.out
private abbrev hFP [h : P59RepHyp T_5_ft14_fixed_presentation_v1] :
    T_5_ft14_fixed_presentation_v1 := h.out
private abbrev hOsgood [h : P59RepHyp T_holo_osgood] :
    T_holo_osgood := h.out
private abbrev hSeries [h : P59RepHyp T_holo_series_differentiable] :
    T_holo_series_differentiable := h.out

/-! ## Basic projections and helper lemmas -/

private theorem p59_tripleTube_mono [P59RepHyp T_5_ft13_flat_normal_v1]
    {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (i j k : K5Chart) :
    ft13TripleTube δ₁ R₁ i j k ⊆ ft13TripleTube δ₂ R₂ i j k :=
  hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hδ hR₁ hR i j k

private theorem p59_normalPart_hom [P59RepHyp T_5_ft13_flat_normal_v1]
    (m : ℕ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (σ τ υ : P1P1Chart) (q : ℂ × ℂ) :
    ft13NormalPart m h σ τ υ q ∈ d5Hom m :=
  hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m h σ τ υ q

private theorem p59_normalPart_props [P59RepHyp T_5_ft13_flat_normal_v1]
    {δ R ρ M : ℝ} (hR : 1 < R) (hρ : 0 < ρ) (hρδ : (1 + R) * ρ < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hd : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) (m : ℕ) :
    (∀ e, IsP1P1Cochain2 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
    (∀ e σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      ‖(ft13NormalPart m h σ τ υ q).coeff e‖ ≤ (R ^ 2 * M) * (ρ⁻¹) ^ m) ∧
    (∀ σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      wRayD (wNullFrame σ q) (ft13NormalPart m h σ τ υ q) = 0) :=
  hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hR hρ hρδ hM hd hb m

private theorem p59_normalPart_hasSum [P59RepHyp T_5_ft13_flat_normal_v1]
    {δ R ρ M : ℝ} (hR : 1 < R) (hρ : 0 < ρ) (hρδ : (1 + R) * ρ < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hd : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ)
    {y : Index → ℂ} (hy : ‖y‖ < ρ) :
    HasSum (fun m : ℕ => eval y (ft13NormalPart m h σ τ υ q)) (ft13SourceDefect h σ τ υ q y) :=
  hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hR hρ hρδ hM hd hb σ τ υ hq hy

private theorem p59_normalPart_cocycle [P59RepHyp T_5_ft13_flat_normal_v1]
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hd : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hc : ft13IsK5CocycleOn δ R h) (m : ℕ) (e : Index →₀ ℕ) :
    IsP1P1Cocycle2 1 1 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e) :=
  hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hδ hR hd hc m e

private theorem p59_normalPart_vanish_low [P59RepHyp T_5_ft13_flat_normal_v1]
    {δ R M : ℝ} (hδ : 0 < δ) (hR : 1 < R) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hd : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (hcub : ∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R i j k))
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ) {m : ℕ} (hm : m < 3) :
    ft13NormalPart m h σ τ υ q = 0 :=
  hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hδ hR hM hd hb hcub σ τ υ hq hm

private theorem p59_p1p1Overlap3_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    {σ τ υ : P1P1Chart} {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 r₁ σ τ υ) :
    q ∈ p1p1Overlap3 r₂ σ τ υ :=
  ⟨⟨hq.1.1.trans_le hle, fun hc => (inv_anti₀ hr₁ hle).trans_lt (hq.1.2 hc)⟩,
   ⟨hq.2.1.trans_le hle, fun hc => (inv_anti₀ hr₁ hle).trans_lt (hq.2.2 hc)⟩⟩

private theorem p59_p1p1Coord_invol (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord τ σ (p1p1Coord σ τ q) = q := by
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
    simp [p1p1Coord, p1FactorCoord]

private theorem p59_p1p1Mult_norm_le {r : ℝ} (hr : 1 ≤ r) (σ τ : P1P1Chart) {q : ℂ × ℂ}
    (hq1 : ‖q.1‖ ≤ r) (hq2 : ‖q.2‖ ≤ r) :
    ‖p1p1Mult 1 1 σ τ q‖ ≤ r ^ 2 := by
  have hfac : ∀ (a b : Bool) (z : ℂ), ‖z‖ ≤ r → ‖p1FactorMult 1 a b z‖ ≤ r := by
    intro a b z hz
    by_cases h : a = b
    · simp only [p1FactorMult, h, ↓reduceIte, norm_one]; exact hr
    · simp only [p1FactorMult, h, ↓reduceIte, zpow_one]; exact hz
  dsimp only [p1p1Mult]
  rw [norm_mul, sq]
  exact mul_le_mul (hfac σ.1 τ.1 q.1 hq1) (hfac σ.2 τ.2 q.2 hq2) (norm_nonneg _)
    (zero_le_one.trans hr)

private theorem p59_finsupp_degree_eq_sum (d : Index →₀ ℕ) :
    d.degree = ∑ α : Index, d α := by
  change ∑ α ∈ d.support, d α = ∑ α : Index, d α
  exact Finset.sum_subset (Finset.subset_univ _) fun α _ hα => Finsupp.notMem_support_iff.mp hα

private theorem p59_finsupp_weight_one_eq_degree (d : Index →₀ ℕ) :
    (Finsupp.weight 1) d = d.degree := by
  change (Finsupp.weight (fun _ : Index => (1 : ℕ))) d = Finsupp.degree d
  rw [← Finsupp.degree_eq_weight_one]

private theorem p59_finsupp_single_one_ne (α β : Index) (h : β ≠ α) :
    (Finsupp.single α (1 : ℕ)) β = 0 :=
  Finsupp.single_eq_of_ne h

private theorem p59_hom_eval_smul {m : ℕ} {P : D5Poly} (hP : P ∈ d5Hom m) (t : ℂ) (y : Index → ℂ) :
    eval (t • y) P = t ^ m * eval y P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ α : Index, e α = m := by
    rw [← p59_finsupp_degree_eq_sum, ← p59_finsupp_weight_one_eq_degree]
    exact hP (MvPolynomial.mem_support_iff.mp he)
  have hprod : (∏ α : Index, (t * y α) ^ e α) = t ^ m * ∏ α : Index, (y α) ^ e α := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

private theorem p59_add_three_le_three_mul_two_pow (n : ℕ) :
    (n : ℝ) + 3 ≤ 3 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast [pow_succ]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

/-! ## Uniform geometric bound for `ft13ReadBack (ft13RepairDegree ...)` -/

private theorem p59_uniform_term_bound
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    {r s R₀ δ : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ) :
    ∃ δ' C_bd : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ 0 ≤ C_bd ∧
      ∀ {M : ℝ}, 0 ≤ M →
      ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
        (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k)) →
        (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M) →
        ft13IsK5CocycleOn δ R₀ h →
        ∀ (i j : K5Chart), ∀ w ∈ ft13OverlapTube δ' r j i, ∀ n : ℕ,
          ‖ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w‖ ≤
            C_bd * M * (1 / 2 : ℝ) ^ n := by
  have hR₀ : 1 < R₀ := (hr.trans hrs).trans hsR
  have hr0 : 0 < r := zero_lt_one.trans hr
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hne : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hne]
    linarith
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd_deg⟩ := hDeg.2.2.2.2 r s R₀ hr hrs hsR
  let δ' : ℝ := min δ (ρ / (4 * (1 + r) * (C₁ + 1)))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let C_bd : ℝ := 3 * r ^ 2 * C₀ * R₀ ^ 2
  have hC_bd : 0 ≤ C_bd := by dsimp [C_bd]; positivity
  refine ⟨δ', C_bd, hδ', hδ'_le, hC_bd, ?_⟩
  intro M hM h hd hb hc i j w hw n
  have hprops := p59_normalPart_props hR₀ hρ hρδ hM hd hb (n + 3)
  have hcoc := p59_normalPart_cocycle hδ hR₀ hd hc (n + 3)
  have hspec := hDeg.1 (n + 2) r s R₀ hr hrs hsR (ft13NormalPart (n + 3) h)
    hprops.1 hcoc (fun a b d q _ => p59_normalPart_hom (n + 3) h a b d q) hprops.2.2
  have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap :=
    hSer.2.2.1 hr0 hw.2
  have hS_hom : ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
      (p1p1Coord j.swap i.swap (w 2, w 4)) ∈ d5Hom (n + 3) :=
    (hspec.1 i.swap j.swap _ hq).1
  let L : ℝ := (1 + r) * δ'
  have hL : 0 < L := by dsimp [L]; positivity
  have hcut : ‖ft13CutPoint j.swap w‖ ≤ L := hFN.1 hδ' hr.le j.swap w hw.1
  let x : Index → ℂ := ((L : ℂ)⁻¹) • ft13CutPoint j.swap w
  have hx_norm : ‖x‖ ≤ 1 := by
    dsimp [x]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le, inv_mul_le_iff₀ hL,
      mul_one]
    exact hcut
  have hcut_eq : ft13CutPoint j.swap w = (L : ℂ) • x := by
    ext α
    change ft13CutPoint j.swap w α = (L : ℂ) * ((L : ℂ)⁻¹ * ft13CutPoint j.swap w α)
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul]
  have hev_eq :
      eval (ft13CutPoint j.swap w)
        (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
          (p1p1Coord j.swap i.swap (w 2, w 4))) =
      (L : ℂ) ^ (n + 3) * eval x
        (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
          (p1p1Coord j.swap i.swap (w 2, w 4))) := by
    conv_lhs => rw [hcut_eq]
    exact p59_hom_eval_smul hS_hom (L : ℂ) x
  have hev_bd :
      ‖eval x (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
        (p1p1Coord j.swap i.swap (w 2, w 4)))‖ ≤
      C₀ * (((n + 2 : ℕ) : ℝ) + 1) * C₁ ^ (n + 2) * ((R₀ ^ 2 * M) * (ρ⁻¹) ^ (n + 3)) :=
    hbd_deg (n + 2) (ft13NormalPart (n + 3) h) ((R₀ ^ 2 * M) * (ρ⁻¹) ^ (n + 3))
      (by positivity) (fun e σ τ υ q' hq' => hprops.2.1 e σ τ υ q' hq')
      i.swap j.swap _ hq x hx_norm
  have hmult_bd : ‖(k5Multiplier j i w)⁻¹‖ ≤ r ^ 2 := by
    rw [hFN.2.2.2.2.2.2.1 j i w]
    exact p59_p1p1Mult_norm_le hr.le j.swap i.swap hw.1.2.2.2.1.le hw.1.2.2.2.2.le
  have hratio : (C₁ + 1) * L * ρ⁻¹ ≤ 1 / 4 := by
    have hle : δ' ≤ ρ / (4 * (1 + r) * (C₁ + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (C₁ + 1) * (1 + r) * ρ⁻¹ by positivity)
    have hsimp : (C₁ + 1) * (1 + r) * ρ⁻¹ * (ρ / (4 * (1 + r) * (C₁ + 1))) = 1 / 4 := by
      have h1 : (1 + r) ≠ 0 := by positivity
      have h2 : (C₁ + 1) ≠ 0 := by positivity
      have h3 : ρ ≠ 0 := hρ.ne'
      field_simp [h1, h2, h3]
    calc (C₁ + 1) * L * ρ⁻¹ = (C₁ + 1) * (1 + r) * ρ⁻¹ * δ' := by dsimp [L]; ring
      _ ≤ (C₁ + 1) * (1 + r) * ρ⁻¹ * (ρ / (4 * (1 + r) * (C₁ + 1))) := hmul
      _ = 1 / 4 := hsimp
  have hC1_pow : C₁ ^ (n + 2) ≤ (C₁ + 1) ^ (n + 3) := by
    have h1 : C₁ ^ (n + 2) ≤ (C₁ + 1) ^ (n + 2) := pow_le_pow_left₀ hC₁ (by linarith) _
    have h2 : (C₁ + 1) ^ (n + 2) ≤ (C₁ + 1) ^ (n + 3) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    exact h1.trans h2
  have hpow_bd : C₁ ^ (n + 2) * L ^ (n + 3) * (ρ⁻¹) ^ (n + 3) ≤ (1 / 4 : ℝ) ^ n := by
    calc C₁ ^ (n + 2) * L ^ (n + 3) * (ρ⁻¹) ^ (n + 3)
        ≤ (C₁ + 1) ^ (n + 3) * L ^ (n + 3) * (ρ⁻¹) ^ (n + 3) := by
          gcongr
      _ = ((C₁ + 1) * L * ρ⁻¹) ^ (n + 3) := by rw [← mul_pow, ← mul_pow]
      _ ≤ (1 / 4 : ℝ) ^ (n + 3) := pow_le_pow_left₀ (by positivity) hratio _
      _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n 3)
  have hgeom : (((n + 2 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) ^ n ≤ 3 * (1 / 2 : ℝ) ^ n := by
    have h1 : (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 3 := by push_cast; ring
    rw [h1]
    have h2 := p59_add_three_le_three_mul_two_pow n
    have h4 : (1 / 4 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ) ^ n := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ * (1 / 2 : ℝ) by norm_num, mul_pow, inv_pow]
    rw [h4, ← mul_assoc]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle3 : ((n : ℝ) + 3) * ((2 : ℝ) ^ n)⁻¹ ≤ 3 := by
      rw [mul_inv_le_iff₀ hpos2]
      exact h2
    exact mul_le_mul_of_nonneg_right hle3 (by positivity)
  unfold ft13ReadBack
  rw [norm_mul, hev_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc ‖(k5Multiplier j i w)⁻¹‖ * (L ^ (n + 3) * ‖eval x _‖)
      ≤ r ^ 2 * (L ^ (n + 3) *
          (C₀ * (((n + 2 : ℕ) : ℝ) + 1) * C₁ ^ (n + 2) * ((R₀ ^ 2 * M) * (ρ⁻¹) ^ (n + 3)))) := by
        gcongr
    _ = (r ^ 2 * C₀ * R₀ ^ 2 * M) *
          ((((n + 2 : ℕ) : ℝ) + 1) * (C₁ ^ (n + 2) * L ^ (n + 3) * (ρ⁻¹) ^ (n + 3))) := by ring
    _ ≤ (r ^ 2 * C₀ * R₀ ^ 2 * M) * ((((n + 2 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by
        gcongr
    _ ≤ (r ^ 2 * C₀ * R₀ ^ 2 * M) * (3 * (1 / 2 : ℝ) ^ n) := by
        gcongr
    _ = C_bd * M * (1 / 2 : ℝ) ^ n := by dsimp [C_bd]; ring

/-! ## Radius independence of individual degree-`n` terms -/

private theorem p59_exists_strict_radii {R : ℝ} (hR : 1 < R) {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (hq : q ∈ p1p1Overlap R σ τ) :
    ∃ r s : ℝ, 1 < r ∧ r < s ∧ s < R ∧ q ∈ p1p1Overlap r σ τ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let a : ℝ := max 1 (max ‖q.1‖ ‖q.2‖)
  let b1 : ℝ := if σ.1 = τ.1 then 1 else ‖q.1‖⁻¹
  let b2 : ℝ := if σ.2 = τ.2 then 1 else ‖q.2‖⁻¹
  let m : ℝ := max a (max b1 b2)
  have h1m : 1 ≤ m := (le_max_left 1 _).trans (le_max_left a _)
  have haR : a < R := max_lt hR (max_lt hq.1.1 hq.2.1)
  have hb1R : b1 < R := by
    dsimp [b1]
    by_cases h : σ.1 = τ.1
    · simp only [h, ↓reduceIte]; exact hR
    · simp only [h, ↓reduceIte]
      have hpos : 0 < ‖q.1‖ := (inv_pos.mpr hR0).trans (hq.1.2 h)
      exact (inv_lt_comm₀ hR0 hpos).mp (hq.1.2 h)
  have hb2R : b2 < R := by
    dsimp [b2]
    by_cases h : σ.2 = τ.2
    · simp only [h, ↓reduceIte]; exact hR
    · simp only [h, ↓reduceIte]
      have hpos : 0 < ‖q.2‖ := (inv_pos.mpr hR0).trans (hq.2.2 h)
      exact (inv_lt_comm₀ hR0 hpos).mp (hq.2.2 h)
  have hmR : m < R := max_lt haR (max_lt hb1R hb2R)
  let r : ℝ := (2 * m + R) / 3
  let s : ℝ := (m + 2 * R) / 3
  have hmr : m < r := by dsimp [r]; linarith
  have hr1 : 1 < r := h1m.trans_lt hmr
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrs : r < s := by dsimp [r, s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  refine ⟨r, s, hr1, hrs, hsR, ?_⟩
  refine ⟨⟨((le_max_left ‖q.1‖ ‖q.2‖).trans (le_max_right 1 _)).trans (le_max_left a _) |>.trans_lt hmr,
    fun h => ?_⟩,
   ⟨((le_max_right ‖q.1‖ ‖q.2‖).trans (le_max_right 1 _)).trans (le_max_left a _) |>.trans_lt hmr,
    fun h => ?_⟩⟩
  · have hpos : 0 < ‖q.1‖ := (inv_pos.mpr hR0).trans (hq.1.2 h)
    have hlt : ‖q.1‖⁻¹ < r := by
      have : b1 ≤ m := (le_max_left b1 b2).trans (le_max_right a _)
      simpa [b1, h] using this.trans_lt hmr
    exact (inv_lt_comm₀ hpos hr0).mp hlt
  · have hpos : 0 < ‖q.2‖ := (inv_pos.mpr hR0).trans (hq.2.2 h)
    have hlt : ‖q.2‖⁻¹ < r := by
      have : b2 ≤ m := (le_max_right b1 b2).trans (le_max_right a _)
      simpa [b2, h] using this.trans_lt hmr
    exact (inv_lt_comm₀ hpos hr0).mp hlt

private theorem p59_laurentNorth_radius_indep_le {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁₂ : s₁ ≤ s₂)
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

private theorem p59_laurentNorth_radius_eq {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁R : s₁ < R)
    (hs₂ : 1 < s₂) (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ζ : ℂ} (hζ₁ : ‖ζ‖ < s₁) (hζ₂ : ‖ζ‖ < s₂) :
    p1LaurentNorth s₁ F ζ = p1LaurentNorth s₂ F ζ := by
  rcases le_total s₁ s₂ with h | h
  · exact p59_laurentNorth_radius_indep_le hs₁ h hs₂R hF hζ₁
  · exact (p59_laurentNorth_radius_indep_le hs₂ h hs₁R hF hζ₂).symm

private theorem p59_laurentSouth_radius_indep_le {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ξ : ℂ} (hξ : ‖ξ‖ < s₁) :
    p1LaurentSouth s₁ F ξ = p1LaurentSouth s₂ F ξ := by
  have hs₁0 : 0 < s₁ := zero_lt_one.trans hs₁
  have hs₂0 : 0 < s₂ := hs₁0.trans_le hs₁₂
  have hRinv_lt : R⁻¹ < s₂⁻¹ := inv_strictAnti₀ hs₂0 hs₂R
  have hs₁inv_lt : s₁⁻¹ < R := (inv_lt_one_of_one_lt₀ hs₁).trans ((hs₁.trans_le hs₁₂).trans hs₂R)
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

private theorem p59_laurentSouth_radius_eq {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁R : s₁ < R)
    (hs₂ : 1 < s₂) (hs₂R : s₂ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    {ξ : ℂ} (hξ₁ : ‖ξ‖ < s₁) (hξ₂ : ‖ξ‖ < s₂) :
    p1LaurentSouth s₁ F ξ = p1LaurentSouth s₂ F ξ := by
  rcases le_total s₁ s₂ with h | h
  · exact p59_laurentSouth_radius_indep_le hs₁ h hs₂R hF hξ₁
  · exact (p59_laurentSouth_radius_indep_le hs₂ h hs₁R hF hξ₂).symm

private theorem p59_contourCochain_radius_eq [P59RepHyp T_5_ft13_repair_series_v1]
    {s₁ s₂ R : ℝ} (hs₁ : 1 < s₁) (hs₁R : s₁ < R) (hs₂ : 1 < s₂) (hs₂R : s₂ < R)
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
        {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} := fun x hx1 hx2 =>
    ((he _ _ _).comp ((differentiableOn_const x).prodMk differentiableOn_id) fun w hw =>
      ⟨⟨hx2, fun _ => hx1⟩, ⟨hw.2, fun _ => hw.1⟩⟩).sub
    ((he _ _ _).comp ((differentiableOn_const x).prodMk differentiableOn_id) fun w hw =>
      ⟨⟨hx2, fun _ => hx1⟩, ⟨hw.2, fun _ => hw.1⟩⟩)
  have hnat : ∀ (a b : P1P1Chart) (q : ℂ × ℂ), q ∈ p1p1Overlap s' a b →
      contactRepairNativeEdges s₁ e a b q = contactRepairNativeEdges s₂ e a b q := by
    intro a b q hq
    have hq2_1 : ‖q.2‖ < s₁ := hq.2.1.trans_le (min_le_left _ _)
    have hq2_2 : ‖q.2‖ < s₂ := hq.2.1.trans_le (min_le_right _ _)
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩
    · rfl
    · rfl
    · exact p59_laurentNorth_radius_eq hs₁ hs₁R hs₂ hs₂R
        (hF_diff q.1 ((inv_strictAnti₀ hs'0 hs'R).trans (hq.1.2 (by decide))) (hq.1.1.trans hs'R))
        hq2_1 hq2_2
    · dsimp only [contactRepairNativeEdges]
      rw [p59_laurentNorth_radius_eq hs₁ hs₁R hs₂ hs₂R
        (hF_diff q.1 ((inv_strictAnti₀ hs'0 hs'R).trans (hq.1.2 (by decide))) (hq.1.1.trans hs'R))
        hq2_1 hq2_2]
    · rfl
    · rfl
    · rfl
    · dsimp only [contactRepairNativeEdges]
      rw [p59_laurentSouth_radius_eq hs₁ hs₁R hs₂ hs₂R
        (hF_diff q.1 ((inv_strictAnti₀ hs'0 hs'R).trans (hq.1.2 (by decide))) (hq.1.1.trans hs'R))
        hq2_1 hq2_2]
    · rfl
    · have hsw := hSer.2.2.1 hs'0 hq
      have hq1_inv : (p1p1Coord (true, false) (false, true) q).1 = q.1⁻¹ := by
        simp [p1p1Coord, p1FactorCoord]
      dsimp only [contactRepairNativeEdges]
      rw [p59_laurentNorth_radius_eq hs₁ hs₁R hs₂ hs₂R
        (hF_diff q.1⁻¹ ((inv_strictAnti₀ hs'0 hs'R).trans (hq1_inv ▸ hsw.1.2 (by decide)))
          ((hq1_inv ▸ hsw.1.1).trans hs'R)) hq2_1 hq2_2]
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
    rw [hnat j i (p1p1Coord i j p) (hSer.2.2.1 hs'0 hp)]

private theorem p59_linePrimitive_radius_eq [P59RepHyp T_5_ft13_repair_series_v1]
    {r₁ s₁ r₂ s₂ : ℝ} (hr₁ : 1 < r₁) (hrs₁ : r₁ < s₁) (hr₂ : 1 < r₂) (hrs₂ : r₂ < s₂)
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
            p59_laurentSouth_radius_eq h1_ρ₁ hρ₁_s₁ h1_ρ₀ hρ₀_s₁ hc1_slice hq1_ρ₁ hq1_ρ₀
        _ = p1LaurentSouth ρ₀ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 := by
            unfold p1LaurentSouth
            congr 1
            refine circleIntegral.integral_congr (inv_pos.mpr hρ₀0).le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀⁻¹ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact heq _ _ (w, q.2)
              ⟨⟨hwn ▸ hρ₀inv_s', fun _ => hwn ▸ hs'inv_ρ₀inv⟩, ⟨hq2, fun h => absurd rfl h⟩⟩
        _ = p1LaurentSouth ρ₂ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p59_laurentSouth_radius_eq h1_ρ₀ hρ₀_s₂ h1_ρ₂ hρ₂_s₂ hc2_slice hq1_ρ₀ hq1_ρ₂
    · calc p1LaurentNorth ρ₁ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1
          = p1LaurentNorth ρ₀ (fun w => c₁ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p59_laurentNorth_radius_eq h1_ρ₁ hρ₁_s₁ h1_ρ₀ hρ₀_s₁ hc1_slice hq1_ρ₁ hq1_ρ₀
        _ = p1LaurentNorth ρ₀ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 := by
            unfold p1LaurentNorth
            congr 2
            refine circleIntegral.integral_congr hρ₀0.le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact heq _ _ (w, q.2)
              ⟨⟨hwn ▸ hρ₀_s', fun _ => hwn ▸ hs'inv_ρ₀⟩, ⟨hq2, fun h => absurd rfl h⟩⟩
        _ = p1LaurentNorth ρ₂ (fun w => c₂ (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1 :=
            p59_laurentNorth_radius_eq h1_ρ₀ hρ₀_s₂ h1_ρ₂ hρ₂_s₂ hc2_slice hq1_ρ₀ hq1_ρ₂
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
    have hfd := hSer.2.2.2.2.2.2.2.1 h1ρ hρs hc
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
      (hfd _).comp ((differentiableOn_const p.1).prodMk differentiableOn_id) fun w hw => ⟨hp1, hw.2⟩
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
            p59_laurentSouth_radius_eq h1_τ₁ hτ₁_s₁ h1_ρ₀ hρ₀_s₁ hv1_diff hp2_τ₁ hp2_ρ₀
        _ = p1LaurentSouth ρ₀ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 := by
            unfold p1LaurentSouth
            congr 1
            refine circleIntegral.integral_congr (inv_pos.mpr hρ₀0).le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀⁻¹ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact hv_eq w (hwn ▸ hs'inv_ρ₀inv) (hwn ▸ hρ₀inv_s')
        _ = p1LaurentSouth τ₂ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p59_laurentSouth_radius_eq h1_ρ₀ hρ₀_s₂ h1_τ₂ hτ₂_s₂ hv2_diff hp2_ρ₀ hp2_τ₂
    · calc p1LaurentNorth τ₁ (fun w => v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2
          = p1LaurentNorth ρ₀ (fun w => v₁ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p59_laurentNorth_radius_eq h1_τ₁ hτ₁_s₁ h1_ρ₀ hρ₀_s₁ hv1_diff hp2_τ₁ hp2_ρ₀
        _ = p1LaurentNorth ρ₀ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 := by
            unfold p1LaurentNorth
            congr 2
            refine circleIntegral.integral_congr hρ₀0.le fun w hw => ?_
            have hwn : ‖w‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hw
            congr 1
            exact hv_eq w (hwn ▸ hs'inv_ρ₀) (hwn ▸ hρ₀_s')
        _ = p1LaurentNorth τ₂ (fun w => v₂ (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2 :=
            p59_laurentNorth_radius_eq h1_ρ₀ hρ₀_s₂ h1_τ₂ hτ₂_s₂ hv2_diff hp2_ρ₀ hp2_τ₂
  change f₁ σ 0 p + contactRepairFactor2 (E := ℂ) 2 τ₁ v₁ σ 0 p =
    f₂ σ 0 p + contactRepairFactor2 (E := ℂ) 2 τ₂ v₂ σ 0 p
  dsimp only [f₁, f₂]
  rw [hf1_eq σ p hp.1.1 (hp.2.1.trans hr's'), hf2_eq]

private theorem p59_repairDegree_radius_eq
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (n : ℕ) {r₁ s₁ r₂ s₂ R : ℝ}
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
  have ha₁_co := (hFirst (n + 1) s₁ R hs₁1 hs₁R D hco hcoc hhom).1
  have ha₂_co := (hFirst (n + 1) s₂ R hs₂1 hs₂R D hco hcoc hhom).1
  have ha_eq : ∀ u v, ∀ p ∈ p1p1Overlap s' u v, a₁ u v p = a₂ u v p := by
    intro u v p hp
    unfold a₁ a₂ contactRepairPolynomialFirst
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    exact p59_contourCochain_radius_eq hs₁1 hs₁R hs₂1 hs₂R (hco e) u v hp
  have hb_eq : ∀ σ, ∀ p ∈ p1p1ChartDomain r',
      contactRepairPolynomialSecond n s₁ r₁ a₁ σ p =
        contactRepairPolynomialSecond n s₂ r₂ a₂ σ p := by
    intro σ p hp
    unfold contactRepairPolynomialSecond
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    exact p59_linePrimitive_radius_eq hr₁ hrs₁ hr₂ hrs₂
      (c₁ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₁ u v q)).coeff e)
      (c₂ := fun u v (_ : ℂ) q => (contactPolynomialSymbol n u q (a₂ u v q)).coeff e)
      (hSer.2.2.2.2.2.2.2.2.1 n hs₁0 le_rfl ha₁_co e)
      (hSer.2.2.2.2.2.2.2.2.1 n hs₂0 le_rfl ha₂_co e)
      (fun u v q hq => by rw [ha_eq u v q hq]) σ hp
  have hz_s' : z ∈ p1p1Overlap s' i j := hSer.2.2.2.1 hr'0 hr's'.le hz
  have hz_dom : z ∈ p1p1ChartDomain r' := ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩
  have hzc_dom : p1p1Coord i j z ∈ p1p1ChartDomain r' := by
    have hsw := hSer.2.2.1 hr'0 hz
    exact ⟨⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩
  unfold ft13RepairDegree
  change a₁ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n (contactRepairPolynomialSecond n s₁ r₁ a₁) j (p1p1Coord i j z) -
      contactPolynomialLift n (contactRepairPolynomialSecond n s₁ r₁ a₁) i z) =
    a₂ i j z - (p1p1Mult 1 1 i j z • contactPolynomialLift n (contactRepairPolynomialSecond n s₂ r₂ a₂) j (p1p1Coord i j z) -
      contactPolynomialLift n (contactRepairPolynomialSecond n s₂ r₂ a₂) i z)
  rw [ha_eq i j z hz_s']
  unfold contactPolynomialLift
  rw [hb_eq i z hz_dom, hb_eq j (p1p1Coord i j z) hzc_dom]

private theorem p59_term_radius_eq_same_R
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (n : ℕ) {r₁ s₁ r₂ s₂ R δ M : ℝ}
    (hr₁ : 1 < r₁) (hrs₁ : r₁ < s₁) (hs₁R : s₁ < R)
    (hr₂ : 1 < r₂) (hrs₂ : r₂ < s₂) (hs₂R : s₂ < R)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (hcoc : ft13IsK5CocycleOn δ R h)
    {i j : K5Chart} {w : P9Pt} (hw : (w 2, w 4) ∈ p1p1Overlap (min r₁ r₂) j.swap i.swap) :
    ft13ReadBack (ft13RepairDegree (n + 2) r₁ s₁ (ft13NormalPart (n + 3) h)) i j w =
      ft13ReadBack (ft13RepairDegree (n + 2) r₂ s₂ (ft13NormalPart (n + 3) h)) i j w := by
  have hR1 : 1 < R := (hr₁.trans hrs₁).trans hs₁R
  have hr'0 : 0 < min r₁ r₂ := zero_lt_one.trans (lt_min hr₁ hr₂)
  let ρ : ℝ := δ / (2 * (1 + R))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : (1 + R) * ρ < δ := by
    dsimp [ρ]
    have hden : (1 + R) ≠ 0 := by positivity
    have : (1 + R) * (δ / (2 * (1 + R))) = δ / 2 := by field_simp [hden]
    linarith
  have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap (min r₁ r₂) i.swap j.swap :=
    hSer.2.2.1 hr'0 hw
  unfold ft13ReadBack
  rw [p59_repairDegree_radius_eq (n + 2) hr₁ hrs₁ hs₁R hr₂ hrs₂ hs₂R
    (p59_normalPart_props hR1 hρ hρδ hM hh hb (n + 3)).1
    (p59_normalPart_cocycle hδ hR1 hh hcoc (n + 3))
    (fun a b d q _ => p59_normalPart_hom (n + 3) h a b d q) i.swap j.swap hq]

/-! ## Term linearity via normal-coordinate scaling -/

private def p59ScaleNormal (t : ℂ) (w : P9Pt) : P9Pt :=
  ![t * w 0, t * w 1, w 2, t * w 3, w 4]

private theorem p59_cutPoint_scaleNormal (σ : P1P1Chart) (t : ℂ) (w : P9Pt) :
    ft13CutPoint σ (p59ScaleNormal t w) = t • ft13CutPoint σ w := by
  ext α
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases α with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [ft13CutPoint, ft13SympFlip, ft13AmbientLabel, p59ScaleNormal] <;> ring

private theorem p59_k5Multiplier_scaleNormal (i j : K5Chart) (t : ℂ) (w : P9Pt) :
    k5Multiplier i j (p59ScaleNormal t w) = k5Multiplier i j w := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [k5Multiplier, p59ScaleNormal]

private theorem p59_term_scaleNormal
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (n : ℕ) {r s R₀ δ M : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M)
    (hcoc : ft13IsK5CocycleOn δ R₀ h)
    {i j : K5Chart} {w : P9Pt} (hw : (w 2, w 4) ∈ p1p1Overlap r j.swap i.swap) (t : ℂ) :
    ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j
      (p59ScaleNormal t w) =
    t ^ (n + 3) *
      ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w := by
  have hR₀ : 1 < R₀ := (hr.trans hrs).trans hsR
  have hr0 : 0 < r := zero_lt_one.trans hr
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hden : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hden]
    linarith
  have hprops := p59_normalPart_props hR₀ hρ hρδ hM hh hb (n + 3)
  have hcoc' := p59_normalPart_cocycle hδ hR₀ hh hcoc (n + 3)
  have hspec := hDeg.1 (n + 2) r s R₀ hr hrs hsR (ft13NormalPart (n + 3) h)
    hprops.1 hcoc' (fun a b d q _ => p59_normalPart_hom (n + 3) h a b d q) hprops.2.2
  have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap :=
    hSer.2.2.1 hr0 hw
  have hS_hom := (hspec.1 i.swap j.swap _ hq).1
  unfold ft13ReadBack
  have hcoords : (p59ScaleNormal t w 2, p59ScaleNormal t w 4) = (w 2, w 4) := rfl
  rw [p59_k5Multiplier_scaleNormal, p59_cutPoint_scaleNormal, hcoords,
    p59_hom_eval_smul hS_hom t (ft13CutPoint j.swap w)]
  ring

private theorem p59_powerSeries_coeff_eq_zero {t₀ K : ℝ} (ht₀ : 0 < t₀) (hK : 0 ≤ K)
    {a : ℕ → ℂ} (hbd : ∀ n, ‖a n‖ * t₀ ^ n ≤ K * (1 / 2 : ℝ) ^ n)
    (hsum0 : ∀ t : ℂ, ‖t‖ < t₀ → ∑' n : ℕ, a n * t ^ n = 0) :
    ∀ n : ℕ, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hne
    have han_pos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
    let B : ℝ := 2 * K / t₀ ^ (n + 1)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let r : ℝ := min (t₀ / 2) (‖a n‖ / (2 * (B + 1)))
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hr_half : r ≤ t₀ / 2 := min_le_left _ _
    have hr_lt : r < t₀ := hr_half.trans_lt (by linarith)
    let t : ℂ := (r : ℂ)
    have ht_norm : ‖t‖ = r := by dsimp [t]; rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have ht_lt : ‖t‖ < t₀ := ht_norm.symm ▸ hr_lt
    have hs_all : Summable (fun m : ℕ => a m * t ^ m) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ => K * (1 / 2 : ℝ) ^ m)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K) fun m => ?_
      rw [norm_mul, norm_pow]
      calc ‖a m‖ * ‖t‖ ^ m ≤ ‖a m‖ * t₀ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht_lt.le m) (norm_nonneg _)
        _ ≤ K * (1 / 2 : ℝ) ^ m := hbd m
    have hshift : (∑' m : ℕ, a m * t ^ m) = ∑' k : ℕ, a (k + n) * t ^ (k + n) := by
      have h0 := hs_all.sum_add_tsum_nat_add n
      have hpref : ∑ m ∈ Finset.range n, a m * t ^ m = 0 :=
        Finset.sum_eq_zero fun m hm => by rw [ih m (Finset.mem_range.mp hm), zero_mul]
      rw [hpref, zero_add] at h0
      exact h0.symm
    have hs_shift : Summable (fun k : ℕ => a (k + n) * t ^ (k + n)) :=
      (summable_nat_add_iff n).mpr hs_all
    have hsplit : (∑' k : ℕ, a (k + n) * t ^ (k + n)) =
        a n * t ^ n + ∑' k : ℕ, a (k + n + 1) * t ^ (k + n + 1) := by
      have h1 := hs_shift.tsum_eq_zero_add
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1
    have hzero : a n * t ^ n = -(∑' k : ℕ, a (k + n + 1) * t ^ (k + n + 1)) := by
      have := hsum0 t ht_lt
      rw [hshift, hsplit] at this
      exact eq_neg_of_add_eq_zero_left this
    have hratio_le : r / t₀ ≤ 1 := by
      rw [div_le_one ht₀]
      exact hr_lt.le
    have htail_bd : ∀ k : ℕ,
        ‖a (k + n + 1) * t ^ (k + n + 1)‖ ≤
          (K * (r / t₀) ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by
      intro k
      rw [norm_mul, norm_pow, ht_norm]
      have hrewrite : r ^ (k + n + 1) = t₀ ^ (k + n + 1) * (r / t₀) ^ (k + n + 1) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ ht₀.ne')]
      rw [hrewrite, ← mul_assoc]
      calc (‖a (k + n + 1)‖ * t₀ ^ (k + n + 1)) * (r / t₀) ^ (k + n + 1)
          ≤ (K * (1 / 2 : ℝ) ^ (k + n + 1)) * (r / t₀) ^ (k + n + 1) :=
            mul_le_mul_of_nonneg_right (hbd (k + n + 1)) (by positivity)
        _ ≤ (K * (1 / 2 : ℝ) ^ k) * (r / t₀) ^ (n + 1) := by
            have hp1 : (1 / 2 : ℝ) ^ (k + n + 1) ≤ (1 / 2 : ℝ) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hp2 : (r / t₀) ^ (k + n + 1) ≤ (r / t₀) ^ (n + 1) :=
              pow_le_pow_of_le_one (by positivity) hratio_le (by omega)
            have h1 : K * (1 / 2 : ℝ) ^ (k + n + 1) ≤ K * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hp1 hK
            exact mul_le_mul h1 hp2 (by positivity) (by positivity)
        _ = (K * (r / t₀) ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by ring
    have hs_tail : Summable (fun k : ℕ => ‖a (k + n + 1) * t ^ (k + n + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have hnorm_le : ‖a n‖ * r ^ n ≤ B * r ^ (n + 1) := by
      calc ‖a n‖ * r ^ n = ‖a n * t ^ n‖ := by rw [norm_mul, norm_pow, ht_norm]
        _ = ‖∑' k : ℕ, a (k + n + 1) * t ^ (k + n + 1)‖ := by rw [hzero, norm_neg]
        _ ≤ ∑' k : ℕ, ‖a (k + n + 1) * t ^ (k + n + 1)‖ := norm_tsum_le_tsum_norm hs_tail
        _ ≤ ∑' k : ℕ, (K * (r / t₀) ^ (n + 1)) * (1 / 2 : ℝ) ^ k :=
            hs_tail.tsum_le_tsum htail_bd
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        _ = (K * (r / t₀) ^ (n + 1)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
        _ = (K * (r / t₀) ^ (n + 1)) * 2 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
        _ = B * r ^ (n + 1) := by dsimp [B]; rw [div_pow]; ring
    have han_le : ‖a n‖ ≤ B * r := by
      have hrn : 0 < r ^ n := by positivity
      have h1 : ‖a n‖ * r ^ n ≤ (B * r) * r ^ n := by
        calc ‖a n‖ * r ^ n ≤ B * r ^ (n + 1) := hnorm_le
          _ = (B * r) * r ^ n := by rw [pow_succ]; ring
      exact le_of_mul_le_mul_right h1 hrn
    have hr_small : r ≤ ‖a n‖ / (2 * (B + 1)) := min_le_right _ _
    have hcontra : B * r < ‖a n‖ := by
      calc B * r ≤ B * (‖a n‖ / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hr_small hB
        _ < (B + 1) * (‖a n‖ / (2 * (B + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ‖a n‖ / 2 := by
            have hne' : B + 1 ≠ 0 := by positivity
            field_simp [hne']
        _ < ‖a n‖ := by linarith
    linarith

private theorem p59_term_combine
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    {r s R₀ δ M₁ M₂ : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀)
    (hδ : 0 < δ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ)
    (hd₁ : ∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R₀ i j k))
    (hd₂ : ∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R₀ i j k))
    (hb₁ : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₁ i j k w‖ ≤ M₁)
    (hb₂ : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h₂ i j k w‖ ≤ M₂)
    (hc₁ : ft13IsK5CocycleOn δ R₀ h₁) (hc₂ : ft13IsK5CocycleOn δ R₀ h₂)
    {i j : K5Chart} {w : P9Pt} (hw : (w 2, w 4) ∈ p1p1Overlap r j.swap i.swap) (n : ℕ) :
    ft13ReadBack (ft13RepairDegree (n + 2) r s
        (ft13NormalPart (n + 3) (fun a b d z => h₁ a b d z + c * h₂ a b d z))) i j w =
      ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h₁)) i j w +
        c * ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h₂)) i j w := by
  let h₁₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ := fun a b d z => h₁ a b d z + c * h₂ a b d z
  have hd₁₂ : ∀ a b d, DifferentiableOn ℂ (h₁₂ a b d) (ft13TripleTube δ R₀ a b d) :=
    fun a b d => (hd₁ a b d).add ((hd₂ a b d).const_mul c)
  have hM₁₂ : 0 ≤ M₁ + ‖c‖ * M₂ := by positivity
  have hb₁₂ : ∀ a b d, ∀ z ∈ ft13TripleTube δ R₀ a b d, ‖h₁₂ a b d z‖ ≤ M₁ + ‖c‖ * M₂ := by
    intro a b d z hz
    dsimp [h₁₂]
    exact (norm_add_le _ _).trans (add_le_add (hb₁ a b d z hz)
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb₂ a b d z hz) (norm_nonneg c)))
  have hc₁₂ : ft13IsK5CocycleOn δ R₀ h₁₂ := by
    intro a b d l z h1 h2 h3 t1 t2 t3 t4
    have e1 := hc₁ a b d l z h1 h2 h3 t1 t2 t3 t4
    have e2 := hc₂ a b d l z h1 h2 h3 t1 t2 t3 t4
    dsimp only [h₁₂]
    linear_combination e1 + c * e2
  obtain ⟨δ_comb, hδ_comb, hcomb⟩ :=
    hSer.2.2.2.2.2.2.2.2.2.2.2.2 hr hrs hsR hδ hM₁ hM₂ c hd₁ hd₂ hb₁ hb₂ hc₁ hc₂
  obtain ⟨δ_u, C_bd, hδ_u, _, hC_bd, hterm_u⟩ := p59_uniform_term_bound hr hrs hsR hδ
  let δ₀ : ℝ := min δ_comb δ_u
  have hδ₀ : 0 < δ₀ := lt_min hδ_comb hδ_u
  let S_w : ℝ := ‖w 0‖ + ‖w 1‖ + ‖w 3‖ + 1
  have hS_w : 0 < S_w := by dsimp [S_w]; positivity
  let t₀ : ℝ := δ₀ / (2 * S_w)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hscale_in : ∀ t : ℂ, ‖t‖ ≤ t₀ → p59ScaleNormal t w ∈ ft13OverlapTube δ₀ r j i := by
    intro t ht
    have hlt_n : ∀ d : Fin 5, ‖w d‖ ≤ S_w - 1 → ‖t * w d‖ < δ₀ := by
      intro d hd
      rw [norm_mul]
      calc ‖t‖ * ‖w d‖ ≤ t₀ * (S_w - 1) :=
            mul_le_mul ht hd (norm_nonneg _) ht₀.le
        _ < t₀ * S_w := mul_lt_mul_of_pos_left (by linarith) ht₀
        _ = δ₀ / 2 := by dsimp [t₀]; field_simp [hS_w.ne']
        _ < δ₀ := by linarith
    refine ⟨⟨?_, ?_, ?_, hw.1.1, hw.2.1⟩, hw⟩
    · exact hlt_n 0 (by dsimp [S_w]; linarith [norm_nonneg (w 1), norm_nonneg (w 3)])
    · exact hlt_n 1 (by dsimp [S_w]; linarith [norm_nonneg (w 0), norm_nonneg (w 3)])
    · exact hlt_n 3 (by dsimp [S_w]; linarith [norm_nonneg (w 0), norm_nonneg (w 1)])
  have hr0 : 0 < r := zero_lt_one.trans hr
  let T : (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) → ℕ → ℂ := fun h k =>
    ft13ReadBack (ft13RepairDegree (k + 2) r s (ft13NormalPart (k + 3) h)) i j w
  let a : ℕ → ℂ := fun m =>
    if hm : 3 ≤ m then T h₁₂ (m - 3) - (T h₁ (m - 3) + c * T h₂ (m - 3)) else 0
  let K : ℝ := 8 * (C_bd * (M₁ + ‖c‖ * M₂) + C_bd * M₁ + ‖c‖ * (C_bd * M₂))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hwt₀_u : p59ScaleNormal (t₀ : ℂ) w ∈ ft13OverlapTube δ_u r j i :=
    hSer.2.2.2.2.1 (min_le_right _ _) hr0 le_rfl j i
      (hscale_in (t₀ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg ht₀.le]))
  have ha_bd : ∀ m : ℕ, ‖a m‖ * t₀ ^ m ≤ K * (1 / 2 : ℝ) ^ m := by
    intro m
    by_cases hm : 3 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have hrew : a (k + 3) = T h₁₂ k - (T h₁ k + c * T h₂ k) := by
        dsimp [a]; simp
      rw [hrew]
      have hsc : ∀ (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (M : ℝ), 0 ≤ M →
          (∀ a b d, DifferentiableOn ℂ (h a b d) (ft13TripleTube δ R₀ a b d)) →
          (∀ a b d, ∀ z ∈ ft13TripleTube δ R₀ a b d, ‖h a b d z‖ ≤ M) →
          ft13IsK5CocycleOn δ R₀ h →
          ‖T h k‖ * t₀ ^ (k + 3) ≤ C_bd * M * (1 / 2 : ℝ) ^ k := by
        intro h M hM hd hb hc
        have h1 := hterm_u hM hd hb hc i j (p59ScaleNormal (t₀ : ℂ) w) hwt₀_u k
        rw [p59_term_scaleNormal k hr hrs hsR hδ hM hd hb hc hw (t₀ : ℂ),
          norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht₀.le, mul_comm] at h1
        exact h1
      have h12 := hsc h₁₂ (M₁ + ‖c‖ * M₂) hM₁₂ hd₁₂ hb₁₂ hc₁₂
      have h1 := hsc h₁ M₁ hM₁ hd₁ hb₁ hc₁
      have h2 := hsc h₂ M₂ hM₂ hd₂ hb₂ hc₂
      have htri : ‖T h₁₂ k - (T h₁ k + c * T h₂ k)‖ * t₀ ^ (k + 3) ≤
          ‖T h₁₂ k‖ * t₀ ^ (k + 3) + (‖T h₁ k‖ * t₀ ^ (k + 3) + ‖c‖ * (‖T h₂ k‖ * t₀ ^ (k + 3))) := by
        have hle1 : ‖T h₁₂ k - (T h₁ k + c * T h₂ k)‖ ≤ ‖T h₁₂ k‖ + (‖T h₁ k‖ + ‖c‖ * ‖T h₂ k‖) := by
          calc ‖T h₁₂ k - (T h₁ k + c * T h₂ k)‖ ≤ ‖T h₁₂ k‖ + ‖T h₁ k + c * T h₂ k‖ := norm_sub_le _ _
            _ ≤ ‖T h₁₂ k‖ + (‖T h₁ k‖ + ‖c * T h₂ k‖) := add_le_add le_rfl (norm_add_le _ _)
            _ = ‖T h₁₂ k‖ + (‖T h₁ k‖ + ‖c‖ * ‖T h₂ k‖) := by rw [norm_mul]
        calc ‖T h₁₂ k - (T h₁ k + c * T h₂ k)‖ * t₀ ^ (k + 3)
            ≤ (‖T h₁₂ k‖ + (‖T h₁ k‖ + ‖c‖ * ‖T h₂ k‖)) * t₀ ^ (k + 3) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = ‖T h₁₂ k‖ * t₀ ^ (k + 3) + (‖T h₁ k‖ * t₀ ^ (k + 3) + ‖c‖ * (‖T h₂ k‖ * t₀ ^ (k + 3))) := by ring
      have hpow : (1 / 2 : ℝ) ^ k = 8 * (1 / 2 : ℝ) ^ (k + 3) := by
        rw [pow_add]; norm_num; ring
      calc ‖T h₁₂ k - (T h₁ k + c * T h₂ k)‖ * t₀ ^ (k + 3)
          ≤ C_bd * (M₁ + ‖c‖ * M₂) * (1 / 2 : ℝ) ^ k +
              (C_bd * M₁ * (1 / 2 : ℝ) ^ k + ‖c‖ * (C_bd * M₂ * (1 / 2 : ℝ) ^ k)) :=
            htri.trans (add_le_add h12 (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg c))))
        _ = (C_bd * (M₁ + ‖c‖ * M₂) + C_bd * M₁ + ‖c‖ * (C_bd * M₂)) * (1 / 2 : ℝ) ^ k := by ring
        _ = K * (1 / 2 : ℝ) ^ (k + 3) := by rw [hpow]; dsimp [K]; ring
    · have ha0 : a m = 0 := by simp [a, hm]
      rw [ha0, norm_zero, zero_mul]
      positivity
  have ha_sum0 : ∀ t : ℂ, ‖t‖ < t₀ → ∑' m : ℕ, a m * t ^ m = 0 := by
    intro t ht
    have hwt : p59ScaleNormal t w ∈ ft13OverlapTube δ₀ r j i := hscale_in t ht.le
    have hwt_c : p59ScaleNormal t w ∈ ft13OverlapTube δ_comb r j i :=
      hSer.2.2.2.2.1 (min_le_left _ _) hr0 le_rfl j i hwt
    have hwt_u : p59ScaleNormal t w ∈ ft13OverlapTube δ_u r j i :=
      hSer.2.2.2.2.1 (min_le_right _ _) hr0 le_rfl j i hwt
    have hsum_h : ∀ (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (M : ℝ), 0 ≤ M →
        (∀ a b d, DifferentiableOn ℂ (h a b d) (ft13TripleTube δ R₀ a b d)) →
        (∀ a b d, ∀ z ∈ ft13TripleTube δ R₀ a b d, ‖h a b d z‖ ≤ M) →
        ft13IsK5CocycleOn δ R₀ h →
        Summable (fun k : ℕ => T h k * t ^ (k + 3)) ∧
          ft13RepairRaw r s h i j (p59ScaleNormal t w) = ∑' k : ℕ, T h k * t ^ (k + 3) := by
      intro h M hM hd hb hc
      have hs : Summable (fun k : ℕ =>
          ft13ReadBack (ft13RepairDegree (k + 2) r s (ft13NormalPart (k + 3) h)) i j
            (p59ScaleNormal t w)) :=
        Summable.of_norm_bounded (g := fun k : ℕ => C_bd * M * (1 / 2 : ℝ) ^ k)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
          (fun k => hterm_u hM hd hb hc i j _ hwt_u k)
      have heq_f : (fun k : ℕ => T h k * t ^ (k + 3)) =
          fun k : ℕ => ft13ReadBack (ft13RepairDegree (k + 2) r s (ft13NormalPart (k + 3) h)) i j
            (p59ScaleNormal t w) := funext fun k => by
        rw [p59_term_scaleNormal k hr hrs hsR hδ hM hd hb hc hw t]; ring
      rw [← heq_f] at hs
      exact ⟨hs, by rw [ft13RepairRaw, ← heq_f]⟩
    obtain ⟨hs12, heq12⟩ := hsum_h h₁₂ (M₁ + ‖c‖ * M₂) hM₁₂ hd₁₂ hb₁₂ hc₁₂
    obtain ⟨hs1, heq1⟩ := hsum_h h₁ M₁ hM₁ hd₁ hb₁ hc₁
    obtain ⟨hs2, heq2⟩ := hsum_h h₂ M₂ hM₂ hd₂ hb₂ hc₂
    have hs_a : Summable (fun m : ℕ => a m * t ^ m) :=
      Summable.of_norm_bounded (g := fun m : ℕ => K * (1 / 2 : ℝ) ^ m)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K) fun m => by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le m)
          (norm_nonneg _)).trans (ha_bd m)
    have hshift : (∑' m : ℕ, a m * t ^ m) = ∑' k : ℕ, a (k + 3) * t ^ (k + 3) := by
      have h0 := hs_a.sum_add_tsum_nat_add 3
      have hpref : ∑ m ∈ Finset.range 3, a m * t ^ m = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have : ¬ (3 ≤ m) := by have := Finset.mem_range.mp hm; omega
          simp [a, this]
      rw [hpref, zero_add] at h0
      exact h0.symm
    rw [hshift]
    have hterm_eq : (fun k : ℕ => a (k + 3) * t ^ (k + 3)) =
        fun k : ℕ => T h₁₂ k * t ^ (k + 3) - (T h₁ k * t ^ (k + 3) + c * (T h₂ k * t ^ (k + 3))) :=
      funext fun k => by dsimp [a]; rw [Nat.add_sub_cancel]; ring
    rw [hterm_eq, hs12.tsum_sub (hs1.add (hs2.mul_left c)), hs1.tsum_add (hs2.mul_left c),
      tsum_mul_left, ← heq12, ← heq1, ← heq2]
    exact sub_eq_zero.mpr (hcomb i j (p59ScaleNormal t w) hwt_c)
  have hzero := p59_powerSeries_coeff_eq_zero ht₀ hK ha_bd ha_sum0 (n + 3)
  have ha_eq : a (n + 3) = T h₁₂ n - (T h₁ n + c * T h₂ n) := by
    dsimp [a]
    rw [Nat.add_sub_cancel]
  rw [ha_eq] at hzero
  exact sub_eq_zero.mp hzero

/-! ## Subspace-based `ft13GermSection`-free `ℂ`-linear repair operator -/

private def p59AngSubspace (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i) :
    Submodule ℂ ft13RepairSubspace where
  carrier := {h | ∃ R δ M : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ M ∧
    (∀ a b d, DifferentiableOn ℂ (h.1 a b d) (ft13TripleTube δ R a b d)) ∧
    (∀ a b d, ∀ z ∈ ft13TripleTube δ R a b d, ‖h.1 a b d z‖ ≤ M) ∧
    ft13IsK5CocycleOn δ R h.1 ∧
    (w 2, w 4) ∈ p1p1Overlap R j.swap i.swap}
  zero_mem' := by
    let R : ℝ := max 2 (max (‖w 2‖ + 1) (max (‖w 4‖ + 1) (max (‖w 2‖⁻¹ + 1) (‖w 4‖⁻¹ + 1))))
    have hR1 : 1 < R := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
    have hR0 : 0 < R := zero_lt_one.trans hR1
    refine ⟨R, 1, 0, hR1, zero_lt_one, le_rfl,
      fun _ _ _ => differentiableOn_const 0, fun _ _ _ _ _ => by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp, ?_⟩
    have hw2_lt : ‖w 2‖ < R :=
      lt_of_lt_of_le (lt_add_one ‖w 2‖) ((le_max_left _ _).trans (le_max_right 2 _))
    have hw4_lt : ‖w 4‖ < R :=
      lt_of_lt_of_le (lt_add_one ‖w 4‖)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 2 _)))
    refine ⟨⟨hw2_lt, fun hne => ?_⟩, ⟨hw4_lt, fun hne => ?_⟩⟩
    · have hpos : 0 < ‖w 2‖ := norm_pos_iff.mpr (hw.2 hne)
      have hlt : ‖w 2‖⁻¹ < R := lt_of_lt_of_le (lt_add_one _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right 2 _))))
      exact (inv_lt_comm₀ hpos hR0).mp hlt
    · have hpos : 0 < ‖w 4‖ := norm_pos_iff.mpr (hw.1 hne)
      have hlt : ‖w 4‖⁻¹ < R := lt_of_lt_of_le (lt_add_one _)
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right 2 _))))
      exact (inv_lt_comm₀ hpos hR0).mp hlt
  add_mem' := by
    rintro h₁ h₂ ⟨R₁, δ₁, M₁, hR₁, hδ₁, hM₁, hd₁, hb₁, hc₁, hov₁⟩
      ⟨R₂, δ₂, M₂, hR₂, hδ₂, hM₂, hd₂, hb₂, hc₂, hov₂⟩
    let R := min R₁ R₂
    have hR1 : 1 < R := lt_min hR₁ hR₂
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hmono1 : ∀ a b d, ft13TripleTube (min δ₁ δ₂) R a b d ⊆ ft13TripleTube δ₁ R₁ a b d :=
      fun a b d z hz =>
        ⟨⟨hz.1.1.trans_le (min_le_left _ _), hz.1.2.1.trans_le (min_le_left _ _),
          hz.1.2.2.1.trans_le (min_le_left _ _), hz.1.2.2.2.1.trans_le (min_le_left _ _),
          hz.1.2.2.2.2.trans_le (min_le_left _ _)⟩,
         p59_p1p1Overlap3_mono hR0 (min_le_left _ _) hz.2⟩
    have hmono2 : ∀ a b d, ft13TripleTube (min δ₁ δ₂) R a b d ⊆ ft13TripleTube δ₂ R₂ a b d :=
      fun a b d z hz =>
        ⟨⟨hz.1.1.trans_le (min_le_right _ _), hz.1.2.1.trans_le (min_le_right _ _),
          hz.1.2.2.1.trans_le (min_le_right _ _), hz.1.2.2.2.1.trans_le (min_le_right _ _),
          hz.1.2.2.2.2.trans_le (min_le_right _ _)⟩,
         p59_p1p1Overlap3_mono hR0 (min_le_right _ _) hz.2⟩
    refine ⟨R, min δ₁ δ₂, M₁ + M₂, hR1, lt_min hδ₁ hδ₂, add_nonneg hM₁ hM₂,
      fun a b d => ((hd₁ a b d).mono (hmono1 a b d)).add ((hd₂ a b d).mono (hmono2 a b d)),
      fun a b d z hz => (norm_add_le _ _).trans (add_le_add (hb₁ a b d z (hmono1 a b d hz))
        (hb₂ a b d z (hmono2 a b d hz))), ?_, ?_⟩
    · intro a b d l z h1 h2 h3 t1 t2 t3 t4
      have e1 := hc₁ a b d l z h1 h2 h3 (hmono1 _ _ _ t1) (hmono1 _ _ _ t2)
        (hmono1 _ _ _ t3) (hmono1 _ _ _ t4)
      have e2 := hc₂ a b d l z h1 h2 h3 (hmono2 _ _ _ t1) (hmono2 _ _ _ t2)
        (hmono2 _ _ _ t3) (hmono2 _ _ _ t4)
      change (h₁.1 b d l _ + h₂.1 b d l _) - (h₁.1 a d l _ + h₂.1 a d l _) +
          (h₁.1 a b l _ + h₂.1 a b l _) - k5Multiplier d l _ * (h₁.1 a b d _ + h₂.1 a b d _) = 0
      linear_combination e1 + e2
    · rcases min_choice R₁ R₂ with hmin | hmin
      · dsimp [R]; rw [hmin]; exact hov₁
      · dsimp [R]; rw [hmin]; exact hov₂
  smul_mem' := by
    rintro c h ⟨R, δ, M, hR, hδ, hM, hd, hb, hc, hov⟩
    refine ⟨R, δ, ‖c‖ * M, hR, hδ, mul_nonneg (norm_nonneg c) hM,
      fun a b d => (hd a b d).const_mul c, ?_, ?_, hov⟩
    · intro a b d z hz
      change ‖c * h.1 a b d z‖ ≤ ‖c‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb a b d z hz) (norm_nonneg c)
    · intro a b d l z h1 h2 h3 t1 t2 t3 t4
      have e := hc a b d l z h1 h2 h3 t1 t2 t3 t4
      change c * h.1 b d l _ - c * h.1 a d l _ + c * h.1 a b l _ -
        k5Multiplier d l _ * (c * h.1 a b d _) = 0
      linear_combination c * e

private def p59TermFun (n : ℕ) (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i)
    (h : p59AngSubspace i j w hw) : ℂ :=
  let R := Classical.choose h.2
  have hspec := Classical.choose_spec h.2
  have hex : ∃ r s : ℝ, 1 < r ∧ r < s ∧ s < R ∧ (w 2, w 4) ∈ p1p1Overlap r j.swap i.swap := by
    obtain ⟨δ, M, hR, _, _, _, _, _, hov⟩ := hspec
    exact p59_exists_strict_radii hR hov
  let r := Classical.choose hex
  let s := Classical.choose (Classical.choose_spec hex)
  ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h.1.1)) i j w

private theorem p59_termFun_eq
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (n : ℕ) (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i)
    (h : p59AngSubspace i j w hw) {r s R δ M : ℝ}
    (hr : 1 < r) (hrs : r < s) (hsR : s < R) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hd : ∀ a b d, DifferentiableOn ℂ (h.1.1 a b d) (ft13TripleTube δ R a b d))
    (hb : ∀ a b d, ∀ z ∈ ft13TripleTube δ R a b d, ‖h.1.1 a b d z‖ ≤ M)
    (hc : ft13IsK5CocycleOn δ R h.1.1)
    (hov : (w 2, w 4) ∈ p1p1Overlap r j.swap i.swap) :
    p59TermFun n i j w hw h =
      ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h.1.1)) i j w := by
  unfold p59TermFun
  dsimp only
  set Rc := Classical.choose h.2
  obtain ⟨δc, Mc, hRc, hδc, hMc, hdc, hbc, hcc, hovc⟩ := Classical.choose_spec h.2
  have hex : ∃ r' s' : ℝ, 1 < r' ∧ r' < s' ∧ s' < Rc ∧ (w 2, w 4) ∈ p1p1Overlap r' j.swap i.swap :=
    p59_exists_strict_radii hRc hovc
  set rc := Classical.choose hex
  set sc := Classical.choose (Classical.choose_spec hex)
  obtain ⟨hrc1, hrcsc, hscRc, hovrc⟩ := Classical.choose_spec (Classical.choose_spec hex)
  let Rmin := min Rc R
  have hRmin1 : 1 < Rmin := lt_min hRc ((hr.trans hrs).trans hsR)
  have hov_min : (w 2, w 4) ∈ p1p1Overlap Rmin j.swap i.swap := by
    rcases min_choice Rc R with hmin | hmin
    · dsimp [Rmin]; rw [hmin]; exact hovc
    · dsimp [Rmin]; rw [hmin]
      exact hSer.2.2.2.1 (zero_lt_one.trans hr) (hrs.trans hsR).le hov
  obtain ⟨r₀, s₀, hr₀1, hr₀s₀, hs₀Rmin, hovr₀⟩ := p59_exists_strict_radii hRmin1 hov_min
  have hov_c0 : (w 2, w 4) ∈ p1p1Overlap (min rc r₀) j.swap i.swap := by
    rcases min_choice rc r₀ with hmin | hmin
    · rw [hmin]; exact hovrc
    · rw [hmin]; exact hovr₀
  have hov_0r : (w 2, w 4) ∈ p1p1Overlap (min r₀ r) j.swap i.swap := by
    rcases min_choice r₀ r with hmin | hmin
    · rw [hmin]; exact hovr₀
    · rw [hmin]; exact hov
  have heq1 := p59_term_radius_eq_same_R n hrc1 hrcsc hscRc hr₀1 hr₀s₀
    (hs₀Rmin.trans_le (min_le_left _ _)) hδc hMc hdc hbc hcc hov_c0
  have heq2 := p59_term_radius_eq_same_R n hr₀1 hr₀s₀
    (hs₀Rmin.trans_le (min_le_right _ _)) hr hrs hsR hδ hM hd hb hc hov_0r
  exact heq1.trans heq2

private def p59TermLin
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (n : ℕ) (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i) :
    p59AngSubspace i j w hw →ₗ[ℂ] ℂ where
  toFun := p59TermFun n i j w hw
  map_add' h₁ h₂ := by
    obtain ⟨R₁, δ₁, M₁, hR₁, hδ₁, hM₁, hd₁, hb₁, hc₁, hov₁⟩ := h₁.2
    obtain ⟨R₂, δ₂, M₂, hR₂, hδ₂, hM₂, hd₂, hb₂, hc₂, hov₂⟩ := h₂.2
    let R := min R₁ R₂
    let δ := min δ₁ δ₂
    have hR1 : 1 < R := lt_min hR₁ hR₂
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hov : (w 2, w 4) ∈ p1p1Overlap R j.swap i.swap := by
      rcases min_choice R₁ R₂ with hmin | hmin
      · dsimp [R]; rw [hmin]; exact hov₁
      · dsimp [R]; rw [hmin]; exact hov₂
    obtain ⟨r, s, hr, hrs, hsR, hovr⟩ := p59_exists_strict_radii hR1 hov
    have hd₁' : ∀ a b d, DifferentiableOn ℂ (h₁.1.1 a b d) (ft13TripleTube δ R a b d) :=
      fun a b d => (hd₁ a b d).mono (p59_tripleTube_mono (min_le_left _ _) hR0 (min_le_left _ _) a b d)
    have hd₂' : ∀ a b d, DifferentiableOn ℂ (h₂.1.1 a b d) (ft13TripleTube δ R a b d) :=
      fun a b d => (hd₂ a b d).mono (p59_tripleTube_mono (min_le_right _ _) hR0 (min_le_right _ _) a b d)
    have hb₁' : ∀ a b d, ∀ z ∈ ft13TripleTube δ R a b d, ‖h₁.1.1 a b d z‖ ≤ M₁ :=
      fun a b d z hz => hb₁ a b d z (p59_tripleTube_mono (min_le_left _ _) hR0 (min_le_left _ _) a b d hz)
    have hb₂' : ∀ a b d, ∀ z ∈ ft13TripleTube δ R a b d, ‖h₂.1.1 a b d z‖ ≤ M₂ :=
      fun a b d z hz => hb₂ a b d z (p59_tripleTube_mono (min_le_right _ _) hR0 (min_le_right _ _) a b d hz)
    have hc₁' : ft13IsK5CocycleOn δ R h₁.1.1 :=
      hSer.2.2.2.2.2.2.2.2.2.1 (min_le_left _ _) hR0 (min_le_left _ _) hc₁
    have hc₂' : ft13IsK5CocycleOn δ R h₂.1.1 :=
      hSer.2.2.2.2.2.2.2.2.2.1 (min_le_right _ _) hR0 (min_le_right _ _) hc₂
    have h12_eq : (h₁ + h₂).1.1 = fun a b d z => h₁.1.1 a b d z + 1 * h₂.1.1 a b d z := by
      funext a b d z; change h₁.1.1 a b d z + h₂.1.1 a b d z = _; ring
    have hd12 : ∀ a b d, DifferentiableOn ℂ ((h₁ + h₂).1.1 a b d) (ft13TripleTube δ R a b d) :=
      fun a b d => (hd₁' a b d).add (hd₂' a b d)
    have hb12 : ∀ a b d, ∀ z ∈ ft13TripleTube δ R a b d, ‖(h₁ + h₂).1.1 a b d z‖ ≤ M₁ + M₂ :=
      fun a b d z hz => (norm_add_le _ _).trans (add_le_add (hb₁' a b d z hz) (hb₂' a b d z hz))
    have hc12 : ft13IsK5CocycleOn δ R (h₁ + h₂).1.1 := by
      intro a b d l z h1 h2 h3 t1 t2 t3 t4
      have e1 := hc₁' a b d l z h1 h2 h3 t1 t2 t3 t4
      have e2 := hc₂' a b d l z h1 h2 h3 t1 t2 t3 t4
      change (h₁.1.1 b d l _ + h₂.1.1 b d l _) - (h₁.1.1 a d l _ + h₂.1.1 a d l _) +
          (h₁.1.1 a b l _ + h₂.1.1 a b l _) - k5Multiplier d l _ * (h₁.1.1 a b d _ + h₂.1.1 a b d _) = 0
      linear_combination e1 + e2
    rw [p59_termFun_eq n i j w hw (h₁ + h₂) hr hrs hsR hδ (add_nonneg hM₁ hM₂) hd12 hb12 hc12 hovr,
      p59_termFun_eq n i j w hw h₁ hr hrs hsR hδ hM₁ hd₁' hb₁' hc₁' hovr,
      p59_termFun_eq n i j w hw h₂ hr hrs hsR hδ hM₂ hd₂' hb₂' hc₂' hovr,
      h12_eq, p59_term_combine hr hrs hsR hδ hM₁ hM₂ 1 hd₁' hd₂' hb₁' hb₂' hc₁' hc₂' hovr n,
      one_mul]
  map_smul' c h := by
    obtain ⟨R, δ, M, hR, hδ, hM, hd, hb, hc, hov⟩ := h.2
    obtain ⟨r, s, hr, hrs, hsR, hovr⟩ := p59_exists_strict_radii hR hov
    have hch_eq : (c • h).1.1 = fun a b d z => (0 : ℂ) + c * h.1.1 a b d z := by
      funext a b d z; change c * h.1.1 a b d z = 0 + c * h.1.1 a b d z; ring
    have hd_ch : ∀ a b d, DifferentiableOn ℂ ((c • h).1.1 a b d) (ft13TripleTube δ R a b d) :=
      fun a b d => (hd a b d).const_mul c
    have hb_ch : ∀ a b d, ∀ z ∈ ft13TripleTube δ R a b d, ‖(c • h).1.1 a b d z‖ ≤ ‖c‖ * M := by
      intro a b d z hz
      change ‖c * h.1.1 a b d z‖ ≤ ‖c‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb a b d z hz) (norm_nonneg c)
    have hc_ch : ft13IsK5CocycleOn δ R (c • h).1.1 := by
      intro a b d l z h1 h2 h3 t1 t2 t3 t4
      have e := hc a b d l z h1 h2 h3 t1 t2 t3 t4
      change c * h.1.1 b d l _ - c * h.1.1 a d l _ + c * h.1.1 a b l _ -
        k5Multiplier d l _ * (c * h.1.1 a b d _) = 0
      linear_combination c * e
    have h0_zero : ft13ReadBack (ft13RepairDegree (n + 2) r s
        (ft13NormalPart (n + 3) (fun _ _ _ _ => (0 : ℂ)))) i j w = 0 := by
      have hnp0 : ft13NormalPart (n + 3) (fun _ _ _ _ => (0 : ℂ)) = 0 := by
        funext σ τ υ q
        unfold ft13NormalPart ft13TaylorPoly4 ft13TaylorCoeff4 ft13SourceDefect
        refine Finset.sum_eq_zero fun e _ => ?_
        have hzero_c : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
          funext m; simp [ampTaylorCoeff]
        have h1 : ∀ z00 z01 z10 : ℂ,
            (fun z11 : ℂ => (k5Multiplier σ.swap υ.swap (ft13FlatPt σ q (ft13Vec4 z00 z01 z10 z11)))⁻¹ *
              (0 : ℂ)) = fun _ => 0 := fun _ _ _ => funext fun _ => mul_zero _
        simp_rw [h1, congrFun hzero_c, map_zero]
      rw [hnp0, hDeg.2.2.2.1 (n + 2) r s]
      simp [ft13ReadBack]
    rw [p59_termFun_eq n i j w hw (c • h) hr hrs hsR hδ (mul_nonneg (norm_nonneg c) hM)
        hd_ch hb_ch hc_ch hovr,
      p59_termFun_eq n i j w hw h hr hrs hsR hδ hM hd hb hc hovr,
      hch_eq,
      p59_term_combine hr hrs hsR hδ le_rfl hM c
        (h₁ := fun _ _ _ _ => (0 : ℂ))
        (fun _ _ _ => differentiableOn_const 0) hd
        (fun _ _ _ _ _ => by simp) hb
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp) hc hovr n,
      h0_zero, zero_add]
    rfl

private def p59SumSubspace
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i) :
    Submodule ℂ ft13RepairSubspace where
  carrier := {h | ∃ hh : h ∈ p59AngSubspace i j w hw,
    Summable (fun n : ℕ => p59TermLin n i j w hw ⟨h, hh⟩)}
  zero_mem' := by
    refine ⟨(p59AngSubspace i j w hw).zero_mem, ?_⟩
    change Summable (fun n : ℕ => p59TermLin n i j w hw 0)
    have h0 : (fun n : ℕ => p59TermLin n i j w hw 0) = 0 :=
      funext fun n => map_zero (p59TermLin n i j w hw)
    rw [h0]
    exact summable_zero
  add_mem' := by
    rintro h₁ h₂ ⟨hh₁, hs₁⟩ ⟨hh₂, hs₂⟩
    refine ⟨(p59AngSubspace i j w hw).add_mem hh₁ hh₂, ?_⟩
    have hadd : (fun n : ℕ => p59TermLin n i j w hw ⟨h₁ + h₂, (p59AngSubspace i j w hw).add_mem hh₁ hh₂⟩) =
        fun n : ℕ => p59TermLin n i j w hw ⟨h₁, hh₁⟩ + p59TermLin n i j w hw ⟨h₂, hh₂⟩ :=
      funext fun n => (p59TermLin n i j w hw).map_add ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    rw [hadd]
    exact hs₁.add hs₂
  smul_mem' := by
    rintro c h ⟨hh, hs⟩
    refine ⟨(p59AngSubspace i j w hw).smul_mem c hh, ?_⟩
    have hsm : (fun n : ℕ => p59TermLin n i j w hw ⟨c • h, (p59AngSubspace i j w hw).smul_mem c hh⟩) =
        fun n : ℕ => c * p59TermLin n i j w hw ⟨h, hh⟩ :=
      funext fun n => (p59TermLin n i j w hw).map_smul c ⟨h, hh⟩
    rw [hsm]
    exact hs.mul_left c

private def p59SumLin
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i) :
    p59SumSubspace i j w hw →ₗ[ℂ] ℂ where
  toFun h := ∑' n : ℕ, p59TermLin n i j w hw ⟨h.1, h.2.1⟩
  map_add' h₁ h₂ := by
    have hadd : (fun n : ℕ => p59TermLin n i j w hw ⟨(h₁ + h₂).1, (h₁ + h₂).2.1⟩) =
        fun n : ℕ => p59TermLin n i j w hw ⟨h₁.1, h₁.2.1⟩ + p59TermLin n i j w hw ⟨h₂.1, h₂.2.1⟩ :=
      funext fun n => (p59TermLin n i j w hw).map_add ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩
    rw [hadd]
    exact h₁.2.2.tsum_add h₂.2.2
  map_smul' c h := by
    have hsm : (fun n : ℕ => p59TermLin n i j w hw ⟨(c • h).1, (c • h).2.1⟩) =
        fun n : ℕ => c * p59TermLin n i j w hw ⟨h.1, h.2.1⟩ :=
      funext fun n => (p59TermLin n i j w hw).map_smul c ⟨h.1, h.2.1⟩
    rw [hsm, tsum_mul_left]
    rfl

private def p59ExtLin
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Overlap j i) :
    ft13RepairSubspace →ₗ[ℂ] ℂ :=
  (p59SumLin i j w hw).comp
    (Submodule.projectionOnto (p59SumSubspace i j w hw)
      (Classical.choose (p59SumSubspace i j w hw).exists_isCompl)
      (Classical.choose_spec (p59SumSubspace i j w hw).exists_isCompl))

private def p59RepairOp
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1] :
    ft13RepairSubspace →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ) where
  toFun h i j w := if hw : w ∈ k5Overlap j i then p59ExtLin i j w hw h else 0
  map_add' h₁ h₂ := by
    funext i j w
    change (if hw : w ∈ k5Overlap j i then p59ExtLin i j w hw (h₁ + h₂) else 0) =
      (if hw : w ∈ k5Overlap j i then p59ExtLin i j w hw h₁ else 0) +
      (if hw : w ∈ k5Overlap j i then p59ExtLin i j w hw h₂ else 0)
    split_ifs with hw
    · exact map_add (p59ExtLin i j w hw) h₁ h₂
    · simp
  map_smul' c h := by
    funext i j w
    change (if hw : w ∈ k5Overlap j i then p59ExtLin i j w hw (c • h) else 0) =
      c * (if hw : w ∈ k5Overlap j i then p59ExtLin i j w hw h else 0)
    split_ifs with hw
    · exact map_smul (p59ExtLin i j w hw) c h
    · simp

/-! ## Holomorphicity of `ft13ReadBack (ft13RepairDegree ...)` -/

private theorem p59_d5_coeff_add (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P + Q).coeff e = P.coeff e + Q.coeff e := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem p59_d5_coeff_sub (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P - Q).coeff e = P.coeff e - Q.coeff e := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private theorem p59_diffOn_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [DecidableEq ι] {U : Set E} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ a ∈ s, DifferentiableOn ℂ (f a) U) :
    DifferentiableOn ℂ (fun x => ∏ a ∈ s, f a x) U := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
  | @insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    exact hmul.congr fun x _ => Finset.prod_insert ha

private theorem p59_poly_coeff_diff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x + Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x + Q x).coeff e) = fun x => (P x).coeff e + (Q x).coeff e :=
    funext fun x => p59_d5_coeff_add (P x) (Q x) e
  rw [heq]; exact (hP e).add (hQ e)

private theorem p59_poly_coeff_diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x - Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x - Q x).coeff e) = fun x => (P x).coeff e - (Q x).coeff e :=
    funext fun x => p59_d5_coeff_sub (P x) (Q x) e
  rw [heq]; exact (hP e).sub (hQ e)

private theorem p59_poly_coeff_diff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {c : E → ℂ} {P : E → D5Poly}
    (hc : DifferentiableOn ℂ c U)
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (c x • P x).coeff e) U := fun e => by
  have heq : (fun x => (c x • P x).coeff e) = fun x => c x * (P x).coeff e :=
    funext fun x => by rw [coeff_smul, smul_eq_mul]
  rw [heq]; exact hc.mul (hP e)

private theorem p59_poly_coeff_diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x * Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x * Q x).coeff e) =
      fun x => ∑ p ∈ Finset.antidiagonal e, (P x).coeff p.1 * (Q x).coeff p.2 :=
    funext fun x => MvPolynomial.coeff_mul (P x) (Q x) e
  rw [heq]
  exact DifferentiableOn.fun_sum fun p _ => (hP p.1).mul (hQ p.2)

private theorem p59_poly_coeff_diff_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) (k : ℕ) :
    ∀ e, DifferentiableOn ℂ (fun x => ((P x) ^ k).coeff e) U := by
  induction k with
  | zero => intro e; simpa only [pow_zero] using differentiableOn_const ((1 : D5Poly).coeff e)
  | succ k ih =>
    intro e
    simpa only [pow_succ] using p59_poly_coeff_diff_mul ih hP e

private theorem p59_poly_coeff_diff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [DecidableEq ι] {U : Set E} (s : Finset ι) {P : ι → E → D5Poly}
    (hP : ∀ a ∈ s, ∀ e, DifferentiableOn ℂ (fun x => (P a x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (∏ a ∈ s, P a x).coeff e) U := by
  induction s using Finset.induction_on with
  | empty => intro e; simpa only [Finset.prod_empty] using differentiableOn_const ((1 : D5Poly).coeff e)
  | @insert a s ha ih =>
    intro e
    have hmul := p59_poly_coeff_diff_mul (hP a (Finset.mem_insert_self a s))
      (ih fun b hb => hP b (Finset.mem_insert_of_mem hb)) e
    simpa only [Finset.prod_insert ha] using hmul

private theorem p59_pderiv_coeff_eq (α : Index) (P : D5Poly) (d : Index →₀ ℕ) :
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
        · intro h; ext β
          have hβ := congrArg (fun f : Index →₀ ℕ => f β) h
          by_cases hβα : β = α
          · subst hβα; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hβ ⊢; omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, p59_finsupp_single_one_ne α β hβα,
              tsub_zero, add_zero] at hβ ⊢; exact hβ
        · intro h; rw [h]; ext β
          by_cases hβα : β = α
          · subst hβα; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, p59_finsupp_single_one_ne α β hβα,
              add_zero, tsub_zero]
      by_cases he : e = d + Finsupp.single α 1
      · have hsub : e - Finsupp.single α 1 = d := hiff.mpr he
        have hea : e α = d α + 1 := by rw [he]; simp
        rw [hsub, hea, he]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · have hsub : e - Finsupp.single α 1 ≠ d := fun h => he (hiff.mp h)
        simp [he, hsub]
  | add P Q ihP ihQ =>
    rw [map_add, p59_d5_coeff_add, p59_d5_coeff_add, ihP, ihQ]; ring

private theorem p59_wRayD_coeff_eq (k : Index → ℂ) (P : D5Poly) (d : Index →₀ ℕ) :
    (wRayD k P).coeff d =
      ∑ α : Index, k α * (((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1)) := by
  change (∑ α : Index, k α • pderiv α P).coeff d = _
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul, p59_pderiv_coeff_eq]

private theorem p59_wSliceI_coeff_eq (a : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (wSliceI a P).coeff d =
      if d a = 0 then 0 else ((d a : ℂ)⁻¹) * P.coeff (d - Finsupp.single a 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : wSliceI a (monomial e c) =
        (((e a : ℂ) + 1)⁻¹) • monomial (e + Finsupp.single a 1) c := by
      unfold wSliceI
      change (Finsupp.lsum ℂ fun f : Index →₀ ℕ =>
        (((f a : ℂ) + 1)⁻¹) • monomial (f + Finsupp.single a 1)) (Finsupp.single e c) = _
      rw [Finsupp.lsum_single]; rfl
    rw [hmon, coeff_smul, coeff_monomial, coeff_monomial, smul_eq_mul]
    by_cases hda : d a = 0
    · have hne : e + Finsupp.single a 1 ≠ d := by
        intro h; have := congrArg (fun f : Index →₀ ℕ => f a) h; simp [hda] at this
      simp [hda, hne]
    · have hiff : e + Finsupp.single a 1 = d ↔ e = d - Finsupp.single a 1 := by
        constructor
        · intro h; rw [← h]; ext β
          by_cases hβa : β = a
          · subst hβa; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, p59_finsupp_single_one_ne a β hβa,
              add_zero, tsub_zero]
        · intro h; rw [h]; ext β
          by_cases hβa : β = a
          · subst hβa; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, p59_finsupp_single_one_ne a β hβa,
              tsub_zero, add_zero]
      by_cases he : e = d - Finsupp.single a 1
      · have hadd : e + Finsupp.single a 1 = d := hiff.mpr he
        have hea : (e a : ℂ) + 1 = (d a : ℂ) := by
          have : e a + 1 = d a := by rw [← hadd]; simp
          exact_mod_cast this
        rw [hadd, hea, he]; simp only [hda, ↓reduceIte]
      · have hadd : e + Finsupp.single a 1 ≠ d := fun h => he (hiff.mp h)
        simp [hda, hadd, he]
  | add P Q ihP ihQ =>
    rw [map_add, p59_d5_coeff_add, p59_d5_coeff_add, ihP, ihQ]; split_ifs <;> ring

private theorem p59_wShear_hom {m : ℕ} (a : Index) (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wShear a k P ∈ d5Hom m := by
  have heq : P = ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
      P.coeff e • monomial e 1 := by
    ext d; rw [coeff_sum]
    by_cases hd : d.degree = m
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [coeff_monomial, hed]
      · intro hnot; exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd) hnot
    · rw [hP.coeff_eq_zero hd]; symm
      refine Finset.sum_eq_zero fun e he => ?_
      have hed : e ≠ d := fun h => hd (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he)
      simp [coeff_monomial, hed]
  rw [heq, map_sum]
  refine (d5Hom m).sum_mem fun e he => ?_
  rw [map_smul]; refine (d5Hom m).smul_mem _ ?_
  have hmon : monomial e (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ e α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_prod]
  have hdeg : ∑ α : Index, e α = m := by
    rw [← p59_finsupp_degree_eq_sum]
    exact (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
  rw [← hdeg]
  have hlin : ∀ α : Index, (wShear a k (X α : D5Poly)) ∈ d5Hom 1 := fun α => by
    simp only [wShear, aeval_X]; split_ifs
    · exact isHomogeneous_X ℂ a
    · exact (isHomogeneous_X ℂ α).add
        (by simpa [zero_add] using (isHomogeneous_C _ (k α)).mul (isHomogeneous_X ℂ a))
  have hprod_hom : ∀ (s : Finset Index),
      (∏ α ∈ s, (wShear a k (X α : D5Poly)) ^ e α) ∈ d5Hom (∑ α ∈ s, e α) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact isHomogeneous_one Index ℂ
    | @insert α s hα ih =>
      rw [Finset.prod_insert hα, Finset.sum_insert hα]
      have hpow : (wShear a k (X α : D5Poly)) ^ e α ∈ d5Hom (e α) := by
        change ((wShear a k (X α : D5Poly)) ^ e α).IsHomogeneous (e α)
        simpa [one_mul] using (hlin α).pow (e α)
      exact hpow.mul ih
  simpa only [map_pow] using hprod_hom Finset.univ

private theorem p59_wSliceI_hom {m : ℕ} (a : Index) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wSliceI a P ∈ d5Hom (m + 1) := by
  intro d hd; rw [p59_wSliceI_coeff_eq] at hd; split_ifs at hd with hda
  · exact absurd rfl hd
  · have hcoeff : P.coeff (d - Finsupp.single a 1) ≠ 0 := right_ne_zero_of_mul hd
    have hdeg : (d - Finsupp.single a 1).degree = m :=
      p59_finsupp_weight_one_eq_degree (d - Finsupp.single a 1) ▸ hP hcoeff
    have hd_deg : d.degree = (d - Finsupp.single a 1).degree + 1 := by
      rw [p59_finsupp_degree_eq_sum d, p59_finsupp_degree_eq_sum (d - Finsupp.single a 1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ β ∈ Finset.univ.erase a, d β =
          ∑ β ∈ Finset.univ.erase a, ((d - Finsupp.single a 1 : Index →₀ ℕ) β) :=
        Finset.sum_congr rfl fun β hβ => by
          simp only [Finsupp.tsub_apply, p59_finsupp_single_one_ne a β (Finset.ne_of_mem_erase hβ),
            tsub_zero]
      rw [hrest]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [p59_finsupp_weight_one_eq_degree]; omega

private theorem p59_wRayD_hom {m : ℕ} (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom (m + 1)) :
    wRayD k P ∈ d5Hom m := by
  intro d hd; rw [p59_wRayD_coeff_eq] at hd
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hcoeff : P.coeff (d + Finsupp.single α 1) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hα)
  have hdeg : (d + Finsupp.single α 1).degree = m + 1 :=
    p59_finsupp_weight_one_eq_degree (d + Finsupp.single α 1) ▸ hP hcoeff
  have hadd : (d + Finsupp.single α 1).degree = d.degree + 1 := by
    rw [p59_finsupp_degree_eq_sum d, p59_finsupp_degree_eq_sum (d + Finsupp.single α 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have hrest : ∑ β ∈ Finset.univ.erase α, ((d + Finsupp.single α 1 : Index →₀ ℕ) β) =
        ∑ β ∈ Finset.univ.erase α, d β :=
      Finset.sum_congr rfl fun β hβ => by
        simp only [Finsupp.add_apply, p59_finsupp_single_one_ne α β (Finset.ne_of_mem_erase hβ),
          add_zero]
    rw [hrest]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  rw [p59_finsupp_weight_one_eq_degree]; omega

private theorem p59_poly_aeval_hom_coeff_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {m : ℕ} {P : E → D5Poly} {g : E → Index → D5Poly}
    (hP_hom : ∀ x ∈ U, P x ∈ d5Hom m)
    (hP_diff : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hg_diff : ∀ α e, DifferentiableOn ℂ (fun x => (g x α).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (aeval (g x) (P x)).coeff e) U := by
  intro e
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hfun : DifferentiableOn ℂ (fun x => ∑ d ∈ S, (P x).coeff d *
      (∏ α : Index, g x α ^ d α).coeff e) U :=
    DifferentiableOn.fun_sum fun d _ => (hP_diff d).mul
      (p59_poly_coeff_diff_finset_prod Finset.univ (fun α _ => p59_poly_coeff_diff_pow (hg_diff α) (d α)) e)
  refine hfun.congr fun x hx => ?_
  have hPx : P x = ∑ d ∈ S, (P x).coeff d • monomial d (1 : ℂ) := by
    ext d'; rw [coeff_sum]
    by_cases hd' : d'.degree = m
    · rw [Finset.sum_eq_single d']
      · simp
      · intro d _ hdd'; simp [coeff_monomial, hdd']
      · intro hnot; exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd') hnot
    · rw [(hP_hom x hx).coeff_eq_zero hd']; symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ d' := fun h => hd' (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp hd)
      simp [coeff_monomial, hne]
  conv_lhs => rw [hPx]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hmon : monomial d (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ d α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [map_smul, coeff_smul, smul_eq_mul, hmon, map_prod]
  simp only [map_pow, aeval_X]

private theorem p59_wNullFrame_differentiable (σ : P1P1Chart) (α : Index) :
    Differentiable ℂ (fun p : ℂ × ℂ => wNullFrame σ p α) := by
  have hspin : ∀ (s : Bool) (i : Fin 2) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => wSpin s (f p) i) := fun s i f hf => by
    unfold wSpin; split_ifs
    · exact differentiable_const 1
    · exact hf
  exact (hspin σ.1 α.1 Prod.fst differentiable_fst).mul (hspin σ.2 α.2 Prod.snd differentiable_snd)

private theorem p59_contactPolynomialLift_coeff_diff {r : ℝ} {n : ℕ} {b : WChart0}
    (hb : WScalar0 r n b) (σ : P1P1Chart) (e : Index →₀ ℕ) :
    DifferentiableOn ℂ (fun p => (contactPolynomialLift n b σ p).coeff e) (p1p1ChartDomain r) := by
  let U := p1p1ChartDomain r
  let a := wPivot σ
  let k : ℂ × ℂ → Index → ℂ := fun p => wNullFrame σ p
  have hk_diff : ∀ α, DifferentiableOn ℂ (fun p => k p α) U := fun α =>
    (p59_wNullFrame_differentiable σ α).differentiableOn
  have hshear_g : ∀ (s : ℂ), ∀ α d, DifferentiableOn ℂ (fun p =>
      ((if α = a then (X a : D5Poly) else X α + C (s * k p α) * X a)).coeff d) U := by
    intro s α d; split_ifs
    · exact differentiableOn_const _
    · refine p59_poly_coeff_diff_add (fun _ => differentiableOn_const _)
        (p59_poly_coeff_diff_mul (fun e' => ?_) (fun _ => differentiableOn_const _)) d
      by_cases he0 : e' = 0
      · subst he0; simpa only [coeff_zero_C] using (hk_diff α).const_mul s
      · simp only [coeff_C, Ne.symm he0, ↓reduceIte]; exact differentiableOn_const (0 : ℂ)
  have h1_hom : ∀ p ∈ U, wShear a (k p) (b σ p) ∈ d5Hom n := fun p hp => p59_wShear_hom a (k p) (hb.2 σ p hp)
  have h1_diff : ∀ d, DifferentiableOn ℂ (fun p => (wShear a (k p) (b σ p)).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff (fun p hp => hb.2 σ p hp) (fun d => hb.1 d σ)
      (by simpa [one_mul] using hshear_g 1)
  have h2_hom : ∀ p ∈ U, wSliceI a (wShear a (k p) (b σ p)) ∈ d5Hom (n + 1) :=
    fun p hp => p59_wSliceI_hom a (h1_hom p hp)
  have h2_diff : ∀ d, DifferentiableOn ℂ (fun p => (wSliceI a (wShear a (k p) (b σ p))).coeff d) U := by
    intro d
    have heq : (fun p => (wSliceI a (wShear a (k p) (b σ p))).coeff d) =
        fun p => if d a = 0 then 0 else ((d a : ℂ)⁻¹) * (wShear a (k p) (b σ p)).coeff (d - Finsupp.single a 1) :=
      funext fun p => p59_wSliceI_coeff_eq a _ d
    rw [heq]; by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h1_diff _).const_mul ((d a : ℂ)⁻¹)
  have h3_hom : ∀ p ∈ U, wSliceI a (wSliceI a (wShear a (k p) (b σ p))) ∈ d5Hom (n + 2) :=
    fun p hp => p59_wSliceI_hom a (h2_hom p hp)
  have h3_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (wSliceI a (wSliceI a (wShear a (k p) (b σ p)))).coeff d) U := by
    intro d
    have heq : (fun p => (wSliceI a (wSliceI a (wShear a (k p) (b σ p)))).coeff d) =
        fun p => if d a = 0 then 0 else
          ((d a : ℂ)⁻¹) * (wSliceI a (wShear a (k p) (b σ p))).coeff (d - Finsupp.single a 1) :=
      funext fun p => p59_wSliceI_coeff_eq a _ d
    rw [heq]; by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h2_diff _).const_mul ((d a : ℂ)⁻¹)
  have h4_hom : ∀ p ∈ U, wRayI2 a (k p) (b σ p) ∈ d5Hom (n + 2) :=
    fun p hp => p59_wShear_hom a (-k p) (h3_hom p hp)
  have h4_diff : ∀ d, DifferentiableOn ℂ (fun p => (wRayI2 a (k p) (b σ p)).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff h3_hom h3_diff (fun α d => by
      simpa only [Pi.neg_apply, neg_one_mul] using hshear_g (-1) α d)
  have h5_hom : ∀ p ∈ U, wRayD (k p) (wRayI2 a (k p) (b σ p)) ∈ d5Hom (n + 1) :=
    fun p hp => p59_wRayD_hom (k p) (h4_hom p hp)
  have h5_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (wRayD (k p) (wRayI2 a (k p) (b σ p))).coeff d) U := fun d => by
    simp_rw [p59_wRayD_coeff_eq]
    exact DifferentiableOn.fun_sum fun α _ => (hk_diff α).mul ((h4_diff _).const_mul ((d α : ℂ) + 1))
  have hret_g : ∀ α d, DifferentiableOn ℂ (fun p => ((X α : D5Poly) - k p α • X a).coeff d) U :=
    fun α d => p59_poly_coeff_diff_sub (fun _ => differentiableOn_const _)
      (p59_poly_coeff_diff_smul (hk_diff α) (fun _ => differentiableOn_const _)) d
  have h6_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (c1ReturnToSlice (k p) (X a) (wRayD (k p) (wRayI2 a (k p) (b σ p)))).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff h5_hom h5_diff hret_g
  exact p59_poly_coeff_diff_smul (differentiableOn_const ((n : ℂ) + 1))
    (p59_poly_coeff_diff_sub h5_diff h6_diff) e

private theorem p59_p1p1Coord_differentiableOn {r : ℝ} (hr : 1 < r) (σ τ : P1P1Chart) :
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

private theorem p59_p1p1Mult_one_differentiable (σ τ : P1P1Chart) :
    Differentiable ℂ (p1p1Mult 1 1 σ τ) := by
  have fac : ∀ (a b : Bool) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => p1FactorMult 1 a b (f p)) := fun a b f hf => by
    by_cases h : a = b
    · simp [p1FactorMult, h]
    · simp [p1FactorMult, h]; exact hf
  exact (fac σ.1 τ.1 Prod.fst differentiable_fst).mul (fac σ.2 τ.2 Prod.snd differentiable_snd)

private theorem p59_repairDegree_holo
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_contact_repair_polynomial_second_spec]
    [P59RepHyp T_5_ft13_repair_series_v1]
    (n : ℕ) {r s R : ℝ} (h1 : 1 < r) (h2 : r < s) (h3 : s < R)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (hco : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (hcoc : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (hhom : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n + 1))
    (hray : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) :
    ∀ e, IsP1P1Cochain1 r (fun i j z => (ft13RepairDegree n r s D i j z).coeff e) := by
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hs0 : 0 < s := hr0.trans h2
  obtain ⟨ha_co, ha_hom, ha_cob⟩ := hFirst (n + 1) s R (h1.trans h2) h3 D hco hcoc hhom
  obtain ⟨hb_sc, _⟩ := hSecond n s r h1 h2 (contactRepairPolynomialFirst (n + 1) s D)
    ha_co (fun i j z _ => ha_hom i j z) (fun i j k z hz => by
      rw [← ha_cob i j k z hz]; exact hray i j k z (p59_p1p1Overlap3_mono hs0 h3.le hz))
  intro e i j
  exact p59_poly_coeff_diff_sub
    (fun d => (ha_co d i j).mono fun _ hz => hSer.2.2.2.1 hr0 h2.le hz)
    (p59_poly_coeff_diff_sub
      (p59_poly_coeff_diff_smul (p59_p1p1Mult_one_differentiable i j).differentiableOn
        (fun d => (p59_contactPolynomialLift_coeff_diff hb_sc j d).comp
          (p59_p1p1Coord_differentiableOn h1 i j) fun z hz => by
            have hsw := hSer.2.2.1 hr0 hz
            exact ⟨⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩))
      (fun d => (p59_contactPolynomialLift_coeff_diff hb_sc i d).mono fun _ hz =>
        ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩)) e

private theorem p59_readBack_differentiableOn
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_contact_repair_polynomial_second_spec]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    {r s R₀ δ M δ'' : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M)
    (hcoc : ft13IsK5CocycleOn δ R₀ h) (i j : K5Chart) (n : ℕ) :
    DifferentiableOn ℂ
      (fun w => ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w)
      (ft13OverlapTube δ'' r j i) := by
  have hR₀ : 1 < R₀ := (hr.trans hrs).trans hsR
  have hr0 : 0 < r := zero_lt_one.trans hr
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hne : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hne]
    linarith
  have hprops := p59_normalPart_props hR₀ hρ hρδ hM hh hb (n + 3)
  have hcoc' := p59_normalPart_cocycle hδ hR₀ hh hcoc (n + 3)
  have hco := p59_repairDegree_holo (n + 2) hr hrs hsR (ft13NormalPart (n + 3) h)
    hprops.1 hcoc' (fun a b d q _ => p59_normalPart_hom (n + 3) h a b d q) hprops.2.2
  have hspec := hDeg.1 (n + 2) r s R₀ hr hrs hsR (ft13NormalPart (n + 3) h)
    hprops.1 hcoc' (fun a b d q _ => p59_normalPart_hom (n + 3) h a b d q) hprops.2.2
  let U := ft13OverlapTube δ'' r j i
  let S_deg := ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)
  let S_fin := (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset
  have hcoord : DifferentiableOn ℂ (fun w : P9Pt => p1p1Coord j.swap i.swap (w 2, w 4)) U :=
    (p59_p1p1Coord_differentiableOn hr j.swap i.swap).comp
      ((differentiable_apply 2).prodMk (differentiable_apply 4)).differentiableOn
      fun _ hw => hw.2
  have hcut : DifferentiableOn ℂ (fun w : P9Pt => ft13CutPoint j.swap w) U :=
    (hFN.2.2.2.2.2.2.2.2.2.1 j.swap).differentiableOn
  have hmult : DifferentiableOn ℂ (fun w : P9Pt => (k5Multiplier j i w)⁻¹) U := by
    have heq : (fun w : P9Pt => (k5Multiplier j i w)⁻¹) =
        fun w => p1p1Mult 1 1 j.swap i.swap (w 2, w 4) := funext fun w => hFN.2.2.2.2.2.2.1 j i w
    rw [heq]
    exact ((p59_p1p1Mult_one_differentiable j.swap i.swap).comp
      ((differentiable_apply 2).prodMk (differentiable_apply 4))).differentiableOn
  have hsum_diff : DifferentiableOn ℂ
      (fun w : P9Pt => (k5Multiplier j i w)⁻¹ * ∑ e ∈ S_fin,
        (S_deg i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))).coeff e *
          ∏ α : Index, (ft13CutPoint j.swap w α) ^ (e α)) U := by
    refine hmult.mul (DifferentiableOn.fun_sum fun e _ => ?_)
    have hc_diff : DifferentiableOn ℂ
        (fun w : P9Pt => (S_deg i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))).coeff e) U :=
      (hco e i.swap j.swap).comp hcoord fun w hw => hSer.2.2.1 hr0 hw.2
    have hprod_diff : DifferentiableOn ℂ
        (fun w : P9Pt => ∏ α : Index, (ft13CutPoint j.swap w α) ^ (e α)) U :=
      p59_diffOn_finset_prod Finset.univ fun α _ =>
        (((differentiable_apply α).comp (hFN.2.2.2.2.2.2.2.2.2.1 j.swap)).pow (e α)).differentiableOn
    exact hc_diff.mul hprod_diff
  refine hsum_diff.congr fun w hw => ?_
  have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap := hSer.2.2.1 hr0 hw.2
  have hhom : S_deg i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4)) ∈ d5Hom (n + 3) :=
    (hspec.1 i.swap j.swap _ hq).1
  unfold ft13ReadBack
  congr 1
  rw [MvPolynomial.eval_eq']
  have hsub : (S_deg i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4))).support ⊆ S_fin := by
    intro e he
    rw [(Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset]
    change e.degree = n + 3
    rw [← p59_finsupp_weight_one_eq_degree]
    exact hhom (MvPolynomial.mem_support_iff.mp he)
  exact Finset.sum_subset hsub fun e _ he => by
    rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]

/-! ## Uniform coboundary, cubic gauge, and `FT13RepairOpSpec` for `p59RepairOp` -/

private theorem p59_readBack_coboundary
    [P59RepHyp T_5_flat_charts_cocycle]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    {n : ℕ} {r : ℝ}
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
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (Nat.cast_add_one_ne_zero n))
  let w := k5Transition i j z
  let y := k5Transition i k z
  let q := (z 2, z 4)
  have hcoc_ijk := hCoc.2.2.1 i j k z hz_ij hz_jk
  have hy_eq : k5Transition j k w = y := hcoc_ijk.2.1
  have hmult_coc : k5Multiplier j k w * k5Multiplier i j z = k5Multiplier i k z := hcoc_ijk.2.2
  have hinv_ij : (k5Multiplier j i w)⁻¹ = k5Multiplier i j z := by
    have h1 := (hCoc.2.2.1 i j i z hz_ij (hCoc.2.1 i j z hz_ij).1).2.2
    rw [(hCoc.1 i z).2.2] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hinv_ik : (k5Multiplier k i y)⁻¹ = k5Multiplier i k z := by
    have h1 := (hCoc.2.2.1 i k i z hz_ik (hCoc.2.1 i k z hz_ik).1).2.2
    rw [(hCoc.1 i z).2.2] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hinv_jk : (k5Multiplier k j y)⁻¹ = k5Multiplier j k w := by
    have h1 := (hCoc.2.2.1 j k j w hz_jk (hCoc.2.1 j k w hz_jk).1).2.2
    rw [(hCoc.1 j w).2.2, hy_eq] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hq_w : (w 2, w 4) = p1p1Coord i.swap j.swap q := hSer.2.2.2.2.2.1 hz_ij
  have hq_y_ik : (y 2, y 4) = p1p1Coord i.swap k.swap q := hSer.2.2.2.2.2.1 hz_ik
  have hq_y_jk : (y 2, y 4) = p1p1Coord j.swap k.swap (w 2, w 4) := by
    rw [← hy_eq]; exact hSer.2.2.2.2.2.1 hz_jk
  have hc_ji : p1p1Coord j.swap i.swap (w 2, w 4) = q := by
    rw [hq_w]; exact p59_p1p1Coord_invol i.swap j.swap q
  have hc_ki : p1p1Coord k.swap i.swap (y 2, y 4) = q := by
    rw [hq_y_ik]; exact p59_p1p1Coord_invol i.swap k.swap q
  have hc_kj : p1p1Coord k.swap j.swap (y 2, y 4) = p1p1Coord i.swap j.swap q := by
    rw [hq_y_jk, p59_p1p1Coord_invol j.swap k.swap (w 2, w 4), hq_w]
  obtain ⟨t₁, ht₁⟩ := hFN.2.2.2.2.1 i.swap j.swap z (by simpa using hz_ij)
  obtain ⟨t₂, ht₂⟩ := hFN.2.2.2.2.1 i.swap k.swap z (by simpa using hz_ik)
  obtain ⟨t₃, ht₃⟩ := hFN.2.2.2.2.1 j.swap k.swap w (by simpa using hz_jk)
  simp only [Prod.swap_swap] at ht₁ ht₂ ht₃
  rw [hy_eq] at ht₃
  have hev_ij : eval (ft13CutPoint j.swap w) (S i.swap j.swap q) =
      eval (ft13CutPoint i.swap z) (S i.swap j.swap q) := by
    rw [ht₁]; exact hFN.2.2.2.2.2.2.2.1 _ _ (hray_D _ _ _ hq_ij) _ _
  have hev_ik : eval (ft13CutPoint k.swap y) (S i.swap k.swap q) =
      eval (ft13CutPoint i.swap z) (S i.swap k.swap q) := by
    rw [ht₂]; exact hFN.2.2.2.2.2.2.2.1 _ _ (hray_D _ _ _ hq_ik) _ _
  have hev_jk : eval (ft13CutPoint k.swap y) (S j.swap k.swap (p1p1Coord i.swap j.swap q)) =
      eval (ft13CutPoint i.swap z) (S j.swap k.swap (p1p1Coord i.swap j.swap q)) := by
    have hq_jk' : p1p1Coord i.swap j.swap q ∈ p1p1Overlap r j.swap k.swap := hq_w ▸ hq_jk
    rw [ht₃, hq_w, hFN.2.2.2.2.2.2.2.1 _ _ (hray_D _ _ _ hq_jk') _ _, ht₁,
      hFN.2.2.2.2.2.1 i.swap j.swap q hz_ij.2 hz_ij.1, smul_smul]
    exact hFN.2.2.2.2.2.2.2.1 _ _ (hray_D _ _ _ hq_jk') _ _
  have hq_3 : q ∈ p1p1Overlap3 r i.swap j.swap k.swap :=
    ⟨⟨hq_ij.1.1, fun hc => hc.elim hq_ij.1.2 hq_ik.1.2⟩,
     ⟨hq_ij.2.1, fun hc => hc.elim hq_ij.2.2 hq_ik.2.2⟩⟩
  have hmult_jk : k5Multiplier j k w = k5Multiplier i k z * p1p1Mult 1 1 i.swap j.swap q := by
    rw [← hFN.2.2.2.2.2.2.1 i j z, ← hmult_coc, mul_assoc,
      mul_inv_cancel₀ (hFN.2.2.2.2.2.2.2.2.2.2.2.1 hz_ij), mul_one]
  dsimp only [ft13ReadBack]
  rw [hinv_jk, hinv_ij, hinv_ik, hc_kj, hc_ji, hc_ki, hev_jk, hev_ij, hev_ik]
  have hcob_eval := congrArg (eval (ft13CutPoint i.swap z)) (hcob i.swap j.swap k.swap q hq_3)
  rw [map_add, map_sub, smul_eq_C_mul, map_mul, eval_C] at hcob_eval
  rw [← hcob_eval]
  linear_combination
    (eval (ft13CutPoint i.swap z) (S j.swap k.swap (p1p1Coord i.swap j.swap q))) * hmult_jk +
      (eval (ft13CutPoint i.swap z) (S i.swap j.swap q)) * hmult_coc

private theorem p59_cubicGauge_extend_of_analytic
    [P59RepHyp T_5_ft13_repair_series_v1]
    {δ₁ δ₂ r : ℝ} (hδ₁ : 0 < δ₁) (_hδ₂ : 0 < δ₂) (_hr : 1 < r)
    {i j : K5Chart} {f : P9Pt → ℂ}
    (hana : AnalyticOnNhd ℂ f (ft13OverlapTube δ₂ r j i))
    (hcg : f ∈ k5CubicGauge (ft13OverlapTube δ₁ r j i)) :
    f ∈ k5CubicGauge (ft13OverlapTube δ₂ r j i) := by
  let U := ft13OverlapTube δ₂ r j i
  have hU_open : IsOpen U := hSer.1 δ₂ r j i
  intro w hw
  by_cases hsky : w 0 = 0 ∧ w 1 = 0 ∧ w 3 = 0
  · have hw1 : w ∈ ft13OverlapTube δ₁ r j i :=
      ⟨⟨by simp [hsky.1, hδ₁], by simp [hsky.2.1, hδ₁], by simp [hsky.2.2, hδ₁],
        hw.1.2.2.2.1, hw.1.2.2.2.2⟩, hw.2⟩
    obtain ⟨W, hW_open, hwW, _, hgen⟩ := hcg w hw1
    refine ⟨W ∩ U, hW_open.inter hU_open, ⟨hwW, hw⟩, Set.inter_subset_right, ?_⟩
    have hmono : ∀ (m : ℕ) (g : P9Pt → ℂ),
        g ∈ k5GenIdeal k5NormalIdx W m → g ∈ k5GenIdeal k5NormalIdx (W ∩ U) m := by
      intro m; induction m with
      | zero => intro g hg y hy; exact hg y hy.1
      | succ m ih =>
        intro g ⟨g', hg', heq⟩
        exact ⟨g', fun a ha => ih (g' a) (hg' a ha), heq.mono Set.inter_subset_left⟩
    exact hmono 3 f hgen
  · have hex : ∃ a ∈ k5NormalIdx, w a ≠ 0 := by
      by_cases h0 : w 0 ≠ 0
      · exact ⟨0, by simp [k5NormalIdx], h0⟩
      · by_cases h1 : w 1 ≠ 0
        · exact ⟨1, by simp [k5NormalIdx], h1⟩
        · by_cases h3 : w 3 ≠ 0
          · exact ⟨3, by simp [k5NormalIdx], h3⟩
          · exfalso; exact hsky ⟨not_ne_iff.mp h0, not_ne_iff.mp h1, not_ne_iff.mp h3⟩
    obtain ⟨a, ha_mem, hwa⟩ := hex
    let W : Set P9Pt := U ∩ {z : P9Pt | z a ≠ 0}
    have hW_open : IsOpen W :=
      hU_open.inter (isOpen_ne_fun (continuous_apply a) continuous_const)
    have hW_sub : W ⊆ U := Set.inter_subset_left
    let g : P9Pt → ℂ := fun z => (z a)⁻¹ * ((z a)⁻¹ * ((z a)⁻¹ * f z))
    have hg_ana : AnalyticOnNhd ℂ g W := by
      intro z hz
      have hza : AnalyticAt ℂ (fun y : P9Pt => y a) z :=
        (ContinuousLinearMap.proj a : P9Pt →L[ℂ] ℂ).analyticAt z
      have hinv : AnalyticAt ℂ (fun y : P9Pt => (y a)⁻¹) z := hza.fun_inv hz.2
      exact hinv.fun_mul (hinv.fun_mul (hinv.fun_mul (hana z hz.1)))
    have h0_ana : AnalyticOnNhd ℂ (fun _ : P9Pt => (0 : ℂ)) W := fun _ _ => analyticAt_const
    let f3 : Fin 5 → P9Pt → ℂ := fun d z => if d = a then g z else 0
    let f2 : Fin 5 → P9Pt → ℂ := fun d z => if d = a then z a * g z else 0
    let f1 : Fin 5 → P9Pt → ℂ := fun d z => if d = a then z a * (z a * g z) else 0
    have hf3 : ∀ d ∈ k5NormalIdx, f3 d ∈ k5GenIdeal k5NormalIdx W 0 := fun d _ => by
      dsimp [f3]; split_ifs
      · exact hg_ana
      · exact h0_ana
    have hf2 : ∀ d ∈ k5NormalIdx, f2 d ∈ k5GenIdeal k5NormalIdx W 1 := by
      intro d _
      by_cases hda : d = a
      · subst hda
        refine ⟨f3, hf3, fun z _ => ?_⟩
        dsimp [f2, f3]
        rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd; simp [hbd]
        · intro hnot; exact absurd ha_mem hnot
      · refine ⟨fun _ _ => 0, fun _ _ => h0_ana, fun z _ => ?_⟩
        simp [f2, hda]
    have hf1 : ∀ d ∈ k5NormalIdx, f1 d ∈ k5GenIdeal k5NormalIdx W 2 := by
      intro d _
      by_cases hda : d = a
      · subst hda
        refine ⟨f2, hf2, fun z _ => ?_⟩
        dsimp [f1, f2]
        rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd; simp [hbd]
        · intro hnot; exact absurd ha_mem hnot
      · refine ⟨fun _ _ => 0, fun _ _ => ⟨fun _ _ => 0, fun _ _ => h0_ana, fun _ _ => by simp⟩,
          fun z _ => ?_⟩
        simp [f1, hda]
    refine ⟨W, hW_open, ⟨hw, hwa⟩, hW_sub, f1, hf1, fun z hz => ?_⟩
    dsimp only
    rw [Finset.sum_eq_single a]
    · dsimp [f1, g]
      simp only [↓reduceIte]
      have hza : z a ≠ 0 := hz.2
      field_simp [hza]
    · intro b _ hba; simp [f1, hba]
    · intro hnot; exact absurd ha_mem hnot

private theorem p59_repairOp_uniform
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_contact_repair_polynomial_second_spec]
    [P59RepHyp T_5_flat_charts_cocycle]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    [P59RepHyp T_holo_osgood]
    [P59RepHyp T_holo_series_differentiable]
    {r s R₀ δ : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ) :
    ∃ δ'' C_bd : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧ 0 ≤ C_bd ∧
      ∀ {M : ℝ}, 0 ≤ M →
      ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
        (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k)) →
        (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M) →
        ft13IsK5CocycleOn δ R₀ h →
        ∀ (hh : h ∈ ft13RepairSubspace),
        (∀ (i j : K5Chart), ∀ w ∈ ft13OverlapTube δ'' r j i,
          p59RepairOp ⟨h, hh⟩ i j w = ft13RepairRaw r s h i j w ∧
          ∀ n : ℕ,
            ‖ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w‖ ≤
              C_bd * M * (1 / 2 : ℝ) ^ n) ∧
        ((∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R₀ i j k)) →
          let U := ft13OverlapTube δ'' r
          (∀ i j, AnalyticOnNhd ℂ (p59RepairOp ⟨h, hh⟩ i j) (U j i)) ∧
          (∀ i j, p59RepairOp ⟨h, hh⟩ i j ∈ k5CubicGauge (U j i)) ∧
          (∀ i j k, ∀ z ∈ U i j, z ∈ U i k → k5Transition i j z ∈ U j k →
            p59RepairOp ⟨h, hh⟩ j k (k5Transition i k z) +
                k5Multiplier j k (k5Transition i j z) *
                  p59RepairOp ⟨h, hh⟩ i j (k5Transition i j z) -
              p59RepairOp ⟨h, hh⟩ i k (k5Transition i k z) =
                h i j k (k5Transition i k z))) := by
  have hR₀ : 1 < R₀ := (hr.trans hrs).trans hsR
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨δ', C_bd, hδ', hδ'_le, hC_bd, hterm_u⟩ := p59_uniform_term_bound hr hrs hsR hδ
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have hne : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hne]
    linarith
  let δ'' : ℝ := min δ' (min (δ' / (2 * (1 + r) ^ 2)) (ρ / (2 * (1 + r))))
  have hδ'' : 0 < δ'' := lt_min hδ' (lt_min (by positivity) (by positivity))
  have hδ''_le_δ' : δ'' ≤ δ' := min_le_left _ _
  have hδ''_le_δ : δ'' ≤ δ := hδ''_le_δ'.trans hδ'_le
  have hstep : (1 + r) ^ 2 * δ'' < δ' := by
    have hle : δ'' ≤ δ' / (2 * (1 + r) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 + r) ^ 2 by positivity)
    have hsimp : (1 + r) ^ 2 * (δ' / (2 * (1 + r) ^ 2)) = δ' / 2 := by
      field_simp [show (1 + r) ^ 2 ≠ 0 by positivity]
    linarith
  have hcut_lt_ρ : (1 + r) * δ'' < ρ := by
    have hle : δ'' ≤ ρ / (2 * (1 + r)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 + r) by positivity)
    have hsimp : (1 + r) * (ρ / (2 * (1 + r))) = ρ / 2 := by
      field_simp [show (1 + r) ≠ 0 by positivity]
    linarith
  refine ⟨δ'', C_bd, hδ'', hδ''_le_δ, hC_bd, ?_⟩
  intro M hM h hd hb hc hh
  have heq_on_δ' : ∀ (i j : K5Chart), ∀ w ∈ ft13OverlapTube δ' r j i,
      p59RepairOp ⟨h, hh⟩ i j w = ft13RepairRaw r s h i j w ∧
      Summable (fun n : ℕ =>
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w) := by
    intro i j w hw
    have hov_k5 : w ∈ k5Overlap j i := hSer.2.1 hr j i hw
    have hang : (⟨h, hh⟩ : ft13RepairSubspace) ∈ p59AngSubspace i j w hov_k5 :=
      ⟨R₀, δ, M, hR₀, hδ, hM, hd, hb, hc, hSer.2.2.2.1 hr0 (hrs.trans hsR).le hw.2⟩
    have hterm_eq : ∀ n : ℕ, p59TermLin n i j w hov_k5 ⟨⟨h, hh⟩, hang⟩ =
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w :=
      fun n => p59_termFun_eq n i j w hov_k5 ⟨⟨h, hh⟩, hang⟩ hr hrs hsR hδ hM hd hb hc hw.2
    have hsumm : Summable (fun n : ℕ =>
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w) :=
      Summable.of_norm_bounded (g := fun n : ℕ => C_bd * M * (1 / 2 : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        (fun n => hterm_u hM hd hb hc i j w hw n)
    have hsum_mem : (⟨h, hh⟩ : ft13RepairSubspace) ∈ p59SumSubspace i j w hov_k5 := by
      refine ⟨hang, ?_⟩
      simpa only [hterm_eq] using hsumm
    have heval : p59RepairOp ⟨h, hh⟩ i j w = ft13RepairRaw r s h i j w := by
      change (if hw' : w ∈ k5Overlap j i then p59ExtLin i j w hw' ⟨h, hh⟩ else 0) = _
      rw [dite_eq_left hov_k5]
      unfold p59ExtLin
      have hproj : ((p59SumSubspace i j w hov_k5).projectionOnto
          (Classical.choose (p59SumSubspace i j w hov_k5).exists_isCompl)
          (Classical.choose_spec (p59SumSubspace i j w hov_k5).exists_isCompl)) ⟨h, hh⟩ =
          ⟨⟨h, hh⟩, hsum_mem⟩ :=
        Submodule.projectionOnto_apply_left _
          (x := (⟨⟨h, hh⟩, hsum_mem⟩ : p59SumSubspace i j w hov_k5))
      rw [LinearMap.comp_apply, hproj]
      change ∑' n : ℕ, p59TermLin n i j w hov_k5 ⟨⟨h, hh⟩, hang⟩ = _
      simp_rw [hterm_eq]
      rfl
    exact ⟨heval, hsumm⟩
  refine ⟨fun i j w hw => ⟨(heq_on_δ' i j w (hSer.2.2.2.2.1 hδ''_le_δ' hr0 le_rfl j i hw)).1,
    fun n => hterm_u hM hd hb hc i j w (hSer.2.2.2.2.1 hδ''_le_δ' hr0 le_rfl j i hw) n⟩, ?_⟩
  intro hcub
  have hana_raw : ∀ i j, AnalyticOnNhd ℂ (ft13RepairRaw r s h i j) (ft13OverlapTube δ'' r j i) := by
    intro i j
    have hopen : IsOpen (ft13OverlapTube δ'' r j i) := hSer.1 δ'' r j i
    have hdiff := (hSeries P9Pt ℕ (ft13OverlapTube δ'' r j i)
      (fun n w => ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w)
      hopen (fun n => p59_readBack_differentiableOn hr hrs hsR hδ hM hd hb hc i j n)
      (fun x hx => by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
        exact ⟨ε, hε, hball, fun n => C_bd * M * (1 / 2 : ℝ) ^ n,
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _,
          fun n y hy => hterm_u hM hd hb hc i j y
            (hSer.2.2.2.2.1 hδ''_le_δ' hr0 le_rfl j i (hball hy)) n⟩)).1
    exact hOsgood P9Pt (ft13OverlapTube δ'' r j i) (ft13RepairRaw r s h i j) hopen hdiff
  have hana_op : ∀ i j, AnalyticOnNhd ℂ (p59RepairOp ⟨h, hh⟩ i j) (ft13OverlapTube δ'' r j i) := by
    intro i j x hx
    exact (hana_raw i j x hx).congr (Filter.Eventually.mono
      ((hSer.1 δ'' r j i).mem_nhds hx) fun w hw =>
        ((heq_on_δ' i j w (hSer.2.2.2.2.1 hδ''_le_δ' hr0 le_rfl j i hw)).1).symm)
  obtain ⟨δ_raw, hδ_raw, _, hcg_raw, _⟩ :=
    hSer.2.2.2.2.2.2.2.2.2.2.2.1 hr hrs hsR hδ hM hd hb hc hcub
  have hcg_op : ∀ i j, p59RepairOp ⟨h, hh⟩ i j ∈ k5CubicGauge (ft13OverlapTube δ'' r j i) := by
    intro i j
    have hcg_raw'' : ft13RepairRaw r s h i j ∈ k5CubicGauge (ft13OverlapTube δ'' r j i) :=
      p59_cubicGauge_extend_of_analytic hδ_raw hδ'' hr (hana_raw i j) (hcg_raw i j)
    intro x hx
    obtain ⟨W, hW_open, hxW, hW_sub, g, hg, heq_g⟩ := hcg_raw'' x hx
    refine ⟨W, hW_open, hxW, hW_sub, g, hg, fun w hw => ?_⟩
    rw [(heq_on_δ' i j w (hSer.2.2.2.2.1 hδ''_le_δ' hr0 le_rfl j i (hW_sub hw))).1]
    exact heq_g hw
  refine ⟨hana_op, hcg_op, ?_⟩
  intro i j k z hz_ij hz_ik hz_jk
  let w := k5Transition i j z
  let y := k5Transition i k z
  have hov_ij : z ∈ k5Overlap i j := hSer.2.1 hr i j hz_ij
  have hov_ik : z ∈ k5Overlap i k := hSer.2.1 hr i k hz_ik
  have hov_jk : w ∈ k5Overlap j k := hSer.2.1 hr j k hz_jk
  have hw_in : w ∈ ft13OverlapTube δ' r j i := hSer.2.2.2.2.2.2.1 hδ'' hr hstep hz_ij
  have hy_in_ki : y ∈ ft13OverlapTube δ' r k i := hSer.2.2.2.2.2.2.1 hδ'' hr hstep hz_ik
  have hy_in_kj : y ∈ ft13OverlapTube δ' r k j := by
    have h1' := hSer.2.2.2.2.2.2.1 hδ'' hr hstep hz_jk
    rwa [(hCoc.2.2.1 i j k z hov_ij hov_jk).2.1] at h1'
  rw [(heq_on_δ' j k y hy_in_kj).1, (heq_on_δ' i j w hw_in).1, (heq_on_δ' i k y hy_in_ki).1]
  have hsum_jk := (heq_on_δ' j k y hy_in_kj).2.hasSum
  have hsum_ij := (heq_on_δ' i j w hw_in).2.hasSum.mul_left (k5Multiplier j k w)
  have hsum_ik := (heq_on_δ' i k y hy_in_ki).2.hasSum
  have hsum_lhs := (hsum_jk.add hsum_ij).sub hsum_ik
  have hq_3_r : (z 2, z 4) ∈ p1p1Overlap3 r i.swap j.swap k.swap :=
    ⟨⟨hz_ij.2.1.1, fun hc => hc.elim hz_ij.2.1.2 hz_ik.2.1.2⟩,
     ⟨hz_ij.2.2.1, fun hc => hc.elim hz_ij.2.2.2 hz_ik.2.2.2⟩⟩
  have hq_3_R : (z 2, z 4) ∈ p1p1Overlap3 R₀ i.swap j.swap k.swap :=
    p59_p1p1Overlap3_mono hr0 (hrs.trans hsR).le hq_3_r
  have hcut_n : ‖ft13CutPoint i.swap z‖ < ρ :=
    (hFN.1 hδ'' hr.le i.swap z hz_ij.1).trans_lt hcut_lt_ρ
  have hterm_cob : ∀ n : ℕ,
      ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) j k y +
        k5Multiplier j k w *
          ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w -
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i k y =
      k5Multiplier i k z *
        eval (ft13CutPoint i.swap z) (ft13NormalPart (n + 3) h i.swap j.swap k.swap (z 2, z 4)) := by
    intro n
    have hprops := p59_normalPart_props hR₀ hρ hρδ hM hd hb (n + 3)
    have hcoc' := p59_normalPart_cocycle hδ hR₀ hd hc (n + 3)
    have hspec := hDeg.1 (n + 2) r s R₀ hr hrs hsR (ft13NormalPart (n + 3) h)
      hprops.1 hcoc' (fun a b d q _ => p59_normalPart_hom (n + 3) h a b d q) hprops.2.2
    exact p59_readBack_coboundary (fun σ τ q hq => (hspec.1 σ τ q hq).2) hspec.2
      hov_ij hov_ik hov_jk hz_ij.2 hz_ik.2 hz_jk.2
  have hsum_all := p59_normalPart_hasSum hR₀ hρ hρδ hM hd hb i.swap j.swap k.swap hq_3_R hcut_n
  have hpref : ∑ m ∈ Finset.range 3,
      eval (ft13CutPoint i.swap z) (ft13NormalPart m h i.swap j.swap k.swap (z 2, z 4)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [p59_normalPart_vanish_low hδ hR₀ hM hd hb hcub i.swap j.swap k.swap hq_3_R
        (Finset.mem_range.mp hm), map_zero]
  have hsum_shift : HasSum (fun n : ℕ =>
      eval (ft13CutPoint i.swap z) (ft13NormalPart (n + 3) h i.swap j.swap k.swap (z 2, z 4)))
      (ft13SourceDefect h i.swap j.swap k.swap (z 2, z 4) (ft13CutPoint i.swap z)) := by
    simpa [hpref] using (hasSum_nat_add_iff' 3).mpr hsum_all
  have hsum_rhs := hsum_shift.mul_left (k5Multiplier i k z)
  have hrhs_val : k5Multiplier i k z *
      ft13SourceDefect h i.swap j.swap k.swap (z 2, z 4) (ft13CutPoint i.swap z) = h i j k y := by
    unfold ft13SourceDefect
    simp only [Prod.swap_swap, hFN.2.1]
    rw [← mul_assoc, mul_inv_cancel₀ (hFN.2.2.2.2.2.2.2.2.2.2.2.1 hov_ik), one_mul]
  rw [hrhs_val] at hsum_rhs
  exact (hsum_lhs.congr_fun fun n => (hterm_cob n).symm).unique hsum_rhs

private theorem p59_repairOp_spec
    [P59RepHyp T_5_contact_repair_polynomial_first_spec]
    [P59RepHyp T_5_contact_repair_polynomial_second_spec]
    [P59RepHyp T_5_flat_charts_cocycle]
    [P59RepHyp T_5_ft13_flat_normal_v1]
    [P59RepHyp T_5_ft13_repair_degree_bounds_v1]
    [P59RepHyp T_5_ft13_repair_series_v1]
    [P59RepHyp T_holo_osgood]
    [P59RepHyp T_holo_series_differentiable] :
    FT13RepairOpSpec ft13RepairSubspace p59RepairOp := by
  refine ⟨fun _ h => h, ?_⟩
  intro h R_cap hR_cap ⟨R₀, δ₀, hR₀, hδ₀, hcub₀⟩
  obtain ⟨R₁, δ₁, M, hR₁, hδ₁, hM, hd₁, hb₁, hc₁⟩ := h.2
  let R_in := min (min R₁ R₀) R_cap
  have hR_in1 : 1 < R_in := lt_min (lt_min hR₁ hR₀) hR_cap
  have hR_in0 : 0 < R_in := zero_lt_one.trans hR_in1
  have hR_in_le1 : R_in ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR_in_le0 : R_in ≤ R₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hR_in_le_cap : R_in ≤ R_cap := min_le_right _ _
  let s_in := (1 + R_in) / 2
  let r_in := (1 + s_in) / 2
  have hr_in1 : 1 < r_in := by dsimp [r_in, s_in]; linarith
  have hrs_in : r_in < s_in := by dsimp [r_in, s_in]; linarith
  have hs_inR : s_in < R_in := by dsimp [s_in]; linarith
  let δ_in := min δ₁ δ₀
  have hδ_in : 0 < δ_in := lt_min hδ₁ hδ₀
  have hd_in : ∀ i j k, DifferentiableOn ℂ (h.1 i j k) (ft13TripleTube δ_in R_in i j k) :=
    fun i j k => (hd₁ i j k).mono (p59_tripleTube_mono (min_le_left _ _) hR_in0 hR_in_le1 i j k)
  have hb_in : ∀ i j k, ∀ w ∈ ft13TripleTube δ_in R_in i j k, ‖h.1 i j k w‖ ≤ M :=
    fun i j k w hw => hb₁ i j k w (p59_tripleTube_mono (min_le_left _ _) hR_in0 hR_in_le1 i j k hw)
  have hc_in : ft13IsK5CocycleOn δ_in R_in h.1 :=
    hSer.2.2.2.2.2.2.2.2.2.1 (min_le_left _ _) hR_in0 hR_in_le1 hc₁
  have hcub_in : ∀ i j k, h.1 i j k ∈ k5CubicGauge (ft13TripleTube δ_in R_in i j k) := by
    intro i j k x hx
    obtain ⟨W, hW_open, hxW, _, hgen⟩ :=
      hcub₀ i j k x (p59_tripleTube_mono (min_le_right _ _) hR_in0 hR_in_le0 i j k hx)
    refine ⟨W ∩ ft13TripleTube δ_in R_in i j k,
      hW_open.inter (hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 δ_in R_in i j k),
      ⟨hxW, hx⟩, Set.inter_subset_right, ?_⟩
    have hmono : ∀ (m : ℕ) (f : P9Pt → ℂ),
        f ∈ k5GenIdeal k5NormalIdx W m →
        f ∈ k5GenIdeal k5NormalIdx (W ∩ ft13TripleTube δ_in R_in i j k) m := by
      intro m; induction m with
      | zero => intro f hf y hy; exact hf y hy.1
      | succ m ih =>
        intro f ⟨g, hg, heq⟩
        exact ⟨g, fun a ha => ih (g a) (hg a ha), heq.mono Set.inter_subset_left⟩
    exact hmono 3 _ hgen
  obtain ⟨δ'', _, hδ'', _, _, hunif⟩ := p59_repairOp_uniform hr_in1 hrs_in hs_inR hδ_in
  obtain ⟨hana, hcg, hcob⟩ := (hunif hM hd_in hb_in hc_in h.2).2 hcub_in
  exact ⟨r_in, δ'', hr_in1, (hrs_in.trans hs_inR).trans_le hR_in_le_cap, hδ'',
    fun i j => hSer.1 δ'' r_in i j,
    fun i j => hSer.2.1 hr_in1 i j,
    hana, hcg, hcob⟩

@[expose] public section

theorem S_5_9_family_repair_op_v1_v1
    (h_first : T_5_contact_repair_polynomial_first_spec)
    (h_second : T_5_contact_repair_polynomial_second_spec)
    (h_coc : T_5_flat_charts_cocycle)
    (h_fn : T_5_ft13_flat_normal_v1)
    (h_deg : T_5_ft13_repair_degree_bounds_v1)
    (h_ser : T_5_ft13_repair_series_v1)
    (h_fp : T_5_ft14_fixed_presentation_v1)
    (h_pderiv : T_5_poly_pderiv_hom)
    (h_flat : T_6_fixed_flat_presentation)
    (h_c1 : T_c_1_fixed_lift)
    (h_osgood : T_holo_osgood)
    (h_series : T_holo_series_differentiable) :
    T_5_9_family_repair_op_v1 := by
  have : P59RepHyp T_5_contact_repair_polynomial_first_spec := ⟨h_first⟩
  have : P59RepHyp T_5_contact_repair_polynomial_second_spec := ⟨h_second⟩
  have : P59RepHyp T_5_flat_charts_cocycle := ⟨h_coc⟩
  have : P59RepHyp T_5_ft13_flat_normal_v1 := ⟨h_fn⟩
  have : P59RepHyp T_5_ft13_repair_degree_bounds_v1 := ⟨h_deg⟩
  have : P59RepHyp T_5_ft13_repair_series_v1 := ⟨h_ser⟩
  have : P59RepHyp T_5_ft14_fixed_presentation_v1 := ⟨h_fp⟩
  have : P59RepHyp T_holo_osgood := ⟨h_osgood⟩
  have : P59RepHyp T_holo_series_differentiable := ⟨h_series⟩
  let baseP : GenerationPresentation :=
    ft12WithRepair (fixedFlatGenerationPresentation (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0))
      ft13RepairSubspace p59RepairOp
  let P : GenerationPresentation := appendixCGuardedC1Presentation baseP h_pderiv 3
  have hGenBase : IsGenerationPresentation baseP :=
    h_fp.2.2.2.2.2.2.1 (h_flat.1 _ _) ft13RepairSubspace p59RepairOp
  have hGen : IsGenerationPresentation P := hGenBase
  have hRep : P.repair = ft12ExtendRepair ft13RepairSubspace p59RepairOp := rfl
  have hRepLin := h_fp.2.2.2.2.2.1
    (fixedFlatGenerationPresentation (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0))
    ft13RepairSubspace p59RepairOp
  have hRep0 : P.repair 0 = 0 := hRepLin.1
  have hLiftEq : ∀ lower : C1HomogeneousPartial,
      P.liftCorrection = (appendixCGuardedC1Presentation P lower 3).liftCorrection :=
    fun _ => rfl
  have hLift0 : ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0 :=
    fun m _ => (h_c1 h_pderiv).2.2.1 baseP 3 m
  have hCoch : IsFixedSec5CochainOperations P :=
    (h_c1 h_pderiv).2.2.2.2.2 baseP hGenBase 3 2 1 (by norm_num) (by norm_num) (by norm_num)
      hRepLin.1 hRepLin.2
  have hSpec : FT13RepairOpSpec ft13RepairSubspace p59RepairOp := p59_repairOp_spec
  refine ⟨P, hGen, hCoch, hRep0, hLiftEq, hLift0,
    ⟨ft13RepairSubspace, p59RepairOp, hSpec, hRep⟩, ?_⟩
  intro r s R₀ δ hr hrs hsR hδ
  obtain ⟨δ'', C_bd, hδ'', hδ''_le, hC_bd, hunif⟩ := p59_repairOp_uniform hr hrs hsR hδ
  refine ⟨δ'', C_bd, hδ'', hδ''_le, hC_bd, ?_⟩
  intro M hM h hd hb hc
  have hh : h ∈ ft13RepairSubspace := ⟨R₀, δ, M, (hr.trans hrs).trans hsR, hδ, hM, hd, hb, hc⟩
  have hrep_eq : P.repair h = p59RepairOp ⟨h, hh⟩ := by
    rw [hRep]
    exact h_fp.2.2.2.2.1 ft13RepairSubspace p59RepairOp h hh
  simpa only [hrep_eq] using hunif hM hd hb hc hh

end

end ProjectiveTwistorEinsteinGerms.Cards

end
