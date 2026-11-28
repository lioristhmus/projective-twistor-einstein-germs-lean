module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_degree_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_kernel_repair_from_defect
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_contact_chart_primitive_integral
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set MeasureTheory
open scoped Interval

private class FT13RepairDegHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_contact_kernel_repair_from_defect [FT13RepairDegHyp T_5_contact_kernel_repair_from_defect] : T_5_contact_kernel_repair_from_defect := FT13RepairDegHyp.out
private abbrev C_c_1_contact_chart_primitive_integral [FT13RepairDegHyp T_c_1_contact_chart_primitive_integral] : T_c_1_contact_chart_primitive_integral := FT13RepairDegHyp.out

private theorem ft13_repairDegree_spec [FT13RepairDegHyp T_5_contact_kernel_repair_from_defect] (n : ℕ) (r s R : ℝ) (h1 : 1 < r) (h2 : r < s) (h3 : s < R)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (hco : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (hcoc : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (hhom : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n + 1))
    (hray : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) :
    (∀ i j z, z ∈ p1p1Overlap r i j →
      ft13RepairDegree n r s D i j z ∈ d5Hom (n + 1) ∧
        contactPolynomialSymbol n i z (ft13RepairDegree n r s D i j z) = 0) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 r i j k →
      p1p1Mult 1 1 i j z • ft13RepairDegree n r s D j k (p1p1Coord i j z) -
        ft13RepairDegree n r s D i k z + ft13RepairDegree n r s D i j z = D i j k z :=
  C_5_contact_kernel_repair_from_defect n r s R h1 h2 h3 D hco hcoc hhom hray

private theorem ft13_laurentNorth_combine (r : ℝ) (F G : ℂ → ℂ) (ζ c : ℂ)
    (hF : CircleIntegrable (fun w => (w - ζ)⁻¹ * F w) 0 r)
    (hG : CircleIntegrable (fun w => (w - ζ)⁻¹ * G w) 0 r) :
    p1LaurentNorth r (fun w => c * F w + G w) ζ = c * p1LaurentNorth r F ζ + p1LaurentNorth r G ζ := by
  have hF' : CircleIntegrable (fun w => c * ((w - ζ)⁻¹ * F w)) 0 r := hF.const_smul (a := c)
  have e : (fun w : ℂ => (w - ζ)⁻¹ * (c * F w + G w)) =
      fun w => c * ((w - ζ)⁻¹ * F w) + (w - ζ)⁻¹ * G w := by
    funext w
    ring
  simp only [p1LaurentNorth]
  rw [e, circleIntegral.integral_add hF' hG, circleIntegral.integral_const_mul]
  ring

private theorem ft13_laurentSouth_combine (r : ℝ) (F G : ℂ → ℂ) (ξ c : ℂ)
    (hF : CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * F w) 0 r⁻¹)
    (hG : CircleIntegrable (fun w => (1 - w * ξ)⁻¹ * G w) 0 r⁻¹) :
    p1LaurentSouth r (fun w => c * F w + G w) ξ = c * p1LaurentSouth r F ξ + p1LaurentSouth r G ξ := by
  have hF' : CircleIntegrable (fun w => c * ((1 - w * ξ)⁻¹ * F w)) 0 r⁻¹ := hF.const_smul (a := c)
  have e : (fun w : ℂ => (1 - w * ξ)⁻¹ * (c * F w + G w)) =
      fun w => c * ((1 - w * ξ)⁻¹ * F w) + (1 - w * ξ)⁻¹ * G w := by
    funext w
    ring
  simp only [p1LaurentSouth]
  rw [e, circleIntegral.integral_add hF' hG, circleIntegral.integral_const_mul]
  ring

private theorem circleIntegral_zero (r : ℝ) :
    circleIntegral (fun _ : ℂ => (0 : ℂ)) 0 r = 0 := by
  have h : (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) * (0 : ℂ) := by
    funext _
    ring
  rw [h, circleIntegral.integral_const_mul, zero_mul]


private theorem p1LaurentNorth_zero (r : ℝ) (ζ : ℂ) :
    p1LaurentNorth r (fun _ => 0) ζ = 0 := by
  simp only [p1LaurentNorth, mul_zero, circleIntegral_zero, neg_zero]


private theorem p1LaurentSouth_zero (r : ℝ) (ξ : ℂ) :
    p1LaurentSouth r (fun _ => 0) ξ = 0 := by
  simp only [p1LaurentSouth, mul_zero, circleIntegral_zero]


private theorem contactRepairNativeEdges_zero (r : ℝ) (i j : P1P1Chart) (p : ℂ × ℂ) :
    contactRepairNativeEdges r (fun _ _ _ _ => 0) i j p = 0 := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    simp [contactRepairNativeEdges, p1LaurentNorth_zero, p1LaurentSouth_zero]


private theorem contactRepairContourCochain_zero (r : ℝ) (i j : P1P1Chart) (p : ℂ × ℂ) :
    contactRepairContourCochain r (fun _ _ _ _ => 0) i j p = 0 := by
  simp [contactRepairContourCochain, contactRepairNativeEdges_zero, p1p1Read]


private theorem contactRepairPolynomialFirst_zero (m : ℕ) (s : ℝ) :
    contactRepairPolynomialFirst m s 0 = 0 := by
  funext i j z
  change ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
    monomial e (contactRepairContourCochain s (fun _ _ _ _ => (0 : D5Poly).coeff e) i j z) = 0
  simp [contactRepairContourCochain_zero]


private theorem contactRepairFactor1_zero (k : ℤ) (r : ℝ) (σ : P1P1Chart) (t : ℂ) (p : ℂ × ℂ) :
    contactRepairFactor1 (E := ℂ) k r (fun _ _ _ _ => (0 : ℂ)) σ t p = 0 := by
  cases h : σ.1 <;> simp [contactRepairFactor1, h, p1LaurentNorth_zero, p1LaurentSouth_zero]


private theorem contactRepairFactor2_zero (k : ℤ) (r : ℝ) (σ : P1P1Chart) (t : ℂ) (p : ℂ × ℂ) :
    contactRepairFactor2 (E := ℂ) k r (fun _ _ _ _ => (0 : ℂ)) σ t p = 0 := by
  cases h : σ.2 <;> simp [contactRepairFactor2, h, p1LaurentNorth_zero, p1LaurentSouth_zero]


private theorem contactRepairLinePrimitive_zero (a b : ℤ) (R r : ℝ) (σ : P1P1Chart) (t : ℂ)
    (p : ℂ × ℂ) :
    contactRepairLinePrimitive (E := ℂ) a b R r (fun _ _ _ _ => (0 : ℂ)) σ t p = 0 := by
  let z0 : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ := fun _ _ _ _ => 0
  have hf : contactRepairFactor1 a ((r + R) / 2) z0 = fun _ _ _ => 0 := by
    funext s u q
    exact contactRepairFactor1_zero a ((r + R) / 2) s u q
  have hv : (fun i j u q => z0 i j u q - p1p1CechDelta0 a b
      (fun l => contactRepairFactor1 a ((r + R) / 2) z0 l u) i j q) = z0 := by
    funext i j u q
    simp [z0, hf, p1p1CechDelta0, p1p1Read]
  change contactRepairFactor1 a ((r + R) / 2) z0 σ t p +
      contactRepairFactor2 b ((r + (r + R) / 2) / 2)
        (fun i j u q => z0 i j u q - p1p1CechDelta0 a b
          (fun l => contactRepairFactor1 a ((r + R) / 2) z0 l u) i j q) σ t p = 0
  rw [hv, hf, contactRepairFactor2_zero, add_zero]


private theorem contactRepairPolynomialSecond_zero (n : ℕ) (s r : ℝ) :
    contactRepairPolynomialSecond n s r 0 = 0 := by
  funext i z
  change ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) n).toFinset,
    monomial e (contactRepairLinePrimitive 2 2 s r
      (fun a b (_ : ℂ) p => (contactPolynomialSymbol n a p 0).coeff e) i 0 z) = 0
  have hsym : ∀ a p, contactPolynomialSymbol n a p 0 = 0 := by
    intro a p
    simp [contactPolynomialSymbol]
  simp [hsym, contactRepairLinePrimitive_zero]


private theorem contactPolynomialLift_zero (n : ℕ) :
    contactPolynomialLift n 0 = 0 := by
  funext i z
  change c1FixedPrimitive n (wPivot i) (wNullFrame i z) (X (wPivot i)) 0 = 0
  simp [c1FixedPrimitive, wRayI2]

private theorem ft13_repairDegree_zero (n : ℕ) (r s : ℝ) :
    ft13RepairDegree n r s 0 = 0 := by
  funext i j z
  simp [ft13RepairDegree, contactRepairPolynomialFirst_zero,
    contactRepairPolynomialSecond_zero, contactPolynomialLift_zero]

private theorem norm_inv_two_pi_I :
    ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
    Complex.norm_of_nonneg Real.pi_pos.le, mul_one]


private theorem p1LaurentNorth_norm_le {r s M : ℝ} (hs : 0 < s) (hrs : r < s)
    {F : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ r) (hF : ∀ w : ℂ, ‖w‖ = s → ‖F w‖ ≤ M) :
    ‖p1LaurentNorth s F ζ‖ ≤ (s / (s - r)) * M := by
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) s, ‖(w - ζ)⁻¹ * F w‖ ≤ (s - r)⁻¹ * M := by
    intro w hw
    have hwn : ‖w‖ = s := mem_sphere_zero_iff_norm.mp hw
    have hdiff : s - r ≤ ‖w - ζ‖ := by
      have h1 : ‖w‖ - ‖ζ‖ ≤ ‖w - ζ‖ := norm_sub_norm_le w ζ
      linarith
    have hinv : ‖w - ζ‖⁻¹ ≤ (s - r)⁻¹ := inv_anti₀ hsr hdiff
    rw [norm_mul, norm_inv]
    exact mul_le_mul hinv (hF w hwn) (norm_nonneg _) (inv_nonneg.mpr hsr.le)
  have hci := circleIntegral.norm_integral_le_of_norm_le_const hs.le hint
  rw [p1LaurentNorth, norm_neg, norm_mul, norm_inv_two_pi_I]
  have hpi : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ (by positivity)
  calc (2 * Real.pi)⁻¹ * ‖circleIntegral (fun w : ℂ => (w - ζ)⁻¹ * F w) 0 s‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s * ((s - r)⁻¹ * M)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (s * (s - r)⁻¹ * M) := by ring
    _ = (s / (s - r)) * M := by rw [hpi, one_mul, div_eq_mul_inv]


private theorem p1LaurentSouth_norm_le {r s M : ℝ} (hs : 0 < s) (hrs : r < s)
    {F : ℂ → ℂ} {ξ : ℂ} (hξ : ‖ξ‖ ≤ r) (hF : ∀ w : ℂ, ‖w‖ = s⁻¹ → ‖F w‖ ≤ M) :
    ‖p1LaurentSouth s F ξ‖ ≤ (s - r)⁻¹ * M := by
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hpos : 0 < (s - r) / s := div_pos hsr hs
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) s⁻¹, ‖(1 - w * ξ)⁻¹ * F w‖ ≤ (s / (s - r)) * M := by
    intro w hw
    have hwn : ‖w‖ = s⁻¹ := mem_sphere_zero_iff_norm.mp hw
    have hmul : ‖w * ξ‖ ≤ s⁻¹ * r := by
      rw [norm_mul, hwn]
      exact mul_le_mul_of_nonneg_left hξ (inv_nonneg.mpr hs.le)
    have hdiff : (s - r) / s ≤ ‖(1 : ℂ) - w * ξ‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖w * ξ‖ ≤ ‖(1 : ℂ) - w * ξ‖ := norm_sub_norm_le 1 (w * ξ)
      have h2 : (s - r) / s = 1 - s⁻¹ * r := by rw [sub_div, div_self hs.ne', div_eq_inv_mul]
      rw [norm_one] at h1
      linarith
    have hinv : ‖(1 : ℂ) - w * ξ‖⁻¹ ≤ s / (s - r) := by
      have h := inv_anti₀ hpos hdiff
      rwa [inv_div] at h
    rw [norm_mul, norm_inv]
    exact mul_le_mul hinv (hF w hwn) (norm_nonneg _) (by positivity)
  have hci := circleIntegral.norm_integral_le_of_norm_le_const (inv_nonneg.mpr hs.le) hint
  rw [p1LaurentSouth, norm_mul, norm_inv_two_pi_I]
  have hpi : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ (by positivity)
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  calc (2 * Real.pi)⁻¹ * ‖circleIntegral (fun w : ℂ => (1 - w * ξ)⁻¹ * F w) 0 s⁻¹‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s⁻¹ * ((s / (s - r)) * M)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * ((s⁻¹ * s) * ((s - r)⁻¹ * M)) := by
        rw [div_eq_mul_inv]; ring
    _ = (s - r)⁻¹ * M := by rw [hpi, hss, one_mul, one_mul]


private theorem inv_lt_inv_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := ha.trans hab
  rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hb ha]
  linarith


private theorem norm_inv_bounds {r : ℝ} (hr : 0 < r) {z : ℂ} (h1 : ‖z‖ < r) (h2 : r⁻¹ < ‖z‖) :
    r⁻¹ < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < r := by
  have hz0 : 0 < ‖z‖ := (inv_pos.mpr hr).trans h2
  have hmul : 1 < ‖z‖ * r := by
    have := mul_lt_mul_of_pos_right h2 hr
    rwa [inv_mul_cancel₀ hr.ne'] at this
  constructor
  · rw [norm_inv, inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hr hz0]
    linarith
  · rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz0]
    linarith


private theorem p1p1Overlap_swap {r : ℝ} (hr : 0 < r) {i j : P1P1Chart} {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap r i j) : p1p1Coord i j p ∈ p1p1Overlap r j i := by
  have factor : ∀ (a b : Bool) (z : ℂ), ‖z‖ < r ∧ (a ≠ b → r⁻¹ < ‖z‖) →
      ‖p1FactorCoord a b z‖ < r ∧ (b ≠ a → r⁻¹ < ‖p1FactorCoord a b z‖) := by
    intro a b z ⟨h1, h2⟩
    by_cases hab : a = b
    · subst hab
      simpa [p1FactorCoord] using h1
    · obtain ⟨hinv1, hinv2⟩ := norm_inv_bounds hr h1 (h2 hab)
      simp only [p1FactorCoord, hab, ↓reduceIte]
      exact ⟨hinv2, fun _ => hinv1⟩
  exact ⟨factor i.1 j.1 p.1 hp.1, factor i.2 j.2 p.2 hp.2⟩


private theorem p1p1Overlap_mono {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r') {i j : P1P1Chart}
    {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap r i j) : p ∈ p1p1Overlap r' i j := by
  have hinv : r'⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrr'
  exact ⟨⟨lt_of_lt_of_le hp.1.1 hrr', fun h => lt_of_le_of_lt hinv (hp.1.2 h)⟩,
    ⟨lt_of_lt_of_le hp.2.1 hrr', fun h => lt_of_le_of_lt hinv (hp.2.2 h)⟩⟩


private theorem p1p1Mult_one_norm_le {r : ℝ} (hr : 1 < r) {i j : P1P1Chart} {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap r i j) : ‖p1p1Mult 1 1 i j p‖ ≤ r ^ 2 := by
  have factor : ∀ (a b : Bool) (z : ℂ), ‖z‖ < r → ‖p1FactorMult 1 a b z‖ ≤ r := by
    intro a b z hz
    by_cases hab : a = b
    · simp only [p1FactorMult, hab, ↓reduceIte, norm_one]
      exact hr.le
    · simp only [p1FactorMult, hab, ↓reduceIte, zpow_one]
      exact hz.le
  rw [p1p1Mult, norm_mul, sq]
  exact mul_le_mul (factor i.1 j.1 p.1 hp.1.1) (factor i.2 j.2 p.2 hp.2.1) (norm_nonneg _)
    (zero_lt_one.trans hr).le

private theorem contactRepairNativeEdges_norm_le {r s R M : ℝ} (h1 : 1 < r) (h2 : r < s)
    (h3 : s < R) (hM : 0 ≤ M)
    {c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ}
    (hc : ∀ a b d z, z ∈ p1p1Overlap3 R a b d → ‖c a b d z‖ ≤ M)
    (i j : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r i j) :
    ‖contactRepairNativeEdges s c i j p‖ ≤ (r ^ 2 * (1 + 2 * (s / (s - r)))) * M := by
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hs0 : 0 < s := hr0.trans h2
  have hR0 : 0 < R := hs0.trans h3
  have hsr : 0 < s - r := sub_pos.mpr h2
  have hinv_rR : R⁻¹ < r⁻¹ := inv_lt_inv_pos hr0 (h2.trans h3)
  have hinv_sR : R⁻¹ < s⁻¹ := inv_lt_inv_pos hs0 h3
  have hinv_s1 : s⁻¹ < 1 := by
    rw [inv_eq_one_div, div_lt_one hs0]
    exact h1.trans h2
  have hinv_R1 : R⁻¹ < 1 := by
    rw [inv_eq_one_div, div_lt_one hR0]
    exact (h1.trans h2).trans h3
  let F := fun x w =>
    c contactRepairNN contactRepairNS contactRepairSS (x, w) -
      c contactRepairNN contactRepairSN contactRepairSS (x, w)
  have hF_ann : ∀ x w : ℂ, r⁻¹ < ‖x‖ → ‖x‖ < r → R⁻¹ < ‖w‖ → ‖w‖ < R → ‖F x w‖ ≤ 2 * M := by
    intro x w hx1 hx2 hw1 hw2
    have hm1 : (x, w) ∈ p1p1Overlap3 R contactRepairNN contactRepairNS contactRepairSS :=
      ⟨⟨hx2.trans (h2.trans h3), fun _ => hinv_rR.trans hx1⟩, ⟨hw2, fun _ => hw1⟩⟩
    have hm2 : (x, w) ∈ p1p1Overlap3 R contactRepairNN contactRepairSN contactRepairSS :=
      ⟨⟨hx2.trans (h2.trans h3), fun _ => hinv_rR.trans hx1⟩, ⟨hw2, fun _ => hw1⟩⟩
    calc ‖F x w‖
        ≤ ‖c contactRepairNN contactRepairNS contactRepairSS (x, w)‖ +
            ‖c contactRepairNN contactRepairSN contactRepairSS (x, w)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hc _ _ _ _ hm1) (hc _ _ _ _ hm2)
      _ = 2 * M := by ring
  have hN : ∀ x y : ℂ, r⁻¹ < ‖x‖ → ‖x‖ < r → ‖y‖ < r →
      ‖p1LaurentNorth s (F x) y‖ ≤ (s / (s - r)) * (2 * M) := by
    intro x y hx1 hx2 hy
    exact p1LaurentNorth_norm_le hs0 h2 hy.le fun w hw =>
      hF_ann x w hx1 hx2 (by rw [hw]; exact hinv_R1.trans (h1.trans h2)) (by rw [hw]; exact h3)
  have hS : ∀ x y : ℂ, r⁻¹ < ‖x‖ → ‖x‖ < r → ‖y‖ < r →
      ‖p1LaurentSouth s (F x) y‖ ≤ (s - r)⁻¹ * (2 * M) := by
    intro x y hx1 hx2 hy
    exact p1LaurentSouth_norm_le hs0 h2 hy.le fun w hw =>
      hF_ann x w hx1 hx2 (by rw [hw]; exact hinv_sR)
        (by rw [hw]; exact hinv_s1.trans ((h1.trans h2).trans h3))
  have hKN : 0 ≤ s / (s - r) := div_nonneg hs0.le hsr.le
  have hr_le_r2 : r ≤ r ^ 2 := by nlinarith
  have h1_le_r2 : 1 ≤ r ^ 2 := by nlinarith
  have hKS_le_KN : (s - r)⁻¹ ≤ s / (s - r) := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hsr.le) (h1.trans h2).le
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂
  all_goals dsimp only [contactRepairNativeEdges]
  all_goals try (rw [norm_zero]; exact mul_nonneg (mul_nonneg (sq_nonneg r) (by linarith)) hM)
  · -- (false, false), (true, false)
    have hx1 : r⁻¹ < ‖p.1‖ := hp.1.2 (by decide)
    have hbd := hN p.1 p.2 hx1 hp.1.1 hp.2.1
    calc ‖p1LaurentNorth s (F p.1) p.2‖
        ≤ (s / (s - r)) * (2 * M) := hbd
      _ = (1 * (2 * (s / (s - r)))) * M := by ring
      _ ≤ (r ^ 2 * (1 + 2 * (s / (s - r)))) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1_le_r2 (by linarith) (by linarith) (sq_nonneg r)) hM
  · -- (false, false), (true, true)
    have hx1 : r⁻¹ < ‖p.1‖ := hp.1.2 (by decide)
    have hy1 : r⁻¹ < ‖p.2‖ := hp.2.2 (by decide)
    have hbd := hN p.1 p.2 hx1 hp.1.1 hp.2.1
    have hm : p ∈ p1p1Overlap3 R contactRepairNN contactRepairSN contactRepairSS :=
      ⟨⟨hp.1.1.trans (h2.trans h3), fun _ => hinv_rR.trans hx1⟩,
       ⟨hp.2.1.trans (h2.trans h3), fun _ => hinv_rR.trans hy1⟩⟩
    calc ‖p1LaurentNorth s (F p.1) p.2 -
            c contactRepairNN contactRepairSN contactRepairSS p‖
        ≤ ‖p1LaurentNorth s (F p.1) p.2‖ +
            ‖c contactRepairNN contactRepairSN contactRepairSS p‖ := norm_sub_le _ _
      _ ≤ (s / (s - r)) * (2 * M) + M := add_le_add hbd (hc _ _ _ _ hm)
      _ = (1 * (1 + 2 * (s / (s - r)))) * M := by ring
      _ ≤ (r ^ 2 * (1 + 2 * (s / (s - r)))) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1_le_r2 (by linarith)) hM
  · -- (false, true), (true, true)
    have hx1 : r⁻¹ < ‖p.1‖ := hp.1.2 (by decide)
    have hbd := hS p.1 p.2 hx1 hp.1.1 hp.2.1
    rw [norm_mul, norm_pow]
    have hp2 : ‖p.2‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp.2.1.le 2
    calc ‖p.2‖ ^ 2 * ‖p1LaurentSouth s (F p.1) p.2‖
        ≤ r ^ 2 * ((s - r)⁻¹ * (2 * M)) :=
          mul_le_mul hp2 hbd (norm_nonneg _) (sq_nonneg r)
      _ ≤ r ^ 2 * ((s / (s - r)) * (2 * M)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hKS_le_KN (by linarith)) (sq_nonneg r)
      _ = (r ^ 2 * (2 * (s / (s - r)))) * M := by ring
      _ ≤ (r ^ 2 * (1 + 2 * (s / (s - r)))) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)) hM
  · -- (true, false), (false, true)
    have hx1 : r⁻¹ < ‖p.1‖ := hp.1.2 (by decide)
    have hy1 : r⁻¹ < ‖p.2‖ := hp.2.2 (by decide)
    obtain ⟨hxi1, hxi2⟩ := norm_inv_bounds hr0 hp.1.1 hx1
    have hbd := hN p.1⁻¹ p.2 hxi1 hxi2 hp.2.1
    have hm : (p.1⁻¹, p.2) ∈ p1p1Overlap3 R contactRepairNN contactRepairSN contactRepairNS :=
      ⟨⟨hxi2.trans (h2.trans h3), fun _ => hinv_rR.trans hxi1⟩,
       ⟨hp.2.1.trans (h2.trans h3), fun _ => hinv_rR.trans hy1⟩⟩
    rw [norm_mul]
    have hsub : ‖c contactRepairNN contactRepairSN contactRepairNS (p.1⁻¹, p.2) -
        p1LaurentNorth s (F p.1⁻¹) p.2‖ ≤ M + (s / (s - r)) * (2 * M) :=
      (norm_sub_le _ _).trans (add_le_add (hc _ _ _ _ hm) hbd)
    calc ‖p.1‖ * ‖c contactRepairNN contactRepairSN contactRepairNS (p.1⁻¹, p.2) -
            p1LaurentNorth s (F p.1⁻¹) p.2‖
        ≤ r * (M + (s / (s - r)) * (2 * M)) :=
          mul_le_mul hp.1.1.le hsub (norm_nonneg _) hr0.le
      _ = (r * (1 + 2 * (s / (s - r)))) * M := by ring
      _ ≤ (r ^ 2 * (1 + 2 * (s / (s - r)))) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr_le_r2 (by linarith)) hM


private theorem contactRepairContourCochain_norm_le {r s R M : ℝ} (h1 : 1 < r) (h2 : r < s)
    (h3 : s < R) (hM : 0 ≤ M)
    {c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ}
    (hc : ∀ a b d z, z ∈ p1p1Overlap3 R a b d → ‖c a b d z‖ ≤ M)
    (i j : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r i j) :
    ‖contactRepairContourCochain s c i j p‖ ≤
      (2 + r ^ 2 * (r ^ 2 * (1 + 2 * (s / (s - r))))) * M := by
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hs0 : 0 < s := hr0.trans h2
  have hsr : 0 < s - r := sub_pos.mpr h2
  have hinv_rR : R⁻¹ < r⁻¹ := inv_lt_inv_pos hr0 (h2.trans h3)
  let Cnat := r ^ 2 * (1 + 2 * (s / (s - r)))
  have hKN : 0 ≤ s / (s - r) := div_nonneg hs0.le hsr.le
  have hCnat_nonneg : 0 ≤ Cnat := mul_nonneg (sq_nonneg r) (by linarith)
  have h1_le_r2 : 1 ≤ r ^ 2 := by nlinarith
  have hpiii : p ∈ p1p1Overlap3 R i i i :=
    ⟨⟨hp.1.1.trans (h2.trans h3), fun h => by rcases h with h | h <;> exact (h rfl).elim⟩,
     ⟨hp.2.1.trans (h2.trans h3), fun h => by rcases h with h | h <;> exact (h rfl).elim⟩⟩
  have hpiji : p ∈ p1p1Overlap3 R i j i :=
    ⟨⟨hp.1.1.trans (h2.trans h3), fun h => by
        rcases h with h | h
        · exact hinv_rR.trans (hp.1.2 h)
        · exact (h rfl).elim⟩,
     ⟨hp.2.1.trans (h2.trans h3), fun h => by
        rcases h with h | h
        · exact hinv_rR.trans (hp.2.2 h)
        · exact (h rfl).elim⟩⟩
  unfold contactRepairContourCochain
  split_ifs
  · have hcoef : 1 ≤ 2 + r ^ 2 * Cnat := by
      have : 0 ≤ r ^ 2 * Cnat := mul_nonneg (sq_nonneg r) hCnat_nonneg
      linarith
    calc ‖c i i i p‖ ≤ M := hc i i i p hpiii
      _ = 1 * M := (one_mul M).symm
      _ ≤ (2 + r ^ 2 * Cnat) * M := mul_le_mul_of_nonneg_right hcoef hM
  · have hcoef : Cnat ≤ 2 + r ^ 2 * Cnat := by
      have : Cnat ≤ r ^ 2 * Cnat := le_mul_of_one_le_left hCnat_nonneg h1_le_r2
      linarith
    calc ‖contactRepairNativeEdges s c i j p‖
        ≤ Cnat * M := contactRepairNativeEdges_norm_le h1 h2 h3 hM hc i j p hp
      _ ≤ (2 + r ^ 2 * Cnat) * M := mul_le_mul_of_nonneg_right hcoef hM
  · have hswap : p1p1Coord i j p ∈ p1p1Overlap r j i := p1p1Overlap_swap hr0 hp
    have hnat := contactRepairNativeEdges_norm_le h1 h2 h3 hM hc j i (p1p1Coord i j p) hswap
    have hmult := p1p1Mult_one_norm_le h1 hp
    have hread : ‖p1p1Read 1 1 i j (contactRepairNativeEdges s c j i) p‖ ≤
        r ^ 2 * (Cnat * M) := by
      rw [p1p1Read, norm_mul]
      exact mul_le_mul hmult hnat (norm_nonneg _) (sq_nonneg r)
    calc ‖c i j i p + c i i i p - p1p1Read 1 1 i j (contactRepairNativeEdges s c j i) p‖
        ≤ ‖c i j i p + c i i i p‖ +
            ‖p1p1Read 1 1 i j (contactRepairNativeEdges s c j i) p‖ := norm_sub_le _ _
      _ ≤ (‖c i j i p‖ + ‖c i i i p‖) + r ^ 2 * (Cnat * M) :=
          add_le_add (norm_add_le _ _) hread
      _ ≤ (M + M) + r ^ 2 * (Cnat * M) :=
          add_le_add (add_le_add (hc _ _ _ _ hpiji) (hc _ _ _ _ hpiii)) le_rfl
      _ = (2 + r ^ 2 * Cnat) * M := by ring

private theorem ft13_repairFirst_coeff_bound (r s R : ℝ) (h1 : 1 < r) (h2 : r < s) (h3 : s < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (M : ℝ),
        0 ≤ M →
        (∀ e i j k z, z ∈ p1p1Overlap3 R i j k → ‖(D i j k z).coeff e‖ ≤ M) →
        ∀ e i j z, z ∈ p1p1Overlap r i j →
          ‖(contactRepairPolynomialFirst m s D i j z).coeff e‖ ≤ C * M := by
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hs0 : 0 < s := hr0.trans h2
  have hsr : 0 < s - r := sub_pos.mpr h2
  have hKN : 0 ≤ s / (s - r) := div_nonneg hs0.le hsr.le
  have hC : 0 ≤ 2 + r ^ 2 * (r ^ 2 * (1 + 2 * (s / (s - r)))) :=
    add_nonneg (by norm_num) (mul_nonneg (sq_nonneg r) (mul_nonneg (sq_nonneg r) (by linarith)))
  refine ⟨2 + r ^ 2 * (r ^ 2 * (1 + 2 * (s / (s - r)))), hC, ?_⟩
  intro m D M hM hD e i j z hz
  classical
  let B := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hcoeff : (contactRepairPolynomialFirst m s D i j z).coeff e =
      if e ∈ B then contactRepairContourCochain s (fun a b c p => (D a b c p).coeff e) i j z
      else 0 := by
    simp [contactRepairPolynomialFirst, B, coeff_monomial]
  rw [hcoeff]
  split_ifs
  · exact contactRepairContourCochain_norm_le h1 h2 h3 hM (fun a b c p hp => hD e a b c p hp)
      i j z hz
  · rw [norm_zero]
    exact mul_nonneg hC hM

private theorem wRayD_apply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl


private theorem wNullFrame_norm_le {R : ℝ} (hR : 1 ≤ R) (i : P1P1Chart) (z : ℂ × ℂ)
    (hz1 : ‖z.1‖ ≤ R) (hz2 : ‖z.2‖ ≤ R) : ‖wNullFrame i z‖ ≤ R ^ 2 := by
  have spin (s : Bool) (w : ℂ) (a : Fin 2) (hw : ‖w‖ ≤ R) : ‖wSpin s w a‖ ≤ R := by
    unfold wSpin
    split
    · simpa only [norm_one] using hR
    · exact hw
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg R)).mpr
  intro a
  rw [wNullFrame, norm_mul, sq]
  exact mul_le_mul (spin _ _ _ hz1) (spin _ _ _ hz2) (norm_nonneg _) (zero_le_one.trans hR)


private theorem finsupp_degree_eq_sum (e : Index →₀ ℕ) : e.degree = ∑ α : Index, e α :=
  Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)


private theorem finsupp_apply_le_degree (e : Index →₀ ℕ) (α : Index) : e α ≤ e.degree := by
  rw [finsupp_degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)


private theorem contactPolynomialSymbol_coeff_norm_le {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (n : ℕ) (i : P1P1Chart) (z : ℂ × ℂ) (hz1 : ‖z.1‖ ≤ R) (hz2 : ‖z.2‖ ≤ R)
    (f : D5Poly) (hf : ∀ e', ‖f.coeff e'‖ ≤ M) (e : Index →₀ ℕ) (he : e.degree = n) :
    ‖(contactPolynomialSymbol n i z f).coeff e‖ ≤ 4 * R ^ 2 * M := by
  have hcoeff : (contactPolynomialSymbol n i z f).coeff e =
      ((n : ℂ) + 1)⁻¹ * ∑ α : Index, wNullFrame i z α *
        (f.coeff (e + Finsupp.single α 1) * (((e α : ℝ) + 1 : ℝ) : ℂ)) := by
    simp only [contactPolynomialSymbol, wRayD_apply, coeff_smul, coeff_sum, coeff_pderiv,
      smul_eq_mul]
    push_cast
    rfl
  have hk : ‖wNullFrame i z‖ ≤ R ^ 2 := wNullFrame_norm_le hR i z hz1 hz2
  have hn_norm : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [norm_inv, show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [hcoeff, norm_mul, hn_norm]
  have hterm : ∀ α : Index,
      ‖wNullFrame i z α * (f.coeff (e + Finsupp.single α 1) * (((e α : ℝ) + 1 : ℝ) : ℂ))‖ ≤
        R ^ 2 * (M * ((n : ℝ) + 1)) := by
    intro α
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hea : (e α : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : e α ≤ n := he ▸ finsupp_apply_le_degree e α
      exact_mod_cast Nat.add_le_add_right this 1
    have hka : ‖wNullFrame i z α‖ ≤ R ^ 2 := (norm_le_pi_norm _ α).trans hk
    have hm2 : ‖f.coeff (e + Finsupp.single α 1)‖ * ((e α : ℝ) + 1) ≤ M * ((n : ℝ) + 1) :=
      mul_le_mul (hf _) hea (by positivity) hM
    exact mul_le_mul hka hm2 (by positivity) (by positivity)
  have hsum : ‖∑ α : Index, wNullFrame i z α *
      (f.coeff (e + Finsupp.single α 1) * (((e α : ℝ) + 1 : ℝ) : ℂ))‖ ≤
      4 * (R ^ 2 * (M * ((n : ℝ) + 1))) := by
    apply (norm_sum_le _ _).trans
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset Index)) (fun α _ => hterm α)
    have hcard : (Finset.univ : Finset Index).card = 4 := by decide
    simpa [Finset.sum_const, hcard, nsmul_eq_mul] using hle
  calc ((n : ℝ) + 1)⁻¹ * ‖∑ α : Index, wNullFrame i z α *
          (f.coeff (e + Finsupp.single α 1) * (((e α : ℝ) + 1 : ℝ) : ℂ))‖
      ≤ ((n : ℝ) + 1)⁻¹ * (4 * (R ^ 2 * (M * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * R ^ 2 * M := by
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn0]


private theorem contactRepairLinePrimitive_norm_le {r r_mid s M : ℝ} (h1 : 1 < r) (h2 : r < s)
    (hm : (r + s) / 2 < r_mid) (hM : 0 ≤ M)
    {c : P1P1Chart → P1P1Chart → ℂ → ℂ × ℂ → ℂ}
    (hc : ∀ i j p, p ∈ p1p1Overlap r_mid i j → ‖c i j 0 p‖ ≤ M) :
    let r₁ := (r + s) / 2
    let r₂ := (r + r₁) / 2
    let Cf := r₁ * r ^ 3 * (r₁ - r)⁻¹
    let Cg := r₂ * r ^ 3 * (r₂ - r)⁻¹
    ∀ σ p, p ∈ p1p1ChartDomain r →
      ‖contactRepairLinePrimitive 2 2 s r c σ 0 p‖ ≤
        (Cf + Cg * (1 + (r₂ ^ 2 + 1) * Cf)) * M := by
  intro r₁ r₂ Cf Cg σ p hp
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hr_r₂ : r < r₂ := by dsimp [r₂, r₁]; linarith
  have hr₂_r₁ : r₂ < r₁ := by dsimp [r₂, r₁]; linarith
  have hr₁_rm : r₁ < r_mid := hm
  have hr₁_pos : 0 < r₁ := hr0.trans (hr_r₂.trans hr₂_r₁)
  have hr₂_pos : 0 < r₂ := hr0.trans hr_r₂
  have hrm_pos : 0 < r_mid := hr₁_pos.trans hr₁_rm
  have h1_r₁ : 1 < r₁ := h1.trans (hr_r₂.trans hr₂_r₁)
  have h1_r₂ : 1 < r₂ := h1.trans hr_r₂
  have h1_rm : 1 < r_mid := h1_r₁.trans hr₁_rm
  have hr₁_sub : 0 < r₁ - r := sub_pos.mpr (hr_r₂.trans hr₂_r₁)
  have hr₂_sub : 0 < r₂ - r := sub_pos.mpr hr_r₂
  have hinv_r₁_rm : r_mid⁻¹ < r₁⁻¹ := inv_lt_inv_pos hr₁_pos hr₁_rm
  have hinv_r₂_rm : r_mid⁻¹ < r₂⁻¹ := inv_lt_inv_pos hr₂_pos (hr₂_r₁.trans hr₁_rm)
  have hinv_rm1 : r_mid⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hrm_pos]; exact h1_rm
  have hinv_r₁_1 : r₁⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hr₁_pos]; exact h1_r₁
  have hinv_r₂_1 : r₂⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hr₂_pos]; exact h1_r₂
  have h1_r3 : 1 ≤ r ^ 3 := by nlinarith [sq_nonneg r]
  have hCf_pos : 0 ≤ Cf := by dsimp [Cf]; positivity
  have hCg_pos : 0 ≤ Cg := by dsimp [Cg]; positivity
  let f := contactRepairFactor1 2 r₁ c
  have hf_bound : ∀ τ : P1P1Chart, ∀ q : ℂ × ℂ, ‖q.1‖ ≤ r → ‖q.2‖ < r_mid →
      ‖f τ 0 q‖ ≤ Cf * M := by
    intro τ q hq1 hq2
    have hc_on : ∀ w : ℂ, r_mid⁻¹ < ‖w‖ → ‖w‖ < r_mid →
        ‖c (false, τ.2) (true, τ.2) 0 (w, q.2)‖ ≤ M := by
      intro w hw1 hw2
      exact hc (false, τ.2) (true, τ.2) (w, q.2)
        ⟨⟨hw2, fun _ => hw1⟩, ⟨hq2, fun h => (h rfl).elim⟩⟩
    dsimp only [f, contactRepairFactor1]
    split_ifs
    · have hS := p1LaurentSouth_norm_le hr₁_pos (hr_r₂.trans hr₂_r₁) hq1 fun w hw =>
        hc_on w (by rw [hw]; exact hinv_r₁_rm) (by rw [hw]; exact hinv_r₁_1.trans h1_rm)
      have hexp : ((2 : ℤ) + 1).toNat = 3 := by decide
      rw [hexp, norm_mul, norm_pow]
      have hq1_3 : ‖q.1‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hq1 3
      calc ‖q.1‖ ^ 3 * ‖p1LaurentSouth r₁ (fun w => c (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1‖
          ≤ r ^ 3 * ((r₁ - r)⁻¹ * M) := mul_le_mul hq1_3 hS (norm_nonneg _) (by positivity)
        _ = 1 * (r ^ 3 * (r₁ - r)⁻¹ * M) := by ring
        _ ≤ r₁ * (r ^ 3 * (r₁ - r)⁻¹ * M) :=
            mul_le_mul_of_nonneg_right h1_r₁.le (by positivity)
        _ = Cf * M := by dsimp [Cf]; ring
    · have hN := p1LaurentNorth_norm_le hr₁_pos (hr_r₂.trans hr₂_r₁) hq1 fun w hw =>
        hc_on w (by rw [hw]; exact hinv_rm1.trans h1_r₁) (by rw [hw]; exact hr₁_rm)
      calc ‖p1LaurentNorth r₁ (fun w => c (false, τ.2) (true, τ.2) 0 (w, q.2)) q.1‖
          ≤ (r₁ / (r₁ - r)) * M := hN
        _ = 1 * (r₁ * (r₁ - r)⁻¹ * M) := by rw [div_eq_mul_inv]; ring
        _ ≤ r ^ 3 * (r₁ * (r₁ - r)⁻¹ * M) :=
            mul_le_mul_of_nonneg_right h1_r3 (by positivity)
        _ = Cf * M := by dsimp [Cf]; ring
  let v := fun i j t q => c i j t q - p1p1CechDelta0 2 2 (fun l => f l t) i j q
  let Mv := (1 + (r₂ ^ 2 + 1) * Cf) * M
  have hMv : 0 ≤ Mv := by dsimp [Mv]; positivity
  have hv_bound : ∀ w : ℂ, ‖w‖ = r₂ ∨ ‖w‖ = r₂⁻¹ →
      ‖v (σ.1, false) (σ.1, true) 0 (p.1, w)‖ ≤ Mv := by
    intro w hw
    have hw_lo : r_mid⁻¹ < ‖w‖ := by
      rcases hw with hw | hw <;> rw [hw]
      · exact hinv_rm1.trans h1_r₂
      · exact hinv_r₂_rm
    have hw_hi : ‖w‖ ≤ r₂ := by
      rcases hw with hw | hw
      · exact hw.le
      · rw [hw]; exact (hinv_r₂_1.trans h1_r₂).le
    have hwinv_hi : ‖w⁻¹‖ ≤ r₂ := by
      rw [norm_inv]
      rcases hw with hw | hw
      · rw [hw]; exact (hinv_r₂_1.trans h1_r₂).le
      · exact le_of_eq (by rw [hw, inv_inv])
    have hc_bd : ‖c (σ.1, false) (σ.1, true) 0 (p.1, w)‖ ≤ M :=
      hc (σ.1, false) (σ.1, true) (p.1, w)
        ⟨⟨hp.1.1.trans ((hr_r₂.trans hr₂_r₁).trans hr₁_rm), fun h => (h rfl).elim⟩,
         ⟨lt_of_le_of_lt hw_hi (hr₂_r₁.trans hr₁_rm), fun _ => hw_lo⟩⟩
    have hf1 : ‖f (σ.1, false) 0 (p.1, w)‖ ≤ Cf * M :=
      hf_bound (σ.1, false) (p.1, w) hp.1.1.le (lt_of_le_of_lt hw_hi (hr₂_r₁.trans hr₁_rm))
    have hf2 : ‖f (σ.1, true) 0 (p.1, w⁻¹)‖ ≤ Cf * M :=
      hf_bound (σ.1, true) (p.1, w⁻¹) hp.1.1.le (lt_of_le_of_lt hwinv_hi (hr₂_r₁.trans hr₁_rm))
    have hmult : ‖p1p1Mult 2 2 (σ.1, false) (σ.1, true) (p.1, w)‖ ≤ r₂ ^ 2 := by
      simp only [p1p1Mult, p1FactorMult, ↓reduceIte, Bool.false_eq_true, one_mul, zpow_two,
        norm_mul]
      rw [sq]
      exact mul_le_mul hw_hi hw_hi (norm_nonneg _) hr₂_pos.le
    have hcoord : p1p1Coord (σ.1, false) (σ.1, true) (p.1, w) = (p.1, w⁻¹) := by
      simp [p1p1Coord, p1FactorCoord]
    dsimp only [v, p1p1CechDelta0, p1p1Read]
    rw [hcoord]
    have hprod : ‖p1p1Mult 2 2 (σ.1, false) (σ.1, true) (p.1, w) *
        f (σ.1, true) 0 (p.1, w⁻¹)‖ ≤ r₂ ^ 2 * (Cf * M) := by
      rw [norm_mul]
      exact mul_le_mul hmult hf2 (norm_nonneg _) (by positivity)
    calc ‖c (σ.1, false) (σ.1, true) 0 (p.1, w) -
            (p1p1Mult 2 2 (σ.1, false) (σ.1, true) (p.1, w) *
              f (σ.1, true) 0 (p.1, w⁻¹) - f (σ.1, false) 0 (p.1, w))‖
        ≤ ‖c (σ.1, false) (σ.1, true) 0 (p.1, w)‖ +
            ‖p1p1Mult 2 2 (σ.1, false) (σ.1, true) (p.1, w) *
              f (σ.1, true) 0 (p.1, w⁻¹) - f (σ.1, false) 0 (p.1, w)‖ := norm_sub_le _ _
      _ ≤ M + (r₂ ^ 2 * (Cf * M) + Cf * M) :=
          add_le_add hc_bd ((norm_sub_le _ _).trans (add_le_add hprod hf1))
      _ = Mv := by dsimp [Mv]; ring
  have hg_bound : ‖contactRepairFactor2 2 r₂ v σ 0 p‖ ≤ Cg * Mv := by
    dsimp only [contactRepairFactor2]
    split_ifs
    · have hS := p1LaurentSouth_norm_le hr₂_pos hr_r₂ hp.2.1.le fun w hw =>
        hv_bound w (Or.inr hw)
      have hexp : ((2 : ℤ) + 1).toNat = 3 := by decide
      rw [hexp, norm_mul, norm_pow]
      have hp2_3 : ‖p.2‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hp.2.1.le 3
      calc ‖p.2‖ ^ 3 * ‖p1LaurentSouth r₂ (fun w => v (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2‖
          ≤ r ^ 3 * ((r₂ - r)⁻¹ * Mv) := mul_le_mul hp2_3 hS (norm_nonneg _) (by positivity)
        _ = 1 * (r ^ 3 * (r₂ - r)⁻¹ * Mv) := by ring
        _ ≤ r₂ * (r ^ 3 * (r₂ - r)⁻¹ * Mv) :=
            mul_le_mul_of_nonneg_right h1_r₂.le (by positivity)
        _ = Cg * Mv := by dsimp [Cg]; ring
    · have hN := p1LaurentNorth_norm_le hr₂_pos hr_r₂ hp.2.1.le fun w hw =>
        hv_bound w (Or.inl hw)
      calc ‖p1LaurentNorth r₂ (fun w => v (σ.1, false) (σ.1, true) 0 (p.1, w)) p.2‖
          ≤ (r₂ / (r₂ - r)) * Mv := hN
        _ = 1 * (r₂ * (r₂ - r)⁻¹ * Mv) := by rw [div_eq_mul_inv]; ring
        _ ≤ r ^ 3 * (r₂ * (r₂ - r)⁻¹ * Mv) :=
            mul_le_mul_of_nonneg_right h1_r3 (by positivity)
        _ = Cg * Mv := by dsimp [Cg]; ring
  have hf_at_p : ‖f σ 0 p‖ ≤ Cf * M :=
    hf_bound σ p hp.1.1.le (hp.2.1.trans ((hr_r₂.trans hr₂_r₁).trans hr₁_rm))
  change ‖f σ 0 p + contactRepairFactor2 2 r₂ v σ 0 p‖ ≤ _
  calc ‖f σ 0 p + contactRepairFactor2 2 r₂ v σ 0 p‖
      ≤ ‖f σ 0 p‖ + ‖contactRepairFactor2 2 r₂ v σ 0 p‖ := norm_add_le _ _
    _ ≤ Cf * M + Cg * Mv := add_le_add hf_at_p hg_bound
    _ = (Cf + Cg * (1 + (r₂ ^ 2 + 1) * Cf)) * M := by dsimp [Mv]; ring

private theorem ft13_repairSecond_coeff_bound (r r_mid s : ℝ) (h1 : 1 < r) (h2 : r < s)
    (hm : (r + s) / 2 < r_mid) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (a : WChart1) (M : ℝ),
        0 ≤ M →
        (∀ e i j z, z ∈ p1p1Overlap r_mid i j → ‖(a i j z).coeff e‖ ≤ M) →
        ∀ e i z, z ∈ p1p1ChartDomain r →
          ‖(contactRepairPolynomialSecond n s r a i z).coeff e‖ ≤ C * M := by
  let r₁ := (r + s) / 2
  let r₂ := (r + r₁) / 2
  let Cf := r₁ * r ^ 3 * (r₁ - r)⁻¹
  let Cg := r₂ * r ^ 3 * (r₂ - r)⁻¹
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hr₁_sub : 0 < r₁ - r := by dsimp [r₁]; linarith
  have hr₂_sub : 0 < r₂ - r := by dsimp [r₂, r₁]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂, r₁]; linarith
  have hrm1 : 1 ≤ r_mid := by linarith
  refine ⟨(Cf + Cg * (1 + (r₂ ^ 2 + 1) * Cf)) * (4 * r_mid ^ 2), by dsimp [Cf, Cg]; positivity, ?_⟩
  intro n a M hM ha e i z hz
  classical
  let E := (Finsupp.finite_of_degree_eq (σ := Index) n).toFinset
  have hcoeff : (contactRepairPolynomialSecond n s r a i z).coeff e =
      if e ∈ E then contactRepairLinePrimitive 2 2 s r
        (fun u v (_ : ℂ) p => (contactPolynomialSymbol n u p (a u v p)).coeff e) i 0 z
      else 0 := by
    simp [contactRepairPolynomialSecond, E, coeff_monomial]
  rw [hcoeff]
  split_ifs with he
  · have hdeg : e.degree = n :=
      (Finsupp.finite_of_degree_eq (σ := Index) n).mem_toFinset.mp he
    have hsym_bd : ∀ u v p, p ∈ p1p1Overlap r_mid u v →
        ‖(contactPolynomialSymbol n u p (a u v p)).coeff e‖ ≤ 4 * r_mid ^ 2 * M := by
      intro u v p hp
      exact contactPolynomialSymbol_coeff_norm_le hrm1 hM n u p hp.1.1.le hp.2.1.le
        (a u v p) (fun e' => ha e' u v p hp) e hdeg
    have hprim := contactRepairLinePrimitive_norm_le
      (c := fun u v (_ : ℂ) p => (contactPolynomialSymbol n u p (a u v p)).coeff e)
      (M := 4 * r_mid ^ 2 * M) h1 h2 hm (by positivity) hsym_bd i z hz
    calc ‖contactRepairLinePrimitive 2 2 s r
            (fun u v (_ : ℂ) p => (contactPolynomialSymbol n u p (a u v p)).coeff e) i 0 z‖
        ≤ (Cf + Cg * (1 + (r₂ ^ 2 + 1) * Cf)) * (4 * r_mid ^ 2 * M) := hprim
      _ = (Cf + Cg * (1 + (r₂ ^ 2 + 1) * Cf)) * (4 * r_mid ^ 2) * M := by ring
  · rw [norm_zero]
    have hC : 0 ≤ (Cf + Cg * (1 + (r₂ ^ 2 + 1) * Cf)) * (4 * r_mid ^ 2) := by
      dsimp [Cf, Cg]; positivity
    exact mul_nonneg hC hM

private theorem card_degree_eq_le (m : ℕ) :
    ((Finsupp.finite_of_degree_eq (σ := Index) m).toFinset.card : ℝ) ≤ 16 * (16 : ℝ) ^ m := by
  classical
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  let f : (Index →₀ ℕ) → (Index → Fin (m + 1)) := fun e α =>
    if h : e α < m + 1 then ⟨e α, h⟩ else ⟨0, Nat.succ_pos m⟩
  have hinj : Set.InjOn f S := by
    intro e₁ he₁ e₂ he₂ heq
    have hd1 : e₁.degree = m :=
      (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he₁
    have hd2 : e₂.degree = m :=
      (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he₂
    ext α
    have hlt1 : e₁ α < m + 1 := Nat.lt_succ_of_le (hd1 ▸ finsupp_apply_le_degree e₁ α)
    have hlt2 : e₂ α < m + 1 := Nat.lt_succ_of_le (hd2 ▸ finsupp_apply_le_degree e₂ α)
    have hα := congrArg (fun g : Index → Fin (m + 1) => (g α).val) heq
    dsimp only [f] at hα
    rw [dite_eq_left hlt1, dite_eq_left hlt2] at hα
    exact hα
  have hcard_le : S.card ≤ (Finset.univ : Finset (Index → Fin (m + 1))).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  have hcard_univ : (Finset.univ : Finset (Index → Fin (m + 1))).card = (m + 1) ^ 4 := by
    have hI : Fintype.card Index = 4 := by decide
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hI]
  have hpow2 : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
  calc (S.card : ℝ)
      ≤ ((m + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hcard_le.trans_eq hcard_univ
    _ = ((m : ℝ) + 1) ^ 4 := by push_cast; rfl
    _ ≤ ((2 : ℝ) ^ (m + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) hpow2 4
    _ = 16 * (16 : ℝ) ^ m := by
        rw [pow_succ (2 : ℝ) m, mul_pow, ← pow_mul, mul_comm m 4, pow_mul]
        norm_num
        ring


private theorem eval_hom_norm_le {m : ℕ} {q : D5Poly} (hq : q ∈ d5Hom m) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ e, ‖q.coeff e‖ ≤ M) (x : Index → ℂ) :
    ‖eval x q‖ ≤ 16 * (16 : ℝ) ^ m * M * ‖x‖ ^ m := by
  classical
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hsub : q.support ⊆ S := by
    intro e he
    refine (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr ?_
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp he (hq.coeff_eq_zero hne)
  rw [MvPolynomial.eval_eq']
  apply (norm_sum_le _ _).trans
  have hterm : ∀ e ∈ q.support, ‖q.coeff e * ∏ i : Index, x i ^ e i‖ ≤ M * ‖x‖ ^ m := by
    intro e he_supp
    have he : e.degree = m :=
      (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp (hsub he_supp)
    rw [norm_mul, norm_prod]
    have hprod : ∏ i : Index, ‖x i ^ e i‖ ≤ ‖x‖ ^ m := by
      calc ∏ i : Index, ‖x i ^ e i‖
          = ∏ i : Index, ‖x i‖ ^ e i :=
            Finset.prod_congr rfl fun i _ => norm_pow _ _
        _ ≤ ∏ i : Index, ‖x‖ ^ e i :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)
        _ = ‖x‖ ^ (∑ i : Index, e i) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = ‖x‖ ^ m := by rw [← finsupp_degree_eq_sum, he]
    exact mul_le_mul (hc e) hprod (by positivity) hM
  calc ∑ e ∈ q.support, ‖q.coeff e * ∏ i : Index, x i ^ e i‖
      ≤ ∑ _e ∈ q.support, M * ‖x‖ ^ m := Finset.sum_le_sum hterm
    _ = (q.support.card : ℝ) * (M * ‖x‖ ^ m) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * (M * ‖x‖ ^ m) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ (16 * (16 : ℝ) ^ m) * (M * ‖x‖ ^ m) :=
        mul_le_mul_of_nonneg_right (card_degree_eq_le m) (by positivity)
    _ = 16 * (16 : ℝ) ^ m * M * ‖x‖ ^ m := by ring


private theorem contactPolynomialLift_eval_norm_le [FT13RepairDegHyp T_c_1_contact_chart_primitive_integral] {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (n : ℕ) (b : WChart0) (i : P1P1Chart) (z : ℂ × ℂ) (hz : z ∈ p1p1ChartDomain r)
    (hb_hom : b i z ∈ d5Hom n) (hb : ∀ e, ‖(b i z).coeff e‖ ≤ M) (x : Index → ℂ) :
    ‖eval x (contactPolynomialLift n b i z)‖ ≤
      16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * M * ‖x‖ ^ (n + 1) := by
  have hpivot : wNullFrame i z (wPivot i) = 1 := by
    obtain ⟨a₁, a₂⟩ := i
    cases a₁ <;> cases a₂ <;> norm_num [wNullFrame, wPivot, wSpin]
  have hk : ‖wNullFrame i z‖ ≤ r ^ 2 := wNullFrame_norm_le hr i z hz.1.1.le hz.2.1.le
  let y := fun t : ℝ => wHitPoint x (wNullFrame i z) (((t : ℂ) - 1) * x (wPivot i))
  have hval : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖eval (y t) (b i z)‖ ≤ 16 * (16 : ℝ) ^ n * M * ((1 + r ^ 2) * ‖x‖) ^ n := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hnormt : ‖(t : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1]
    have hscal : ‖((t : ℂ) - 1) * x (wPivot i)‖ ≤ ‖x‖ := by
      rw [norm_mul]
      exact (mul_le_mul hnormt (norm_le_pi_norm x (wPivot i)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hy_bd : ‖y t‖ ≤ (1 + r ^ 2) * ‖x‖ := by
      change ‖x + (((t : ℂ) - 1) * x (wPivot i)) • wNullFrame i z‖ ≤ _
      calc ‖x + (((t : ℂ) - 1) * x (wPivot i)) • wNullFrame i z‖
          ≤ ‖x‖ + ‖(((t : ℂ) - 1) * x (wPivot i)) • wNullFrame i z‖ := norm_add_le _ _
        _ = ‖x‖ + ‖((t : ℂ) - 1) * x (wPivot i)‖ * ‖wNullFrame i z‖ := by rw [norm_smul]
        _ ≤ ‖x‖ + ‖x‖ * r ^ 2 := add_le_add le_rfl (mul_le_mul hscal hk (norm_nonneg _) (norm_nonneg _))
        _ = (1 + r ^ 2) * ‖x‖ := by ring
    calc ‖eval (y t) (b i z)‖
        ≤ 16 * (16 : ℝ) ^ n * M * ‖y t‖ ^ n := eval_hom_norm_le hb_hom hM hb (y t)
      _ ≤ 16 * (16 : ℝ) ^ n * M * ((1 + r ^ 2) * ‖x‖) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_bd n) (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hval
  have hint' : ‖∫ t : ℝ in 0..1, eval (y t) (b i z)‖ ≤
      16 * (16 : ℝ) ^ n * M * ((1 + r ^ 2) * ‖x‖) ^ n := by
    simpa using hint
  rw [contactPolynomialLift,
    C_c_1_contact_chart_primitive_integral n (wPivot i) (wNullFrame i z) x hpivot (b i z) hb_hom,
    norm_mul, norm_mul]
  have hnormn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [hnormn]
  calc ((n : ℝ) + 1) * ‖x (wPivot i)‖ * ‖∫ t : ℝ in 0..1, eval (y t) (b i z)‖
      ≤ (((n : ℝ) + 1) * ‖x‖) * (16 * (16 : ℝ) ^ n * M * ((1 + r ^ 2) * ‖x‖) ^ n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm x (wPivot i)) (by positivity))
          hint' (norm_nonneg _) (by positivity)
    _ = 16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * M * ‖x‖ ^ (n + 1) := by
        rw [mul_pow (1 + r ^ 2) ‖x‖, mul_pow (16 : ℝ) (1 + r ^ 2), pow_succ ‖x‖ n]
        ring

private theorem ft13_repairDegree_bound [FT13RepairDegHyp T_c_1_contact_chart_primitive_integral] (r s R : ℝ) (h1 : 1 < r) (h2 : r < s) (h3 : s < R) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (n : ℕ) (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (M : ℝ),
        0 ≤ M →
        (∀ e i j k z, z ∈ p1p1Overlap3 R i j k → ‖(D i j k z).coeff e‖ ≤ M) →
        ∀ i j z, z ∈ p1p1Overlap r i j → ∀ x : Index → ℂ,
          ‖eval x (ft13RepairDegree n r s D i j z)‖ ≤
            C₀ * ((n : ℝ) + 1) * C₁ ^ n * M * ‖x‖ ^ (n + 1) := by
  let r_mid := (r + 3 * s) / 4
  have h1_mid : 1 < r_mid := by dsimp [r_mid]; linarith
  have hmid_s : r_mid < s := by dsimp [r_mid]; linarith
  have hr_mid : r ≤ r_mid := by dsimp [r_mid]; linarith
  have hhalf_mid : (r + s) / 2 < r_mid := by dsimp [r_mid]; linarith
  obtain ⟨Ca, hCa, hB1⟩ := ft13_repairFirst_coeff_bound r_mid s R h1_mid hmid_s h3
  obtain ⟨Cb, hCb, hB2⟩ := ft13_repairSecond_coeff_bound r r_mid s h1 h2 hhalf_mid
  refine ⟨(256 + 16 * (r ^ 2 + 1) * Cb) * Ca, 16 * (1 + r ^ 2), by positivity, by positivity, ?_⟩
  intro n D M hM hD i j z hz x
  let a := contactRepairPolynomialFirst (n + 1) s D
  let b := contactRepairPolynomialSecond n s r a
  let u := contactPolynomialLift n b
  have ha_coeff : ∀ e u' v' w, w ∈ p1p1Overlap r_mid u' v' → ‖(a u' v' w).coeff e‖ ≤ Ca * M :=
    hB1 (n + 1) D M hM hD
  have hb_coeff : ∀ e u' w, w ∈ p1p1ChartDomain r → ‖(b u' w).coeff e‖ ≤ Cb * (Ca * M) :=
    hB2 n a (Ca * M) (mul_nonneg hCa hM) ha_coeff
  have ha_hom : a i j z ∈ d5Hom (n + 1) :=
    (d5Hom (n + 1)).sum_mem fun e he =>
      isHomogeneous_monomial _
        ((Finsupp.finite_of_degree_eq (σ := Index) (n + 1)).mem_toFinset.mp he)
  have hb_hom : ∀ u' w, b u' w ∈ d5Hom n := fun u' w =>
    (d5Hom n).sum_mem fun e he =>
      isHomogeneous_monomial _
        ((Finsupp.finite_of_degree_eq (σ := Index) n).mem_toFinset.mp he)
  have hz_mid : z ∈ p1p1Overlap r_mid i j := p1p1Overlap_mono (zero_lt_one.trans h1) hr_mid hz
  have hz_dom : z ∈ p1p1ChartDomain r := ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩
  have hzc_ov : p1p1Coord i j z ∈ p1p1Overlap r j i := p1p1Overlap_swap (zero_lt_one.trans h1) hz
  have hzc_dom : p1p1Coord i j z ∈ p1p1ChartDomain r :=
    ⟨⟨hzc_ov.1.1, False.elim⟩, ⟨hzc_ov.2.1, False.elim⟩⟩
  have ha_eval : ‖eval x (a i j z)‖ ≤
      256 * Ca * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * M * ‖x‖ ^ (n + 1) := by
    have hraw := eval_hom_norm_le ha_hom (mul_nonneg hCa hM) (fun e => ha_coeff e i j z hz_mid) x
    have hpow : (16 : ℝ) ^ n ≤ (16 * (1 + r ^ 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖eval x (a i j z)‖
        ≤ 16 * (16 : ℝ) ^ (n + 1) * (Ca * M) * ‖x‖ ^ (n + 1) := hraw
      _ = 256 * Ca * 1 * (16 : ℝ) ^ n * M * ‖x‖ ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ 256 * Ca * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * M * ‖x‖ ^ (n + 1) := by
          gcongr
  have hu_i : ‖eval x (u i z)‖ ≤
      16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * (Cb * (Ca * M)) * ‖x‖ ^ (n + 1) :=
    contactPolynomialLift_eval_norm_le h1.le (by positivity) n b i z hz_dom (hb_hom i z)
      (fun e => hb_coeff e i z hz_dom) x
  have hu_j : ‖eval x (u j (p1p1Coord i j z))‖ ≤
      16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * (Cb * (Ca * M)) * ‖x‖ ^ (n + 1) :=
    contactPolynomialLift_eval_norm_le h1.le (by positivity) n b j (p1p1Coord i j z) hzc_dom
      (hb_hom j (p1p1Coord i j z)) (fun e => hb_coeff e j (p1p1Coord i j z) hzc_dom) x
  have hmult : ‖p1p1Mult 1 1 i j z‖ ≤ r ^ 2 := p1p1Mult_one_norm_le h1 hz
  change ‖eval x (a i j z - (p1p1Mult 1 1 i j z • u j (p1p1Coord i j z) - u i z))‖ ≤ _
  rw [map_sub, map_sub, smul_eq_C_mul, map_mul, eval_C]
  have hmul_j : ‖p1p1Mult 1 1 i j z * eval x (u j (p1p1Coord i j z))‖ ≤
      r ^ 2 * (16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * (Cb * (Ca * M)) * ‖x‖ ^ (n + 1)) := by
    rw [norm_mul]
    exact mul_le_mul hmult hu_j (norm_nonneg _) (by positivity)
  calc ‖eval x (a i j z) - (p1p1Mult 1 1 i j z * eval x (u j (p1p1Coord i j z)) - eval x (u i z))‖
      ≤ ‖eval x (a i j z)‖ +
          ‖p1p1Mult 1 1 i j z * eval x (u j (p1p1Coord i j z)) - eval x (u i z)‖ := norm_sub_le _ _
    _ ≤ 256 * Ca * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * M * ‖x‖ ^ (n + 1) +
          (r ^ 2 * (16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * (Cb * (Ca * M)) * ‖x‖ ^ (n + 1)) +
            16 * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * (Cb * (Ca * M)) * ‖x‖ ^ (n + 1)) :=
        add_le_add ha_eval ((norm_sub_le _ _).trans (add_le_add hmul_j hu_i))
    _ = (256 + 16 * (r ^ 2 + 1) * Cb) * Ca * ((n : ℝ) + 1) * (16 * (1 + r ^ 2)) ^ n * M *
          ‖x‖ ^ (n + 1) := by ring

private theorem ft13_repairDegree_bound_unit [FT13RepairDegHyp T_c_1_contact_chart_primitive_integral] (r s R : ℝ) (h1 : 1 < r) (h2 : r < s) (h3 : s < R) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (n : ℕ) (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (M : ℝ),
        0 ≤ M →
        (∀ e i j k z, z ∈ p1p1Overlap3 R i j k → ‖(D i j k z).coeff e‖ ≤ M) →
        ∀ i j z, z ∈ p1p1Overlap r i j → ∀ x : Index → ℂ, ‖x‖ ≤ 1 →
          ‖eval x (ft13RepairDegree n r s D i j z)‖ ≤
            C₀ * ((n : ℝ) + 1) * C₁ ^ n * M := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ := ft13_repairDegree_bound r s R h1 h2 h3
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro n D M hM hD i j z hz x hx
  have hpow : ‖x‖ ^ (n + 1) ≤ 1 := by
    calc ‖x‖ ^ (n + 1) ≤ (1 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hx (n + 1)
      _ = 1 := one_pow _
  calc ‖eval x (ft13RepairDegree n r s D i j z)‖
      ≤ C₀ * ((n : ℝ) + 1) * C₁ ^ n * M * ‖x‖ ^ (n + 1) := hbd n D M hM hD i j z hz x
    _ ≤ C₀ * ((n : ℝ) + 1) * C₁ ^ n * M * 1 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C₀ * ((n : ℝ) + 1) * C₁ ^ n * M := mul_one _

@[expose] public section

theorem S_5_ft13_repair_degree_bounds_v1_v1
    (h_1 : T_5_contact_kernel_repair_from_defect)
    (h_2 : T_c_1_contact_chart_primitive_integral) :
    T_5_ft13_repair_degree_bounds_v1 := by
  have : FT13RepairDegHyp T_5_contact_kernel_repair_from_defect := ⟨h_1⟩
  have : FT13RepairDegHyp T_c_1_contact_chart_primitive_integral := ⟨h_2⟩
  exact ⟨
    ft13_repairDegree_spec,
    ft13_laurentNorth_combine,
    ft13_laurentSouth_combine,
    ft13_repairDegree_zero,
    ft13_repairDegree_bound_unit⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
