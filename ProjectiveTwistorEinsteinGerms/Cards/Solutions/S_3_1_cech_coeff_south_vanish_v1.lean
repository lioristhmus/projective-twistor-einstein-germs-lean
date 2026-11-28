module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_south_vanish
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_swap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_param_continuous
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_rotate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_slice_vanish
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Continuity of `G` along a continuous family of points of the chart piece. -/
theorem S_3_1_cech_coeff_south_vanish_v1.Gcont (δ ρ : ℝ) (hδ : 0 < δ) (G : CechPt → ℂ)
    (hG : DifferentiableOn ℂ G (cechChartDomain δ ρ)) {X : Type} [TopologicalSpace X]
    (f g z : X → ℂ) (hf : Continuous f) (hg : Continuous g) (hz : Continuous z)
    (hfb : ∀ x, ‖f x‖ < δ) (hgb : ∀ x, ‖g x‖ < δ) (hzb : ∀ x, ‖z x‖ < ρ) :
    Continuous (fun x => G (![f x, g x], z x)) := by
  have hv : Continuous (fun x => (![f x, g x] : CechFiber)) :=
    continuous_pi (Fin.forall_fin_two.2 ⟨hf, hg⟩)
  exact hG.continuousOn.comp_continuous (hv.prodMk hz)
    (fun x => show ‖(![f x, g x] : CechFiber)‖ < δ ∧ ‖z x‖ < ρ from
      ⟨(pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 ⟨hfb x, hgb x⟩), hzb x⟩)

theorem S_3_1_cech_coeff_south_vanish_v1.zero (R : ℝ) :
    circleIntegral (fun _ : ℂ => (0 : ℂ)) 0 R = 0 := by
  simp [circleIntegral]

theorem S_3_1_cech_coeff_south_vanish_v1.sc (z : ℂ) (hz0 : z ≠ 0) (v0 v1 : ℂ) :
    cechSouthCoord (![z * v0, z * v1], z) = (![v0, v1], z⁻¹) := by
  simp only [cechSouthCoord]
  congr 1
  funext i
  fin_cases i <;> simp [hz0]

/-- Rotating both fiber circles by `z` (`|z| = 1`) turns the south pull-back into a
power of `z` times a function of `(v, 1/z)`. -/
theorem S_3_1_cech_coeff_south_vanish_v1.rot (hrot : T_circle_integral_rotate) (G : CechPt → ℂ)
    (m e0 e1 e2 : ℤ) (r : ℝ) (z : ℂ) (hz1 : ‖z‖ = 1) :
    circleIntegral (fun w1 => circleIntegral (fun w0 => w0 ^ e0 * w1 ^ e1 * z ^ e2 *
      (z ^ m * G (cechSouthCoord (![w0, w1], z)))) 0 r) 0 r =
      z * (z * (z ^ (e0 + e1 + e2 + m) * circleIntegral (fun v1 => circleIntegral (fun v0 =>
        v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹)) 0 r) 0 r)) := by
  have hr := hrot
  unfold T_circle_integral_rotate at hr
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz1
    exact zero_ne_one hz1
  have inner : ∀ v1 : ℂ, circleIntegral (fun w0 => w0 ^ e0 * (z * v1) ^ e1 * z ^ e2 *
      (z ^ m * G (cechSouthCoord (![w0, z * v1], z)))) 0 r =
      z * (z ^ (e0 + e1 + e2 + m) * circleIntegral (fun v0 =>
        v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹)) 0 r) := by
    intro v1
    have e := hr (fun w0 => w0 ^ e0 * (z * v1) ^ e1 * z ^ e2 *
      (z ^ m * G (cechSouthCoord (![w0, z * v1], z)))) r z hz1
    beta_reduce at e
    rw [e]
    congr 1
    rw [← circleIntegral.integral_const_mul]
    congr 1
    funext v0
    rw [S_3_1_cech_coeff_south_vanish_v1.sc z hz0, mul_zpow, mul_zpow, zpow_add₀ hz0,
      zpow_add₀ hz0, zpow_add₀ hz0]
    ring
  have e := hr (fun w1 => circleIntegral (fun w0 => w0 ^ e0 * w1 ^ e1 * z ^ e2 *
    (z ^ m * G (cechSouthCoord (![w0, w1], z)))) 0 r) r z hz1
  beta_reduce at e
  rw [e]
  simp only [inner, circleIntegral.integral_const_mul]

theorem S_3_1_cech_coeff_south_vanish_v1 (hswap : T_circle_integral_swap)
    (hpc : T_circle_integral_param_continuous) (hrot : T_circle_integral_rotate)
    (hinv : T_circle_integral_inv) (hslice : T_3_1_cech_slice_vanish) :
    T_3_1_cech_coeff_south_vanish := by
  have hsw := hswap
  unfold T_circle_integral_swap at hsw
  have hp := hpc
  unfold T_circle_integral_param_continuous at hp
  have hiv := hinv
  unfold T_circle_integral_inv at hiv
  have hsl := hslice
  unfold T_3_1_cech_slice_vanish at hsl
  unfold T_3_1_cech_coeff_south_vanish
  intro m δ ρ r G hρ hr hrδ hG n a h han hmh
  have hδ : 0 < δ := hr.trans hrδ
  have nr : ∀ θ : ℝ, ‖circleMap 0 r θ‖ < δ := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hr]; exact hrδ
  have ninv : ∀ θ : ℝ, ‖(circleMap 0 1 θ)⁻¹‖ < ρ := fun θ => by
    rw [norm_inv, norm_circleMap_zero, abs_one, inv_one]; exact hρ
  have cr : Continuous (circleMap 0 r) := continuous_circleMap 0 r
  have c1 : Continuous (circleMap 0 1) := continuous_circleMap 0 1
  have ne1 : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ => circleMap_ne_center one_ne_zero
  have ner : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  unfold cechCoeff
  generalize he0 : -((n - a : ℕ) : ℤ) - 1 = e0
  generalize he1 : -(a : ℤ) - 1 = e1
  generalize he2 : -h - 1 = e2
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = e0 + e1 + e2 + m + 2 := ⟨_, rfl⟩
  have hEk : 0 ≤ -E - 2 := by omega
  show ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 3 * circleIntegral (fun z => circleIntegral
    (fun w1 => circleIntegral (fun w0 => w0 ^ e0 * w1 ^ e1 * z ^ e2 *
      (z ^ m * G (cechSouthCoord (![w0, w1], z)))) 0 r) 0 r) 0 1 = 0
  refine mul_eq_zero_of_right _ ?_
  have rot : ∀ z ∈ Metric.sphere (0 : ℂ) 1, circleIntegral (fun w1 => circleIntegral (fun w0 =>
      w0 ^ e0 * w1 ^ e1 * z ^ e2 * (z ^ m * G (cechSouthCoord (![w0, w1], z)))) 0 r) 0 r =
      z ^ E * circleIntegral (fun v1 => circleIntegral (fun v0 =>
        v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹)) 0 r) 0 r := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz1
      exact zero_ne_one hz1
    have hzE : z ^ E = z * (z * z ^ (e0 + e1 + e2 + m)) := by
      rw [hE, zpow_add₀ hz0 (e0 + e1 + e2 + m) 2, zpow_two]
      ring
    rw [S_3_1_cech_coeff_south_vanish_v1.rot hrot G m e0 e1 e2 r z hz1, hzE]
    ring
  rw [circleIntegral.integral_congr zero_le_one rot]
  simp only [← circleIntegral.integral_const_mul]
  have hc3 : Continuous (fun q : ℝ × ℝ => circleIntegral (fun v0 => circleMap 0 1 q.2 ^ E *
      (v0 ^ e0 * circleMap 0 r q.1 ^ e1 *
        G (![v0, circleMap 0 r q.1], (circleMap 0 1 q.2)⁻¹))) 0 r) := by
    refine hp (ℝ × ℝ) _ r ?_
    have hG3 := S_3_1_cech_coeff_south_vanish_v1.Gcont δ ρ hδ G hG
      (fun p : (ℝ × ℝ) × ℝ => circleMap 0 r p.2) (fun p => circleMap 0 r p.1.1)
      (fun p => (circleMap 0 1 p.1.2)⁻¹) (cr.comp continuous_snd)
      (cr.comp (continuous_fst.comp continuous_fst))
      ((c1.comp (continuous_snd.comp continuous_fst)).inv₀ (fun _ => ne1 _))
      (fun p => nr _) (fun p => nr _) (fun p => ninv _)
    exact ((c1.comp (continuous_snd.comp continuous_fst)).zpow₀ E (fun _ => Or.inl (ne1 _))).mul
      ((((cr.comp continuous_snd).zpow₀ e0 (fun _ => Or.inl (ner _))).mul
        ((cr.comp (continuous_fst.comp continuous_fst)).zpow₀ e1
          (fun _ => Or.inl (ner _)))).mul hG3)
  have hs1 := hsw (fun v1 z => circleIntegral (fun v0 => z ^ E * (v0 ^ e0 * v1 ^ e1 *
    G (![v0, v1], z⁻¹))) 0 r) r 1 hc3
  beta_reduce at hs1
  rw [hs1]
  have inner2 : ∀ v1 ∈ Metric.sphere (0 : ℂ) r, circleIntegral (fun z => circleIntegral (fun v0 =>
      z ^ E * (v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹))) 0 r) 0 1 = 0 := by
    intro v1 hv1
    have hv1' : ‖v1‖ < δ := by rw [mem_sphere_zero_iff_norm.1 hv1]; exact hrδ
    have hc4 : Continuous (fun q : ℝ × ℝ => circleMap 0 1 q.2 ^ E *
        (circleMap 0 r q.1 ^ e0 * v1 ^ e1 * G (![circleMap 0 r q.1, v1], (circleMap 0 1 q.2)⁻¹))) := by
      have hG2 := S_3_1_cech_coeff_south_vanish_v1.Gcont δ ρ hδ G hG
        (fun q : ℝ × ℝ => circleMap 0 r q.1) (fun _ => v1) (fun q => (circleMap 0 1 q.2)⁻¹)
        (cr.comp continuous_fst) continuous_const
        ((c1.comp continuous_snd).inv₀ (fun _ => ne1 _))
        (fun q => nr _) (fun _ => hv1') (fun q => ninv _)
      exact ((c1.comp continuous_snd).zpow₀ E (fun _ => Or.inl (ne1 _))).mul
        ((((cr.comp continuous_fst).zpow₀ e0 (fun _ => Or.inl (ner _))).mul
          continuous_const).mul hG2)
    have hs2 := hsw (fun v0 z => z ^ E * (v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹))) r 1 hc4
    beta_reduce at hs2
    rw [hs2]
    have hz : ∀ v0 ∈ Metric.sphere (0 : ℂ) r,
        circleIntegral (fun z => z ^ E * (v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹))) 0 1 = 0 := by
      intro v0 hv0
      have hv0' : ‖v0‖ < δ := by rw [mem_sphere_zero_iff_norm.1 hv0]; exact hrδ
      have e : (fun z : ℂ => z ^ E * (v0 ^ e0 * v1 ^ e1 * G (![v0, v1], z⁻¹))) =
          fun z => (v0 ^ e0 * v1 ^ e1) * (z ^ E * G (![v0, v1], z⁻¹)) := by
        funext z; ring
      have hi := hiv (fun ξ => G (![v0, v1], ξ)) E
      beta_reduce at hi
      rw [e, circleIntegral.integral_const_mul, hi, hsl δ ρ G v0 v1 (-E - 2) hρ hv0' hv1' hG hEk,
        mul_zero]
    rw [circleIntegral.integral_congr hr.le hz, S_3_1_cech_coeff_south_vanish_v1.zero]
  rw [circleIntegral.integral_congr hr.le inner2, S_3_1_cech_coeff_south_vanish_v1.zero]

end ProjectiveTwistorEinsteinGerms.Cards
