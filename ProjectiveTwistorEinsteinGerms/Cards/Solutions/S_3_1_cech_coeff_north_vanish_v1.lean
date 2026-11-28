module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_north_vanish
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_swap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_param_continuous
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_slice_vanish
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Continuity of `G` along a continuous family of points of the chart piece. -/
theorem S_3_1_cech_coeff_north_vanish_v1.Gcont (δ ρ : ℝ) (hδ : 0 < δ) (G : CechPt → ℂ)
    (hG : DifferentiableOn ℂ G (cechChartDomain δ ρ)) {X : Type} [TopologicalSpace X]
    (f g z : X → ℂ) (hf : Continuous f) (hg : Continuous g) (hz : Continuous z)
    (hfb : ∀ x, ‖f x‖ < δ) (hgb : ∀ x, ‖g x‖ < δ) (hzb : ∀ x, ‖z x‖ < ρ) :
    Continuous (fun x => G (![f x, g x], z x)) := by
  have hv : Continuous (fun x => (![f x, g x] : CechFiber)) :=
    continuous_pi (Fin.forall_fin_two.2 ⟨hf, hg⟩)
  exact hG.continuousOn.comp_continuous (hv.prodMk hz)
    (fun x => show ‖(![f x, g x] : CechFiber)‖ < δ ∧ ‖z x‖ < ρ from
      ⟨(pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 ⟨hfb x, hgb x⟩), hzb x⟩)

theorem S_3_1_cech_coeff_north_vanish_v1.zero (R : ℝ) :
    circleIntegral (fun _ : ℂ => (0 : ℂ)) 0 R = 0 := by
  simp [circleIntegral]

theorem S_3_1_cech_coeff_north_vanish_v1 (hswap : T_circle_integral_swap)
    (hpc : T_circle_integral_param_continuous) (hslice : T_3_1_cech_slice_vanish) :
    T_3_1_cech_coeff_north_vanish := by
  have hsw := hswap
  unfold T_circle_integral_swap at hsw
  have hp := hpc
  unfold T_circle_integral_param_continuous at hp
  have hsl := hslice
  unfold T_3_1_cech_slice_vanish at hsl
  unfold T_3_1_cech_coeff_north_vanish
  intro δ ρ r G hρ hr hrδ hG n a h hh
  have hδ : 0 < δ := hr.trans hrδ
  have nr : ∀ θ : ℝ, ‖circleMap 0 r θ‖ < δ := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hr]; exact hrδ
  have n1 : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ < ρ := fun θ => by
    rw [norm_circleMap_zero, abs_one]; exact hρ
  have cr : Continuous (circleMap 0 r) := continuous_circleMap 0 r
  have c1 : Continuous (circleMap 0 1) := continuous_circleMap 0 1
  unfold cechCoeff
  generalize -((n - a : ℕ) : ℤ) - 1 = e0
  generalize -(a : ℤ) - 1 = e1
  generalize hk : -h - 1 = k
  have hk0 : 0 ≤ k := by omega
  suffices H : circleIntegral (fun z => circleIntegral (fun w1 => circleIntegral (fun w0 =>
      w0 ^ e0 * w1 ^ e1 * z ^ k * G (![w0, w1], z)) 0 r) 0 r) 0 1 = 0 by
    rw [H, mul_zero]
  have hc1 : Continuous (fun q : ℝ × ℝ => circleIntegral (fun w0 =>
      w0 ^ e0 * circleMap 0 r q.1 ^ e1 * circleMap 0 1 q.2 ^ k *
        G (![w0, circleMap 0 r q.1], circleMap 0 1 q.2)) 0 r) := by
    refine hp (ℝ × ℝ) _ r ?_
    have hG3 := S_3_1_cech_coeff_north_vanish_v1.Gcont δ ρ hδ G hG
      (fun p : (ℝ × ℝ) × ℝ => circleMap 0 r p.2) (fun p => circleMap 0 r p.1.1)
      (fun p => circleMap 0 1 p.1.2) (cr.comp continuous_snd)
      (cr.comp (continuous_fst.comp continuous_fst)) (c1.comp (continuous_snd.comp continuous_fst))
      (fun p => nr _) (fun p => nr _) (fun p => n1 _)
    exact ((((cr.comp continuous_snd).zpow₀ e0 (fun _ => Or.inl (circleMap_ne_center hr.ne'))).mul
      ((cr.comp (continuous_fst.comp continuous_fst)).zpow₀ e1
        (fun _ => Or.inl (circleMap_ne_center hr.ne')))).mul
      ((c1.comp (continuous_snd.comp continuous_fst)).zpow₀ k (fun _ => Or.inr hk0))).mul hG3
  have hs1 := hsw (fun w1 z => circleIntegral (fun w0 => w0 ^ e0 * w1 ^ e1 * z ^ k *
    G (![w0, w1], z)) 0 r) r 1 hc1
  beta_reduce at hs1
  rw [hs1]
  have inner : ∀ w1 ∈ Metric.sphere (0 : ℂ) r, circleIntegral (fun z => circleIntegral (fun w0 =>
      w0 ^ e0 * w1 ^ e1 * z ^ k * G (![w0, w1], z)) 0 r) 0 1 = 0 := by
    intro w1 hw1
    have hw1' : ‖w1‖ < δ := by rw [mem_sphere_zero_iff_norm.1 hw1]; exact hrδ
    have hc2 : Continuous (fun q : ℝ × ℝ => circleMap 0 r q.1 ^ e0 * w1 ^ e1 *
        circleMap 0 1 q.2 ^ k * G (![circleMap 0 r q.1, w1], circleMap 0 1 q.2)) := by
      have hG2 := S_3_1_cech_coeff_north_vanish_v1.Gcont δ ρ hδ G hG
        (fun q : ℝ × ℝ => circleMap 0 r q.1) (fun _ => w1) (fun q => circleMap 0 1 q.2)
        (cr.comp continuous_fst) continuous_const (c1.comp continuous_snd)
        (fun q => nr _) (fun _ => hw1') (fun q => n1 _)
      exact ((((cr.comp continuous_fst).zpow₀ e0
        (fun _ => Or.inl (circleMap_ne_center hr.ne'))).mul continuous_const).mul
        ((c1.comp continuous_snd).zpow₀ k (fun _ => Or.inr hk0))).mul hG2
    have hs2 := hsw (fun w0 z => w0 ^ e0 * w1 ^ e1 * z ^ k * G (![w0, w1], z)) r 1 hc2
    beta_reduce at hs2
    rw [hs2]
    have hz : ∀ w0 ∈ Metric.sphere (0 : ℂ) r,
        circleIntegral (fun z => w0 ^ e0 * w1 ^ e1 * z ^ k * G (![w0, w1], z)) 0 1 = 0 := by
      intro w0 hw0
      have hw0' : ‖w0‖ < δ := by rw [mem_sphere_zero_iff_norm.1 hw0]; exact hrδ
      have e : (fun z : ℂ => w0 ^ e0 * w1 ^ e1 * z ^ k * G (![w0, w1], z)) =
          fun z => (w0 ^ e0 * w1 ^ e1) * (z ^ k * G (![w0, w1], z)) := by
        funext z; ring
      rw [e, circleIntegral.integral_const_mul, hsl δ ρ G w0 w1 k hρ hw0' hw1' hG hk0, mul_zero]
    rw [circleIntegral.integral_congr hr.le hz, S_3_1_cech_coeff_north_vanish_v1.zero]
  rw [circleIntegral.integral_congr hr.le inner, S_3_1_cech_coeff_north_vanish_v1.zero]

end ProjectiveTwistorEinsteinGerms.Cards
