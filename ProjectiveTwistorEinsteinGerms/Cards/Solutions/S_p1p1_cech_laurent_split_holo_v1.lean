module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_holo
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A circle integral of a kernel times `F`, holomorphic in the parameter and the free point. -/
theorem S_p1p1_cech_laurent_split_holo_v1.kernel (hci : T_holo_circle_integral_differentiable)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (F : E → ℂ → ℂ) (R ρ r : ℝ) (k : ℂ → ℂ → ℂ) (hP : IsOpen P) (hρ : 0 < ρ)
    (hρA : R⁻¹ < ρ ∧ ρ < R)
    (hF : DifferentiableOn ℂ (fun q : E × ℂ => F q.1 q.2) (P ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}))
    (hk0 : ∀ w : ℂ, ‖w‖ = ρ → ∀ ζ : ℂ, ‖ζ‖ < r → k w ζ ≠ 0)
    (hkc : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hkd : ∀ w : ℂ, Differentiable ℂ (fun ζ => k w ζ)) :
    DifferentiableOn ℂ (fun q : E × ℂ => circleIntegral (fun w => (k w q.2)⁻¹ * F q.1 w) 0 ρ)
      (P ×ˢ Metric.ball (0 : ℂ) r) := by
  unfold T_holo_circle_integral_differentiable at hci
  have hU : IsOpen (P ×ˢ Metric.ball (0 : ℂ) r) := hP.prod Metric.isOpen_ball
  have habs : |ρ| = ρ := abs_of_pos hρ
  have hsph : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|, ‖w‖ = ρ := by
    intro w hw
    rw [habs] at hw
    simpa using hw
  have hball : ∀ ζ ∈ Metric.ball (0 : ℂ) r, ‖ζ‖ < r := by
    intro ζ hζ
    simpa using hζ
  have hcont : ContinuousOn (fun p : (E × ℂ) × ℂ => (k p.2 p.1.2)⁻¹ * F p.1.1 p.2)
      ((P ×ˢ Metric.ball (0 : ℂ) r) ×ˢ Metric.sphere (0 : ℂ) |ρ|) := by
    refine ContinuousOn.fun_mul ?_ ?_
    · refine ContinuousOn.fun_inv₀ ?_ ?_
      · exact (hkc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).continuousOn
      · intro p hp
        exact hk0 p.2 (hsph p.2 hp.2) p.1.2 (hball p.1.2 hp.1.2)
    · have hm : Set.MapsTo (fun p : (E × ℂ) × ℂ => (p.1.1, p.2))
          ((P ×ˢ Metric.ball (0 : ℂ) r) ×ˢ Metric.sphere (0 : ℂ) |ρ|)
          (P ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
        intro p hp
        have h1 := hsph p.2 hp.2
        exact ⟨hp.1.1, show R⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < R by rw [h1]; exact hρA⟩
      exact hF.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn hm
  have hdiff : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|,
      DifferentiableOn ℂ (fun q : E × ℂ => (k w q.2)⁻¹ * F q.1 w) (P ×ˢ Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hw' := hsph w hw
    refine DifferentiableOn.fun_mul ?_ ?_
    · refine DifferentiableOn.fun_inv ?_ ?_
      · exact ((hkd w).comp differentiable_snd).differentiableOn
      · intro q hq
        exact hk0 w hw' q.2 (hball q.2 hq.2)
    · have hm : Set.MapsTo (fun q : E × ℂ => (q.1, w)) (P ×ˢ Metric.ball (0 : ℂ) r)
          (P ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
        intro q hq
        exact ⟨hq.1, show R⁻¹ < ‖w‖ ∧ ‖w‖ < R by rw [hw']; exact hρA⟩
      exact hF.comp (differentiableOn_fst.prodMk (differentiableOn_const w)) hm
  exact hci (E × ℂ) (P ×ˢ Metric.ball (0 : ℂ) r) (fun q w => (k w q.2)⁻¹ * F q.1 w) 0 ρ hU
    hcont hdiff

theorem S_p1p1_cech_laurent_split_holo_v1 (hci : T_holo_circle_integral_differentiable) :
    T_p1p1_cech_laurent_split_holo := by
  intro E _ _ _ P F r R hP hr hrR hF
  have hr0 : 0 < r := lt_trans one_pos hr
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr0
  have hRr : R⁻¹ < r⁻¹ := (inv_lt_inv₀ hR0 hr0).mpr hrR
  have hr1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hN := S_p1p1_cech_laurent_split_holo_v1.kernel hci P F R r r (fun w ζ => w - ζ) hP hr0
    ⟨lt_trans hRr (lt_trans hr1 hr), hrR⟩ hF
    (by
      intro w hw ζ hζ h
      have : w = ζ := sub_eq_zero.mp h
      rw [this] at hw
      linarith)
    (continuous_fst.sub continuous_snd) (fun w => (differentiable_const w).fun_sub differentiable_id)
  have hS := S_p1p1_cech_laurent_split_holo_v1.kernel hci P F R r⁻¹ r (fun w ξ => 1 - w * ξ) hP
    hrinv ⟨hRr, lt_trans (lt_trans hr1 hr) hrR⟩ hF
    (by
      intro w hw ξ hξ h
      have h1 : w * ξ = 1 := (sub_eq_zero.mp h).symm
      have h2 : ‖w * ξ‖ < 1 := by
        rw [norm_mul, hw]
        calc r⁻¹ * ‖ξ‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hξ hrinv
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hr0)
      rw [h1, norm_one] at h2
      exact lt_irrefl _ h2)
    (continuous_const.sub (continuous_fst.mul continuous_snd))
    (fun w => (differentiable_const 1).fun_sub ((differentiable_const w).fun_mul differentiable_id))
  refine ⟨?_, ?_⟩
  · exact (hN.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).fun_neg
  · exact hS.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
