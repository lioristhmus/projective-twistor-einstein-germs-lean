module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- Cauchy estimate for the derivative of a bounded holomorphic map between complex normed
spaces, along complex lines. -/
theorem S_4_1_flow_uniqueness_v1.deriv_bound {S : Type} [NormedAddCommGroup S]
    [NormedSpace ℂ S] (f : S → S) (y : S) (r M : ℝ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball y (2 * r))) (hb : ∀ z ∈ ball y (2 * r), ‖f z‖ ≤ M) :
    ‖fderiv ℂ f y‖ ≤ M / r := by
  have hyb : y ∈ ball y (2 * r) := mem_ball_self (by linarith)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb y hyb)
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr.le) fun h => ?_
  by_cases hh : h = 0
  · simp [hh]
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hρ : 0 < r / ‖h‖ := div_pos hr hhpos
  have hmap : ∀ ζ ∈ closedBall (0 : ℂ) (r / ‖h‖), y + ζ • h ∈ ball y (2 * r) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hζ' : ‖ζ‖ ≤ r / ‖h‖ := mem_closedBall_zero_iff.mp hζ
    have h1 : ‖ζ‖ * ‖h‖ ≤ r := by
      have := mul_le_mul_of_nonneg_right hζ' hhpos.le
      rwa [div_mul_cancel₀ r hhpos.ne'] at this
    linarith
  have hpath : ∀ ζ : ℂ, HasDerivAt (fun w : ℂ => y + w • h) h ζ := by
    intro ζ
    have := ((hasDerivAt_id ζ).smul_const h).const_add y
    simpa using this
  have hdiff : DifferentiableOn ℂ (fun ζ : ℂ => f (y + ζ • h)) (closedBall (0 : ℂ) (r / ‖h‖)) :=
    fun ζ hζ => (hf.differentiableAt (isOpen_ball.mem_nhds (hmap ζ hζ))).comp ζ
      (hpath ζ).differentiableAt |>.differentiableWithinAt
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hdiff.diffContOnCl_ball subset_rfl)
    (fun z hz => hb _ (hmap z (sphere_subset_closedBall hz)))
  have hD : HasDerivAt (fun ζ : ℂ => f (y + ζ • h)) (fderiv ℂ f y h) 0 :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hyb)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℂ) (hpath 0) (by simp)
  rw [hD.deriv] at hd
  calc ‖fderiv ℂ f y h‖ ≤ M / (r / ‖h‖) := hd
    _ = M / r * ‖h‖ := by
      field_simp

theorem S_4_1_flow_uniqueness_v1 : T_4_1_flow_uniqueness := by
  unfold T_4_1_flow_uniqueness
  intro Q S _ _ _ _ _ U F R M ρ T' hρR hFa hFb q hq γ₁ γ₂ h0 h1 h2 t ht
  have hT' : 0 ≤ T' := ht.1.trans ht.2
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (h1 0 h0mem).2
  have hr : 0 < (R - ρ) / 2 := by linarith
  have hsub : ∀ y ∈ closedBall (0 : S) ρ, ball y (2 * ((R - ρ) / 2)) ⊆ ball (0 : S) R := by
    intro y hy z hz
    rw [mem_ball_zero_iff]
    have hy' : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.mp hy
    have hz' : ‖z - y‖ < 2 * ((R - ρ) / 2) := by
      rw [← dist_eq_norm]
      exact hz
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ < R := by linarith
  have hFq : ∀ z ∈ ball (0 : S) R, DifferentiableAt ℂ (fun w => F (q, w)) z := fun z hz =>
    ((hFa (q, z) ⟨hq, hz⟩).comp_of_eq ((analyticAt_const (v := q)).prod analyticAt_id)
      rfl).differentiableAt
  have hbound : ∀ y ∈ closedBall (0 : S) ρ,
      ‖fderiv ℂ (fun w => F (q, w)) y‖ ≤ M / ((R - ρ) / 2) := fun y hy =>
    S_4_1_flow_uniqueness_v1.deriv_bound (fun w => F (q, w)) y ((R - ρ) / 2) M hr
      (fun z hz => (hFq z (hsub y hy hz)).differentiableWithinAt)
      (fun z hz => hFb (q, z) ⟨hq, hsub y hy hz⟩)
  have hM : 0 ≤ M / ((R - ρ) / 2) := (norm_nonneg _).trans (hbound 0 (by simpa using hρ0))
  have hlip : LipschitzOnWith (M / ((R - ρ) / 2)).toNNReal (fun w => F (q, w))
      (closedBall (0 : S) ρ) := by
    refine (convex_closedBall (0 : S) ρ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => hFq y ?_) (fun y hy => ?_)
    · have hy' : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.mp hy
      exact mem_ball_zero_iff.mpr (by linarith)
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM]
      exact hbound y hy
  have hc : ∀ γ : ℝ → S, (∀ s ∈ Icc (0 : ℝ) T',
      HasDerivWithinAt γ (F (q, γ s)) (Icc (0 : ℝ) T') s ∧ ‖γ s‖ ≤ ρ) →
      ContinuousOn γ (Icc (0 : ℝ) T') ∧
      (∀ s ∈ Ico (0 : ℝ) T', HasDerivWithinAt γ (F (q, γ s)) (Ici s) s) ∧
      ∀ s ∈ Ico (0 : ℝ) T', γ s ∈ closedBall (0 : S) ρ := by
    intro γ hγ
    refine ⟨fun s hs => (hγ s hs).1.continuousWithinAt, fun s hs => ?_, fun s hs => ?_⟩
    · exact (hγ s (Ico_subset_Icc_self hs)).1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    · exact mem_closedBall_zero_iff.mpr (hγ s (Ico_subset_Icc_self hs)).2
  obtain ⟨c1, d1, s1⟩ := hc γ₁ h1
  obtain ⟨c2, d2, s2⟩ := hc γ₂ h2
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ w => F (q, w))
    (s := fun _ => closedBall (0 : S) ρ) (fun _ _ => hlip) c1 d1 s1 c2 d2 s2
    (le_of_eq (by rw [h0, dist_self])) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

end ProjectiveTwistorEinsteinGerms.Cards
