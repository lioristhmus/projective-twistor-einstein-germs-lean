module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_vanish_of_bound
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `e^x − 1 ≤ x e^x`. -/
theorem S_6_jet_ode_congruent_v1.exp_sub_one_le (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have hx := Real.one_sub_le_exp_neg x
  have hE : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_right hx (Real.exp_pos x).le
  nlinarith [hm, hE]

/-- `gronwallBound δ K e t ≤ (δ + e T) e^{K T}` for `δ, e, K ≥ 0` and `0 ≤ t ≤ T`. -/
theorem S_6_jet_ode_congruent_v1.gronwall_le (δ K e t T : ℝ) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (ht : 0 ≤ t) (htT : t ≤ T) :
    gronwallBound δ K e t ≤ (δ + e * T) * Real.exp (K * T) := by
  have h1 : gronwallBound δ K e t ≤ (δ + e * t) * Real.exp (K * t) := by
    by_cases hK0 : K = 0
    · subst hK0
      simp [gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 hK0]
      show δ * Real.exp (K * t) + e / K * (Real.exp (K * t) - 1) ≤ _
      have key := S_6_jet_ode_congruent_v1.exp_sub_one_le (K * t)
      have h2 : e / K * (Real.exp (K * t) - 1) ≤ e / K * (K * t * Real.exp (K * t)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg he hK)
      have h3 : e / K * (K * t * Real.exp (K * t)) = e * t * Real.exp (K * t) := by
        rw [div_mul_eq_mul_div, div_eq_iff hK0]
        ring
      nlinarith [h2, h3]
  have hle1 : δ + e * t ≤ δ + e * T := by nlinarith
  have hle2 : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hK)
  have hnn : 0 ≤ δ + e * T := by nlinarith
  exact h1.trans (mul_le_mul hle1 hle2 (Real.exp_pos _).le hnn)

theorem S_6_jet_ode_congruent_v1 (h₁ : T_6_jet_coeff_vanish_of_bound) :
    T_6_jet_ode_congruent := by
  unfold T_6_jet_coeff_vanish_of_bound at h₁
  unfold T_6_jet_ode_congruent
  intro S _ _ _ N F₁ F₂ Φ₁ Φ₂ D r T C C₀ K hr hF hL hΦ hd
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ε ∈ Metric.ball (0 : ℂ) r,
      ‖Φ₁ ε t - Φ₂ ε t‖ ≤ (C₀ + C * T) * Real.exp (K * T) * ‖ε‖ ^ (N + 1) := by
    intro t ht ε hε
    have hT : 0 ≤ T := ht.1.trans ht.2
    have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    -- signs of the constants, from a point `ε₀ ≠ 0` of the ball
    set ε₀ : ℂ := ((r / 2 : ℝ) : ℂ) with hε₀
    have hn₀ : ‖ε₀‖ = r / 2 := by
      rw [hε₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hε₀B : ε₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, hn₀]
      linarith
    have hw₀ : 0 < ‖ε₀‖ ^ (N + 1) := by
      rw [hn₀]
      exact pow_pos (by linarith) _
    obtain ⟨h00, hsol0⟩ := hΦ ε₀ hε₀B
    have hC₀ : 0 ≤ C₀ := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.mp hneg) hw₀
      linarith [norm_nonneg (Φ₁ ε₀ 0 - Φ₂ ε₀ 0)]
    have hC : 0 ≤ C := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.mp hneg) hw₀
      have hF0 := hF ε₀ hε₀B 0 h0T _ (hsol0 0 h0T).2.2.1
      linarith [norm_nonneg (F₁ ε₀ 0 (Φ₁ ε₀ 0) - F₂ ε₀ 0 (Φ₁ ε₀ 0))]
    obtain ⟨h0, hsol⟩ := hΦ ε hε
    have key := dist_le_of_approx_trajectories_ODE_of_mem (v := F₂ ε)
      (s := fun _ => D) (K := K) (f' := fun s => F₁ ε s (Φ₁ ε s))
      (g' := fun s => F₂ ε s (Φ₂ ε s)) (εf := C * ‖ε‖ ^ (N + 1)) (εg := 0)
      (δ := C₀ * ‖ε‖ ^ (N + 1))
      (fun s hs => hL ε hε s (Set.Ico_subset_Icc_self hs))
      (fun s hs => (hsol s hs).1.continuousWithinAt)
      (fun s hs => (hsol s (Set.Ico_subset_Icc_self hs)).1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => by
        rw [dist_eq_norm]
        exact hF ε hε s (Set.Ico_subset_Icc_self hs) _
          (hsol s (Set.Ico_subset_Icc_self hs)).2.2.1)
      (fun s hs => (hsol s (Set.Ico_subset_Icc_self hs)).2.2.1)
      (fun s hs => (hsol s hs).2.1.continuousWithinAt)
      (fun s hs => (hsol s (Set.Ico_subset_Icc_self hs)).2.1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => by simp)
      (fun s hs => (hsol s (Set.Ico_subset_Icc_self hs)).2.2.2)
      (by rw [dist_eq_norm]; exact h0) t ht
    rw [add_zero, sub_zero, dist_eq_norm] at key
    have hw : 0 ≤ ‖ε‖ ^ (N + 1) := pow_nonneg (norm_nonneg ε) _
    have hg := S_6_jet_ode_congruent_v1.gronwall_le (C₀ * ‖ε‖ ^ (N + 1)) K
      (C * ‖ε‖ ^ (N + 1)) t T K.2 (mul_nonneg hC₀ hw) (mul_nonneg hC hw) ht.1 ht.2
    exact (key.trans hg).trans_eq (by ring)
  refine ⟨hbound, ?_⟩
  intro t ht
  refine h₁ S (fun ε => Φ₁ ε t - Φ₂ ε t) N r ((C₀ + C * T) * Real.exp (K * T)) hr
    ((hd t ht).1.fun_sub (hd t ht).2) ?_
  intro ε hε
  exact hbound t ht ε hε

end ProjectiveTwistorEinsteinGerms.Cards
