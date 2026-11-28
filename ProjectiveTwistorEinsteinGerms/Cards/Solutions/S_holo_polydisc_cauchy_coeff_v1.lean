module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_polydisc_cauchy_coeff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_iteratedFDeriv
public import ProjectiveTwistorEinsteinGerms.Spinor.GeneralRecords
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One-variable Cauchy formula for derivatives at the center, in the form used here. -/
theorem S_holo_polydisc_cauchy_coeff_v1.cauchy1 (g : ℂ → ℂ) (s : ℝ) (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 s)) (m : ℕ) :
    iteratedDeriv m g 0 = (m.factorial : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      circleIntegral (fun z => z ^ (-(m : ℤ) - 1) * g z) 0 s := by
  have h := hg.circleIntegral_one_div_sub_center_pow_smul hs m
  have e : circleIntegral (fun z => z ^ (-(m : ℤ) - 1) * g z) 0 s =
      circleIntegral (fun z => (1 / (z - 0) ^ (m + 1)) • g z) 0 s := by
    refine circleIntegral.integral_congr hs.le (fun z _ => ?_)
    show z ^ (-(m : ℤ) - 1) * g z = (1 / (z - 0) ^ (m + 1)) • g z
    rw [smul_eq_mul, sub_zero, one_div, ← zpow_natCast, ← zpow_neg]
    congr 2
    omega
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [e, h, smul_eq_mul]
  calc iteratedDeriv m g 0 = ((m.factorial : ℂ) * (m.factorial : ℂ)⁻¹) *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (2 * Real.pi * Complex.I)) * iteratedDeriv m g 0 := by
        rw [mul_inv_cancel₀ h1, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, one_mul]
    _ = _ := by ring

/-- A derivative along a fixed direction is a one-variable derivative along the line. -/
theorem S_holo_polydisc_cauchy_coeff_v1.line (h₂ : T_holo_iteratedFDeriv_comp_affine)
    (F : (Fin 2 → ℂ) → ℂ) (U : Set (Fin 2 → ℂ)) (hU : IsOpen U)
    (hF : ∀ n : ℕ, ContDiffOn ℂ n F U) (y e : Fin 2 → ℂ) (hy : y ∈ U) (m : ℕ) :
    iteratedFDeriv ℂ m F y (fun _ => e) = iteratedDeriv m (fun t : ℂ => F (t • e + y)) 0 := by
  unfold T_holo_iteratedFDeriv_comp_affine at h₂
  have h : iteratedFDeriv ℂ m (fun t : ℂ => F (t • e + y)) 0 (fun _ => 1) =
      iteratedFDeriv ℂ m F (ContinuousLinearMap.toSpanSingleton ℂ e 0 + y)
        (fun _ => ContinuousLinearMap.toSpanSingleton ℂ e 1) :=
    h₂ ℂ (Fin 2 → ℂ) F U (ContinuousLinearMap.toSpanSingleton ℂ e) y 0 m hU (hF m)
      (by rw [map_zero, zero_add]; exact hy) (fun _ => 1)
  rw [map_zero, zero_add, ContinuousLinearMap.toSpanSingleton_apply_one] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, h]

theorem S_holo_polydisc_cauchy_coeff_v1.vec1 (t : ℂ) :
    t • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0 = ![0, t] := by
  funext i
  fin_cases i <;> simp

theorem S_holo_polydisc_cauchy_coeff_v1.vec2 (t u : ℂ) :
    t • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) + (u • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0) =
      ![t, u] := by
  funext i
  fin_cases i <;> simp

theorem S_holo_polydisc_cauchy_coeff_v1.memb (δ : ℝ) (hδ : 0 < δ) (t u : ℂ) (ht : ‖t‖ < δ)
    (hu : ‖u‖ < δ) : (![t, u] : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) δ := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
  intro i
  fin_cases i
  · exact ht
  · exact hu

theorem S_holo_polydisc_cauchy_coeff_v1 (h₁ : T_holo_osgood)
    (h₂ : T_holo_iteratedFDeriv_comp_affine) (h₃ : T_holo_iteratedFDeriv_iteratedFDeriv) :
    T_holo_polydisc_cauchy_coeff := by
  unfold T_holo_polydisc_cauchy_coeff
  unfold T_holo_osgood at h₁
  unfold T_holo_iteratedFDeriv_iteratedFDeriv at h₃
  intro f δ s hf hs hsδ N v a hv
  have hδ : 0 < δ := hs.trans hsδ
  have h0 : (0 : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) δ := Metric.mem_ball_self hδ
  have hfan : AnalyticOnNhd ℂ f (Metric.ball 0 δ) := h₁ (Fin 2 → ℂ) _ f Metric.isOpen_ball hf
  have haN : a ≤ N := by
    have h1 := (Spinor.onesCount v).isLt
    have h2 : (Spinor.onesCount v : ℕ) = a := hv
    omega
  obtain ⟨k, rfl⟩ : ∃ k, N = a + k := ⟨N - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  -- reorder the directions: `a` copies of `e₁`, then `k` copies of `e₀`
  obtain ⟨σ, hσ⟩ := Spinor.exists_perm_of_onesCount_eq v
    (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin k => (0 : Fin 2))) (by
      apply Fin.ext
      show (∑ i, ((v i : Fin 2) : ℕ)) =
        ∑ i, ((Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin k => (0 : Fin 2)) i :
          Fin 2) : ℕ)
      rw [hv, Fin.sum_univ_add]
      simp)
  have hvec : (fun i => (Pi.single (v i) (1 : ℂ) : Fin 2 → ℂ)) ∘ σ =
      Fin.append (fun _ : Fin a => (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ))
        (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) := by
    funext i
    have hi := congrFun hσ i
    simp only [Function.comp_apply] at hi ⊢
    rw [hi]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hφ : AnalyticOnNhd ℂ (fun y => iteratedFDeriv ℂ k f y
      (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) (Metric.ball 0 δ) :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin 2 → ℂ) ℂ
      (fun _ => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))).comp_analyticOnNhd (hfan.iteratedFDeriv k)
  have E1 : iteratedFDeriv ℂ (a + k) f 0 (fun i => (Pi.single (v i) (1 : ℂ) : Fin 2 → ℂ)) =
      iteratedFDeriv ℂ a (fun y => iteratedFDeriv ℂ k f y
        (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) 0
        (fun _ : Fin a => (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ)) := by
    rw [h₃ (Fin 2 → ℂ) f _ 0 Metric.isOpen_ball hfan h0 a k, ← hvec,
      (hfan 0 h0).contDiffAt.iteratedFDeriv_comp_perm]
  have hdφ : DifferentiableOn ℂ (fun t : ℂ => iteratedFDeriv ℂ k f
      (t • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0)
      (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) (Metric.closedBall 0 s) :=
    hφ.differentiableOn.comp
      (by fun_prop : Differentiable ℂ
        (fun t : ℂ => t • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0)).differentiableOn
      (fun t ht => by
        show t • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0 ∈ Metric.ball (0 : Fin 2 → ℂ) δ
        rw [S_holo_polydisc_cauchy_coeff_v1.vec1]
        exact S_holo_polydisc_cauchy_coeff_v1.memb δ hδ 0 t (by rw [norm_zero]; exact hδ)
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp ht) hsδ))
  have E2 : iteratedFDeriv ℂ a (fun y => iteratedFDeriv ℂ k f y
        (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) 0
        (fun _ : Fin a => (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ)) =
      (a.factorial : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        circleIntegral (fun w1 : ℂ => w1 ^ (-(a : ℤ) - 1) * iteratedFDeriv ℂ k f
          (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0)
          (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) 0 s := by
    rw [S_holo_polydisc_cauchy_coeff_v1.line h₂ _ _ Metric.isOpen_ball
      (fun _ => hφ.contDiffOn_of_completeSpace) 0 _ h0 a]
    exact S_holo_polydisc_cauchy_coeff_v1.cauchy1 _ s hs hdφ a
  have E3 : circleIntegral (fun w1 : ℂ => w1 ^ (-(a : ℤ) - 1) * iteratedFDeriv ℂ k f
          (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0)
          (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) 0 s =
      ((k.factorial : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
        circleIntegral (fun w1 : ℂ =>
          circleIntegral (fun w0 : ℂ =>
            w0 ^ (-((k : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * f ![w0, w1]) 0 s) 0 s := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hs.le (fun w1 hw1 => ?_)
    show w1 ^ (-(a : ℤ) - 1) * iteratedFDeriv ℂ k f
          (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0)
          (fun _ : Fin k => (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) =
      ((k.factorial : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
        circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((k : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * f ![w0, w1]) 0 s
    have hw1' : ‖w1‖ = s := mem_sphere_zero_iff_norm.mp hw1
    have hw1δ : ‖w1‖ < δ := by rw [hw1']; exact hsδ
    have hy : w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0 ∈ Metric.ball (0 : Fin 2 → ℂ) δ := by
      rw [S_holo_polydisc_cauchy_coeff_v1.vec1]
      exact S_holo_polydisc_cauchy_coeff_v1.memb δ hδ 0 w1 (by rw [norm_zero]; exact hδ) hw1δ
    have hdi : DifferentiableOn ℂ (fun t : ℂ => f (t • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
        (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0))) (Metric.closedBall 0 s) :=
      hf.comp
        (by fun_prop : Differentiable ℂ (fun t : ℂ => t • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
          (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0))).differentiableOn
        (fun t ht => by
          show t • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
            (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0) ∈ Metric.ball (0 : Fin 2 → ℂ) δ
          rw [S_holo_polydisc_cauchy_coeff_v1.vec2]
          exact S_holo_polydisc_cauchy_coeff_v1.memb δ hδ t w1
            (lt_of_le_of_lt (mem_closedBall_zero_iff.mp ht) hsδ) hw1δ)
    have hI : circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((k : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * f ![w0, w1]) 0 s =
        w1 ^ (-(a : ℤ) - 1) * circleIntegral (fun w0 : ℂ => w0 ^ (-((k : ℕ) : ℤ) - 1) *
          f (w0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
            (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0))) 0 s := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hs.le (fun w0 _ => ?_)
      show w0 ^ (-((k : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * f ![w0, w1] =
        w1 ^ (-(a : ℤ) - 1) * (w0 ^ (-((k : ℕ) : ℤ) - 1) *
          f (w0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
            (w1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) + 0)))
      rw [S_holo_polydisc_cauchy_coeff_v1.vec2]
      ring
    rw [S_holo_polydisc_cauchy_coeff_v1.line h₂ f _ Metric.isOpen_ball
      (fun _ => hfan.contDiffOn_of_completeSpace) _ _ hy k,
      S_holo_polydisc_cauchy_coeff_v1.cauchy1 _ s hs hdi k, hI]
    ring
  rw [E1, E2, E3, Nat.cast_mul]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
