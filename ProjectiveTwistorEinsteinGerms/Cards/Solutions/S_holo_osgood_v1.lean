module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.RCLike.Lemmas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Nat

/-- Iterated Cauchy estimates on nested balls: with step `s`, at distance `≤ R - k s` from `x`
the `k`-th derivative is bounded by `M s^{-k} ∏ ‖v i‖`. -/
theorem S_holo_osgood_v1.bound (hcb : T_holo_fderiv_cauchy_bound) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (f : E → ℂ) (hU : IsOpen U)
    (hC : ∀ m : ℕ, ContDiffOn ℂ m f U) (x : E) (R M s : ℝ) (hs : 0 < s)
    (hR : Metric.closedBall x R ⊆ U) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) :
    ∀ k : ℕ, ∀ y : E, dist y x ≤ R - k * s → ∀ v : Fin k → E,
      ‖iteratedFDeriv ℂ k f y v‖ ≤ M * (s⁻¹) ^ k * ∏ i, ‖v i‖ := by
  unfold T_holo_fderiv_cauchy_bound at hcb
  intro k
  induction k with
  | zero =>
    intro y hy v
    rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
    refine hM y ?_
    rw [Metric.mem_closedBall]
    simpa using hy
  | succ k ih =>
    intro y hy v
    have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
    rw [Nat.cast_succ] at hy
    have hyU : y ∈ U := hR (by rw [Metric.mem_closedBall]; nlinarith)
    have hdk : ∀ z ∈ U, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z := fun z hz =>
      ((hC (k + 1)).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    have hdist : ∀ z ∈ Metric.ball y s, dist z x ≤ R - k * s := by
      intro z hz
      have h1 := dist_triangle z y x
      have h2 : dist z y < s := hz
      nlinarith
    have hsub : Metric.ball y s ⊆ U := fun z hz =>
      hR (by rw [Metric.mem_closedBall]; have := hdist z hz; nlinarith)
    have hgd : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v))
        (Metric.ball y s) := fun z hz =>
      ((hdk z (hsub hz)).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
    have hgb : ∀ z ∈ Metric.ball y s, ‖iteratedFDeriv ℂ k f z (Fin.tail v)‖ ≤
        M * (s⁻¹) ^ k * ∏ i, ‖Fin.tail v i‖ := fun z hz => ih z (hdist z hz) (Fin.tail v)
    have h1 := hcb E (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y s _ hs hgd hgb
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (hdk y hyU)]
    calc ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y (v 0)‖
        ≤ ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y‖ * ‖v 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (s⁻¹) ^ k * (∏ i, ‖Fin.tail v i‖) / s * ‖v 0‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = M * (s⁻¹) ^ (k + 1) * ∏ i, ‖v i‖ := by
          rw [Fin.prod_univ_succ]
          simp only [Fin.tail]
          rw [div_eq_mul_inv]
          ring

/-- `(n+1)^n / n! ≤ e^(n+1)`. -/
theorem S_holo_osgood_v1.factorial (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h1 := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ,
    mul_comm (((n + 1 : ℕ) : ℝ)) ((n ! : ℕ) : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h1
  exact h1

theorem S_holo_osgood_v1 (h₁ : T_holo_contDiffOn) (h₂ : T_holo_fderiv_cauchy_bound)
    (h₃ : T_holo_iteratedFDeriv_comp_affine) : T_holo_osgood := by
  unfold T_holo_osgood
  intro E _ _ _ U f hU hf x hx
  have hProper : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  have hC : ∀ m : ℕ, ContDiffOn ℂ m f U := by
    unfold T_holo_contDiffOn at h₁
    exact h₁ E U f hU hf
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  have hR0 : 0 < ε / 2 := by linarith
  have hR : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hR)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR0.le))
  -- bound on the derivatives at the center
  have hDn : ∀ n : ℕ, ‖iteratedFDeriv ℂ n f x‖ ≤
      M * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹) ^ n := by
    intro n
    have hs : 0 < ε / 2 / ((n + 1 : ℕ) : ℝ) := by positivity
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hs.le) n)) (fun v => ?_)
    refine S_holo_osgood_v1.bound h₂ E U f hU hC x (ε / 2) M _ hs hR hM n x ?_ v
    rw [dist_self, sub_nonneg, mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_succ]
    nlinarith
  set r : ℝ := ε / 2 / Real.exp 1 with hr
  have hr0 : 0 < r := by positivity
  have hbound : ∀ n : ℕ, ‖((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x)‖ * r ^ n ≤
      M * Real.exp 1 := by
    intro n
    have hq : (ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r = ((n + 1 : ℕ) : ℝ) / Real.exp 1 := by
      rw [hr, inv_div, div_mul_div_comm, mul_comm (((n + 1 : ℕ) : ℝ)) (ε / 2),
        mul_div_mul_left _ _ hR0.ne']
    have key : ((n ! : ℕ) : ℝ)⁻¹ * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r) ^ n ≤ Real.exp 1 := by
      rw [hq, div_pow, ← mul_div_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity),
        ← pow_succ']
      exact S_holo_osgood_v1.factorial n
    calc ‖((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x)‖ * r ^ n
        = ((n ! : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * r ^ n := by
          rw [norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ ((n ! : ℕ) : ℝ)⁻¹ * (M * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹) ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDn n) (by positivity))
            (pow_nonneg hr0.le n)
      _ = M * (((n ! : ℕ) : ℝ)⁻¹ * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r) ^ n) := by
          rw [mul_pow]
          ring
      _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left key hM0
  -- the power series
  have hps : HasFPowerSeriesOnBall f
      (fun n => ((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) : FormalMultilinearSeries ℂ E ℂ) x
      (ENNReal.ofReal r) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hr0, ?_⟩
    · exact FormalMultilinearSeries.le_radius_of_bound _ (M * Real.exp 1)
        (r := r.toNNReal) (fun n => by rw [Real.coe_toNNReal _ hr0.le]; exact hbound n)
    · intro y hy
      rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
      obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℂ] E, ∀ t : ℂ, L t = t • y :=
        ⟨ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) y, fun t => by simp⟩
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hmaps : Set.MapsTo (fun t : ℂ => L t + x) (Metric.ball 0 (Real.exp 1)) U := by
        intro t ht
        rw [mem_ball_zero_iff] at ht
        apply hR
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, hL, norm_smul]
        calc ‖t‖ * ‖y‖ ≤ Real.exp 1 * (ε / 2 / Real.exp 1) :=
              mul_le_mul ht.le hy.le (norm_nonneg _) (Real.exp_pos 1).le
          _ = ε / 2 := by field_simp
      have hgd : DifferentiableOn ℂ (fun t : ℂ => f (L t + x)) (Metric.ball 0 (Real.exp 1)) :=
        hf.comp (L.differentiable.add_const x).differentiableOn hmaps
      have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp 1) := by
        rw [mem_ball_zero_iff, norm_one]
        exact he1
      have hT := Complex.hasSum_taylorSeries_on_ball hgd h1mem
      have h0U : L 0 + x ∈ U := by
        rw [map_zero, zero_add]
        exact hx
      have hterm : ∀ n : ℕ, (n ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
          iteratedDeriv n (fun t : ℂ => f (L t + x)) 0 =
          (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => y) := by
        intro n
        unfold T_holo_iteratedFDeriv_comp_affine at h₃
        have h : iteratedFDeriv ℂ n (fun t : ℂ => f (L t + x)) 0 (fun _ => 1) =
            iteratedFDeriv ℂ n f x (fun _ => y) := by
          have h' := h₃ ℂ E f U L x 0 n hU (hC n) h0U (fun _ => 1)
          rw [h', map_zero, zero_add]
          congr 1
          funext i
          show L 1 = y
          rw [hL, one_smul]
        rw [sub_zero, one_pow, one_smul, iteratedDeriv_eq_iteratedFDeriv, h]
      have hval : f (L 1 + x) = f (x + y) := by
        rw [hL, one_smul, add_comm]
      have hT' : HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => y))
          (f (L 1 + x)) := by
        rw [← funext hterm]
        exact hT
      rw [hval] at hT'
      exact hT'
  exact hps.analyticAt

end ProjectiveTwistorEinsteinGerms.Cards
