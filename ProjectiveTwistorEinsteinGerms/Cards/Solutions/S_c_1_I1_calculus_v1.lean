module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_I1_calculus_v1.mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (w : ℂ)
    (hw : ‖w‖ ≤ ‖x 1‖) : Function.update x 1 w ∈ c1Polydisc ρ := by
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x 1 w ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro i
  by_cases hi : i = 1
  · subst hi
    rw [Function.update_self]
    exact hw.trans_lt ((norm_le_pi_norm x 1).trans_lt hx')
  · rw [Function.update_of_ne hi]
    exact (norm_le_pi_norm x i).trans_lt hx'

theorem S_c_1_I1_calculus_v1.norm_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (w : ℂ) :
    ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg w) hs.2

theorem S_c_1_I1_calculus_v1.at_rep (x : C1Pt) (t : ℂ) :
    Function.update x 1 t = x + (t - x 1) • (Pi.single 1 1 : C1Pt) := by
  funext i
  by_cases hi : i = 1
  · subst hi
    simp
  · simp [hi]

theorem S_c_1_I1_calculus_v1.at_deriv (F : C1Pt → ℂ) (x : C1Pt) (t : ℂ)
    (hF : DifferentiableAt ℂ F (Function.update x 1 t)) :
    HasDerivAt (fun s => F (Function.update x 1 s)) (c1D 1 F (Function.update x 1 t)) t := by
  have hg : HasDerivAt (fun s : ℂ => x + (s - x 1) • (Pi.single 1 1 : C1Pt))
      ((1 : ℂ) • (Pi.single 1 1 : C1Pt)) t :=
    (((hasDerivAt_id' (x := t)).sub_const (x 1)).smul_const _).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq t hg (S_c_1_I1_calculus_v1.at_rep x t)
  rw [one_smul] at h
  have hfun : (fun s => F (Function.update x 1 s)) =
      F ∘ fun s : ℂ => x + (s - x 1) • (Pi.single 1 1 : C1Pt) := by
    funext s
    rw [Function.comp_apply, S_c_1_I1_calculus_v1.at_rep x s]
  rw [hfun]
  exact h

/-- A partial derivative is the derivative along the coordinate line. -/
theorem S_c_1_I1_calculus_v1.D_line (F : C1Pt → ℂ) (x : C1Pt) (i : Fin 4)
    (hF : DifferentiableAt ℂ F x) :
    deriv (fun s : ℂ => F (x + s • (Pi.single i 1 : C1Pt))) 0 = c1D i F x := by
  have hg : HasDerivAt (fun s : ℂ => x + s • (Pi.single i 1 : C1Pt))
      ((1 : ℂ) • (Pi.single i 1 : C1Pt)) 0 :=
    ((hasDerivAt_id' (x := (0 : ℂ))).smul_const _).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [one_smul] at h
  exact h.deriv

theorem S_c_1_I1_calculus_v1.line (G : C1Pt → ℂ) (P : C1Pt) (a : Fin 4) (c : ℂ)
    (hG : DifferentiableAt ℂ G P) :
    HasDerivAt (fun z : ℂ => G (P + (c * z) • (Pi.single a 1 : C1Pt))) (c * c1D a G P) 0 := by
  have hg : HasDerivAt (fun z : ℂ => P + (c * z) • (Pi.single a 1 : C1Pt))
      ((c * 1) • (Pi.single a 1 : C1Pt)) 0 :=
    (((hasDerivAt_id' (x := (0 : ℂ))).const_mul c).smul_const _).const_add P
  have h := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [mul_one, map_smul, smul_eq_mul] at h
  exact h

theorem S_c_1_I1_calculus_v1.vec_one (x : C1Pt) (σ z : ℂ) :
    Function.update (x + z • (Pi.single 1 1 : C1Pt)) 1 (σ * (x + z • (Pi.single 1 1 : C1Pt)) 1) =
      Function.update x 1 (σ * x 1) + (σ * z) • (Pi.single 1 1 : C1Pt) := by
  funext i
  by_cases hi : i = 1
  · subst hi
    simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    ring
  · simp only [Function.update_of_ne hi, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi,
      smul_eq_mul, mul_zero, add_zero]

theorem S_c_1_I1_calculus_v1.vec_ne (x : C1Pt) (σ z : ℂ) (a : Fin 4) (ha : a ≠ 1) :
    Function.update (x + z • (Pi.single a 1 : C1Pt)) 1 (σ * (x + z • (Pi.single a 1 : C1Pt)) 1) =
      Function.update x 1 (σ * x 1) + (1 * z) • (Pi.single a 1 : C1Pt) := by
  funext i
  by_cases hi : i = 1
  · subst hi
    simp only [Function.update_self, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Ne.symm ha), smul_eq_mul, mul_zero, add_zero]
  · simp only [Function.update_of_ne hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]

theorem S_c_1_I1_calculus_v1 (h₁ : T_holo_interval_integral_fderiv)
    (h₂ : T_c_1_partial_calculus) : T_c_1_I1_calculus := by
  have hII := h₁
  unfold T_holo_interval_integral_fderiv at hII
  have hpc := h₂
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_I1_calculus
  intro ρ k hk
  have hU : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
  have hmem : ∀ y ∈ c1Polydisc ρ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.update y 1 ((s : ℂ) * y 1) ∈ c1Polydisc ρ := fun y hy s hs =>
    S_c_1_I1_calculus_v1.mem ρ y hy _ (S_c_1_I1_calculus_v1.norm_le s hs (y 1))
  have hap : Differentiable ℂ (fun y : C1Pt => y 1) := differentiable_apply 1
  have hL : ∀ σ : ℂ, Differentiable ℂ (fun y : C1Pt => Function.update y 1 (σ * y 1)) := by
    intro σ
    have hrep : (fun y : C1Pt => Function.update y 1 (σ * y 1)) =
        fun y => y + (σ * y 1 - y 1) • (Pi.single 1 1 : C1Pt) := by
      funext y
      exact S_c_1_I1_calculus_v1.at_rep y _
    rw [hrep]
    exact differentiable_id.add (((hap.const_mul σ).sub hap).smul_const _)
  have hpath : Continuous (fun p : C1Pt × ℝ => Function.update p.1 1 ((p.2 : ℂ) * p.1 1)) :=
    continuous_fst.update 1
      ((Complex.continuous_ofReal.comp continuous_snd).mul ((continuous_apply 1).comp continuous_fst))
  have hcont : ContinuousOn
      (fun p : C1Pt × ℝ => p.1 1 * k (Function.update p.1 1 ((p.2 : ℂ) * p.1 1)))
      (c1Polydisc ρ ×ˢ Set.Icc 0 1) :=
    ((continuous_apply 1).comp continuous_fst).continuousOn.mul
      (hk.continuousOn.comp hpath.continuousOn fun p hp => hmem p.1 hp.1 p.2 hp.2)
  have hdx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ c1Polydisc ρ,
      DifferentiableAt ℂ (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) y := by
    intro s hs y hy
    have hk' : DifferentiableAt ℂ k (Function.update y 1 ((s : ℂ) * y 1)) :=
      hk.differentiableAt (hU.mem_nhds (hmem y hy s hs))
    exact (hap y).mul (hk'.comp y (hL s y))
  obtain ⟨hDI, hfd⟩ := hII C1Pt (c1Polydisc ρ)
    (fun y s => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) 0 1 hU zero_le_one hcont
    (fun s hs y hy => (hdx s hs y hy).differentiableWithinAt)
  refine ⟨hDI, ?_, ?_⟩
  · intro x hx
    have h1 : fderiv ℂ (c1I1 k) x (Pi.single 1 1) = ∫ s in (0 : ℝ)..1,
        fderiv ℂ (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) x
          (Pi.single 1 1) := hfd x hx _
    have hval : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℂ (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) x
            (Pi.single 1 1) =
          k (Function.update x 1 ((s : ℂ) * x 1)) +
            (s : ℂ) * (c1D 1 k (Function.update x 1 ((s : ℂ) * x 1)) * x 1) := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hk' : DifferentiableAt ℂ k (Function.update x 1 ((s : ℂ) * x 1)) :=
        hk.differentiableAt (hU.mem_nhds (hmem x hx s hs'))
      have hd : HasDerivAt (fun z : ℂ => (x 1 + z) *
          k (Function.update x 1 ((s : ℂ) * x 1) + ((s : ℂ) * z) • (Pi.single 1 1 : C1Pt)))
          (k (Function.update x 1 ((s : ℂ) * x 1)) +
            (s : ℂ) * (c1D 1 k (Function.update x 1 ((s : ℂ) * x 1)) * x 1)) 0 := by
        have hl := S_c_1_I1_calculus_v1.line k _ 1 (s : ℂ) hk'
        refine (((hasDerivAt_id' (x := (0 : ℂ))).const_add (x 1)).mul hl).congr_deriv ?_
        rw [mul_zero, zero_smul, add_zero, add_zero, one_mul]
        ring
      show c1D 1 (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) x = _
      rw [← S_c_1_I1_calculus_v1.D_line _ x 1 (hdx s hs' x hx), ← hd.deriv]
      congr 1
      funext z
      show (x + z • (Pi.single 1 1 : C1Pt)) 1 * k (Function.update (x + z • (Pi.single 1 1 : C1Pt))
        1 ((s : ℂ) * (x + z • (Pi.single 1 1 : C1Pt)) 1)) = _
      rw [S_c_1_I1_calculus_v1.vec_one]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    have hD1 : DifferentiableOn ℂ (c1D 1 k) (c1Polydisc ρ) := (hpc _ k hU hk).1 1
    have hpathx : Continuous (fun t : ℝ => Function.update x 1 ((t : ℂ) * x 1)) :=
      continuous_const.update 1 (Complex.continuous_ofReal.mul continuous_const)
    have hmapsx : Set.MapsTo (fun t : ℝ => Function.update x 1 ((t : ℂ) * x 1))
        (Set.uIcc 0 1) (c1Polydisc ρ) :=
      fun t ht => hmem x hx t (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    have hint : IntervalIntegrable (fun s : ℝ => k (Function.update x 1 ((s : ℂ) * x 1)) +
        (s : ℂ) * (c1D 1 k (Function.update x 1 ((s : ℂ) * x 1)) * x 1))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      exact (hk.continuousOn.comp hpathx.continuousOn hmapsx).add
        (Complex.continuous_ofReal.continuousOn.mul
          ((hD1.continuousOn.comp hpathx.continuousOn hmapsx).mul continuousOn_const))
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * k (Function.update x 1 ((t : ℂ) * x 1)))
          (k (Function.update x 1 ((s : ℂ) * x 1)) +
            (s : ℂ) * (c1D 1 k (Function.update x 1 ((s : ℂ) * x 1)) * x 1)) s := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hk' : DifferentiableAt ℂ k (Function.update x 1 ((s : ℂ) * x 1)) :=
        hk.differentiableAt (hU.mem_nhds (hmem x hx s hs'))
      have hc1 := (S_c_1_I1_calculus_v1.at_deriv k x _ hk').comp (s : ℂ)
        (hasDerivAt_mul_const (x 1))
      have hc2 := (hasDerivAt_id' (x := (s : ℂ))).mul hc1
      rw [one_mul] at hc2
      exact hc2.comp_ofReal
    have hfin := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint
    show fderiv ℂ (c1I1 k) x (Pi.single 1 1) = k x
    rw [h1, intervalIntegral.integral_congr hval, hfin]
    simp
  · intro a ha x hx
    have h1 : fderiv ℂ (c1I1 k) x (Pi.single a 1) = ∫ s in (0 : ℝ)..1,
        fderiv ℂ (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) x
          (Pi.single a 1) := hfd x hx _
    have hval : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℂ (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) x
            (Pi.single a 1) =
          x 1 * c1D a k (Function.update x 1 ((s : ℂ) * x 1)) := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hk' : DifferentiableAt ℂ k (Function.update x 1 ((s : ℂ) * x 1)) :=
        hk.differentiableAt (hU.mem_nhds (hmem x hx s hs'))
      have hd : HasDerivAt (fun z : ℂ => x 1 *
          k (Function.update x 1 ((s : ℂ) * x 1) + (1 * z) • (Pi.single a 1 : C1Pt)))
          (x 1 * c1D a k (Function.update x 1 ((s : ℂ) * x 1))) 0 :=
        ((S_c_1_I1_calculus_v1.line k _ a 1 hk').const_mul (x 1)).congr_deriv
          (by rw [one_mul])
      show c1D a (fun y : C1Pt => y 1 * k (Function.update y 1 ((s : ℂ) * y 1))) x = _
      rw [← S_c_1_I1_calculus_v1.D_line _ x a (hdx s hs' x hx), ← hd.deriv]
      congr 1
      funext z
      show (x + z • (Pi.single a 1 : C1Pt)) 1 * k (Function.update (x + z • (Pi.single a 1 : C1Pt))
        1 ((s : ℂ) * (x + z • (Pi.single a 1 : C1Pt)) 1)) = _
      rw [S_c_1_I1_calculus_v1.vec_ne _ _ _ _ ha]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm ha), smul_eq_mul,
        mul_zero, add_zero]
    show fderiv ℂ (c1I1 k) x (Pi.single a 1) = c1I1 (c1D a k) x
    rw [h1, intervalIntegral.integral_congr hval]
    rfl

end ProjectiveTwistorEinsteinGerms.Cards
