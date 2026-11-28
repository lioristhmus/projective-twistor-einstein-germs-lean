module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_tractor_transport_inverse_bound_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Topology
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators

private abbrev trb_Param (Q : Type) := (Q × (Point × Point)) × ℂ

private theorem trb_tractorVecDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {σ ρ : E → ℂ} {μ : E → Point} {x : E} (hσ : DifferentiableAt ℂ σ x)
    (hμ : ∀ m, DifferentiableAt ℂ (fun y => μ y m) x) (hρ : DifferentiableAt ℂ ρ x)
    (l : Fin 6) : DifferentiableAt ℂ (fun y => trVec (σ y) (μ y) (ρ y) l) x := by
  by_cases h0 : l = 0
  · simpa only [trVec, ite_eq_left h0] using hσ
  · by_cases h5 : l = 5
    · simpa only [trVec, ite_eq_right h0, ite_eq_left h5] using hρ
    · simpa only [trVec, ite_eq_right h0, ite_eq_right h5] using hμ (trUnIdx l)

private theorem trb_trIdx_ne_zero (p : Index) : trIdx p ≠ 0 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

private theorem trb_trIdx_ne_five (p : Index) : trIdx p ≠ 5 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

private theorem trb_trIdx_trUnIdx {a : Fin 6} (ha0 : a ≠ 0) (ha5 : a ≠ 5) :
    trIdx (trUnIdx a) = a := by
  fin_cases a <;> simp_all [trIdx, trUnIdx]

private theorem trb_trUnIdx_trIdx (p : Index) : trUnIdx (trIdx p) = p := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

private theorem trb_trMu_single (a : Fin 6) :
    trMu (Pi.single a (1 : ℂ)) = if a = 0 ∨ a = 5 then 0 else Pi.single (trUnIdx a) 1 := by
  ext p
  dsimp [trMu]
  split_ifs with ha
  · rcases ha with rfl | rfl
    · simp [Pi.single_eq_of_ne (trb_trIdx_ne_zero p)]
    · simp [Pi.single_eq_of_ne (trb_trIdx_ne_five p)]
  · have ha0 : a ≠ 0 := fun h => ha (Or.inl h)
    have ha5 : a ≠ 5 := fun h => ha (Or.inr h)
    simp only [Pi.single_apply]
    congr 1
    exact propext ⟨fun h => by rw [← h, trb_trUnIdx_trIdx],
      fun h => by rw [h, trb_trIdx_trUnIdx ha0 ha5]⟩

private theorem trb_metricPair_single (A : Matrix Index Index ℂ) (i j : Index) :
    metricPair A (Pi.single i 1) (Pi.single j 1) = A i j := by
  unfold metricPair
  rw [Matrix.mulVec_single_one]
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

private theorem trb_trFormMatAt_entry (A : Matrix Index Index ℂ) (a b : Fin 6) :
    trFormMatAt A a b =
      if a = 0 then (if b = 5 then 1 else 0)
      else if a = 5 then (if b = 0 then 1 else 0)
      else if b = 0 ∨ b = 5 then 0
      else A (trUnIdx a) (trUnIdx b) := by
  dsimp only [trFormMatAt, Matrix.of_apply, trFormAt]
  by_cases ha0 : a = 0
  · subst ha0
    rw [trb_trMu_single 0]
    simp only [true_or, ite_true, Pi.single_eq_same, one_mul,
      metricPair, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Pi.single_eq_of_ne (by decide : (5 : Fin 6) ≠ 0), zero_mul, add_zero]
    by_cases hb5 : b = 5
    · subst hb5; simp
    · simp [hb5]
  · by_cases ha5 : a = 5
    · subst ha5
      rw [trb_trMu_single 5]
      simp only [show (5 : Fin 6) ≠ 0 by decide, ite_false, or_true, ite_true, Pi.single_eq_same,
        one_mul, metricPair, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Pi.single_eq_of_ne (by decide : (0 : Fin 6) ≠ 5), zero_mul, zero_add]
      by_cases hb0 : b = 0
      · subst hb0; simp
      · simp [hb0]
    · have ha : ¬(a = 0 ∨ a = 5) := fun h => h.elim ha0 ha5
      rw [trb_trMu_single a, ite_eq_right (fun h => (ha h).elim), Pi.single_eq_of_ne (Ne.symm ha0),
        Pi.single_eq_of_ne (Ne.symm ha5), zero_mul, zero_mul, add_zero, zero_add]
      simp only [ha0, ha5, ite_false]
      by_cases hb : b = 0 ∨ b = 5
      · rw [trb_trMu_single b]
        simp only [hb, ite_true, metricPair, Matrix.mulVec_zero, dotProduct_zero]
      · rw [trb_trMu_single b]
        simp only [hb, ite_false, trb_metricPair_single]

private theorem trb_trFormMatAt_inv_mul (m : Matrix Index Index ℂ) (hm : m.det ≠ 0) :
    trFormMatAt m⁻¹ * trFormMatAt m = 1 := by
  have hMinv : m⁻¹ * m = 1 := Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.mpr hm)
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [trb_trFormMatAt_entry]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [hb0, Ne.symm hb0]
  · by_cases ha5 : a = 5
    · subst ha5
      by_cases hb5 : b = 5
      · subst hb5; simp
      · simp [hb5, Ne.symm hb5]
    · by_cases hb0 : b = 0
      · subst hb0; simp [ha0, ha5]
      · by_cases hb5 : b = 5
        · subst hb5; simp [ha0, ha5]
        · have h1 : (1 : Fin 6) ≠ 0 ∧ (1 : Fin 6) ≠ 5 := by decide
          have h2 : (2 : Fin 6) ≠ 0 ∧ (2 : Fin 6) ≠ 5 := by decide
          have h3 : (3 : Fin 6) ≠ 0 ∧ (3 : Fin 6) ≠ 5 := by decide
          have h4 : (4 : Fin 6) ≠ 0 ∧ (4 : Fin 6) ≠ 5 := by decide
          have hu1 : trUnIdx 1 = (0, 0) := by decide
          have hu2 : trUnIdx 2 = (0, 1) := by decide
          have hu3 : trUnIdx 3 = (1, 0) := by decide
          have hu4 : trUnIdx 4 = (1, 1) := by decide
          have hsum := congrFun (congrFun hMinv (trUnIdx a)) (trUnIdx b)
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at hsum
          have heq : trUnIdx a = trUnIdx b ↔ a = b :=
            ⟨fun h => by rw [← trb_trIdx_trUnIdx ha0 ha5, h, trb_trIdx_trUnIdx hb0 hb5],
              fun h => by rw [h]⟩
          simp only [ha0, ha5, hb0, hb5, or_self, ite_false,
            show (5 : Fin 6) ≠ 0 by decide, show (0 : Fin 6) ≠ 5 by decide,
            h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, ite_true,
            mul_zero, zero_add, add_zero, Matrix.one_apply, ← heq, hu1, hu2, hu3, hu4]
          simpa only [add_assoc] using hsum

private theorem trb_normSq_hasDerivAt (f : ℝ → ℂ) (w : ℂ) (s : ℝ)
    (hf : HasDerivAt f w s) :
    HasDerivAt (fun r => Complex.normSq (f r))
      (2 * ((f s).re * w.re + (f s).im * w.im)) s := by
  have hRe : HasDerivAt (fun r => (f r).re) w.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hIm : HasDerivAt (fun r => (f r).im) w.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hEq : (fun r => Complex.normSq (f r)) =
      fun r => (f r).re * (f r).re + (f r).im * (f r).im := by
    funext r
    simp [Complex.normSq_apply]
  rw [hEq]
  refine ((hRe.mul hRe).add (hIm.mul hIm)).congr_deriv ?_
  ring

private theorem trb_gronwall_vec (K : ℝ) (hK : 0 ≤ K) (u : ℝ → Fin 6 → ℂ)
    (v : ℝ → Fin 6 → ℂ)
    (hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ l : Fin 6, HasDerivAt (fun r => u r l) (v s l) s)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ l : Fin 6, ‖v s l‖ ≤ K * ∑ j : Fin 6, ‖u s j‖) :
    ∀ l : Fin 6, ‖u 1 l‖ ≤ Real.exp (6 * K) * Real.sqrt (∑ j : Fin 6, Complex.normSq (u 0 j)) := by
  let E : ℝ → ℝ := fun s => ∑ l : Fin 6, Complex.normSq (u s l)
  have hE_nonneg (s : ℝ) : 0 ≤ E s :=
    Finset.sum_nonneg fun l _ => Complex.normSq_nonneg (u s l)
  have hED (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt E (∑ l : Fin 6, 2 * ((u s l).re * (v s l).re + (u s l).im * (v s l).im)) s :=
    HasDerivAt.fun_sum fun l _ => trb_normSq_hasDerivAt (fun r => u r l) (v s l) s (hD s hs l)
  have hCS (a b : ℂ) : a.re * b.re + a.im * b.im ≤ ‖a‖ * ‖b‖ := by
    have hsq : (a.re * b.re + a.im * b.im) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  have hEBound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (∑ l : Fin 6, 2 * ((u s l).re * (v s l).re + (u s l).im * (v s l).im)) ≤ 12 * K * E s := by
    have h1 : ∀ l : Fin 6,
        2 * ((u s l).re * (v s l).re + (u s l).im * (v s l).im) ≤
          K * ∑ j : Fin 6, (Complex.normSq (u s l) + Complex.normSq (u s j)) := by
      intro l
      have hl1 : 2 * ((u s l).re * (v s l).re + (u s l).im * (v s l).im) ≤ 2 * (‖u s l‖ * ‖v s l‖) :=
        mul_le_mul_of_nonneg_left (hCS (u s l) (v s l)) (by norm_num)
      have hl2 : 2 * (‖u s l‖ * ‖v s l‖) ≤ 2 * (‖u s l‖ * (K * ∑ j : Fin 6, ‖u s j‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hB s hs l) (norm_nonneg _)) (by norm_num)
      have hl3 : 2 * (‖u s l‖ * (K * ∑ j : Fin 6, ‖u s j‖)) =
          K * ∑ j : Fin 6, (2 * ‖u s l‖ * ‖u s j‖) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hl4 : ∑ j : Fin 6, (2 * ‖u s l‖ * ‖u s j‖) ≤
          ∑ j : Fin 6, (Complex.normSq (u s l) + Complex.normSq (u s j)) := by
        apply Finset.sum_le_sum; intro j _
        rw [← Complex.sq_norm, ← Complex.sq_norm]
        nlinarith [sq_nonneg (‖u s l‖ - ‖u s j‖)]
      exact hl1.trans (hl2.trans (hl3.le.trans (mul_le_mul_of_nonneg_left hl4 hK)))
    calc ∑ l : Fin 6, 2 * ((u s l).re * (v s l).re + (u s l).im * (v s l).im)
        ≤ ∑ l : Fin 6, K * ∑ j : Fin 6, (Complex.normSq (u s l) + Complex.normSq (u s j)) :=
          Finset.sum_le_sum fun l _ => h1 l
      _ = K * ∑ l : Fin 6, ∑ j : Fin 6, (Complex.normSq (u s l) + Complex.normSq (u s j)) := by
          rw [← Finset.mul_sum]
      _ = 12 * K * E s := by
          have hsum : ∑ l : Fin 6, ∑ j : Fin 6, (Complex.normSq (u s l) + Complex.normSq (u s j)) =
              12 * E s := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum]
            push_cast
            dsimp [E]
            ring
          rw [hsum]; ring
  let h : ℝ → ℝ := fun s => Real.exp (-(12 * K) * s) * E s
  have hhD (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt h (Real.exp (-(12 * K) * s) *
        ((∑ l : Fin 6, 2 * ((u s l).re * (v s l).re + (u s l).im * (v s l).im)) - 12 * K * E s)) s := by
    have hExp : HasDerivAt (fun r => Real.exp (-(12 * K) * r))
        (Real.exp (-(12 * K) * s) * (-(12 * K))) s := by
      have hlin : HasDerivAt (fun r : ℝ => -(12 * K) * r) (-(12 * K)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(12 * K))
      exact (Real.hasDerivAt_exp _).comp s hlin
    exact (hExp.mul (hED s hs)).congr_deriv (by ring)
  have hAnti : AntitoneOn h (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    · exact fun s hs => (hhD s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hhD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hhD s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hEBound s (interior_subset hs)))
  have h10 : h 1 ≤ h 0 := hAnti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hE1 : E 1 ≤ Real.exp (12 * K) * E 0 := by
    dsimp [h] at h10
    rw [mul_zero, Real.exp_zero, one_mul, mul_one] at h10
    calc E 1 = Real.exp (12 * K) * (Real.exp (-(12 * K)) * E 1) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (12 * K) * E 0 := mul_le_mul_of_nonneg_left h10 (Real.exp_pos _).le
  intro l
  have hsq : ‖u 1 l‖ ^ 2 ≤ (Real.exp (6 * K) * Real.sqrt (E 0)) ^ 2 := by
    rw [Complex.sq_norm, mul_pow, Real.sq_sqrt (hE_nonneg 0), ← Real.exp_nat_mul]
    have hterm : Complex.normSq (u 1 l) ≤ E 1 :=
      Finset.single_le_sum (f := fun j => Complex.normSq (u 1 j))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ l)
    have h12 : (2 : ℕ) * (6 * K) = 12 * K := by push_cast; ring
    rw [h12]
    exact hterm.trans hE1
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))

theorem S_6_1_tractor_transport_inverse_bound_v1_v1
    (hΓb : T_4_1_christoffel_cauchy_bound)
    (linear : T_4_2_tractor_linear)
    (hPar : T_4_2_tractor_transport_parallel)
    (solve : T_holo_linear_ode_star)
    (osgood : T_holo_osgood) :
    T_6_1_tractor_transport_inverse_bound_v1 := by
  intro Q _ _ _ Ω Λ G F γ ρ R K T B MΛ hΩ hρ hR hK hT hB hMΛ hΛ hΛb hG hGInv hGb hγ hD hStayHalf
  obtain ⟨-, -, -, -, expand, -⟩ := linear
  -- Step 1: Construct jointly analytic tractor transport P via T_holo_linear_ode_star
  let W : Set (trb_Param Q) := {p | p.1.1 ∈ Ω ∧ ‖p.1.2.1‖ < R ∧ ‖p.1.2.2‖ < K ∧ ‖p.2‖ < T}
  have hW : IsOpen W :=
    (hΩ.preimage (continuous_fst.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
        continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
          continuous_const).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  have hstar : ∀ p ∈ W, ∀ s ∈ Set.Icc (0 : ℝ) 1, (p.1, (s : ℂ) * p.2) ∈ W := by
    intro p hp s hs
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    show ‖(s : ℂ) * p.2‖ < T
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < T := by rw [one_mul]; exact hp.2.2.2
  let Γ : trb_Param Q → Point := fun p => γ (p.1.1, p.1.2.1, p.1.2.2, p.2)
  have hΓ : AnalyticOnNhd ℂ Γ W := fun p hp =>
    AnalyticAt.comp (g := γ) (f := fun w : trb_Param Q => (w.1.1, w.1.2.1, w.1.2.2, w.2))
      (hγ _ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩)
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
          ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd)))
  let V : trb_Param Q → Point := fun p => deriv (fun t => γ (p.1.1, p.1.2.1, p.1.2.2, t)) p.2
  have hV (p : trb_Param Q) (hp : p ∈ W) : V p = fderiv ℂ Γ p (0, 1) := by
    let L : ℂ →L[ℂ] trb_Param Q := ContinuousLinearMap.inr ℂ _ _
    have hline : HasDerivAt (fun t : ℂ => (p.1, t)) ((0 : Q × (Point × Point)), (1 : ℂ)) p.2 := by
      have h := ((L.hasFDerivAt (x := p.2)).const_add (p.1, (0 : ℂ))).hasDerivAt
      simpa [L, ContinuousLinearMap.inr_apply] using h
    exact ((hΓ p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline rfl).deriv
  have hVd (p : trb_Param Q) (hp : p ∈ W) : DifferentiableAt ℂ V p := by
    have h : DifferentiableAt ℂ (fun p => fderiv ℂ Γ p (0, 1)) p :=
      ((hΓ.fderiv p hp).differentiableAt).clm_apply (differentiableAt_const _)
    exact h.congr_of_eventuallyEq (by filter_upwards [hW.mem_nhds hp] with y hy; exact hV y hy)
  have hdata (p : trb_Param Q) (hp : p ∈ W) :
      (p.1.1, Γ p) ∈ Ω ×ˢ Metric.ball (0 : Point) ρ ∧ (G (p.1.1, Γ p)).det ≠ 0 := by
    obtain ⟨-, -, -, -, hball, -, -, -, hcontained, -⟩ := hD p.1.1 hp.1
    have hr := hcontained _ _ _ hp.2.1 hp.2.2.1 hp.2.2.2
    exact ⟨⟨hp.1, mem_ball_zero_iff.mpr hr⟩, (hball _ hr).2.2⟩
  have hx (p : trb_Param Q) (hp : p ∈ W) :
      AnalyticAt ℂ (fun y : trb_Param Q => (y.1.1, Γ y)) p :=
    (analyticAt_fst.comp analyticAt_fst).prod (hΓ p hp)
  have hmetric (p : trb_Param Q) (hp : p ∈ W) (a b : Index) :
      DifferentiableAt ℂ (fun y => G (y.1.1, Γ y) a b) p :=
    (AnalyticAt.comp (f := fun y : trb_Param Q => (y.1.1, Γ y))
      (hG a b _ (hdata p hp).1) (hx p hp)).differentiableAt
  have hconn (p : trb_Param Q) (hp : p ∈ W) (a b m : Index) :
      DifferentiableAt ℂ (fun y => connection (fun x => G (y.1.1, x))
        (ordinaryMetricInverse (fun x => G (y.1.1, x))) (Γ y) a b m) p := by
    have h := GenericAnalyticGeodesic.analyticAt_connection_joint (fun q x => G (q, x))
      (fun i j => hG i j _ (hdata p hp).1) (hdata p hp).2 a b m
    exact (AnalyticAt.comp (f := fun y : trb_Param Q => (y.1.1, Γ y)) h (hx p hp)).differentiableAt
  let coeff : trb_Param Q → Matrix (Fin 6) (Fin 6) ℂ := fun p =>
    Matrix.of fun l m => trConn (Λ p.1.1) (fun x => G (p.1.1, x)) (Γ p) (V p) (Pi.single m 1) l
  have hcoef (l m : Fin 6) : DifferentiableOn ℂ (fun p => coeff p l m) W := by
    intro p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    have hspeed (i : Index) : DifferentiableAt ℂ (fun y => V y i) p :=
      (differentiableAt_pi.mp (hVd p hp)) i
    let u : Fin 6 → ℂ := Pi.single m 1
    have hpair : DifferentiableAt ℂ (fun y => metricPair (G (y.1.1, Γ y)) (V y) (trMu u)) p := by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      exact DifferentiableAt.fun_sum fun a _ => (hspeed a).mul
        (DifferentiableAt.fun_sum fun b _ => (hmetric p hp a b).mul_const _)
    have hproj : AnalyticAt ℂ (fun y : trb_Param Q => y.1.1) p := analyticAt_fst.comp analyticAt_fst
    have hlabel : AnalyticAt ℂ (fun y : trb_Param Q => Λ y.1.1) p :=
      AnalyticAt.comp (f := fun y : trb_Param Q => y.1.1) (hΛ p.1.1 hp.1) hproj
    have hl : DifferentiableAt ℂ (fun y : trb_Param Q => Λ y.1.1 / 6) p :=
      (hlabel.div_const (c := (6 : ℂ))).differentiableAt
    have hmid (i : Index) : DifferentiableAt ℂ (fun y =>
        (christoffelAction (fun x => G (y.1.1, x)) (Γ y) (V y) (trMu u) +
          ((Λ y.1.1 / 6) * u 0 + u 5) • V y) i) p := by
      simp only [christoffelAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hconn p hp a b i).mul (hspeed a)).mul_const _).add
          (((hl.mul_const (u 0)).add_const (u 5)).mul (hspeed i))
    exact trb_tractorVecDiff hpair.fun_neg hmid (hl.fun_neg.mul hpair) l
  obtain ⟨A, hA, hInit, hODE⟩ := solve (Q × (Point × Point)) W coeff hW hstar hcoef
  let extract : Q × (Point × Point × ℂ) → trb_Param Q := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  have hExtract (p : Q × (Point × Point × ℂ)) : AnalyticAt ℂ extract p :=
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))).prod
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  let P : Q × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ := A ∘ extract
  have hPAn (l m : Fin 6) : AnalyticOnNhd ℂ (fun p => P p l m) (Ω ×ˢ flowDom R K T) := by
    intro p hp
    exact (osgood _ W (fun p => A p l m) hW (hA l m) _ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩).comp
      (hExtract p)
  have hTr : ∀ q ∈ Ω, IsTractorTransportOn (Λ q) (fun x => G (q, x)) R K T
      (fun x k t => γ (q, x, k, t)) (fun x k t => P (q, x, k, t)) := by
    intro q hq
    refine ⟨fun l m p hp =>
      ((hPAn l m (q, p) ⟨hq, hp⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt,
      fun x k hx hk => ⟨?_, ?_⟩⟩
    · have hmem : (((q, x, k), (0 : ℂ)) : trb_Param Q) ∈ W :=
        ⟨hq, hx, hk, by rw [norm_zero]; exact hT⟩
      exact hInit _ hmem
    · intro t ht u
      have hmem : (((q, x, k), t) : trb_Param Q) ∈ W := ⟨hq, hx, hk, ht⟩
      have h := hODE _ hmem u
      refine h.congr_deriv ?_
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext l
      rw [expand]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, coeff, Γ, V, P, extract, Function.comp_apply]
  -- Step 2: Algebraic inverse formula P⁻¹ = trFormMatAt ((G x)⁻¹) * Pᵀ * trFormMatAt (G (γ t))
  have hPInvEq : ∀ q ∈ Ω, ∀ u ∈ flowDom R K T,
      (P (q, u)).det ≠ 0 ∧
      (P (q, u))⁻¹ = trFormMatAt (G (q, u.1))⁻¹ * (P (q, u)).transpose *
        trFormMatAt (G (q, γ (q, u))) := by
    intro q hq u hu
    obtain ⟨-, -, hRρ, -, hball, -, hflow, -, hStay, -⟩ := hD q hq
    have hPres := (hPar (Λ q) (fun x => G (q, x)) (fun x k t => γ (q, x, k, t))
      (fun x k t => P (q, x, k, t)) ρ R K T hball hflow (hTr q hq) hStay u.1 u.2.1 hu.1 hu.2.1).1
      u.2.2 hu.2.2
    have hGxDet : (G (q, u.1)).det ≠ 0 := (hball u.1 (hu.1.trans hRρ)).2.2
    have hLeft : (trFormMatAt (G (q, u.1))⁻¹ * (P (q, u)).transpose *
        trFormMatAt (G (q, γ (q, u)))) * P (q, u) = 1 := by
      calc (trFormMatAt (G (q, u.1))⁻¹ * (P (q, u)).transpose * trFormMatAt (G (q, γ (q, u)))) * P (q, u)
          = trFormMatAt (G (q, u.1))⁻¹ * ((P (q, u)).transpose * trFormMatAt (G (q, γ (q, u))) * P (q, u)) := by
            simp [Matrix.mul_assoc]
        _ = trFormMatAt (G (q, u.1))⁻¹ * trFormMatAt (G (q, u.1)) := by rw [hPres]
        _ = 1 := trb_trFormMatAt_inv_mul (G (q, u.1)) hGxDet
    have hUnit := Matrix.isUnit_det_of_left_inverse hLeft
    refine ⟨hUnit.ne_zero, ?_⟩
    exact (left_inv_eq_right_inv hLeft (Matrix.mul_nonsing_inv (P (q, u)) hUnit)).symm
  -- Step 3: Joint analyticity of P⁻¹ from algebraic formula
  have hPInvAn (l m : Fin 6) : AnalyticOnNhd ℂ (fun p => (P p)⁻¹ l m) (Ω ×ˢ flowDom R K T) := by
    have hTrMatAn : ∀ (M : Q × (Point × Point × ℂ) → Matrix Index Index ℂ)
        (p : Q × (Point × Point × ℂ)),
        (∀ a b, AnalyticAt ℂ (fun y => M y a b) p) →
        ∀ i j : Fin 6, AnalyticAt ℂ (fun y => trFormMatAt (M y) i j) p := by
      intro M p hM i j
      have heq : (fun y => trFormMatAt (M y) i j) =
          fun y =>
            if i = 0 then (if j = 5 then (1 : ℂ) else 0)
            else if i = 5 then (if j = 0 then 1 else 0)
            else if j = 0 ∨ j = 5 then 0
            else M y (trUnIdx i) (trUnIdx j) :=
        funext fun y => trb_trFormMatAt_entry (M y) i j
      rw [heq]
      split_ifs
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact hM (trUnIdx i) (trUnIdx j)
    have hOpenDom : IsOpen (Ω ×ˢ flowDom R K T) :=
      hΩ.prod ((isOpen_lt continuous_norm continuous_const).prod
        ((isOpen_lt continuous_norm continuous_const).prod (isOpen_lt continuous_norm continuous_const)))
    intro p hp
    have hMap1 : AnalyticAt ℂ (fun w : Q × (Point × Point × ℂ) => (w.1, w.2.1)) p :=
      analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    have hMap2 : AnalyticAt ℂ (fun w : Q × (Point × Point × ℂ) => (w.1, γ w)) p :=
      analyticAt_fst.prod (hγ p hp)
    obtain ⟨-, -, hRρ, -, -, -, -, -, hStay, -⟩ := hD p.1 hp.1
    have hGxMem : (p.1, p.2.1) ∈ Ω ×ˢ Metric.ball (0 : Point) ρ :=
      ⟨hp.1, mem_ball_zero_iff.mpr (hp.2.1.trans hRρ)⟩
    have hGγMem : (p.1, γ p) ∈ Ω ×ˢ Metric.ball (0 : Point) ρ :=
      ⟨hp.1, mem_ball_zero_iff.mpr (hStay p.2.1 p.2.2.1 p.2.2.2 hp.2.1 hp.2.2.1 hp.2.2.2)⟩
    have hH1 : ∀ i j, AnalyticAt ℂ (fun w => trFormMatAt (G (w.1, w.2.1))⁻¹ i j) p :=
      hTrMatAn (fun w => (G (w.1, w.2.1))⁻¹) p (fun a b =>
        AnalyticAt.comp (g := fun v => (G v)⁻¹ a b) (f := fun w : Q × (Point × Point × ℂ) => (w.1, w.2.1))
          (hGInv a b _ hGxMem) hMap1)
    have hH2 : ∀ i j, AnalyticAt ℂ (fun w => trFormMatAt (G (w.1, γ w)) i j) p :=
      hTrMatAn (fun w => G (w.1, γ w)) p (fun a b =>
        AnalyticAt.comp (g := fun v => G v a b) (f := fun w : Q × (Point × Point × ℂ) => (w.1, γ w))
          (hG a b _ hGγMem) hMap2)
    have hAlg : AnalyticAt ℂ (fun w =>
        (trFormMatAt (G (w.1, w.2.1))⁻¹ * (P w).transpose * trFormMatAt (G (w.1, γ w))) l m) p := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
        (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
          (hH1 l j).mul (hPAn k j p hp)).mul (hH2 k m)
    refine hAlg.congr ?_
    filter_upwards [hOpenDom.mem_nhds hp] with w hw
    exact (congrFun (congrFun (hPInvEq w.1 hw.1 w.2 hw.2).2 l) m).symm
  -- Step 4: Uniform Grönwall bound on P and algebraic bound on P⁻¹
  let CΓ : ℝ := 12 * B * B / ρ
  let Vb : ℝ := K + 1
  let Cmat : ℝ := max (16 * B * Vb) (max (16 * CΓ * Vb + (MΛ / 6 + 1) * Vb) ((MΛ / 6) * (16 * B * Vb)))
  have hCmat : 0 ≤ Cmat := by
    dsimp [Cmat, Vb]; exact le_trans (by positivity) (le_max_left _ _)
  let KP : ℝ := T * Cmat
  have hKP : 0 ≤ KP := mul_nonneg hT.le hCmat
  let CP0 : ℝ := Real.exp (6 * KP) * Real.sqrt 1
  let Hbound : ℝ := max 1 B
  have hHbound : 0 ≤ Hbound := le_trans zero_le_one (le_max_left _ _)
  let CP : ℝ := max CP0 (36 * Hbound * Hbound * CP0)
  have hCP0 : 0 ≤ CP0 := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hCP : 0 ≤ CP := hCP0.trans (le_max_left _ _)
  have hPBound : ∀ q ∈ Ω, ∀ u ∈ flowDom R K T, ∀ l m : Fin 6, ‖P (q, u) l m‖ ≤ CP0 := by
    intro q hq u hu l m
    let x := u.1; let k := u.2.1; let t := u.2.2
    have hxR : ‖x‖ < R := hu.1
    have hkK : ‖k‖ < K := hu.2.1
    have htT : ‖t‖ < T := hu.2.2
    let f : ℝ → Fin 6 → ℂ := fun s => (P (q, x, k, (s : ℂ) * t)).mulVec (Pi.single m 1)
    let w : ℝ → Fin 6 → ℂ := fun s =>
      -(t • trConn (Λ q) (fun y => G (q, y)) (γ (q, x, k, (s : ℂ) * t))
        (deriv (fun z => γ (q, x, k, z)) ((s : ℂ) * t)) (f s))
    have hst (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖(s : ℂ) * t‖ < T := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      calc s * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < T := by rw [one_mul]; exact htT
    have hfDeriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : Fin 6) :
        HasDerivAt (fun r => f r j) (w s j) s := by
      have hTrD := (hTr q hq).2 x k hxR hkK |>.2 ((s : ℂ) * t) (hst s hs) (Pi.single m 1)
      have hLine : HasDerivAt (fun r : ℝ => (r : ℂ) * t) t s := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          ((Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt).mul_const t
      have hComp := (hTrD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hLine
      have hEv := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) j).hasFDerivAt.comp_hasDerivAt s hComp
      exact hEv.congr_deriv (by simp [w, f])
    have hCoeffB (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : Fin 6) :
        ‖trConn (Λ q) (fun y => G (q, y)) (γ (q, x, k, (s : ℂ) * t))
          (deriv (fun z => γ (q, x, k, z)) ((s : ℂ) * t)) (Pi.single b 1) a‖ ≤ Cmat := by
      let y := γ (q, x, k, (s : ℂ) * t)
      let v := deriv (fun z => γ (q, x, k, z)) ((s : ℂ) * t)
      have hyHalf : y ∈ Metric.ball (0 : Point) (ρ / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hStayHalf q hq (x, k, (s : ℂ) * t) ⟨hxR, hkK, hst s hs⟩
      have hyRho : y ∈ Metric.ball (0 : Point) ρ :=
        Metric.ball_subset_ball (half_le_self hρ.le) hyHalf
      have hΓest : ∀ p₁ p₂ p₃ : Index,
          ‖connection (fun z => G (q, z)) (ordinaryMetricInverse (fun z => G (q, z))) y p₁ p₂ p₃‖ ≤ CΓ :=
        hΓb ρ B (fun z => G (q, z)) hρ
          (fun z hz i j => (hG i j (q, z) ⟨hq, hz⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun z hz => hGb q hq z hz) y hyHalf
      have hvDiff := ((hD q hq).2.2.2.2.2.2.2.2.2.2.2.1 x k ((s : ℂ) * t) hxR hkK (hst s hs)).1
      have hvNorm : ‖v‖ ≤ Vb := by
        have h1 : ‖v‖ ≤ ‖v - k‖ + ‖k‖ := by
          have heq := sub_add_cancel v k
          calc ‖v‖ = ‖(v - k) + k‖ := congrArg norm heq.symm
            _ ≤ _ := norm_add_le _ _
        dsimp [Vb]; linarith
      have hvComp (p : Index) : ‖v p‖ ≤ Vb := (norm_le_pi_norm v p).trans hvNorm
      have hSingle (p : Index) : ‖trMu (Pi.single b (1 : ℂ)) p‖ ≤ 1 := by
        dsimp [trMu]
        rw [Pi.single_apply]
        split_ifs <;> simp
      have hSingle0 : ‖(Pi.single b (1 : ℂ) : Fin 6 → ℂ) 0‖ ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      have hSingle5 : ‖(Pi.single b (1 : ℂ) : Fin 6 → ℂ) 5‖ ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      have hPairB : ‖metricPair (G (q, y)) v (trMu (Pi.single b 1))‖ ≤ 16 * B * Vb := by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        calc ‖∑ p₁ : Index, v p₁ * ∑ p₂ : Index, G (q, y) p₁ p₂ * trMu (Pi.single b 1) p₂‖
            ≤ ∑ p₁ : Index, ‖v p₁‖ * ∑ p₂ : Index, ‖G (q, y) p₁ p₂‖ * ‖trMu (Pi.single b 1) p₂‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ _ => by rw [norm_mul]))
                (norm_nonneg _)
          _ ≤ ∑ _p₁ : Index, Vb * ∑ _p₂ : Index, B * 1 := by
              refine Finset.sum_le_sum fun p₁ _ =>
                mul_le_mul (hvComp p₁) (Finset.sum_le_sum fun p₂ _ =>
                  mul_le_mul (hGb q hq y hyRho p₁ p₂).1 (hSingle p₂) (norm_nonneg _) hB)
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (by dsimp [Vb]; positivity)
          _ = 16 * B * Vb := by
              simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      have hChrB (p : Index) : ‖christoffelAction (fun z => G (q, z)) y v (trMu (Pi.single b 1)) p‖ ≤
          16 * CΓ * Vb := by
        simp only [christoffelAction]
        calc ‖∑ p₁ : Index, ∑ p₂ : Index,
              connection (fun z => G (q, z)) (ordinaryMetricInverse (fun z => G (q, z))) y p₁ p₂ p *
                v p₁ * trMu (Pi.single b 1) p₂‖
            ≤ ∑ p₁ : Index, ∑ p₂ : Index,
              ‖connection (fun z => G (q, z)) (ordinaryMetricInverse (fun z => G (q, z))) y p₁ p₂ p‖ *
                ‖v p₁‖ * ‖trMu (Pi.single b 1) p₂‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ _ => by rw [norm_mul, norm_mul]))
          _ ≤ ∑ _p₁ : Index, ∑ _p₂ : Index, CΓ * Vb * 1 := by
              refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ =>
                mul_le_mul (mul_le_mul (hΓest p₁ p₂ p) (hvComp p₁) (norm_nonneg _) (by dsimp [CΓ]; positivity))
                  (hSingle p₂) (norm_nonneg _) (by dsimp [CΓ, Vb]; positivity)
          _ = 16 * CΓ * Vb := by
              simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      have hΛ6 : ‖Λ q / 6‖ ≤ MΛ / 6 := by
        rw [norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num]
        exact div_le_div_of_nonneg_right (hΛb q hq) (by norm_num)
      change ‖trVec (-metricPair (G (q, y)) v (trMu (Pi.single b 1)))
        (christoffelAction (fun z => G (q, z)) y v (trMu (Pi.single b 1)) +
          ((Λ q / 6) * (Pi.single b (1 : ℂ) : Fin 6 → ℂ) 0 + (Pi.single b (1 : ℂ) : Fin 6 → ℂ) 5) • v)
        (-(Λ q / 6) * metricPair (G (q, y)) v (trMu (Pi.single b 1))) a‖ ≤ Cmat
      by_cases ha0 : a = 0
      · subst ha0
        simp only [trVec, ite_true, norm_neg]
        exact hPairB.trans (le_max_left _ _)
      · by_cases ha5 : a = 5
        · subst ha5
          simp only [trVec, show (5 : Fin 6) ≠ 0 by decide, ite_false, ite_true, neg_mul, norm_neg,
            norm_mul]
          calc ‖Λ q / 6‖ * ‖metricPair (G (q, y)) v (trMu (Pi.single b 1))‖
              ≤ (MΛ / 6) * (16 * B * Vb) :=
                mul_le_mul hΛ6 hPairB (norm_nonneg _) (by positivity)
            _ ≤ Cmat := (le_max_right _ _).trans (le_max_right _ _)
        · simp only [trVec, ha0, ha5, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hsc : ‖((Λ q / 6) * (Pi.single b (1 : ℂ) : Fin 6 → ℂ) 0 +
              (Pi.single b (1 : ℂ) : Fin 6 → ℂ) 5) * v (trUnIdx a)‖ ≤ (MΛ / 6 + 1) * Vb := by
            rw [norm_mul]
            refine mul_le_mul ?_ (hvComp _) (norm_nonneg _) (by positivity)
            calc ‖(Λ q / 6) * (Pi.single b (1 : ℂ) : Fin 6 → ℂ) 0 + (Pi.single b (1 : ℂ) : Fin 6 → ℂ) 5‖
                ≤ ‖(Λ q / 6)‖ * ‖(Pi.single b (1 : ℂ) : Fin 6 → ℂ) 0‖ +
                    ‖(Pi.single b (1 : ℂ) : Fin 6 → ℂ) 5‖ :=
                  (norm_add_le _ _).trans (add_le_add (by rw [norm_mul]) le_rfl)
              _ ≤ (MΛ / 6) * 1 + 1 :=
                  add_le_add (mul_le_mul hΛ6 hSingle0 (norm_nonneg _) (by positivity)) hSingle5
              _ = MΛ / 6 + 1 := by ring
          exact ((norm_add_le _ _).trans (add_le_add (hChrB _) hsc)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
    have hStepB (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin 6) :
        ‖w s a‖ ≤ KP * ∑ j : Fin 6, ‖f s j‖ := by
      dsimp [w]
      rw [norm_neg, norm_mul, expand]
      calc ‖t‖ * ‖∑ j : Fin 6, trConn (Λ q) (fun z => G (q, z)) (γ (q, x, k, (s : ℂ) * t))
            (deriv (fun z => γ (q, x, k, z)) ((s : ℂ) * t)) (Pi.single j 1) a * f s j‖
          ≤ T * ∑ j : Fin 6, ‖trConn (Λ q) (fun z => G (q, z)) (γ (q, x, k, (s : ℂ) * t))
              (deriv (fun z => γ (q, x, k, z)) ((s : ℂ) * t)) (Pi.single j 1) a‖ * ‖f s j‖ := by
            refine mul_le_mul htT.le ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul])) (norm_nonneg _) hT.le
        _ ≤ T * ∑ j : Fin 6, Cmat * ‖f s j‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hCoeffB s hs a j) (norm_nonneg _)) hT.le
        _ = KP * ∑ j : Fin 6, ‖f s j‖ := by rw [← Finset.mul_sum]; dsimp [KP]; ring
    have hGr := trb_gronwall_vec KP hKP f w hfDeriv hStepB l
    have hf0 : ∑ j : Fin 6, Complex.normSq (f 0 j) = 1 := by
      have hP0 : P (q, x, k, 0) = 1 := ((hTr q hq).2 x k hxR hkK).1
      have h0 : f 0 = Pi.single m 1 := by
        dsimp [f]
        rw [zero_mul, hP0, Matrix.one_mulVec]
      rw [h0]
      simp [Pi.single_apply]
    have hf1 : f 1 l = P (q, u) l m := by
      dsimp [f, x, k, t]
      rw [one_mul, Matrix.mulVec_single_one]
      rfl
    rw [hf1, hf0] at hGr
    exact hGr
  have hTrMatBound : ∀ (M : Matrix Index Index ℂ), (∀ a b, ‖M a b‖ ≤ B) →
      ∀ i j : Fin 6, ‖trFormMatAt M i j‖ ≤ Hbound := by
    intro M hM i j
    have h1 : (1 : ℝ) ≤ Hbound := le_max_left _ _
    have hB' : B ≤ Hbound := le_max_right _ _
    rw [trb_trFormMatAt_entry]
    split_ifs
    · rw [norm_one]; exact h1
    · rw [norm_zero]; exact hHbound
    · rw [norm_one]; exact h1
    · rw [norm_zero]; exact hHbound
    · rw [norm_zero]; exact hHbound
    · exact (hM _ _).trans hB'
  refine ⟨P, CP, hCP, hPAn, hPInvAn, ?_, hTr⟩
  intro q hq u hu
  obtain ⟨hDet, hInvEq⟩ := hPInvEq q hq u hu
  obtain ⟨-, -, hRρ, -, -, -, -, -, hStay, -⟩ := hD q hq
  have hxMem : u.1 ∈ Metric.ball (0 : Point) ρ := mem_ball_zero_iff.mpr (hu.1.trans hRρ)
  have hγMem : γ (q, u) ∈ Metric.ball (0 : Point) ρ :=
    mem_ball_zero_iff.mpr (hStay u.1 u.2.1 u.2.2 hu.1 hu.2.1 hu.2.2)
  refine ⟨hDet, fun l m => ⟨(hPBound q hq u hu l m).trans (le_max_left _ _), ?_⟩⟩
  rw [hInvEq, Matrix.mul_apply]
  have hEst : ‖∑ k : Fin 6, (∑ j : Fin 6, trFormMatAt (G (q, u.1))⁻¹ l j * P (q, u) k j) *
      trFormMatAt (G (q, γ (q, u))) k m‖ ≤ 36 * Hbound * Hbound * CP0 := by
    calc ‖∑ k : Fin 6, (∑ j : Fin 6, trFormMatAt (G (q, u.1))⁻¹ l j * P (q, u) k j) *
            trFormMatAt (G (q, γ (q, u))) k m‖
        ≤ ∑ k : Fin 6, (∑ j : Fin 6, ‖trFormMatAt (G (q, u.1))⁻¹ l j‖ * ‖P (q, u) k j‖) *
            ‖trFormMatAt (G (q, γ (q, u))) k m‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => by rw [norm_mul])) (norm_nonneg _)
      _ ≤ ∑ _k : Fin 6, (∑ _j : Fin 6, Hbound * CP0) * Hbound := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul (Finset.sum_le_sum fun j _ =>
              mul_le_mul (hTrMatBound _ (fun a b => (hGb q hq u.1 hxMem a b).2) l j)
                (hPBound q hq u hu k j) (norm_nonneg _) hHbound)
              (hTrMatBound _ (fun a b => (hGb q hq (γ (q, u)) hγMem a b).1) k m)
              (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg hHbound hCP0)
      _ = 36 * Hbound * Hbound * CP0 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hEq : ∑ k : Fin 6, (trFormMatAt (G (q, u.1))⁻¹ * (P (q, u)).transpose) l k *
      trFormMatAt (G (q, γ (q, u))) k m =
      ∑ k : Fin 6, (∑ j : Fin 6, trFormMatAt (G (q, u.1))⁻¹ l j * P (q, u) k j) *
        trFormMatAt (G (q, γ (q, u))) k m := by
    apply Finset.sum_congr rfl; intro k _; rw [Matrix.mul_apply]; rfl
  rw [hEq]
  exact hEst.trans (le_max_right _ _)

end ProjectiveTwistorEinsteinGerms.Cards
