module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_norming_analytic_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology
open scoped Nat

variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (B : J → F →L[ℂ] ℂ)
  (test : ∀ y : F, ∀ c : ℝ, 0 ≤ c → (∀ j, ‖B j y‖ ≤ c) → ‖y‖ ≤ c)

include test in
private theorem h3norm_ext {u v : F} (h : ∀ j, B j u = B j v) : u = v := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply test _ _ le_rfl
  intro j
  rw [map_sub, h j, sub_self, norm_zero]

include test in
private theorem h3norm_cont (cb : T_holo_fderiv_cauchy_bound)
    (U : Set E) (hU : IsOpen U) (f : E → F) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ j, DifferentiableOn ℂ (B j ∘ f) U)
    (hb : ∀ j x, x ∈ U → ‖B j (f x)‖ ≤ M) : ContinuousOn f U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have h2 : 0 < r/2 := half_pos hr
  have hB : Metric.ball x (r/2) ⊆ U := (Metric.ball_subset_ball (half_le_self hr.le)).trans hsub
  have hl (y : E) (hy : y ∈ Metric.ball x (r/2)) :
      ‖f y - f x‖ ≤ M/(r/2) * ‖y-x‖ := by
    apply test _ _ (mul_nonneg (div_nonneg hM h2.le) (norm_nonneg _))
    intro j
    rw [map_sub]
    have hd' (z : E) (hz : z ∈ Metric.ball x (r/2)) :
        DifferentiableAt ℂ (B j ∘ f) z := (hd j).differentiableAt (hU.mem_nhds (hB hz))
    apply (convex_ball x (r/2)).norm_image_sub_le_of_norm_fderiv_le
      hd' _ (Metric.mem_ball_self h2) hy
    intro z hz
    have hZ : Metric.ball z (r/2) ⊆ U := by
      intro t ht
      apply hsub
      apply Metric.mem_ball.mpr
      have h1 : dist t z < r/2 := ht
      have h3 : dist z x < r/2 := hz
      exact (dist_triangle t z x).trans_lt (by linarith)
    exact cb E _ z _ M h2 ((hd j).mono hZ) (fun t ht => hb j t (hZ ht))
  apply ContinuousAt.continuousWithinAt
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_pos_mul_lt hε (M/(r/2))
  refine ⟨min (r/2) δ, lt_min h2 hδ, fun y hy => ?_⟩
  rw [dist_eq_norm]
  refine (hl y (lt_min_iff.mp hy).1).trans_lt ?_
  rw [← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (lt_min_iff.mp hy).2.le (div_nonneg hM h2.le)).trans_lt hδε

variable [CompleteSpace F]

include test in
/-- The derivative of every scalar test comes from one vector. Integrate
the vector values on a small complex circle in the chosen direction. -/
private theorem h3norm_dir (cb : T_holo_fderiv_cauchy_bound)
    (U : Set E) (hU : IsOpen U) (g : J → E → ℂ)
    (hlift : ∀ x ∈ U, ∃ y, ∀ j, B j y = g j x)
    (M : ℝ) (hM : 0 ≤ M) (hd : ∀ j, DifferentiableOn ℂ (g j) U)
    (hb : ∀ j x, x ∈ U → ‖g j x‖ ≤ M) (x : E) (hx : x ∈ U) (v : E) :
    ∃ y, ∀ j, B j y = fderiv ℂ (g j) x v := by
  choose! f hf using hlift
  have hc := h3norm_cont B test cb U hU f M hM
    (fun j => (hd j).congr (fun t ht => hf t ht j))
    (fun j t ht => by rw [hf t ht j]; exact hb j t ht)
  let l := fun t : ℂ => x + t • v
  have hl (t : ℂ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have lz : l 0 = x := by simp [l]
  have hpre : l ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (hl 0).continuousAt.preimage_mem_nhds (hU.mem_nhds (lz.symm ▸ hx))
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp hpre
  let R := r/2
  have hR : 0 < R := half_pos hr
  have hmap : Set.MapsTo l (Metric.closedBall 0 R) U :=
    fun _ hz => hm (Metric.closedBall_subset_ball (half_lt_self hr) hz)
  let w := fun t : ℂ => (1 / (t - 0)^2) • f (l t)
  have hw : CircleIntegrable w 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    apply ContinuousOn.smul
    · apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      intro z hz
      apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro he
      change z = 0 at he
      rw [Metric.mem_sphere, he, dist_self] at hz
      exact hR.ne hz
    · exact (hc.comp (fun t _ => (hl t).continuousAt.continuousWithinAt) hmap).mono
        Metric.sphere_subset_closedBall
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨c⁻¹ • circleIntegral w 0 R, fun j => ?_⟩
  rw [map_smul]
  have he : B j (circleIntegral w 0 R) =
      circleIntegral (fun t => (1 / (t - 0)^2) • (g j ∘ l) t) 0 R := by
    have eq : B j (circleIntegral w 0 R) = circleIntegral (fun t => B j (w t)) 0 R := by
      rw [circleIntegral, ← (B j).intervalIntegral_comp_comm hw.out, circleIntegral]
      simp only [map_smul]
    rw [eq]
    apply circleIntegral.integral_congr hR.le
    intro t ht
    dsimp only [w,Function.comp_apply]
    rw [map_smul, hf _ (hmap (Metric.sphere_subset_closedBall ht)) j]
  have hdiff : DifferentiableOn ℂ (g j ∘ l) (Metric.closedBall 0 R) :=
    (hd j).comp (fun t _ => (hl t).differentiableAt.differentiableWithinAt) hmap
  have hder : deriv (g j ∘ l) 0 = fderiv ℂ (g j) x v :=
    (((hd j).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℂ) (hl 0) lz.symm).deriv
  rw [he, hdiff.deriv_eq_smul_circleIntegral hR, hder]
  exact inv_smul_smul₀ hc0 _

include test in
/-- At each order use the same step between successive concentric balls
both for lifting the derivatives and for their norm bounds. -/
private theorem h3norm_jet (cb : T_holo_fderiv_cauchy_bound)
    (f : E → F) (R M s : ℝ) (hM : 0 ≤ M) (hs : 0 < s)
    (ha : ∀ j, AnalyticOnNhd ℂ (B j ∘ f) (Metric.ball 0 R))
    (hb : ∀ j x, x ∈ Metric.ball 0 R → ‖B j (f x)‖ ≤ M) :
    ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : E) (R - n*s), ∀ v : Fin n → E,
      ∃ w, (∀ j, B j w = iteratedFDeriv ℂ n (B j ∘ f) y v) ∧
        ∀ j, ‖iteratedFDeriv ℂ n (B j ∘ f) y v‖ ≤ M * (s⁻¹)^n * ∏ i, ‖v i‖ := by
  intro n
  induction n with
  | zero =>
    intro y hy v
    have hy' : y ∈ Metric.ball (0 : E) R := by simpa using hy
    refine ⟨f y, fun j => ?_, fun j => ?_⟩
    · rw [iteratedFDeriv_zero_apply]
      rfl
    · simpa only [iteratedFDeriv_zero_apply, pow_zero, Fin.prod_univ_zero,
        mul_one, Function.comp_apply] using hb j y hy'
  | succ n ih =>
    intro y hy v
    let W := Metric.ball (0 : E) (R - (n : ℝ)*s)
    have hW : W ⊆ Metric.ball 0 R := Metric.ball_subset_ball
      (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hs.le))
    have hY : Metric.ball y s ⊆ W := by
      intro z hz
      have ht : dist y 0 < R - ((n+1 : ℕ) : ℝ)*s := hy
      rw [Nat.cast_succ] at ht
      have hu : dist z y < s := hz
      exact Metric.mem_ball.mpr ((dist_triangle z y 0).trans_lt (by linarith))
    have hyW := hY (Metric.mem_ball_self hs)
    let A := fun j => iteratedFDeriv ℂ n (B j ∘ f)
    let g := fun j z => A j z (Fin.tail v)
    have hA (j : J) (z : E) (hz : z ∈ W) : DifferentiableAt ℂ (A j) z :=
      ((ha j z (hW hz)).contDiffAt (n := (n+1 : ℕ))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self n)
    have hd (j : J) : DifferentiableOn ℂ (g j) W :=
      fun z hz => ((hA j z hz).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
    let C := M * (s⁻¹)^n * ∏ i, ‖Fin.tail v i‖
    have hC : 0 ≤ C := by unfold C; positivity
    have hg (j : J) (z : E) (hz : z ∈ W) : ‖g j z‖ ≤ C := (ih z hz (Fin.tail v)).choose_spec.2 j
    have hh (z : E) (hz : z ∈ W) : ∃ w, ∀ j, B j w = g j z := by
      obtain ⟨w,hw,_⟩ := ih z hz (Fin.tail v)
      exact ⟨w,hw⟩
    obtain ⟨w,hw⟩ := h3norm_dir B test cb W Metric.isOpen_ball g hh C hC hd hg y hyW (v 0)
    have he (j : J) : iteratedFDeriv ℂ (n+1) (B j ∘ f) y v = fderiv ℂ (g j) y (v 0) := by
      rw [iteratedFDeriv_succ_apply_left]
      exact (fderiv_continuousMultilinear_apply_const_apply (hA j y hyW) (Fin.tail v) (v 0)).symm
    refine ⟨w, fun j => (hw j).trans (he j).symm, fun j => ?_⟩
    rw [he]
    have h := cb E (g j) y s C hs ((hd j).mono hY) (fun t ht => hg j t (hY ht))
    calc
      _ ≤ ‖fderiv ℂ (g j) y‖ * ‖v 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C / s * ‖v 0‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ]; simp only [C, Fin.tail, div_eq_mul_inv]; ring

include test in
private theorem h3norm_coeff (cb : T_holo_fderiv_cauchy_bound)
    (f : E → F) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (ha : ∀ j, AnalyticOnNhd ℂ (B j ∘ f) (Metric.ball 0 R))
    (hb : ∀ j x, x ∈ Metric.ball 0 R → ‖B j (f x)‖ ≤ M) (n : ℕ) :
    ∃ P : E [×n]→L[ℂ] F,
      (∀ v j, B j (P v) = iteratedFDeriv ℂ n (B j ∘ f) 0 v) ∧
      ‖P‖ ≤ M * ((R / ((n+1 : ℕ) : ℝ))⁻¹)^n := by
  let s := R / ((n+1 : ℕ) : ℝ)
  have hs : 0 < s := by unfold s; positivity
  have h0 : (0 : E) ∈ Metric.ball 0 (R - (n : ℝ)*s) := by
    rw [Metric.mem_ball, dist_self, sub_pos]
    dsimp [s]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity), Nat.cast_succ]
    nlinarith
  choose P hP hbound using h3norm_jet B test cb f R M s hM hs ha hb n 0 h0
  let A : MultilinearMap ℂ (fun _ : Fin n => E) F :=
    { toFun := P
      map_update_add' := by
        intro _ v i x y
        apply h3norm_ext B test
        intro j
        rw [map_add, hP, hP, hP, ContinuousMultilinearMap.map_update_add]
      map_update_smul' := by
        intro _ v i c x
        apply h3norm_ext B test
        intro j
        rw [map_smul, hP, hP, ContinuousMultilinearMap.map_update_smul] }
  have hA (v : Fin n → E) : ‖A v‖ ≤ M * (s⁻¹)^n * ∏ i, ‖v i‖ := by
    apply test _ _ (by positivity)
    intro j
    change ‖B j (P v)‖ ≤ _
    rw [hP]
    exact hbound v j
  exact ⟨A.mkContinuous _ hA, hP, A.mkContinuous_norm_le (by positivity) hA⟩

private theorem h3norm_fact (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_comm (((n+1 : ℕ) : ℝ)) (n ! : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h
  exact h

theorem S_h_3_norming_analytic_v4_v1 (cb : T_holo_fderiv_cauchy_bound)
    (aff : T_holo_iteratedFDeriv_comp_affine) : T_h_3_norming_analytic_v4 := by
  intro E F _ _ _ _ _ J B test f R M hR hM ha hb
  choose A hA hbound using h3norm_coeff B test cb f R M hR hM ha hb
  let P : FormalMultilinearSeries ℂ E F := fun n => (n ! : ℂ)⁻¹ • A n
  let r := R / Real.exp 1
  have hr : 0 < r := by unfold r; positivity
  have hrad : ENNReal.ofReal r ≤ P.radius := by
    apply P.le_radius_of_bound (M * Real.exp 1) (r := r.toNNReal)
    intro n
    rw [Real.coe_toNNReal _ hr.le]
    have hc : ((R / ((n+1 : ℕ) : ℝ))⁻¹ * r) = ((n+1 : ℕ) : ℝ) / Real.exp 1 := by
      unfold r
      rw [inv_div, div_mul_div_comm, mul_comm (((n+1 : ℕ) : ℝ)) R, mul_div_mul_left _ _ hR.ne']
    have hfac : (n ! : ℝ)⁻¹ * ((R / ((n+1 : ℕ) : ℝ))⁻¹ * r)^n ≤ Real.exp 1 := by
      rw [hc, div_pow, ← mul_div_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
      exact h3norm_fact n
    calc
      ‖P n‖ * r^n = (n ! : ℝ)⁻¹ * ‖A n‖ * r^n := by
        rw [show P n = (n ! : ℂ)⁻¹ • A n from rfl, norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ (n ! : ℝ)⁻¹ * (M * ((R / ((n+1 : ℕ) : ℝ))⁻¹)^n) * r^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound n) (by positivity))
          (pow_nonneg hr.le _)
      _ = M * ((n ! : ℝ)⁻¹ * ((R / ((n+1 : ℕ) : ℝ))⁻¹ * r)^n) := by rw [mul_pow]; ring
      _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hfac hM
  have hps : HasFPowerSeriesOnBall f P 0 (ENNReal.ofReal r) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, ?_⟩
    intro y hy
    have hh := P.hasSum (Metric.eball_subset_eball hrad hy)
    rw [zero_add]
    suffices he : P.sum y = f y by rw [← he]; exact hh
    rw [Metric.eball_ofReal,mem_ball_zero_iff] at hy
    apply h3norm_ext B test
    intro j
    let L : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) y
    have hL (t : ℂ) : L t = t • y := by simp [L]
    have hmap : Set.MapsTo (fun t : ℂ => L t + 0) (Metric.ball 0 (Real.exp 1))
        (Metric.ball (0 : E) R) := by
      intro t ht
      rw [mem_ball_zero_iff] at ht ⊢
      change ‖L t + 0‖ < R
      rw [add_zero, hL, norm_smul]
      calc
        _ ≤ Real.exp 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
        _ < Real.exp 1 * (R / Real.exp 1) := mul_lt_mul_of_pos_left hy (Real.exp_pos 1)
        _ = R := mul_div_cancel₀ R (Real.exp_pos 1).ne'
    have hd : DifferentiableOn ℂ (fun t => (B j ∘ f) (L t + 0)) (Metric.ball 0 (Real.exp 1)) :=
      (ha j).differentiableOn.comp (L.differentiable.add_const _).differentiableOn hmap
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp 1) := by
      rw [mem_ball_zero_iff, norm_one]
      exact Real.one_lt_exp_iff.mpr one_pos
    have ht := Complex.hasSum_taylorSeries_on_ball hd h1
    have hs : HasSum (fun n => B j (P n (fun _ => y))) (B j (P.sum y)) :=
      (B j).hasSum hh
    apply hs.unique
    have ht' (n : ℕ) : (n ! : ℂ)⁻¹ • ((1 : ℂ)-0)^n •
        iteratedDeriv n (fun t => (B j ∘ f) (L t + 0)) 0 = B j (P n (fun _ => y)) := by
      have he := aff ℂ E (B j ∘ f) (Metric.ball 0 R) L 0 0 n Metric.isOpen_ball
        (ha j).contDiffOn_of_completeSpace (by rw [map_zero,zero_add]; exact Metric.mem_ball_self hR)
        (fun _ => 1)
      rw [sub_zero, one_pow, one_smul, iteratedDeriv_eq_iteratedFDeriv, he, map_zero, zero_add]
      simp only [P, _root_.smul_apply, map_smul, hA, hL, one_smul]
    rw [← funext ht']
    simpa only [hL, one_smul, add_zero, Function.comp_apply] using ht
  exact hps.analyticAt

end ProjectiveTwistorEinsteinGerms.Cards
