module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_exists
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- Cauchy estimate for the derivative of a bounded holomorphic map, along complex lines. -/
theorem S_4_1_flow_exists_v1.deriv_bound {S : Type} [NormedAddCommGroup S]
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

/-- Lipschitz estimate on `closedBall 0 (3R/4)` from analyticity and a bound on `ball 0 R`. -/
theorem S_4_1_flow_exists_v1.lip {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    (f : S → S) (R M : ℝ) (hR : 0 < R)
    (hf : ∀ z ∈ ball (0 : S) R, DifferentiableAt ℂ f z) (hb : ∀ z ∈ ball (0 : S) R, ‖f z‖ ≤ M) :
    ∀ x ∈ closedBall (0 : S) (3 * R / 4), ∀ z ∈ closedBall (0 : S) (3 * R / 4),
      ‖f x - f z‖ ≤ 8 * M / R * ‖x - z‖ := by
  have hsub : ∀ w ∈ closedBall (0 : S) (3 * R / 4), ball w (2 * (R / 8)) ⊆ ball (0 : S) R := by
    intro w hw v hv
    rw [mem_ball_zero_iff]
    have hw' : ‖w‖ ≤ 3 * R / 4 := mem_closedBall_zero_iff.mp hw
    have hv' : ‖v - w‖ < 2 * (R / 8) := by
      rw [← dist_eq_norm]
      exact hv
    calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
      _ < R := by linarith
  have hbd : ∀ w ∈ closedBall (0 : S) (3 * R / 4), ‖fderiv ℂ f w‖ ≤ M / (R / 8) :=
    fun w hw => S_4_1_flow_exists_v1.deriv_bound f w (R / 8) M (by positivity)
      (fun v hv => (hf v (hsub w hw hv)).differentiableWithinAt)
      (fun v hv => hb v (hsub w hw hv))
  have hcb : closedBall (0 : S) (3 * R / 4) ⊆ ball (0 : S) R :=
    closedBall_subset_ball (by linarith)
  intro x hx z hz
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun w hw => hf w (hcb hw)) hbd (convex_closedBall (0 : S) (3 * R / 4)) hz hx
  have he : M / (R / 8) = 8 * M / R := by
    rw [div_div_eq_mul_div, mul_comm M 8]
  rwa [he] at h

theorem S_4_1_flow_exists_v1 : T_4_1_flow_exists := by
  unfold T_4_1_flow_exists
  intro R M hR
  refine ⟨R / (16 * (|M| + 1)), by positivity, ?_⟩
  intro Q S _ _ _ _ _ _ U F hFa hFb q hq y hy
  set T : ℝ := R / (16 * (|M| + 1)) with hTdef
  have hT : 0 < T := by positivity
  have hM1 : 0 < 16 * (|M| + 1) := by positivity
  have hMT : |M| * T ≤ R / 16 := by
    rw [hTdef, ← mul_div_assoc, div_le_div_iff₀ hM1 (by norm_num)]
    nlinarith [abs_nonneg M]
  have hLT : 8 * |M| / R * T ≤ 1 / 2 := by
    rw [hTdef, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg M]
  have hy' : ‖y‖ < R / 2 := mem_ball_zero_iff.mp hy
  let f : S → S := fun z => F (q, z)
  have hf : ∀ z ∈ ball (0 : S) R, DifferentiableAt ℂ f z := fun z hz =>
    ((hFa (q, z) ⟨hq, hz⟩).comp_of_eq ((analyticAt_const (v := q)).prod analyticAt_id)
      rfl).differentiableAt
  have hfb : ∀ z ∈ ball (0 : S) R, ‖f z‖ ≤ |M| := fun z hz =>
    (hFb (q, z) ⟨hq, hz⟩).trans (le_abs_self M)
  have hyb : closedBall y (R / 4) ⊆ closedBall (0 : S) (3 * R / 4) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hz' : ‖z - y‖ ≤ R / 4 := by
      rw [← dist_eq_norm]
      exact hz
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 3 * R / 4 := by linarith
  have hcb : closedBall (0 : S) (3 * R / 4) ⊆ ball (0 : S) R :=
    closedBall_subset_ball (by linarith)
  have hfc : ContinuousOn f (closedBall y (R / 4)) := fun z hz =>
    (hf z (hcb (hyb hz))).continuousAt.continuousWithinAt
  have hlip := S_4_1_flow_exists_v1.lip f R |M| hR hf hfb
  set s : Set C(Icc (0 : ℝ) T, S) := {γ | ∀ t, γ t ∈ closedBall y (R / 4)}
  have hsmem : ∀ γ : C(Icc (0 : ℝ) T, S), γ ∈ s ↔ ∀ t, γ t ∈ closedBall y (R / 4) :=
    fun _ => Iff.rfl
  have hs : IsClosed s := by
    have h : IsClosed (⋂ t : Icc (0 : ℝ) T,
        (fun γ : C(Icc (0 : ℝ) T, S) => γ t) ⁻¹' closedBall y (R / 4)) :=
      isClosed_iInter fun t => isClosed_closedBall.preimage (continuous_eval_const t)
    convert h using 1
    ext γ
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact hsmem γ
  have hcont : ∀ γ : C(Icc (0 : ℝ) T, S), γ ∈ s →
      Continuous (fun u => f (IccExtend hT.le γ u)) := by
    intro γ hγ
    exact hfc.comp_continuous γ.continuous.Icc_extend' fun u => by
      rw [IccExtend_apply]
      exact (hsmem γ).mp hγ _
  have hprim : ∀ γ : C(Icc (0 : ℝ) T, S), γ ∈ s →
      Continuous (fun t : Icc (0 : ℝ) T => y + ∫ u in (0 : ℝ)..(t : ℝ), f (IccExtend hT.le γ u)) := by
    intro γ hγ
    have hc : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, f (IccExtend hT.le γ u)) :=
      continuous_iff_continuousAt.mpr fun b =>
        ((hcont γ hγ).integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt
    exact continuous_const.add (hc.comp continuous_subtype_val)
  have hint : ∀ γ : C(Icc (0 : ℝ) T, S), γ ∈ s → ∀ t ∈ Icc (0 : ℝ) T,
      ‖∫ u in (0 : ℝ)..t, f (IccExtend hT.le γ u)‖ ≤ R / 16 := by
    intro γ hγ t ht
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := |M|) (f := fun u => f (IccExtend hT.le γ u)) fun u _ => hfb _ (hcb (hyb (by
        rw [IccExtend_apply]
        exact (hsmem γ).mp hγ _)))
    have ht' : |t - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    calc ‖∫ u in (0 : ℝ)..t, f (IccExtend hT.le γ u)‖ ≤ |M| * |t - 0| := h
      _ ≤ |M| * T := mul_le_mul_of_nonneg_left ht' (abs_nonneg M)
      _ ≤ R / 16 := hMT
  have hmem : ∀ γ : C(Icc (0 : ℝ) T, S), ∀ hγ : γ ∈ s,
      (⟨fun t => y + ∫ u in (0 : ℝ)..(t : ℝ), f (IccExtend hT.le γ u), hprim γ hγ⟩ :
        C(Icc (0 : ℝ) T, S)) ∈ s := by
    intro γ hγ
    refine (hsmem _).mpr fun t => ?_
    simp only [mem_closedBall, ContinuousMap.coe_mk, dist_eq_norm, add_sub_cancel_left]
    have := hint γ hγ t t.2
    linarith
  let P : s → s := fun γ => ⟨⟨fun t => y + ∫ u in (0 : ℝ)..(t : ℝ),
    f (IccExtend hT.le γ.1 u), hprim γ.1 γ.2⟩, hmem γ.1 γ.2⟩
  have hPc : ∀ a b : s, dist (P a) (P b) ≤ 2⁻¹ * dist a b := by
    intro a b
    have hd0 : 0 ≤ 2⁻¹ * dist a b := by positivity
    change dist (P a).1 (P b).1 ≤ 2⁻¹ * dist a.1 b.1
    refine (ContinuousMap.dist_le hd0).mpr fun t => ?_
    change dist (y + ∫ u in (0 : ℝ)..(t : ℝ), f (IccExtend hT.le a.1 u))
      (y + ∫ u in (0 : ℝ)..(t : ℝ), f (IccExtend hT.le b.1 u)) ≤ 2⁻¹ * dist a.1 b.1
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      ((hcont a.1 a.2).intervalIntegrable _ _) ((hcont b.1 b.2).intervalIntegrable _ _)]
    have hpt : ∀ u : ℝ, ‖f (IccExtend hT.le a.1 u) - f (IccExtend hT.le b.1 u)‖ ≤
        8 * |M| / R * dist a.1 b.1 := by
      intro u
      rw [IccExtend_apply, IccExtend_apply]
      have h1 := hlip _ (hyb ((hsmem _).mp a.2 (projIcc 0 T hT.le u))) _
        (hyb ((hsmem _).mp b.2 (projIcc 0 T hT.le u)))
      have h2 : ‖a.1 (projIcc 0 T hT.le u) - b.1 (projIcc 0 T hT.le u)‖ ≤ dist a.1 b.1 := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      have h3 : 0 ≤ 8 * |M| / R := by positivity
      exact h1.trans (mul_le_mul_of_nonneg_left h2 h3)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
      (C := 8 * |M| / R * dist a.1 b.1)
      (f := fun u => f (IccExtend hT.le a.1 u) - f (IccExtend hT.le b.1 u)) fun u _ => hpt u
    have ht' : |(t : ℝ) - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2
    have hdn : 0 ≤ dist a.1 b.1 := dist_nonneg
    calc ‖∫ u in (0 : ℝ)..(t : ℝ), (f (IccExtend hT.le a.1 u) - f (IccExtend hT.le b.1 u))‖
        ≤ 8 * |M| / R * dist a.1 b.1 * |(t : ℝ) - 0| := h
      _ ≤ 8 * |M| / R * dist a.1 b.1 * T :=
          mul_le_mul_of_nonneg_left ht' (mul_nonneg (by positivity) hdn)
      _ = (8 * |M| / R * T) * dist a.1 b.1 := by ring
      _ ≤ 1 / 2 * dist a.1 b.1 := mul_le_mul_of_nonneg_right hLT hdn
      _ = 2⁻¹ * dist a.1 b.1 := by norm_num
  have hP : ContractingWith (2⁻¹ : NNReal) P := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      norm_num
    calc dist (P a) (P b) ≤ 2⁻¹ * dist a b := hPc a b
      _ = ((2⁻¹ : NNReal) : ℝ) * dist a b := by norm_num
  have hcomp : CompleteSpace s := hs.isComplete.completeSpace_coe
  have hne : Nonempty s :=
    ⟨⟨ContinuousMap.const _ y, (hsmem _).mpr fun _ => mem_closedBall_self (by positivity)⟩⟩
  set γs : s := ContractingWith.fixedPoint P hP
  have hfix : P γs = γs := ContractingWith.fixedPoint_isFixedPt (f := P) hP
  set γe : ℝ → S := IccExtend hT.le γs.1 with hγedef
  have heq : ∀ t ∈ Icc (0 : ℝ) T, γe t = y + ∫ u in (0 : ℝ)..t, f (γe u) := by
    intro t ht
    have h1 : γe t = γs.1 ⟨t, ht⟩ := IccExtend_of_mem hT.le _ ht
    have h2 := congrArg (fun γ : s => γ.1 ⟨t, ht⟩) hfix
    rw [h1]
    exact h2.symm
  have hcγ : Continuous (fun u => f (γe u)) := hcont γs.1 γs.2
  refine ⟨γe, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · rw [heq 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, add_zero]
  · have hH : HasDerivAt (fun t : ℝ => y + ∫ u in (0 : ℝ)..t, f (γe u)) (f (γe t)) t :=
      (hcγ.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y
    exact hH.hasDerivWithinAt.congr (fun x hx => heq x hx) (heq t ht)
  · have hm : γe t ∈ closedBall y (R / 4) := by
      rw [hγedef, IccExtend_apply]
      exact (hsmem _).mp γs.2 _
    exact mem_closedBall_zero_iff.mp (hyb hm)

end ProjectiveTwistorEinsteinGerms.Cards
