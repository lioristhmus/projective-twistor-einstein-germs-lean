module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_frame_near_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix.Norms.Elementwise

private abbrev FrameMatrix := Matrix Index Index ℂ

private def radialFrameForce (g F : MetricField) (x : Point) (z : ℂ) (m j : Index) : ℂ :=
  -(∑ a : Index, ∑ b : Index, connection g (ordinaryMetricInverse g) (z • x) a b m *
    x a * F (z • x) b j)

private theorem radialFrameDeriv (g F : MetricField) (r : ℝ) (x : Point) (m j : Index)
    (hF : IsRadialFrameOn g r F)
    (hΓ₀ : ∀ a b m, AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y a b m) 0)
    (t : ℂ) (ht : t • x ∈ Metric.ball (0 : Point) r) :
    HasDerivAt (fun z : ℂ => F (z • x) m j) (radialFrameForce g F x t m j) t := by
  let φ : ℂ → ℂ := fun z => F (z • x) m j
  let Ω := (fun z : ℂ => z • x) ⁻¹' Metric.ball (0 : Point) r
  have hΩ : IsOpen Ω := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hlin (z : ℂ) : AnalyticAt ℂ (fun u : ℂ => u • x) z :=
    analyticAt_id.smul analyticAt_const
  have hφ (z : ℂ) (hz : z ∈ Ω) : AnalyticAt ℂ φ z :=
    AnalyticAt.comp (f := fun u : ℂ => u • x) ((hF.2 (z • x) hz).1 m j) (hlin z)
  have hnz (z : ℂ) (hz : z ∈ Ω) (hz₀ : z ≠ 0) :
      deriv φ z = radialFrameForce g F x z m j := by
    have hD := ((hF.2 (z • x) hz).1 m j).differentiableAt.hasFDerivAt.comp_hasDerivAt z
      (ActualGeodesicAcceleration.radial_parameter_derivative x z)
    have hP := (hF.2 (z • x) hz).2.2 m j
    have hsum : (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) (z • x) a b m * (z • x) a *
          F (z • x) b j) =
        z * (∑ a : Index, ∑ b : Index,
          connection g (ordinaryMetricInverse g) (z • x) a b m * x a * F (z • x) b j) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [map_smul, smul_eq_mul, hsum, ← mul_add] at hP
    calc
      deriv φ z = fderiv ℂ (fun y => F y m j) (z • x) x := hD.deriv
      _ = radialFrameForce g F x z m j :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hP).resolve_left hz₀)
  have hEq : deriv φ t = radialFrameForce g F x t m j := by
    by_cases ht₀ : t = 0
    · subst t
      have hforce : AnalyticAt ℂ (fun z => radialFrameForce g F x z m j) 0 := by
        unfold radialFrameForce
        apply AnalyticAt.neg
        apply Finset.analyticAt_fun_sum
        intro a _
        apply Finset.analyticAt_fun_sum
        intro b _
        have hγ := (hΓ₀ a b m).comp_of_eq (hlin 0) (zero_smul ℂ x)
        have hfb := AnalyticAt.comp (f := fun u : ℂ => u • x)
          ((hF.2 ((0 : ℂ) • x) ht).1 b j) (hlin 0)
        exact (hγ.fun_mul analyticAt_const).fun_mul hfb
      have hev : deriv φ =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => radialFrameForce g F x z m j) := by
        have hmem : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Ω :=
          eventually_nhdsWithin_of_eventually_nhds (hΩ.mem_nhds ht)
        filter_upwards [hmem, self_mem_nhdsWithin] with z hz hz₀
        exact hnz z hz hz₀
      exact tendsto_nhds_unique_of_eventuallyEq
        (hφ 0 ht).deriv.continuousAt.continuousWithinAt hforce.continuousAt.continuousWithinAt hev
    · exact hnz t ht ht₀
  exact (hφ t ht).differentiableAt.hasDerivAt.congr_deriv hEq

private theorem frameSegmentEstimate (g F : MetricField) (r C : ℝ) (x : Point)
    (hx : x ∈ Metric.ball (0 : Point) r) (hF : IsRadialFrameOn g r F)
    (hΓ₀ : ∀ a b m, AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y a b m) 0)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b m : Index,
      ‖connection g (ordinaryMetricInverse g) ((t : ℂ) • x) a b m‖ ≤ C)
    (hC : 0 ≤ C) (hSmall : 16 * C * ‖x‖ ≤ 1 / 2) :
    ‖F x - (1 : FrameMatrix)‖ ≤ 32 * C * ‖x‖ := by
  let Y : ℝ → FrameMatrix := fun t => F ((t : ℂ) • x)
  have htx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) • x ∈ Metric.ball (0 : Point) r := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans_lt <|
      by simpa only [one_mul] using mem_ball_zero_iff.mp hx
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (m j : Index) :
      HasDerivAt (fun u => Y u m j) (radialFrameForce g F x (t : ℂ) m j) t :=
    (radialFrameDeriv g F r x m j hF hΓ₀ (t : ℂ) (htx t ht)).comp_ofReal
  have hY : ContinuousOn Y (Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.2 fun m => continuousOn_pi.2 fun j t ht => ?_
    exact (hD t ht m j).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hY.norm
  let M := ‖Y t₀‖
  let c := 16 * C * ‖x‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hM : 0 ≤ M := norm_nonneg _
  have hmax' : ∀ t ∈ Icc (0 : ℝ) 1, ‖Y t‖ ≤ M :=
    fun t ht => isMaxOn_iff.mp hmax t ht
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (m j : Index) :
      ‖radialFrameForce g F x (t : ℂ) m j‖ ≤ c * M := by
    rw [radialFrameForce, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a : Index, ∑ _b : Index, C * ‖x‖ * M := Finset.sum_le_sum fun a _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
          rw [norm_mul, norm_mul]
          exact mul_le_mul
            (mul_le_mul (hΓ t ht a b m) (norm_le_pi_norm x a) (norm_nonneg _) hC)
            ((Matrix.norm_entry_le_entrywise_sup_norm (Y t)).trans (hmax' t ht))
            (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
      _ = c * M := by
        have hcard : Fintype.card Index = 4 := by simp
        simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
        dsimp [c]
        ring
  have hY₀ : Y 0 = 1 := by simp [Y, hF.1]
  have hclose (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖Y t - (1 : FrameMatrix)‖ ≤ c * M := by
    refine (Matrix.norm_le_iff (mul_nonneg hc hM)).mpr fun m j => ?_
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hD u hu m j).hasDerivWithinAt)
      (fun u hu => hf u (Ico_subset_Icc_self hu) m j) t ht
    rw [hY₀, sub_zero] at h
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc hM))
  have hMineq : M ≤ c * M + 1 := by
    calc
      M = ‖(Y t₀ - (1 : FrameMatrix)) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y t₀ - (1 : FrameMatrix)‖ + ‖(1 : FrameMatrix)‖ := norm_add_le _ _
      _ ≤ c * M + 1 := by rw [norm_one]; linarith [hclose t₀ ht₀]
  have hM₂ : M ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right (show c ≤ 1 / 2 from hSmall) hM]
  have hEnd := hclose 1 (right_mem_Icc.mpr zero_le_one)
  simp only [Y, Complex.ofReal_one, one_smul] at hEnd
  exact hEnd.trans (by
    calc c * M ≤ c * 2 := mul_le_mul_of_nonneg_left hM₂ hc
         _ = 32 * C * ‖x‖ := by dsimp [c]; ring)

private theorem frameMulEstimate (A B : FrameMatrix) : ‖A * B‖ ≤ 4 * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Index, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * ‖A‖ * ‖B‖ := by
      have hcard : Fintype.card Index = 4 := by simp
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem frameInverseEstimate (A : FrameMatrix) (hA : A.det ≠ 0)
    (hclose : ‖A - (1 : FrameMatrix)‖ ≤ 1 / 800) :
    ‖A⁻¹ - (1 : FrameMatrix)‖ ≤ 1 / 100 := by
  have heq : A⁻¹ - (1 : FrameMatrix) = A⁻¹ * (1 - A) := by
    rw [mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]
  have h := frameMulEstimate A⁻¹ (1 - A)
  rw [← heq, norm_sub_rev (1 : FrameMatrix) A] at h
  have hdiff : ‖A⁻¹ - (1 : FrameMatrix)‖ ≤ (1 / 200) * ‖A⁻¹‖ := by
    calc
      _ ≤ 4 * ‖A⁻¹‖ * ‖A - (1 : FrameMatrix)‖ := h
      _ ≤ 4 * ‖A⁻¹‖ * (1 / 800) :=
        mul_le_mul_of_nonneg_left hclose (by positivity)
      _ = (1 / 200) * ‖A⁻¹‖ := by ring
  have hnorm : ‖A⁻¹‖ ≤ ‖A⁻¹ - (1 : FrameMatrix)‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (A⁻¹ - (1 : FrameMatrix)) 1
  linarith

theorem S_4_2_family_frame_near_identity_v1 (hΓb : T_4_1_christoffel_cauchy_bound)
    (hRadial : T_4_1_family_radial_frame) : T_4_2_family_frame_near_identity := by
  intro ρ₀ B hρ
  obtain ⟨r, hr, _, hFam⟩ := hRadial ρ₀ B hρ
  let C := 12 * B * B / ρ₀
  have hC : 0 ≤ C := div_nonneg (by nlinarith [sq_nonneg B]) hρ.le
  let R := min (min r (ρ₀ / 2)) (1 / (25600 * (C + 1)))
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hRhalf : R ≤ ρ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨R, hR, hRhalf.trans_lt (half_lt_self hρ), ?_⟩
  intro Q _ _ _ U g hU hg hb hmark
  obtain ⟨F, hFA, hRad⟩ := hFam Q U g hU hg hb
  have hsub := Metric.ball_subset_ball (x := (0 : Point)) hRr
  refine ⟨F, fun a b => (hFA a b).mono (Set.prod_mono subset_rfl hsub), ?_⟩
  intro q hq
  let gq : MetricField := fun y => g (q, y)
  let Fq : MetricField := fun y => F (q, y)
  have hF : IsRadialFrameOn gq r Fq := hRad q hq (hmark q hq)
  refine ⟨⟨hF.1, fun x hx => hF.2 x (hsub hx)⟩, ?_⟩
  intro x hx a b
  have hxR := mem_ball_zero_iff.mpr hx
  have hdata : (q, (0 : Point)) ∈ U ×ˢ Metric.ball (0 : Point) ρ₀ :=
    ⟨hq, Metric.mem_ball_self hρ⟩
  have hΓ₀ (i j m : Index) :
      AnalyticAt ℂ (fun y => connection gq (ordinaryMetricInverse gq) y i j m) 0 :=
    AnalyticAt.comp (f := fun y : Point => (q, y))
      (GenericAnalyticGeodesic.analyticAt_connection_joint
        (fun (p : Q) (y : Point) => g (p, y)) (fun i j => hg i j _ hdata)
        (hb _ hdata).2.1 i j m) (analyticAt_const.prod analyticAt_id)
  have hΓ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i j m : Index) :
      ‖connection gq (ordinaryMetricInverse gq) ((t : ℂ) • x) i j m‖ ≤ C := by
    apply hΓb ρ₀ B gq hρ
    · intro y hy i j
      exact AnalyticAt.comp (f := fun y : Point => (q, y)) (hg i j _ ⟨hq, hy⟩)
        (analyticAt_const.prod analyticAt_id)
    · intro y hy i j
      exact (hb _ ⟨hq, hy⟩).2.2 i j
    · rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans_lt
        (by simpa only [one_mul] using hx.trans_le hRhalf)
  have hden : 0 < 25600 * (C + 1) := by positivity
  have hrad : ‖x‖ ≤ 1 / (25600 * (C + 1)) := hx.le.trans (min_le_right _ _)
  have hprod := (le_div_iff₀ hden).mp hrad
  have hcloseBound : 32 * C * ‖x‖ ≤ 1 / 800 := by nlinarith [norm_nonneg x]
  have hSmall : 16 * C * ‖x‖ ≤ 1 / 2 := by linarith
  have hclose := (frameSegmentEstimate gq Fq r C x (hsub hxR) hF hΓ₀ hΓ hC hSmall).trans
    hcloseBound
  have hdet : (Fq x).det ≠ 0 := by
    have he := congrArg Matrix.det (hF.2 x (hsub hxR)).2.1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at he
    intro hzero
    rw [hzero, zero_mul, zero_mul] at he
    exact FiniteWaveFamily.det_metric_ne_zero he.symm
  have hinv := frameInverseEstimate (Fq x) hdet hclose
  exact ⟨((Matrix.norm_entry_le_entrywise_sup_norm _ (i := a) (j := b)).trans hclose).trans
      (by norm_num),
    (Matrix.norm_entry_le_entrywise_sup_norm _ (i := a) (j := b)).trans hinv⟩

end ProjectiveTwistorEinsteinGerms.Cards
