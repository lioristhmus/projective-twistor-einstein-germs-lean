module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_radial_frame_column_has_deriv_at
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology BigOperators

/-- The actual radial frame equation gives a time ODE on each radial line,
including its center. At zero use continuity of the actual derivative. -/
private theorem radialFrameColumn_hasDerivAt {g : MetricField}
    {E : Point → Matrix Index Index ℂ} {R : ℝ}
    (hE : IsRadialFrameOn g R E)
    (hg : ∀ y : Point, ‖y‖ < R →
      (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧ (g y).det ≠ 0)
    (x : Point) (j : Index) (t : ℂ) (ht : ‖t • x‖ < R) :
    HasDerivAt (radialFrameColumn E x j)
      (-christoffelAction g (t • x) x (radialFrameColumn E x j t)) t := by
  have hline (u : ℂ) : HasDerivAt (fun w : ℂ => w • x) x u :=
    by simpa only [id_eq, one_smul] using (hasDerivAt_id u).smul_const x
  have hcol (u : ℂ) (hu : ‖u • x‖ < R) (m : Index) :
      HasDerivAt (fun w : ℂ => E (w • x) m j)
        (fderiv ℂ (fun y => E y m j) (u • x) x) u := by
    have hE' := (hE.2 _ (by simpa only [Metric.mem_ball, dist_zero_right] using hu)).1 m j
    exact hE'.differentiableAt.hasFDerivAt.comp_hasDerivAt u (hline u)
  have punctured (u : ℂ) (hu : ‖u • x‖ < R) (hu0 : u ≠ 0) (m : Index) :
      fderiv ℂ (fun y => E y m j) (u • x) x =
        -christoffelAction g (u • x) x (radialFrameColumn E x j u) m := by
    have eq := (hE.2 _ (by simpa only [Metric.mem_ball, dist_zero_right] using hu)).2.2 m j
    have hsum : (∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          (u • x) a b m * (u • x) a * E (u • x) b j) =
        u * christoffelAction g (u • x) x (radialFrameColumn E x j u) m := by
      simp only [christoffelAction, radialFrameColumn, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [map_smul, hsum, smul_eq_mul, ← mul_add, mul_eq_zero] at eq
    exact eq_neg_of_add_eq_zero_left (eq.resolve_left hu0)
  change HasFDerivAt (radialFrameColumn E x j)
    (ContinuousLinearMap.toSpanSingleton ℂ
      (-christoffelAction g (t • x) x (radialFrameColumn E x j t))) t
  apply hasFDerivAt_pi''
  intro m
  change HasFDerivAt (fun w : ℂ => E (w • x) m j)
    (ContinuousLinearMap.toSpanSingleton ℂ
      (-christoffelAction g (t • x) x (radialFrameColumn E x j t) m)) t
  apply HasDerivAt.hasFDerivAt
  apply (hcol t ht m).congr_deriv
  by_cases ht0 : t = 0
  · subst t
    have hR : 0 < R := by simpa only [zero_smul, norm_zero] using ht
    have hE0 := (hE.2 0 (Metric.mem_ball_self hR)).1
    have hG0 := hg 0 (by simpa only [norm_zero] using hR)
    have hl : AnalyticAt ℂ (fun t : ℂ => t • x) 0 := analyticAt_id.smul analyticAt_const
    have ha : AnalyticAt ℂ (fun t : ℂ =>
        fderiv ℂ (fun y => E y m j) (t • x) x) 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ x).analyticAt _).comp
        ((hE0 m j).fderiv.comp_of_eq hl (zero_smul ℂ x))
    have hb : AnalyticAt ℂ (fun t : ℂ =>
        -christoffelAction g (t • x) x (radialFrameColumn E x j t) m) 0 := by
      unfold christoffelAction radialFrameColumn
      apply AnalyticAt.neg
      apply Finset.analyticAt_fun_sum
      intro a _
      apply Finset.analyticAt_fun_sum
      intro b _
      exact (((ActualMetricCovariantSlotCommutator.analyticAt_connection g 0 hG0.1
        hG0.2 a b m).comp_of_eq hl (zero_smul ℂ x)).fun_mul analyticAt_const).fun_mul
        ((hE0 b j).comp_of_eq hl (zero_smul ℂ x))
    have hzeroBall : (0 : ℂ) • x ∈ Metric.ball (0 : Point) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u • x‖ < R :=
      ((hline 0).continuousAt.tendsto.eventually_mem
        (Metric.isOpen_ball.mem_nhds hzeroBall)).mono
        (fun u hu => by simpa only [Metric.mem_ball, dist_zero_right] using hu)
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
      ha.continuousAt.continuousWithinAt hb.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with u hne hu
    exact punctured u hu (Set.mem_compl_singleton_iff.mp hne) m
  · exact punctured t ht ht0 m

/-- The card `T_6_3_radial_frame_column_has_deriv_at`. -/
theorem S_6_3_radial_frame_column_has_deriv_at_v1 :
    T_6_3_radial_frame_column_has_deriv_at := by
  unfold T_6_3_radial_frame_column_has_deriv_at
  intro g E R hE hg x j t ht
  exact @radialFrameColumn_hasDerivAt g E R hE hg x j t ht

end ProjectiveTwistorEinsteinGerms.Cards
