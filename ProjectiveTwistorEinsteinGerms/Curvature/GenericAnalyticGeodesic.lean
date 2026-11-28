module

public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearODE

/-!
# Actual coordinate geodesics of a general joint analytic metric germ

The inverse is the ordinary matrix inverse of the supplied metric. The
coordinate connection is derived from actual coordinate partials, not an
analytic-connection hypothesis. Local nondegeneracy follows from the
joint analytic germ of the entries and its nonzero determinant at the
base point; global continuity and a globally open domain are not assumed.
Initial velocity is independent of the time-independent metric parameter.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GenericAnalyticGeodesic

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature AnalyticRadialLift
open AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness Set
open MultiParameterNativeJets
open scoped BigOperators Topology
open Filter

abbrev State := Point × Point
abbrev Launch (P : Type*) := P × Point

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable (g : P → MetricField)

def inverseField (q : P) : MetricField := fun x => (g q x)⁻¹

def acceleration (q : P) (x v : Point) : Point :=
  fun m => -(∑ a, ∑ b, connection (g q) (inverseField g q) x a b m * v a * v b)

def vectorField (y : P × State) : State :=
  (y.2.2, acceleration g y.1 y.2.1 y.2.2)

def translatedVectorField (x₀ : Point) (y : Launch P × State) : State :=
  vectorField g (y.1.1, (x₀ + y.2.1, y.1.2 + y.2.2))

theorem analyticAt_inverse_component {u : P × Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u)
    (hdet : (g u.1 u.2).det ≠ 0) (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => inverseField g y.1 y.2 a b) u :=
  AnalyticMatrixInverse.analyticAt_inverse_component (fun y : P × Point => g y.1 y.2)
    hg hdet a b

/-- Analyticity of the actual coordinate connection from the metric germ
and ordinary inverse; no separate connection analyticity is assumed. -/
theorem analyticAt_connection_joint {u : P × Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u)
    (hdet : (g u.1 u.2).det ≠ 0) (a b m : Index) :
    AnalyticAt ℂ (fun y : P × Point =>
      connection (g y.1) (inverseField g y.1) y.2 a b m) u := by
  simp only [connection, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_fun_sum
  intro n _
  apply (analyticAt_inverse_component g hg hdet m n).fun_mul
  change AnalyticAt ℂ (fun y : P × Point =>
    (coordinatePartial a (fun z : P × Point => g z.1 z.2 b n) y +
      coordinatePartial b (fun z : P × Point => g z.1 z.2 a n) y -
      coordinatePartial n (fun z : P × Point => g z.1 z.2 a b) y) / 2) u
  exact (((analyticAt_coordinatePartial (hg b n) a).fun_add
    (analyticAt_coordinatePartial (hg a n) b)).fun_sub
      (analyticAt_coordinatePartial (hg a b) n)).div_const

theorem analyticAt_vectorField (y : P × State)
    (hg : ∀ a b, AnalyticAt ℂ (fun z : P × Point => g z.1 z.2 a b) (y.1, y.2.1))
    (hdet : (g y.1 y.2.1).det ≠ 0) :
    AnalyticAt ℂ (vectorField g) y := by
  have hlift : AnalyticAt ℂ (fun z : P × State => (z.1, z.2.1)) y :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hv : AnalyticAt ℂ (fun z : P × State => z.2.2) y :=
    analyticAt_snd.comp analyticAt_snd
  have hvc (a : Index) : AnalyticAt ℂ (fun z : P × State => z.2.2 a) y :=
    ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt y.2.2).comp
      (f := fun z : P × State => z.2.2) hv
  change AnalyticAt ℂ (fun z : P × State => (z.2.2, acceleration g z.1 z.2.1 z.2.2)) y
  refine hv.prod ?_
  apply AnalyticAt.pi
  intro m
  change AnalyticAt ℂ (fun z : P × State =>
    -(∑ a, ∑ b, connection (g z.1) (inverseField g z.1) z.2.1 a b m * z.2.2 a * z.2.2 b)) y
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (((analyticAt_connection_joint g hg hdet a b m).comp
    (f := fun z : P × State => (z.1, z.2.1)) hlift).fun_mul (hvc a)).fun_mul (hvc b)

theorem analyticAt_translatedVectorField (x₀ : Point) (y : Launch P × State)
    (hg : ∀ a b, AnalyticAt ℂ (fun z : P × Point => g z.1 z.2 a b) (y.1.1, x₀ + y.2.1))
    (hdet : (g y.1.1 (x₀ + y.2.1)).det ≠ 0) :
    AnalyticAt ℂ (translatedVectorField g x₀) y := by
  have hlift : AnalyticAt ℂ (fun z : Launch P × State =>
      (z.1.1, (x₀ + z.2.1, z.1.2 + z.2.2))) y :=
    (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_const.fun_add (analyticAt_fst.comp analyticAt_snd)).prod
        ((analyticAt_snd.comp analyticAt_fst).fun_add
          (analyticAt_snd.comp analyticAt_snd)))
  exact (analyticAt_vectorField g (y.1.1, (x₀ + y.2.1, y.1.2 + y.2.2)) hg hdet).comp
    (f := fun z : Launch P × State =>
      (z.1.1, (x₀ + z.2.1, z.1.2 + z.2.2))) hlift

/-- A genuine nondegenerate joint ball from the base analytic germ alone. -/
theorem exists_nondegenerate_ball {u : P × Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u)
    (hdet : (g u.1 u.2).det ≠ 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ y ∈ Metric.ball u delta, (g y.1 y.2).det ≠ 0 := by
  have hd : ContinuousAt (fun y : P × Point => (g y.1 y.2).det) u :=
    (AnalyticMatrixInverse.analyticAt_det (fun y : P × Point => g y.1 y.2) hg).continuousAt
  obtain ⟨delta, hdelta, he⟩ := Metric.eventually_nhds_iff.mp (hd.eventually_ne hdet)
  exact ⟨delta, hdelta, fun y hy => he hy⟩

variable [CompleteSpace P]

/-- Actual initialized coordinate geodesics from a joint analytic metric
germ, in the original Point/Pi/product norms and one common path domain. -/
theorem exists_analytic_geodesic (q₀ : P) (x₀ v₀ : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q₀, x₀))
    (hdet : (g q₀ x₀).det ≠ 0) :
    ∃ (Y : Launch P × ℂ → Path State) (U : Launch P × ℂ → State)
      (X V : Launch P × ℂ → Point) (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball ((q₀, v₀), 0) r) ∧
      AnalyticOnNhd ℂ U (Metric.ball ((q₀, v₀), 0) r) ∧
      AnalyticOnNhd ℂ X (Metric.ball ((q₀, v₀), 0) r) ∧
      AnalyticOnNhd ℂ V (Metric.ball ((q₀, v₀), 0) r) ∧
      ∀ y ∈ Metric.ball ((q₀, v₀), 0) r,
        Y y ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho ∧
        Equation (translatedVectorField g x₀) 0 y (Y y) ∧
        (∀ s : Segment, Y y s = U (AnalyticVolterraCommonBall.timeScale s y)) ∧
        (X y, V y) = (x₀ + (U y).1, y.1.2 + (U y).2) ∧
        (∀ s : Segment,
          (x₀ + (Y y s).1, y.1.2 + (Y y s).2) =
            (X (AnalyticVolterraCommonBall.timeScale s y),
              V (AnalyticVolterraCommonBall.timeScale s y)) ∧
          (g y.1.1 (x₀ + (Y y s).1)).det ≠ 0) ∧
        (g y.1.1 (X y)).det ≠ 0 ∧
        U (y.1, 0) = 0 ∧
        X (y.1, 0) = x₀ ∧ V (y.1, 0) = y.1.2 ∧
        HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
        HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
          (acceleration g y.1.1 (X y) (V y)) y.2 ∧
        ∀ f ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho,
          Equation (translatedVectorField g x₀) 0 y f → f = Y y := by
  have hA : AnalyticAt ℂ (translatedVectorField g x₀) ((q₀, v₀), (0 : State)) := by
    apply analyticAt_translatedVectorField g x₀
    · simpa only [Prod.fst_zero, add_zero] using! hg
    · simpa only [Prod.fst_zero, add_zero] using! hdet
  obtain ⟨Y, U, r₀, rho, hr₀, hrho, hY, hU, hprop⟩ :=
    AnalyticNonlinearODE.exists_analytic_initialized_solution
      (translatedVectorField g x₀) (q₀, v₀) 0 hA
  let X : Launch P × ℂ → Point := fun y => x₀ + (U y).1
  let V : Launch P × ℂ → Point := fun y => y.1.2 + (U y).2
  have hX : AnalyticOnNhd ℂ X (Metric.ball ((q₀, v₀), 0) r₀) := by
    intro y hy
    exact analyticAt_const.fun_add (analyticAt_fst.comp (hU y hy))
  have hV : AnalyticOnNhd ℂ V (Metric.ball ((q₀, v₀), 0) r₀) := by
    intro y hy
    exact (analyticAt_snd.comp analyticAt_fst).fun_add
      (analyticAt_snd.comp (hU y hy))
  have hbase : ((q₀, v₀), (0 : ℂ)) ∈ Metric.ball ((q₀, v₀), 0) r₀ :=
    Metric.mem_ball_self hr₀
  have hYbase : Y ((q₀, v₀), 0) = ContinuousMap.const Segment (0 : State) := by
    apply ContinuousMap.ext
    intro s
    simpa only [zero_smul, add_zero, ContinuousMap.const_apply] using
      (hprop ((q₀, v₀), 0) hbase).2.1 s
  obtain ⟨delta, hdelta, hnondegenerate⟩ := exists_nondegenerate_ball g hg hdet
  have hq : ContinuousAt (fun y : Launch P × ℂ => y.1.1) ((q₀, v₀), 0) :=
    (show AnalyticAt ℂ (fun y : Launch P × ℂ => y.1.1) ((q₀, v₀), 0) from
      analyticAt_fst.comp (f := fun y : Launch P × ℂ => y.1) analyticAt_fst).continuousAt
  have hstate : ∀ᶠ y : Launch P × ℂ in 𝓝 ((q₀, v₀), 0),
      Y y ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) delta := by
    have ht := (hY ((q₀, v₀), 0) hbase).continuousAt.tendsto
    rw [hYbase] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hdelta)
  have hgood : ∀ᶠ y : Launch P × ℂ in 𝓝 ((q₀, v₀), 0),
      y ∈ Metric.ball ((q₀, v₀), 0) r₀ ∧ y.1.1 ∈ Metric.ball q₀ delta ∧
        Y y ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) delta := by
    filter_upwards [Metric.ball_mem_nhds ((q₀, v₀), (0 : ℂ)) hr₀,
      hq.tendsto.eventually (Metric.ball_mem_nhds q₀ hdelta), hstate] with y hy hc hs
    exact ⟨hy, hc, hs⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hgood
  have hdomain : ∀ y ∈ Metric.ball ((q₀, v₀), 0) r, ∀ s : Segment,
      (g y.1.1 (x₀ + (Y y s).1)).det ≠ 0 := by
    intro y hy s
    have hc : ‖y.1.1 - q₀‖ < delta := by
      simpa only [Metric.mem_ball, dist_eq_norm] using (he hy).2.1
    have hs : ‖Y y‖ < delta := by
      have hh := (he hy).2.2
      simpa only [ContinuousMap.const_zero, Metric.mem_ball, dist_zero_right] using! hh
    have hx : x₀ + (Y y s).1 - x₀ = (Y y s).1 := by abel
    have hposition : ‖x₀ + (Y y s).1 - x₀‖ < delta := by
      calc
        ‖x₀ + (Y y s).1 - x₀‖ = ‖(Y y s).1‖ := by rw [hx]
        _ ≤ ‖Y y s‖ := norm_fst_le _
        _ ≤ ‖Y y‖ := (Y y).norm_coe_le_norm s
        _ < delta := hs
    apply hnondegenerate (y.1.1, x₀ + (Y y s).1)
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖y.1.1 - q₀‖ ‖x₀ + (Y y s).1 - x₀‖ < delta
    exact max_lt_iff.mpr ⟨hc, hposition⟩
  refine ⟨Y, U, X, V, r, rho, hr, hrho, fun y hy => hY y (he hy).1,
    fun y hy => hU y (he hy).1, fun y hy => hX y (he hy).1,
    fun y hy => hV y (he hy).1, ?_⟩
  intro y hy
  have hp := hprop y (he hy).1
  have hscale (s : Segment) :
      (x₀ + (Y y s).1, y.1.2 + (Y y s).2) =
        (X (AnalyticVolterraCommonBall.timeScale s y),
          V (AnalyticVolterraCommonBall.timeScale s y)) :=
    congrArg (fun state : State => (x₀ + state.1, y.1.2 + state.2)) (hp.2.2.1 s)
  let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
  have hone : AnalyticVolterraCommonBall.timeScale oneSegment y = y := by
    apply Prod.ext
    · rfl
    · change (1 : ℂ) * y.2 = y.2
      exact one_mul _
  have heval : Y y oneSegment = U y := by
    have hh := hp.2.2.1 oneSegment
    rw [hone] at hh
    exact hh
  have hdomainEnd : (g y.1.1 (X y)).det ≠ 0 := by
    simpa only [heval] using hdomain y hy oneSegment
  have hXinit : X (y.1, 0) = x₀ := by
    change x₀ + (U (y.1, 0)).1 = x₀
    rw [hp.2.2.2.1]
    simpa only [Prod.fst_zero] using add_zero x₀
  have hVinit : V (y.1, 0) = y.1.2 := by
    change y.1.2 + (U (y.1, 0)).2 = y.1.2
    rw [hp.2.2.2.1]
    simpa only [Prod.snd_zero] using add_zero y.1.2
  have hd := hp.2.2.2.2.1
  have hfst := (ContinuousLinearMap.fst ℂ Point Point).hasFDerivAt.comp_hasDerivAt y.2 hd
  have hsnd := (ContinuousLinearMap.snd ℂ Point Point).hasFDerivAt.comp_hasDerivAt y.2 hd
  have hdX : HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 :=
    HasDerivAt.const_add x₀ hfst
  have hdV : HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
      (acceleration g y.1.1 (X y) (V y)) y.2 :=
    HasDerivAt.const_add y.1.2 hsnd
  exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, fun s => ⟨hscale s, hdomain y hy s⟩,
    hdomainEnd, hp.2.2.2.1, hXinit, hVinit, hdX, hdV, hp.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.GenericAnalyticGeodesic
