module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericGeodesicVelocityJacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# An actual normal endpoint inverse with direct partial-homeomorphism construction

An explicit nonzero time inside the constructed disk gives an endpoint
map with derivative diag(id,h id). The parameter block is derived from
zero-launch stationarity. The analytic Banach inverse theorem constructs
the actual inverse. Tangent coordinates are u=h v, with no time-one
existence assumption. Radial velocity/time scaling and spin-frame
normalization are separate statements. The normalized partial homeomorphism
is built directly, without importing its composition module.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GenericGeodesicNormalChartNoComposition

open FixedTangent PlaneWaves CoordinateFields GenericAnalyticGeodesic
open GenericGeodesicVelocityJacobian AnalyticRadialLift
open AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness Set
open scoped Topology
open Filter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def endpointMap (X : Input P → Point) (h : ℂ) (y : Launch P) : Launch P :=
  (y.1, X (y, h))

def scaleEquiv (h : ℂ) (hh : h ≠ 0) : Launch P ≃L[ℂ] Launch P :=
  (ContinuousLinearEquiv.refl ℂ P).prodCongr
    ((Units.mk0 h hh) • ContinuousLinearEquiv.refl ℂ Point)

theorem scaleEquiv_apply (h : ℂ) (hh : h ≠ 0) (y : Launch P) :
    scaleEquiv (P := P) h hh y = (y.1, h • y.2) := rfl

theorem scaleEquiv_symm_apply (h : ℂ) (hh : h ≠ 0) (y : Launch P) :
    (scaleEquiv (P := P) h hh).symm y = (y.1, h⁻¹ • y.2) := rfl

def normalEndpoint (X : Input P → Point) (h : ℂ) (hh : h ≠ 0) (y : Launch P) : Launch P :=
  endpointMap X h ((scaleEquiv (P := P) h hh).symm y)

def normalizedChart (e : OpenPartialHomeomorph (Launch P) (Launch P))
    (h : ℂ) (hh : h ≠ 0) : OpenPartialHomeomorph (Launch P) (Launch P) :=
  let i := scaleEquiv (P := P) h hh
  { toPartialEquiv :=
      { toFun := fun y => e (i.symm y)
        invFun := fun y => i (e.symm y)
        source := i.symm ⁻¹' e.source
        target := e.target
        map_source' := by
          intro y hy
          exact e.map_source hy
        map_target' := by
          intro y hy
          change i.symm (i (e.symm y)) ∈ e.source
          rw [i.symm_apply_apply]
          exact e.map_target hy
        left_inv' := by
          intro y hy
          rw [e.left_inv hy, i.apply_symm_apply]
        right_inv' := by
          intro y hy
          rw [i.symm_apply_apply, e.right_inv hy] }
    continuousOn_toFun := e.continuousOn.comp i.symm.continuous.continuousOn
      (fun y hy => hy)
    continuousOn_invFun := i.continuous.comp_continuousOn e.continuousOn_symm
    open_source := e.open_source.preimage i.symm.continuous
    open_target := e.open_target }

theorem normalizedChart_apply (e : OpenPartialHomeomorph (Launch P) (Launch P))
    (h : ℂ) (hh : h ≠ 0) (y : Launch P) :
    normalizedChart e h hh y = e ((scaleEquiv (P := P) h hh).symm y) := rfl

theorem normalizedChart_symm_apply (e : OpenPartialHomeomorph (Launch P) (Launch P))
    (h : ℂ) (hh : h ≠ 0) (y : Launch P) :
    (normalizedChart e h hh).symm y = scaleEquiv (P := P) h hh (e.symm y) := rfl

/-- Stationarity yields the zero parameter block. The velocity block is
the already derived actual initial-velocity Jacobian. -/
theorem endpoint_hasFDerivAt (X : Input P → Point) (q₀ : P) (x₀ : Point)
    (h : ℂ) (hh : h ≠ 0) (hX : AnalyticAt ℂ X ((q₀, 0), h))
    (hzero : (fun q : P => X ((q, 0), h)) =ᶠ[𝓝 q₀] (fun _ => x₀))
    (hvelocity : ∀ w : Point,
      fderiv ℂ (fun v : Point => X ((q₀, v), h)) 0 w = h • w) :
    HasFDerivAt (endpointMap X h)
      (scaleEquiv (P := P) h hh : Launch P →L[ℂ] Launch P) (q₀, 0) := by
  let f : Launch P → Point := fun y => X (y, h)
  have hf : AnalyticAt ℂ f (q₀, 0) :=
    hX.comp (f := fun y : Launch P => (y, h)) (analyticAt_id.prod analyticAt_const)
  let L : Launch P →L[ℂ] Point := fderiv ℂ f (q₀, 0)
  have hq : ∀ dq : P, L (dq, 0) = 0 := by
    intro dq
    have hseed : HasFDerivAt (fun q : P => (q, (0 : Point)))
        ((ContinuousLinearMap.id ℂ P).prod (0 : P →L[ℂ] Point)) q₀ :=
      (hasFDerivAt_id q₀).prodMk (hasFDerivAt_const (0 : Point) q₀)
    have hd := hf.differentiableAt.hasFDerivAt.comp q₀ hseed
    have hc : fderiv ℂ (fun _ : P => x₀) q₀ = (0 : P →L[ℂ] Point) :=
      (hasFDerivAt_const x₀ q₀).fderiv
    have hz := congrArg (fun M : P →L[ℂ] Point => M dq)
      ((hzero.fderiv_eq (𝕜 := ℂ)).trans hc)
    have he := congrArg (fun M : P →L[ℂ] Point => M dq) hd.fderiv
    exact he.symm.trans hz
  have hv : ∀ dv : Point, L (0, dv) = h • dv := by
    intro dv
    have hseed : HasFDerivAt (fun v : Point => (q₀, v))
        ((0 : Point →L[ℂ] P).prod (ContinuousLinearMap.id ℂ Point)) 0 :=
      (hasFDerivAt_const q₀ (0 : Point)).prodMk (hasFDerivAt_id (0 : Point))
    have hd := hf.differentiableAt.hasFDerivAt.comp (0 : Point) hseed
    have he := congrArg (fun M : Point →L[ℂ] Point => M dv) hd.fderiv
    exact he.symm.trans (hvelocity dv)
  have hL (dy : Launch P) : L dy = h • dy.2 := by
    have he : dy = (dy.1, (0 : Point)) + ((0 : P), dy.2) := by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    calc
      L dy = L ((dy.1, 0) + (0, dy.2)) := congrArg L he
      _ = L (dy.1, 0) + L (0, dy.2) := L.map_add _ _
      _ = h • dy.2 := by rw [hq, hv, zero_add]
  have hd := hasFDerivAt_fst.prodMk hf.differentiableAt.hasFDerivAt
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro dy
  apply Prod.ext
  · rfl
  · exact hL dy

/-- Pulling normalized tangent coordinates back by the original linear mark
gives that same mark as the coordinate derivative, without changing norms. -/
theorem marked_endpoint_hasFDerivAt (N : Launch P → Launch P) (q₀ : P)
    (hN : HasFDerivAt N (ContinuousLinearMap.id ℂ (Launch P)) (q₀, 0))
    (B : Point →L[ℂ] Point) :
    HasFDerivAt (fun xi : Point => (N (q₀, B xi)).2) B 0 := by
  have hseed : HasFDerivAt (fun xi : Point => (q₀, B xi))
      ((0 : Point →L[ℂ] P).prod B) 0 :=
    (hasFDerivAt_const q₀ (0 : Point)).prodMk B.hasFDerivAt
  have hN' : HasFDerivAt N (ContinuousLinearMap.id ℂ (Launch P)) (q₀, B (0 : Point)) := by
    simpa only [map_zero] using hN
  have hc := hN'.comp (0 : Point) hseed
  have hd := (ContinuousLinearMap.snd ℂ P Point).hasFDerivAt.comp (0 : Point) hc
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rfl

variable [CompleteSpace P]

/-- The inverse is obtained from the actual endpoint's invertible strict
derivative, with both source and target balls controlled by the old domain. -/
theorem exists_normal_endpoint_chart (X : Input P → Point) (q₀ : P) (x₀ : Point)
    (r : ℝ) (_hr : 0 < r) (h : ℂ) (hh : h ≠ 0) (hhr : h ∈ Metric.ball (0 : ℂ) r)
    (hX : AnalyticOnNhd ℂ X (Metric.ball ((q₀, (0 : Point)), 0) r))
    (hstationary : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
      y.1.2 = 0 → X y = x₀)
    (hvelocity : ∀ w : Point,
      fderiv ℂ (fun v : Point => X ((q₀, v), h)) 0 w = h • w) :
    ∃ (e n : OpenPartialHomeomorph (Launch P) (Launch P)) (delta eta : ℝ),
      0 < delta ∧ 0 < eta ∧
      (∀ y, e y = endpointMap X h y) ∧
      n = normalizedChart e h hh ∧
      (∀ y, n y = normalEndpoint X h hh y) ∧
      (q₀, (0 : Point)) ∈ n.source ∧ n (q₀, 0) = (q₀, x₀) ∧
      HasFDerivAt n (ContinuousLinearMap.id ℂ (Launch P)) (q₀, 0) ∧
      AnalyticOnNhd ℂ n (Metric.ball (q₀, 0) delta) ∧
      AnalyticOnNhd ℂ n.symm (Metric.ball (q₀, x₀) eta) ∧
      (∀ y ∈ Metric.ball (q₀, 0) delta,
        y ∈ n.source ∧ ((scaleEquiv (P := P) h hh).symm y, h) ∈
          Metric.ball ((q₀, (0 : Point)), 0) r ∧ n.symm (n y) = y) ∧
      ∀ y ∈ Metric.ball (q₀, x₀) eta,
        y ∈ n.target ∧ (e.symm y, h) ∈ Metric.ball ((q₀, (0 : Point)), 0) r ∧
        (e.symm y).1 = y.1 ∧ X (e.symm y, h) = y.2 ∧
        n.symm y = (y.1, h • (e.symm y).2) ∧ n (n.symm y) = y := by
  let a : Launch P := (q₀, 0)
  let b : Launch P := (q₀, x₀)
  let i := scaleEquiv (P := P) h hh
  have hu := zero_launch_mem_ball q₀ h hhr
  have hseed : AnalyticAt ℂ (fun q : P => ((q, (0 : Point)), h)) q₀ :=
    (analyticAt_id.prod analyticAt_const).prod analyticAt_const
  have hzero : (fun q : P => X ((q, 0), h)) =ᶠ[𝓝 q₀] (fun _ => x₀) := by
    filter_upwards [hseed.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hu)] with q hq
    exact hstationary ((q, 0), h) hq rfl
  have hF : AnalyticAt ℂ (endpointMap X h) a :=
    analyticAt_fst.prod ((hX (a, h) hu).comp
      (f := fun y : Launch P => (y, h)) (analyticAt_id.prod analyticAt_const))
  have hd : HasFDerivAt (endpointMap X h) (i : Launch P →L[ℂ] Launch P) a :=
    endpoint_hasFDerivAt X q₀ x₀ h hh (hX (a, h) hu) hzero hvelocity
  have hstrict : HasStrictFDerivAt (endpointMap X h) (i : Launch P →L[ℂ] Launch P) a := by
    rw [← hd.fderiv]
    exact hF.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph (endpointMap X h)
  let n := normalizedChart e h hh
  have hefun (y : Launch P) : e y = endpointMap X h y := rfl
  have hefunc : (e : Launch P → Launch P) = endpointMap X h := funext hefun
  have heanalytic : AnalyticAt ℂ e a := by
    rw [hefunc]
    exact hF
  have hederivative : HasFDerivAt e (i : Launch P →L[ℂ] Launch P) a := by
    rw [hefunc]
    exact hd
  have hea : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have heb : e a = b := by
    change (q₀, X ((q₀, 0), h)) = (q₀, x₀)
    rw [hzero.eq_of_nhds]
  have heinv : AnalyticAt ℂ e.symm b := by
    have hi := e.analyticAt_symm' hea heanalytic hederivative.fderiv
    simpa only [heb] using hi
  have heinvb : e.symm b = a := by
    rw [← heb]
    exact e.left_inv hea
  have hia : i a = a := by
    apply Prod.ext
    · rfl
    · exact smul_zero h
  have hiia : i.symm a = a := by
    calc
      i.symm a = i.symm (i a) := congrArg i.symm hia.symm
      _ = a := i.symm_apply_apply a
  have hna : a ∈ n.source := by
    change i.symm a ∈ e.source
    simpa only [hiia] using hea
  have hnfun (y : Launch P) : n y = normalEndpoint X h hh y := rfl
  have hnb : n a = b := by
    change e (i.symm a) = b
    rw [hiia, heb]
  have hn : AnalyticAt ℂ n a := by
    have hf : AnalyticAt ℂ e (i.symm a) := by simpa only [hiia] using heanalytic
    exact hf.comp (f := i.symm) (i.symm.analyticAt a)
  have hninv : AnalyticAt ℂ n.symm b :=
    (i.analyticAt (e.symm b)).comp (f := e.symm) heinv
  have hdn : HasFDerivAt n (ContinuousLinearMap.id ℂ (Launch P)) a := by
    have hd' : HasFDerivAt e (i : Launch P →L[ℂ] Launch P) (i.symm a) := by
      simpa only [hiia] using hederivative
    have hc := hd'.comp a i.symm.hasFDerivAt
    apply hc.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    exact i.apply_symm_apply v
  have hsource : ∀ᶠ y : Launch P in 𝓝 a,
      y ∈ n.source ∧ (i.symm y, h) ∈ Metric.ball ((q₀, (0 : Point)), 0) r ∧
        AnalyticAt ℂ n y := by
    have hinput : Tendsto (fun y : Launch P => (i.symm y, h)) (𝓝 a) (𝓝 (a, h)) := by
      have hc : ContinuousAt (fun y : Launch P => (i.symm y, h)) a :=
        i.symm.continuousAt.prodMk continuousAt_const
      simpa only [hiia] using hc.tendsto
    filter_upwards [n.open_source.mem_nhds hna,
      hinput.eventually (Metric.isOpen_ball.mem_nhds hu), hn.eventually_analyticAt] with y hy hd ha
    exact ⟨hy, hd, ha⟩
  obtain ⟨delta, hdelta, hsourceBall⟩ := Metric.eventually_nhds_iff.mp hsource
  have htarget : ∀ᶠ y : Launch P in 𝓝 b,
      y ∈ e.target ∧ y ∈ n.target ∧ (e.symm y, h) ∈
        Metric.ball ((q₀, (0 : Point)), 0) r ∧ AnalyticAt ℂ n.symm y := by
    have hinput : Tendsto (fun y : Launch P => (e.symm y, h)) (𝓝 b) (𝓝 (a, h)) := by
      simpa only [heinvb] using (heinv.continuousAt.prodMk continuousAt_const).tendsto
    have hne : b ∈ n.target := hnb ▸ n.map_source hna
    have hee : b ∈ e.target := heb ▸ e.map_source hea
    filter_upwards [e.open_target.mem_nhds hee, n.open_target.mem_nhds hne,
      hinput.eventually (Metric.isOpen_ball.mem_nhds hu), hninv.eventually_analyticAt] with y he hn hd ha
    exact ⟨he, hn, hd, ha⟩
  obtain ⟨eta, heta, htargetBall⟩ := Metric.eventually_nhds_iff.mp htarget
  refine ⟨e, n, delta, eta, hdelta, heta, hefun, rfl, hnfun, hna, hnb, hdn,
    fun y hy => (hsourceBall hy).2.2, fun y hy => (htargetBall hy).2.2.2, ?_, ?_⟩
  · intro y hy
    have hp := hsourceBall hy
    exact ⟨hp.1, hp.2.1, n.left_inv hp.1⟩
  · intro y hy
    have hp := htargetBall hy
    have hrE : endpointMap X h (e.symm y) = y := by
      rw [← hefun (e.symm y)]
      exact e.right_inv hp.1
    have hfirst : (e.symm y).1 = y.1 := by
      simpa only [endpointMap] using congrArg (fun v : Launch P => v.1) hrE
    have hsecond : X (e.symm y, h) = y.2 := by
      simpa only [endpointMap] using congrArg (fun v : Launch P => v.2) hrE
    have hnrepr : n.symm y = (y.1, h • (e.symm y).2) := by
      change i (e.symm y) = _
      rw [scaleEquiv_apply, hfirst]
    exact ⟨hp.2.1, hp.2.2.1, hfirst, hsecond, hnrepr, n.right_inv hp.2.1⟩

/-- The actual metric-germ family and an actual analytic endpoint inverse,
using a constructed small nonzero time and normalized tangent coordinates. -/
theorem exists_actual_normal_endpoint_inverse (g : P → MetricField) (q₀ : P) (x₀ : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q₀, x₀))
    (hdet : (g q₀ x₀).det ≠ 0) :
    ∃ (Y : Input P → Path State) (U : Input P → State) (X V : Input P → Point)
      (r rho : ℝ) (h : ℂ) (hh : h ≠ 0)
      (e n : OpenPartialHomeomorph (Launch P) (Launch P)) (delta eta : ℝ),
      0 < r ∧ 0 < rho ∧ h = ((r / 2 : ℝ) : ℂ) ∧ h ∈ Metric.ball (0 : ℂ) r ∧
      AnalyticOnNhd ℂ Y (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ U (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ X (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ V (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      (∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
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
        U (y.1, 0) = 0 ∧ X (y.1, 0) = x₀ ∧ V (y.1, 0) = y.1.2 ∧
        HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
        HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
          (acceleration g y.1.1 (X y) (V y)) y.2 ∧
        (∀ f ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho,
          Equation (translatedVectorField g x₀) 0 y f → f = Y y) ∧
        (y.1.2 = 0 → Y y = ContinuousMap.const Segment (0 : State) ∧
          U y = 0 ∧ X y = x₀ ∧ V y = 0)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ w : Point,
        fderiv ℂ (fun v : Point => V ((q₀, v), z)) 0 w = w ∧
        fderiv ℂ (fun v : Point => X ((q₀, v), z)) 0 w = z • w) ∧
      0 < delta ∧ 0 < eta ∧
      (∀ y, e y = endpointMap X h y) ∧ n = normalizedChart e h hh ∧
      (∀ y, n y = normalEndpoint X h hh y) ∧
      (q₀, (0 : Point)) ∈ n.source ∧ n (q₀, 0) = (q₀, x₀) ∧
      HasFDerivAt n (ContinuousLinearMap.id ℂ (Launch P)) (q₀, 0) ∧
      AnalyticOnNhd ℂ n (Metric.ball (q₀, 0) delta) ∧
      AnalyticOnNhd ℂ n.symm (Metric.ball (q₀, x₀) eta) ∧
      (∀ y ∈ Metric.ball (q₀, 0) delta,
        y ∈ n.source ∧ ((scaleEquiv (P := P) h hh).symm y, h) ∈
          Metric.ball ((q₀, (0 : Point)), 0) r ∧ n.symm (n y) = y) ∧
      ∀ y ∈ Metric.ball (q₀, x₀) eta,
        y ∈ n.target ∧ (e.symm y, h) ∈ Metric.ball ((q₀, (0 : Point)), 0) r ∧
        (e.symm y).1 = y.1 ∧ X (e.symm y, h) = y.2 ∧
        n.symm y = (y.1, h • (e.symm y).2) ∧ n (n.symm y) = y := by
  obtain ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, hprop, hjac⟩ :=
    exists_geodesic_family_with_velocity_jacobian g q₀ x₀ hg hdet
  let h : ℂ := ((r / 2 : ℝ) : ℂ)
  have hhalf : 0 < r / 2 := half_pos hr
  have hh : h ≠ 0 := by
    intro hz
    have he := congrArg Complex.re hz
    change r / 2 = 0 at he
    exact (ne_of_gt hhalf) he
  have hhr : h ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖((r / 2 : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real, Real.norm_of_nonneg hhalf.le]
    exact half_lt_self hr
  have hstationary : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
      y.1.2 = 0 → X y = x₀ := by
    intro y hy hv
    rcases hprop y hy with
      ⟨_hclose, _hEquation, _hscale, _hXV, _hpath, _hnondegenerate,
        _hU0, _hX0, _hV0, _hDX, _hDV, _hunique, hstationary⟩
    exact (hstationary hv).2.2.1
  obtain ⟨e, n, delta, eta, hdelta, heta, hefun, hn, hnfun, hna, hnb,
      hdn, hnanalytic, hninvanalytic, hsource, htarget⟩ :=
    exists_normal_endpoint_chart X q₀ x₀ r hr h hh hhr hX hstationary
      (fun w => (hjac h hhr w).2)
  exact ⟨Y, U, X, V, r, rho, h, hh, e, n, delta, eta,
    hr, hrho, rfl, hhr, hY, hU, hX, hV, hprop, hjac, hdelta, heta,
    hefun, hn, hnfun, hna, hnb, hdn, hnanalytic, hninvanalytic, hsource, htarget⟩

end ProjectiveTwistorEinsteinGerms.GenericGeodesicNormalChartNoComposition
