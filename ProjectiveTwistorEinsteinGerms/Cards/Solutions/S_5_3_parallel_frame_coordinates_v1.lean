module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_frame_coordinates
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private abbrev Mat := Matrix Index Index ℂ

private theorem mulVecDeriv {H : ℂ → Mat} {U : ℂ → Point} {x : ℂ} {P : Mat} {u : Point}
    (hm : ∀ i j, HasDerivAt (fun s => H s i j) (P i j) x) (hu : HasDerivAt U u x) :
    HasDerivAt (fun s => (H s).mulVec (U s)) (P.mulVec (U x) + (H x).mulVec u) x := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hm i j).mul (hasDerivAt_pi.mp hu j)

theorem S_5_3_parallel_frame_coordinates_v1 : T_5_3_parallel_frame_coordinates := by
  intro g f v H T hH U t B ht hU
  let A : Mat := Matrix.of fun m n => ∑ a, connection g
    (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (f t) a n m * v t a
  have act (u : Point) : christoffelAction g (f t) (v t) u = A.mulVec u := by
    funext m
    simp only [christoffelAction,A,Matrix.mulVec,Matrix.of_apply,dotProduct,Finset.sum_mul]
    exact Finset.sum_comm
  let h := H t
  have hmat (i j : Index) : HasDerivAt (fun s => H s i j) ((-(A*h)) i j) t := by
    have z := hasDerivAt_pi.mp ((hH t ht).2 j) i
    rw [act] at z
    exact z
  have nei := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht)
  have an (i j : Index) : AnalyticAt ℂ (fun s => H s i j) t := by
    apply DifferentiableOn.analyticAt (s := Metric.ball 0 T) _ nei
    intro s hs
    exact (hasDerivAt_pi.mp ((hH s (mem_ball_zero_iff.mp hs)).2 j) i).differentiableAt.differentiableWithinAt
  let C := fun s => (H s)⁻¹.mulVec (U s)
  have cd : DifferentiableAt ℂ C t := by
    apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℂ (fun s => ∑ j, (H s)⁻¹ i j * U s j) t
    exact DifferentiableAt.fun_sum fun j _ =>
      ((AnalyticMatrixInverse.analyticAt_inverse_component H an (hH t ht).1 i j).differentiableAt).mul
        (differentiableAt_pi.mp hU.differentiableAt j)
  have eqH : (fun s => (H s).mulVec (C s)) =ᶠ[𝓝 t] U := by
    filter_upwards [nei] with s hs
    simp only [C,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (hH s (mem_ball_zero_iff.mp hs)).1),Matrix.one_mulVec]
  have e := (mulVecDeriv hmat cd.hasDerivAt).unique (hU.congr_of_eventuallyEq eqH)
  have hc : h.mulVec (C t) = U t := eqH.self_of_nhds
  rw [act,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,hc] at e
  have q : h.mulVec (deriv C t) = B := by
    apply add_left_cancel (a := -(A.mulVec (U t)))
    simpa only [sub_eq_add_neg,add_comm B] using e
  apply cd.hasDerivAt.congr_deriv
  have hh := congrArg (h⁻¹.mulVec ·) q
  have unit : IsUnit h.det := isUnit_iff_ne_zero.mpr (hH t ht).1
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul h unit,Matrix.one_mulVec] at hh
  exact hh

end ProjectiveTwistorEinsteinGerms.Cards
