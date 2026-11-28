module

public import ProjectiveTwistorEinsteinGerms.Curvature.NativeJetVariation

/-!
# Actual finite-wave native jets and their first variation

The metric and inverse are the original finite-wave functions, on the same
determinant-nonzero domain. Every parameter direction is allowed. No null,
Einstein, moving-frame or nonlinear field-equation conclusion is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteNativeVariation

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields
open FiniteWaveGeometry CoordinateCovariantJets NativeJetVariation
open FiniteWaveFamily (Parameters)
open scoped BigOperators

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem analyticAt_connection_joint (u : FiniteWaveFamily.Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b m : Index) :
    AnalyticAt ℂ (fun z : FiniteWaveFamily.Joint ι =>
      connection (metricField amplitude τ k p z.1) (inverseField amplitude τ k p z.1) z.2 a b m) u := by
  simp only [connection, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_fun_sum
  intro n _
  apply (FiniteWaveFamily.analyticAt_inverse_component amplitude τ k p u hu m n).fun_mul
  simpa only [lowerConnection, metricFirst_eq] using
    analyticAt_lowerConnection_joint amplitude τ k p u a b n

def lineMap (direction : Parameters ι) (u : JointPartials.Joint) : FiniteWaveFamily.Joint ι :=
  (parameterLine direction u.1, u.2)

theorem analyticAt_lineMap (direction : Parameters ι) (u : JointPartials.Joint) :
    AnalyticAt ℂ (lineMap direction) u :=
  ((analyticAt_parameterLine direction u.1).comp analyticAt_fst).prod analyticAt_snd

theorem analyticAt_nativeJet_line (direction : Parameters ι) (u : JointPartials.Joint)
    (hu : lineMap direction u ∈ FiniteWaveFamily.domain amplitude τ k p)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun z : JointPartials.Joint =>
      nativeJet (metricField amplitude τ k p (parameterLine direction z.1))
        (inverseField amplitude τ k p (parameterLine direction z.1)) r z.2 v) u := by
  refine analyticAt_nativeJet
    (fun t => metricField amplitude τ k p (parameterLine direction t))
    (fun t => inverseField amplitude τ k p (parameterLine direction t)) ?_ ?_ r v
  · intro w
    exact (FiniteWaveWeyl.analyticAt_weyl_joint amplitude τ k p (lineMap direction u) hu
      (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))).comp (analyticAt_lineMap direction u)
  · intro a b m
    exact (analyticAt_connection_joint amplitude τ k p (lineMap direction u) hu a b m).comp
      (analyticAt_lineMap direction u)

theorem deriv_nativeJet_line_zero (direction : Parameters ι)
    (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun t : ℂ => nativeJet
      (metricField amplitude τ k p (parameterLine direction t))
      (inverseField amplitude τ k p (parameterLine direction t)) r x v) 0 =
    partialJet (fun y w => deriv (fun t : ℂ => weylField
      (metricField amplitude τ k p (parameterLine direction t))
      (inverseField amplitude τ k p (parameterLine direction t)) y w) 0) r x v := by
  apply deriv_nativeJet_zero
  · intro y w
    have hu : lineMap direction (0, y) ∈ FiniteWaveFamily.domain amplitude τ k p := by
      simpa only [lineMap, parameterLine_zero] using FiniteWaveFamily.zero_mem_domain amplitude τ k p y
    exact (FiniteWaveWeyl.analyticAt_weyl_joint amplitude τ k p (lineMap direction (0, y)) hu
      (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))).comp (analyticAt_lineMap direction (0, y))
  · intro y a b m
    have hu : lineMap direction (0, y) ∈ FiniteWaveFamily.domain amplitude τ k p := by
      simpa only [lineMap, parameterLine_zero] using FiniteWaveFamily.zero_mem_domain amplitude τ k p y
    exact (analyticAt_connection_joint amplitude τ k p (lineMap direction (0, y)) hu a b m).comp
      (analyticAt_lineMap direction (0, y))
  · intro y a b c d
    simpa only [parameterLine_zero] using finite_background_weyl_zero amplitude τ k p y a b c d
  · intro y a b m
    simpa only [parameterLine_zero] using finite_background_connection_zero amplitude τ k p y a b m

end ProjectiveTwistorEinsteinGerms.FiniteNativeVariation
