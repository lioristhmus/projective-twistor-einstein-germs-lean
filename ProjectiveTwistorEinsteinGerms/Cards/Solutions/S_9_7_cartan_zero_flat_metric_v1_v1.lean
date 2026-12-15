module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology Matrix BigOperators

private theorem cartanZero_flat_connection (x : Point) (a b c : Index) :
    connection (fun _ => FixedTangent.metric) (ordinaryMetricInverse (fun _ => FixedTangent.metric)) x a b c = 0 := by
  unfold connection CoordinateCurvature.lowerConnection metricFirst coordPartial
  simp [Matrix.mulVec, dotProduct]

private theorem cartanZero_flat_curvature (x : Point) (a b c d : Index) :
    CoordinateFields.curvature (fun _ => FixedTangent.metric)
      (ordinaryMetricInverse (fun _ => FixedTangent.metric)) x a b c d = 0 := by
  unfold CoordinateFields.curvature raisedCurvature connection
    CoordinateCurvature.lowerConnection metricFirst coordPartial
  simp [Matrix.mulVec, dotProduct]

private theorem cartanZero_flat_record (r : ℕ) :
    germRecordPair 0 (fun _ => FixedTangent.metric) r = (0, 0) := by
  have hR : ∀ n, ActualFullRiemannJets.riemannJet (fun _ => FixedTangent.metric) n = 0 := by
    intro n
    induction n with
    | zero =>
      funext x w
      exact cartanZero_flat_curvature x (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))
    | succ n ih =>
      rw [ActualFullRiemannJets.riemannJet_succ, ih]
      exact CoordinateCovariantJets.step_zero _ _ n
  have hJet : FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet (fun _ => FixedTangent.metric)) 0) = 0 := by
    funext v a b c d
    unfold FiniteCurvature.atOrderJet ActualPointMarkedScalarProjection.framedFamily
    rw [TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor, hR r]
    simp [FrameContraction.transform]
  have hScalar : FiniteCurvature.scalarJet r (0 : ℂ) = 0 := by
    cases r with
    | zero => funext _ a b c d; simp [FiniteCurvature.scalarJet, OrderZeroCurvature.scalarPart]
    | succ r => rfl
  have hPlus : HighestCurvature.plusArray (0 : HighestCurvature.Jet r) = 0 := by
    funext u p
    simp [HighestCurvature.plusArray, OrderZeroCurvature.readPlus]
  have hMinus : HighestCurvature.minusArray (0 : HighestCurvature.Jet r) = 0 := by
    funext u p
    simp [HighestCurvature.minusArray, OrderZeroCurvature.readMinus]
  have hAverage : HighestSpinor.average (0 : HighestSpinor.Array r) = 0 := by
    funext u p
    simp [HighestSpinor.average]
  have hInput : HighestSpinor.inputOf (0 : HighestSpinor.Array r) = 0 := by
    have hRecord : HighestSpinor.record (0 : HighestSpinor.Array r) = 0 := by
      funext i
      rfl
    simp [HighestSpinor.inputOf, hRecord]
  unfold germRecordPair FiniteCurvature.sourceProjection
  rw [hJet, hScalar, sub_zero]
  simp [HighestCurvature.plusInput, HighestCurvature.minusInput, HighestSpinor.plusProjection,
    HighestSpinor.minusProjection, hPlus, hMinus, hAverage, hInput]

theorem S_9_7_cartan_zero_flat_metric_v1_v1 (hUnique : T_a_4_formal_marked_normal_uniqueness) :
    T_9_7_cartan_zero_flat_metric_v1 := by
  intro k P a W hW p hp
  have h0 : (0 : ℂ) ∈ closedBall 0 W.Tb := mem_closedBall_self (zero_lt_one.trans hW.1).le
  have hAt := hW.2.2.2.2.2 p hp 0 h0
  have hNormal : IsMarkedNormalEinsteinOn 0 (W.metric p 0) W.radius := by simpa using hAt.2.1
  have hPlus : germPlusRecord 0 (W.metric p 0) = (fun _ => 0) := by simpa using hAt.2.2.2.2.2.2.2.2.2.2.1
  have hMinus : germMinusRecord 0 (W.metric p 0) = (fun _ => 0) := by simpa using hAt.2.2.2.2.2.2.2.2.2.2.2
  let g := W.metric p 0
  let flat : MetricField := fun _ => FixedTangent.metric
  have hm : ∀ᶠ x in 𝓝 (0 : Point), x ∈ ball (0 : Point) W.radius := ball_mem_nhds _ hNormal.1
  have hGerm : g =ᶠ[𝓝 (0 : Point)] flat := by
    refine hUnique.2.2 g flat 0
      ((hNormal.2.2 0 (mem_ball_self hNormal.1)).1) (fun _ _ => analyticAt_const)
      (hm.mono fun x hx => (hNormal.2.2 x hx).2.2.1) (Eventually.of_forall fun _ => metric_symmetric)
      hNormal.2.1 rfl
      (hm.mono fun x hx => (hNormal.2.2 x hx).2.2.2.1) ?_
      (hm.mono fun x hx => (hNormal.2.2 x hx).2.2.2.2) ?_ ?_
    · exact Eventually.of_forall fun x a b => by
        simp [flat, WaveMetricGeometry.ricci, cartanZero_flat_curvature]
    · exact Eventually.of_forall fun x d => by simp [flat, cartanZero_flat_connection]
    · intro r
      change germRecordPair 0 g r = germRecordPair 0 flat r
      rw [cartanZero_flat_record]
      exact Prod.ext (congrFun hPlus r) (congrFun hMinus r)
  have hAll : EqOn g flat (ball (0 : Point) W.radius) := by
    intro x hx
    ext i j
    have hg : AnalyticOnNhd ℂ (fun y => g y i j) (ball (0 : Point) W.radius) :=
      fun y hy => (hNormal.2.2 y hy).1 i j
    exact hg.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := flat x i j))
      (convex_ball _ _).isPreconnected (mem_ball_self hNormal.1)
      (hGerm.mono fun y hy => congrArg (fun m : Matrix Index Index ℂ => m i j) hy) hx
  intro x hx
  refine ⟨hAll hx, fun b c d => ?_⟩
  have heq : g =ᶠ[𝓝 x] flat := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hAll hy
  have hc0 (u v w : Index) : coordPartial u (fun y => g y v w) x = 0 := by
    unfold coordPartial
    have hEq : (fun y => g y v w) =ᶠ[𝓝 x] (fun y => flat y v w) :=
      heq.mono fun y hy => congrArg (fun m : Matrix Index Index ℂ => m v w) hy
    have hShift : Continuous (shift x u) := CoordinateFields.continuous_shift x u
    have he : shift x u 0 = x := by funext i; simp [shift]
    have ht' : Tendsto (shift x u) (𝓝 (0 : ℂ)) (𝓝 (shift x u 0)) := hShift.continuousAt
    have ht : Tendsto (shift x u) (𝓝 (0 : ℂ)) (𝓝 x) := by simpa only [he] using ht'
    have hShiftEq := hEq.comp_tendsto ht
    change deriv ((fun y : Point => g y v w) ∘ shift x u) 0 = 0
    exact hShiftEq.deriv_eq.trans (by simp [flat, Function.comp_def])
  change connection g (ordinaryMetricInverse g) x b c d = 0
  unfold connection CoordinateCurvature.lowerConnection metricFirst
  simp [hc0, Matrix.mulVec, dotProduct]

end ProjectiveTwistorEinsteinGerms.Cards

end
