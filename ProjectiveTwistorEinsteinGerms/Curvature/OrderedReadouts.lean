module

public import ProjectiveTwistorEinsteinGerms.Analysis.JointPartials
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveReadouts

/-!
# The original signed contractions commute with actual ordered derivatives

The readouts remain the original minus-one-quarter epsilon contractions.
All differentiability premises are ordinary analyticity of actual components.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedReadouts

open FixedTangent PlaneWaves OrderZeroCurvature OrderedWaveJets

theorem analyticAt_orderedPartial (w : List Index) {f : Point → ℂ} {x : Point}
    (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (orderedPartial w f) x := by
  have hJ : AnalyticAt ℂ (fun u : JointPartials.Joint => f u.2) (0, x) :=
    h.comp analyticAt_snd
  exact (JointPartials.analyticAt_orderedCoordinate w hJ).comp
    (f := fun y : Point => ((0 : ℂ), y)) (analyticAt_const.prod analyticAt_id)

theorem coordPartial_readPlus (T : Point → Tensor) (x : Point) (i : Index)
    (hT : ∀ a b c d, AnalyticAt ℂ (fun y => T y a b c d) x) (a b c d : SpinIndex) :
    coordPartial i (fun y => readPlus (T y) a b c d) x =
      readPlus (fun e f g h => coordPartial i (fun y => T y e f g h) x) a b c d := by
  have hd e f g h := ((hT e f g h).comp_of_eq
    (FiniteWaveGeometry.analyticAt_shift x i) (CoordinateFields.shift_zero x i)).differentiableAt.hasDerivAt
  exact (WaveMetricGeometry.hasDerivAt_readPlus
    (fun t => T (shift x i t)) (fun e f g h => coordPartial i (fun y => T y e f g h) x)
    hd a b c d).deriv

theorem coordPartial_readMinus (T : Point → Tensor) (x : Point) (i : Index)
    (hT : ∀ a b c d, AnalyticAt ℂ (fun y => T y a b c d) x) (a b c d : SpinIndex) :
    coordPartial i (fun y => readMinus (T y) a b c d) x =
      readMinus (fun e f g h => coordPartial i (fun y => T y e f g h) x) a b c d := by
  have hd e f g h := ((hT e f g h).comp_of_eq
    (FiniteWaveGeometry.analyticAt_shift x i) (CoordinateFields.shift_zero x i)).differentiableAt.hasDerivAt
  exact (WaveMetricGeometry.hasDerivAt_readMinus
    (fun t => T (shift x i t)) (fun e f g h => coordPartial i (fun y => T y e f g h) x)
    hd a b c d).deriv

theorem orderedPartial_readPlus (T : Point → Tensor)
    (hT : ∀ x a b c d, AnalyticAt ℂ (fun y => T y a b c d) x)
    (w : List Index) (x : Point) (a b c d : SpinIndex) :
    orderedPartial w (fun y => readPlus (T y) a b c d) x =
      readPlus (fun e f g h => orderedPartial w (fun y => T y e f g h) x) a b c d := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
      rw [orderedPartial_cons]
      have he : orderedPartial w (fun y => readPlus (T y) a b c d) =
          fun y => readPlus (fun e f g h => orderedPartial w (fun z => T z e f g h) y) a b c d :=
        funext (fun y => ih y)
      rw [he]
      exact coordPartial_readPlus _ x i
        (fun e f g h => analyticAt_orderedPartial w (hT x e f g h)) a b c d

theorem orderedPartial_readMinus (T : Point → Tensor)
    (hT : ∀ x a b c d, AnalyticAt ℂ (fun y => T y a b c d) x)
    (w : List Index) (x : Point) (a b c d : SpinIndex) :
    orderedPartial w (fun y => readMinus (T y) a b c d) x =
      readMinus (fun e f g h => orderedPartial w (fun y => T y e f g h) x) a b c d := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
      rw [orderedPartial_cons]
      have he : orderedPartial w (fun y => readMinus (T y) a b c d) =
          fun y => readMinus (fun e f g h => orderedPartial w (fun z => T z e f g h) y) a b c d :=
        funext (fun y => ih y)
      rw [he]
      exact coordPartial_readMinus _ x i
        (fun e f g h => analyticAt_orderedPartial w (hT x e f g h)) a b c d

end ProjectiveTwistorEinsteinGerms.OrderedReadouts
