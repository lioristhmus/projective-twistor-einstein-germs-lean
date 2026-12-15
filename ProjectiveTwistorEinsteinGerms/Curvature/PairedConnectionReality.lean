module

public import ProjectiveTwistorEinsteinGerms.Curvature.PairedSigmaEquivariance
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateFields
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveGeometry
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The actual paired metric first derivatives and LC coefficients under sigma

The direction slot as well as both metric slots is swapped. Ordinary
HasDerivAt under conjugation proves the coordinate-derivative identity.
The final application uses the same explicit paired metric and ordinary
inverse on its actual determinant domain. No spin-coordinate direction is
declared to be physical time, and no solder derivative is asserted here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedConnectionReality

open FixedTangent PlaneWaves LorentzWavePair CoordinateFields CoordinateCurvature
open PairedSigmaEquivariance ComplexConjugate
open scoped BigOperators

theorem shift_sigma (x : Point) (a : Index) (t : ℂ) :
    sigma (shift x a t) = shift (sigma x) a.swap (conj t) := by
  funext i
  by_cases h : i = a.swap
  · subst i
    simp [sigma, shift]
  · have hs : i.swap ≠ a := by
      intro hi
      apply h
      simpa only [Prod.swap_swap] using congrArg Prod.swap hi
    simp [sigma, shift, h, hs]

theorem coordPartial_conjugate_direction (f fσ : Point → ℂ) (x : Point) (a : Index)
    (hf : AnalyticAt ℂ f x) (he : ∀ y, fσ (sigma y) = conj (f y)) :
    coordPartial a.swap fσ (sigma x) = conj (coordPartial a f x) := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [shift_zero] using hf
  have hd : HasDerivAt (fun t => f (shift x a t)) (coordPartial a f x) 0 :=
    (hf'.comp (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t => conj (f (shift x a (conj t))))
      (conj (coordPartial a f x)) 0 := by
    simpa only [Function.comp_apply, map_zero] using! hd.conj_conj
  have heq : (fun t => fσ (shift (sigma x) a.swap t)) =
      (fun t => conj (f (shift x a (conj t)))) := by
    funext t
    have hs : sigma (shift x a (conj t)) = shift (sigma x) a.swap t := by
      simpa using shift_sigma x a (conj t)
    rw [← hs, he]
  change deriv (fun t => fσ (shift (sigma x) a.swap t)) 0 = _
  rw [heq]
  exact hc.deriv

theorem metricFirst_sigma (g : MetricField) (x : Point)
    (hG : ∀ y, g (sigma y) = sigmaMatrix (g y))
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (a b c : Index) :
    metricFirst g (sigma x) a.swap b.swap c.swap = conj (metricFirst g x a b c) := by
  apply coordPartial_conjugate_direction (fun y => g y b c)
    (fun y => g y b.swap c.swap) x a (hg b c)
  intro y
  have he := congrFun (congrFun (hG y) b.swap) c.swap
  simpa only [sigmaMatrix, Prod.swap_swap] using he

theorem lowerConnection_sigma (g : MetricField) (x : Point)
    (hG : ∀ y, g (sigma y) = sigmaMatrix (g y))
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (a b d : Index) :
    lowerConnection (metricFirst g (sigma x)) a.swap b.swap d.swap =
      conj (lowerConnection (metricFirst g x) a b d) := by
  unfold lowerConnection
  rw [metricFirst_sigma g x hG hg a b d, metricFirst_sigma g x hG hg b a d,
    metricFirst_sigma g x hG hg d a b]
  simp [map_ofNat]

theorem connection_sigma (g inverse : MetricField) (x : Point)
    (hG : ∀ y, g (sigma y) = sigmaMatrix (g y))
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x)
    (hI : inverse (sigma x) = sigmaMatrix (inverse x)) (a b m : Index) :
    connection g inverse (sigma x) a.swap b.swap m.swap =
      conj (connection g inverse x a b m) := by
  have hi (n : Index) : inverse (sigma x) m.swap n.swap = conj (inverse x m n) := by
    have he := congrFun (congrFun hI m.swap) n.swap
    simpa only [sigmaMatrix, Prod.swap_swap] using he
  unfold connection Matrix.mulVec dotProduct
  calc
    (∑ n : Index, inverse (sigma x) m.swap n *
        lowerConnection (metricFirst g (sigma x)) a.swap b.swap n) =
        ∑ n : Index, inverse (sigma x) m.swap n.swap *
          lowerConnection (metricFirst g (sigma x)) a.swap b.swap n.swap :=
      (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) (fun n : Index =>
        inverse (sigma x) m.swap n *
          lowerConnection (metricFirst g (sigma x)) a.swap b.swap n)).symm
    _ = conj (∑ n, inverse x m n * lowerConnection (metricFirst g x) a b n) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [hi n, lowerConnection_sigma g x hG hg a b n, map_mul]

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem paired_connection_sigma (c : ι → ℂ) (x : Point)
    (hu : (c, x) ∈ pairedDomain amplitude τ k p) (a b m : Index) :
    connection (pairedMetric amplitude τ k p c) (pairedInverse amplitude τ k p c)
      (sigma x) a.swap b.swap m.swap =
      conj (connection (pairedMetric amplitude τ k p c) (pairedInverse amplitude τ k p c)
        x a b m) := by
  apply connection_sigma _ _ x (pairedMetric_sigma amplitude τ k p c) _
    (pairedInverse_sigma amplitude τ k p c x hu) a b m
  intro d e
  exact (FiniteWaveFamily.analyticAt_metric_component (pairedParameters amplitude)
    (pairedFrequency τ) (pairedCovectors k) (pairedCovectors p)
      (pairedParameters c, x) d e).comp (analyticAt_const.prod analyticAt_id)

end ProjectiveTwistorEinsteinGerms.PairedConnectionReality
