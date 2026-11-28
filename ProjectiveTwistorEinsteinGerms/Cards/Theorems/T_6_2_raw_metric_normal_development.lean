module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator Filter Set Metric
open scoped Topology BigOperators

/-- Develop a nondegenerate analytic raw metric family with its actual connection (`rawMetricNormalDevelopment`). -/
def T_6_2_raw_metric_normal_development : Prop :=
  ∀ (g : ℂ → MetricField)
    (_ : ∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 a b) (0,0))
    (_ : (g 0 0).det ≠ 0),
    (let Γ := fun u : ℂ × Point => connection (g u.1) (ordinaryMetricInverse (g u.1)) u.2
    ∃ (d r : ℝ) (χ I : ℂ × Point → Point) (U V : Set (ℂ × Point)),
      0 < d ∧ 0 < r ∧ IsOpen U ∧ ((0:ℂ),(0:Point)) ∈ U ∧ IsOpen V ∧ ((0:ℂ),(0:Point)) ∈ V ∧
      AnalyticOnNhd ℂ χ (ball (0:ℂ) d ×ˢ ball (0:Point) r) ∧ AnalyticOnNhd ℂ I V ∧
      (∀ u ∈ U, I (u.1,χ u) = u.2) ∧ (∀ v ∈ V, χ (v.1,I v) = v.2) ∧
      (∀ᶠ e in 𝓝 (0:ℂ), I (e,0) = 0 ∧ HasFDerivAt (fun x => I (e,x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      ∀ e ∈ ball (0:ℂ) d, χ (e,0) = 0 ∧
        HasFDerivAt (fun x => χ (e,x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        ∀ (k : Point) (t : ℂ), t • k ∈ ball (0:Point) r →
          let γ := fun s : ℂ => χ (e,s • k)
          HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
            Γ (e,γ t) a b m * deriv γ t a * deriv γ t b)) t)

end ProjectiveTwistorEinsteinGerms.Cards
