module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMarkedMetricTaylor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTaylorGerm

open FixedTangent PlaneWaves Filter
open scoped Topology

/-- Actual analytic Taylor equality gives equality on a common neighborhood.
No convergence or Taylor-interface witness is an additional premise. -/
theorem finite_eventuallyEq {N : ℕ} (f g : ActualFiniteTaylor.Point N → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ActualFiniteTaylor.taylor f hf = ActualFiniteTaylor.taylor g hg) :
    f =ᶠ[𝓝 0] g :=
  FiniteCoordinateTaylorGermExtensionality.eventuallyEq_of_canonical_eq hf hg
    (ActualFiniteTaylor.taylor_canonical f hf) (ActualFiniteTaylor.taylor_canonical g hg) h

theorem spin_eventuallyEq (f g : Point → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ActualSpinTaylor.taylor f hf = ActualSpinTaylor.taylor g hg) :
    f =ᶠ[𝓝 0] g := by
  have hflat : ActualFiniteTaylor.taylor (ActualSpinTaylor.flatten f)
      (ActualSpinTaylor.analytic_flatten f hf) =
      ActualFiniteTaylor.taylor (ActualSpinTaylor.flatten g)
        (ActualSpinTaylor.analytic_flatten g hg) := by
    exact (MvPowerSeries.renameEquiv ℂ ActualSpinTaylor.indexEquiv.symm).injective h
  have he := finite_eventuallyEq (ActualSpinTaylor.flatten f) (ActualSpinTaylor.flatten g)
    (ActualSpinTaylor.analytic_flatten f hf) (ActualSpinTaylor.analytic_flatten g hg) hflat
  have ht : Tendsto ActualSpinTaylor.coordinates (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using
      ActualSpinTaylor.coordinates.continuous.continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually he] with x hx
  change f (ActualSpinTaylor.coordinates.symm (ActualSpinTaylor.coordinates x)) =
    g (ActualSpinTaylor.coordinates.symm (ActualSpinTaylor.coordinates x)) at hx
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx

/-- The sixteen actual metric entries share a finite common neighborhood. -/
theorem matrix_eventuallyEq (g h : ActualMarkedMetricTaylor.MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (he : ActualMarkedMetricTaylor.matrixTaylor g hg =
      ActualMarkedMetricTaylor.matrixTaylor h hh) :
    g =ᶠ[𝓝 0] h := by
  have heij (i j : Index) : (fun x => g x i j) =ᶠ[𝓝 0] (fun x => h x i j) :=
    spin_eventuallyEq _ _ (hg i j) (hh i j)
      (congrArg (fun M : Matrix Index Index ActualSpinTaylor.Series => M i j) he)
  have hall : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j : Index, g x i j = h x i j :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => heij i j))
  exact hall.mono (fun x hx => by
    funext i j
    exact hx i j)

end ProjectiveTwistorEinsteinGerms.ActualTaylorGerm
