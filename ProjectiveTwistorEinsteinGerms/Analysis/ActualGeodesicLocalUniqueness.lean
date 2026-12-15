module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalIsometryRadialODE
public import Mathlib.Analysis.ODE.Gronwall

/-!
Local Lipschitz regularity of the actual geodesic field, in the original Pi
and product norms. Gronwall compares real trajectories on their whole common
interval; membership and initial data are explicit obligations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGeodesicLocalUniqueness

open FixedTangent PlaneWaves CoordinateFields ActualNormalIsometryRadialODE Set Filter
open scoped Topology

/-- Strict differentiability from the actual analytic germ supplies genuine
local Lipschitz control; no new norm or connection regularity is assumed. -/
theorem exists_state_ball_lipschitz (g : MetricField) (z : Point × Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) z.1) (hd : (g z.1).det ≠ 0) :
    ∃ (K : NNReal) (r : ℝ), 0 < r ∧
      LipschitzOnWith K (geodesicVectorField g) (Metric.ball z r) := by
  obtain ⟨K, s, hs, hL⟩ :=
    (analyticAt_geodesicVectorField g z hg hd).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨K, r, hr, hL.mono hrs⟩

/-- Exact trajectories with identical initial state agree on the common
closed interval. This does not manufacture the interval-containment proofs. -/
theorem trajectories_eq_on_Icc (g : MetricField) (z : Point × Point)
    (K : NNReal) (r a b : ℝ) (f q : ℝ → Point × Point)
    (hL : LipschitzOnWith K (geodesicVectorField g) (Metric.ball z r))
    (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hfD : ∀ t ∈ Ico a b,
      HasDerivWithinAt f (geodesicVectorField g (f t)) (Ici t) t)
    (hqD : ∀ t ∈ Ico a b,
      HasDerivWithinAt q (geodesicVectorField g (q t)) (Ici t) t)
    (hfmem : ∀ t ∈ Ico a b, f t ∈ Metric.ball z r)
    (hqmem : ∀ t ∈ Ico a b, q t ∈ Metric.ball z r)
    (hinit : f a = q a) : ∀ t ∈ Icc a b, f t = q t := by
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => geodesicVectorField g) (s := fun _ => Metric.ball z r)
    (fun _ _ => hL) hf hfD hfmem hq hqD hqmem
    (δ := 0) (by simp only [hinit, dist_self, le_refl])
  intro t ht
  apply dist_le_zero.mp
  simpa only [zero_mul] using hdist t ht

end ProjectiveTwistorEinsteinGerms.ActualGeodesicLocalUniqueness
