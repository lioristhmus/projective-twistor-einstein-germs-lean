module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_partial_fderiv_apply

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric

open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback

open scoped Topology

/-- The spatial partial derivative of a jointly differentiable map. -/
private theorem partialFDeriv_apply (Φ : ℂ × MPt → MPt) (ε : ℂ) (x : MPt)
    (h : DifferentiableAt ℂ Φ (ε, x)) (v : MPt) :
    fderiv ℂ (fun y => Φ (ε, y)) x v = fderiv ℂ Φ (ε, x) (0, v) := by
  have hi : HasFDerivAt (fun y : MPt => (ε, y))
      ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt)) x :=
    (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
  have hc : HasFDerivAt (fun y => Φ (ε, y))
      ((fderiv ℂ Φ (ε, x)).comp ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt))) x :=
    h.hasFDerivAt.comp x hi
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply]

/-- The card `T_6_3_partial_fderiv_apply`. -/
theorem S_6_3_partial_fderiv_apply_v1 :
    T_6_3_partial_fderiv_apply := by
  unfold T_6_3_partial_fderiv_apply
  intro Φ ε x h v
  exact @partialFDeriv_apply Φ ε x h v

end ProjectiveTwistorEinsteinGerms.Cards
