module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_direction_analytic_recovery

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

noncomputable section
open Filter
open scoped Topology

theorem S_5_2_nine_direction_analytic_recovery_v1.main
    (nineGridRightInverse : T_5_2_nine_grid_right_inverse)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (M : E → Matrix (Fin 10) (Fin 10) ℂ) (q : E → Fin 10 → ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x)
    (flat : M x = (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors))
    (rhs : Fin 10 → ℂ) (satisfies : ∀ᶠ y in 𝓝 x, (M y).mulVec (q y) = rhs) :
    (q =ᶠ[𝓝 x] fun y => ((M y)⁻¹).mulVec rhs) ∧
    ∀ j, AnalyticAt ℂ (fun y => q y j) x := by
  unfold T_5_2_nine_grid_right_inverse at nineGridRightInverse
  have unit := Matrix.isUnit_det_of_right_inverse nineGridRightInverse
  have hd : (M x).det ≠ 0 := by
    rw [flat, ← RingHom.map_det]
    exact (unit.map (algebraMap ℚ ℂ)).ne_zero
  have hdNear : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hd
  have he : q =ᶠ[𝓝 x] fun y => ((M y)⁻¹).mulVec rhs := by
    filter_upwards [satisfies, hdNear] with y hy hdy
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdy), Matrix.one_mulVec]
  refine ⟨he, fun j => ?_⟩
  have h : AnalyticAt ℂ (fun y => ((M y)⁻¹).mulVec rhs j) x := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component M hM hd j i).mul analyticAt_const
  exact h.congr (he.mono fun y hy => (congrFun hy j).symm)

theorem S_5_2_nine_direction_analytic_recovery_v1 (h₁ : T_5_2_nine_grid_right_inverse) :
    T_5_2_nine_direction_analytic_recovery := by
  unfold T_5_2_nine_direction_analytic_recovery
  exact S_5_2_nine_direction_analytic_recovery_v1.main h₁

end
end ProjectiveTwistorEinsteinGerms.Cards
