module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_spin_lift_kernel
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinOriginalSourceProjection

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_2_4_spin_lift_kernel_v1.minus_one_one (v : Point) :
    FullSpinGroup.vectorAction (FullSpinGroup.minusIdentity, 1) v = -v := by
  funext a
  rcases a with ⟨a, a'⟩
  rw [FullSpinGroup.vectorAction_apply]
  simp only [FullSpinGroup.minusIdentity_apply, Matrix.SpecialLinearGroup.coe_one,
    Fintype.sum_prod_type, Fin.sum_univ_two, Pi.neg_apply]
  fin_cases a <;> fin_cases a' <;> simp [Matrix.one_apply]

theorem S_2_4_spin_lift_kernel_v1 : T_2_4_spin_lift_kernel := by
  unfold T_2_4_spin_lift_kernel
  refine ⟨fun s => ?_, FullSpinGroup.vectorAction_kernel,
    S_2_4_spin_lift_kernel_v1.minus_one_one, FullSpinGroup.spinorAction_minusIdentity⟩
  have h := FiniteSpinOriginalSourceProjection.vectorAction_gram s
  rw [FiniteSpinOriginalSourceProjection.frameMatrix_vectorAction] at h
  exact h

end ProjectiveTwistorEinsteinGerms.Cards
