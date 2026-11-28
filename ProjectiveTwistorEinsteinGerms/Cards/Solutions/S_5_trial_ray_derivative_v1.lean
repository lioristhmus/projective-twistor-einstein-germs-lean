module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent MvPolynomial

private theorem dkX (k : Index → ℂ) (j : Index) : wRayD k (X j) = C (k j) := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) (X j) = _
  rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply]
  change ∑ i : Index, k i • pderiv i (X j : D5Poly) = _
  simp [pderiv_X,Pi.single_apply,smul_ite,MvPolynomial.smul_eq_C_mul]

theorem S_5_trial_ray_derivative_v1 : T_5_trial_ray_derivative := by
  intro p k x u
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : wRayD k (C a) = 0 := (wRayD k).map_algebraMap a
    simpa [h] using hasDerivAt_const u a
  | add p q hp hq =>
    simpa only [map_add,Pi.add_apply] using! hp.add hq
  | mul_X p i hp =>
    have hi : HasDerivAt (fun t => wHitPoint x k t i) (k i) u := by
      simpa only [wHitPoint,one_mul,id_eq] using! (((hasDerivAt_id u).mul_const (k i)).const_add (x i))
    simpa [Derivation.leibniz,dkX,Pi.mul_def,mul_comm,add_comm] using! hp.mul hi

end ProjectiveTwistorEinsteinGerms.Cards
