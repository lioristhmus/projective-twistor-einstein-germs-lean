module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_hessian_eval
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

private theorem w_apply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem null_scalar (u v : Fin 2 → ℂ) :
    (∑ i : Index, ∑ j : Index, ((u i.1 * v i.2) * (u j.1 * v j.2) * metric i j)) = 0 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower]
  ring

theorem S_5_weighted_hessian_eval_v1 : T_5_weighted_hessian_eval := by
  intro u v f
  let k : Index → ℂ := fun i => u i.1 * v i.2
  change wRayD k (wRayD k f) = _
  have raw : wRayD k (wRayD k f) = wTensorValue (d5Hess f) k := by
    simp only [w_apply, map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
    unfold wTensorValue
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun p : D5Poly => (k i * k j) • p) (pderiv_comm j i f)
  have evalTrace (p : D5Poly) : wTensorValue (d5EtaMul p) k = 0 := by
    change (∑ i, ∑ j, (k i * k j) • (metric i j • p)) = 0
    simp only [smul_smul, ← Finset.sum_smul]
    rw [show (∑ i, ∑ j, k i * k j * metric i j) = 0 from null_scalar u v, zero_smul]
  have htf (i j : Index) : d5Hess0 f i j =
      d5Hess f i j - (1/4 : ℂ) • d5EtaMul (d5Trace (d5Hess f)) i j := rfl
  rw [raw]
  unfold wTensorValue
  simp only [htf, smul_sub, Finset.sum_sub_distrib]
  apply (sub_eq_self.mpr ?_).symm
  have ht := evalTrace (d5Trace (d5Hess f))
  change (∑ i, ∑ j, (k i * k j) • d5EtaMul (d5Trace (d5Hess f)) i j) = 0 at ht
  simpa only [Finset.smul_sum, smul_zero, smul_comm (1/4 : ℂ)] using
    congrArg (fun p : D5Poly => (1/4 : ℂ) • p) ht

end ProjectiveTwistorEinsteinGerms.Cards
