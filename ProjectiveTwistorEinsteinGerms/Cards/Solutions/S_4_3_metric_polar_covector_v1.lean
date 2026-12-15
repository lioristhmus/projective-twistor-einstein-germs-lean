module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_polar_covector
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent
open scoped Matrix

theorem S_4_3_metric_polar_covector_v1 : T_4_3_metric_polar_covector := by
  intro m hsym hdet
  let H : MPt →ₗ[ℂ] (MPt →ₗ[ℂ] ℂ) :=
    { toFun := fun v =>
        { toFun := fun w => metricPair m v w
          map_add' := fun _ _ => by simp only [metricPair,Matrix.mulVec_add,dotProduct_add]
          map_smul' := fun c w => by simp only [metricPair,Matrix.mulVec_smul,dotProduct_smul]; rfl }
      map_add' := fun u v => by
        apply LinearMap.ext
        intro w
        change (u+v) ⬝ᵥ m.mulVec w = u ⬝ᵥ m.mulVec w + v ⬝ᵥ m.mulVec w
        exact add_dotProduct _ _ _
      map_smul' := fun c v => by
        apply LinearMap.ext
        intro w
        change (c • v) ⬝ᵥ m.mulVec w = c • (v ⬝ᵥ m.mulVec w)
        exact smul_dotProduct _ _ _ }
  let M := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp H)
  refine ⟨M,fun _ _ => rfl,?_,?_⟩
  · intro v w
    change v ⬝ᵥ m.mulVec w = w ⬝ᵥ m.mulVec v
    rw [Matrix.dotProduct_mulVec, dotProduct_comm]
    have ht : m.transpose = m := Matrix.ext fun i j => hsym j i
    have hw : Matrix.vecMul v m = m.mulVec v := by rw [← Matrix.mulVec_transpose,ht]
    rw [hw]
  · intro v hv hn
    apply hv
    funext i
    have h := congrArg (fun L : MPt →L[ℂ] ℂ => L (m⁻¹.mulVec (Pi.single i 1))) hn
    change v ⬝ᵥ m.mulVec (m⁻¹.mulVec (Pi.single i 1)) = 0 at h
    change v i = 0
    simpa only [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec,dotProduct_single,mul_one] using h

end ProjectiveTwistorEinsteinGerms.Cards
