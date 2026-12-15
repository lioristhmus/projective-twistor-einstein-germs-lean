module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiberwise_inverse_chart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter FiniteDimensional Module
open scoped Topology

theorem S_4_3_fiberwise_inverse_chart_v1 : T_4_3_fiberwise_inverse_chart := by
  intro D r z₀ hD hr hleft
  let x₀ : MPt := 0
  let l := fderiv ℂ D (x₀,z₀)
  let M := (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).prod l
  have hd := hD.differentiableAt (by decide)
  have hrd := (hr.hasFDerivAt.comp (x₀,z₀) hd.hasFDerivAt).comp z₀
    (hasFDerivAt_prodMk_right x₀ z₀)
  have hi : HasFDerivAt (fun z : ℂ × ℂ => r (D (x₀,z)))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) z₀ :=
    (hasFDerivAt_id z₀).congr_of_eventuallyEq hleft
  have heql := hrd.unique hi
  have hz (w : ℂ × ℂ) (hw : l (0,w) = 0) : w = 0 := by
    have heq := congrArg (fun A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => A w) heql
    change (fderiv ℂ r (D (x₀,z₀))) (l (0,w)) = w at heq
    simpa [hw] using heq.symm
  have hinj : Function.Injective M := by
    intro u v huv
    have hzero : M (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have ha : (u-v).1 = 0 := congrArg Prod.fst hzero
    have hb : l (0,(u-v).2) = 0 := by
      rw [← ha]
      exact congrArg Prod.snd hzero
    exact sub_eq_zero.mp (Prod.ext ha (hz _ hb))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.toLinearMap) rfl).mp hinj
  let el := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  let f := fun u : MPt × (ℂ × ℂ) => (u.1,D u)
  have hf : ContDiffAt ℂ 1 f (x₀,z₀) := (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).contDiff.contDiffAt.prodMk hD
  have hdf : HasFDerivAt f (el : _ →L[ℂ] _) (x₀,z₀) := by
    rw [show (el : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hasFDerivAt_fst.prodMk hd.hasFDerivAt
  have ht := hf.hasStrictFDerivAt' hdf (by decide)
  let e := ht.toOpenPartialHomeomorph f
  have hsrc : (x₀,z₀) ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨e,hsrc,fun _ => rfl,?_⟩
  change ContDiffAt ℂ 1 e.symm (e (x₀,z₀))
  apply e.contDiffAt_symm (f₀' := el) (e.map_source hsrc) <;> rw [e.left_inv hsrc]
  · exact hdf
  · exact hf

end ProjectiveTwistorEinsteinGerms.Cards
