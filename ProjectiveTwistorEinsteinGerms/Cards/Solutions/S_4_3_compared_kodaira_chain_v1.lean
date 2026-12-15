module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_compared_kodaira_chain_v1 : T_4_3_compared_kodaira_chain := by
  intro q f Q ψ a x α α' μ hq hf hQ hψ ha he hc hLegendrian v
  have hLeft := (hf.hasFDerivAt.comp x hq.hasFDerivAt).congr_of_eventuallyEq he
  have hRight := hQ.hasFDerivAt.comp x (hψ.hasFDerivAt.prodMk ha.hasFDerivAt)
  have hEq := DFunLike.congr_fun (hLeft.unique hRight) v
  change fderiv ℂ f (q x) (fderiv ℂ q x v) =
    fderiv ℂ Q (ψ x,a x) (fderiv ℂ ψ x v,fderiv ℂ a x v) at hEq
  have hDerX : HasFDerivAt (fun y => Q (y,a x))
      ((fderiv ℂ Q (ψ x,a x)).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) (ψ x) :=
    hQ.hasFDerivAt.comp (ψ x) (hasFDerivAt_prodMk_left (ψ x) (a x))
  have hDerZ : HasFDerivAt (fun z => Q (ψ x,z))
      ((fderiv ℂ Q (ψ x,a x)).comp (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) (a x) :=
    hQ.hasFDerivAt.comp (a x) (hasFDerivAt_prodMk_right (ψ x) (a x))
  have hDx := hDerX.fderiv
  have hDz := hDerZ.fderiv
  let u := fderiv ℂ ψ x v
  let w := fderiv ℂ a x v
  have hh : (u,w) = (u,0) + (0,w) := by simp
  calc
    α' (fderiv ℂ (fun y => Q (y,a x)) (ψ x) u)
        = α' (fderiv ℂ Q (ψ x,a x) (u,w)) := by
          rw [hDx]
          change α' (fderiv ℂ Q (ψ x,a x) (u,0)) = _
          have hz := hLegendrian w
          rw [hDz] at hz
          change α' (fderiv ℂ Q (ψ x,a x) (0,w)) = 0 at hz
          rw [hh,map_add,map_add,hz,add_zero]
    _ = μ * α (fderiv ℂ q x v) := by
      change α' (fderiv ℂ Q (ψ x,a x) (fderiv ℂ ψ x v,fderiv ℂ a x v)) = _
      rw [← hEq]
      exact hc _

end ProjectiveTwistorEinsteinGerms.Cards
