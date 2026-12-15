module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_contact_multiplier_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

theorem S_4_3_contact_multiplier_holomorphic_v1 (hC : T_holo_contDiffOn) :
    T_4_3_contact_multiplier_holomorphic := by
  classical
  intro D f α β hD df H
  let m := fun x => if hx : x ∈ D then ((H x hx).2.2.2).choose else 0
  have spec (x) (hx : x ∈ D) : m x ≠ 0 ∧ ∀ v, β (f x) (fderiv ℂ f x v) = m x * α x v := by
    simpa only [m,dite_eq_left hx] using ((H x hx).2.2.2).choose_spec
  have dir (x) (hx : x ∈ D) : ∃ v, α x v ≠ 0 := by
    by_contra! hz
    exact (H x hx).2.2.1 (ContinuousLinearMap.ext hz)
  refine ⟨m,?_,spec,?_⟩
  · intro x hx
    obtain ⟨v,hv⟩ := dir x hx
    have fx : DifferentiableAt ℂ f x := df.differentiableAt (hD.mem_nhds hx)
    have hf₂ : ContDiffAt ℂ 2 f x := by
      apply contDiffAt_pi.mpr
      intro i
      have d : DifferentiableOn ℂ (fun y => f y i) D := fun y hy =>
        (differentiableAt_pi.mp (df.differentiableAt (hD.mem_nhds hy)) i).differentiableWithinAt
      have h := (hC _ D _ hD d 2).contDiffAt (hD.mem_nhds hx)
      exact_mod_cast h
    have dA := (H x hx).1.clm_apply (differentiableAt_const v)
    have dB := ((H x hx).2.1.comp x fx).clm_apply
      ((hf₂.fderiv_right (m := 1) (by decide)).differentiableAt (by decide) |>.clm_apply (differentiableAt_const v))
    let num := fun y => β (f y) (fderiv ℂ f y v)
    let den := fun y => α y v
    have dd : DifferentiableAt ℂ den x := dA
    have dn : DifferentiableAt ℂ num x := dB
    have rr := dn.fun_mul (dd.fun_inv hv)
    apply DifferentiableAt.differentiableWithinAt
    apply rr.congr_of_eventuallyEq
    filter_upwards [hD.mem_nhds hx,dd.continuousAt.eventually_ne hv] with y hy hne
    change m y = num y * (den y)⁻¹
    have ident : num y = m y * den y := (spec y hy).2 v
    rw [ident,mul_assoc,mul_inv_cancel₀ hne,mul_one]
  · intro m' hm x hx
    obtain ⟨v,hv⟩ := dir x hx
    exact mul_right_cancel₀ hv ((hm x hx v).symm.trans ((spec x hx).2 v))

end ProjectiveTwistorEinsteinGerms.Cards
