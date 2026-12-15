module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_contact_normal_fiber

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Module

theorem S_4_2_contact_normal_fiber_v1 : T_4_2_contact_normal_fiber := by
  classical
  intro α p d hd hα nondeg leg iso
  let l := (α p).toLinearMap
  let H := l.ker
  let K := LinearMap.range d
  have sub : K ≤ H := by rintro _ ⟨t,rfl⟩; exact leg t
  let out := K.liftQ l sub
  have hn : l ≠ 0 := fun h => hα (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  have surOut : Function.Surjective out := by
    intro z
    obtain ⟨v,h⟩ := LinearMap.surjective hn z
    exact ⟨K.mkQ v,h⟩
  let i := d.codRestrict H (fun t => leg t)
  have hi : Function.Injective i := fun _ _ h => hd (congrArg Subtype.val h)
  let B := fderiv ℂ α p - ContinuousLinearMap.flip (fderiv ℂ α p)
  let b : H →ₗ[ℂ] Module.Dual ℂ H :=
    { toFun := fun v => ((B v.val).toLinearMap).comp H.subtype
      map_add' := by intro u v; ext w; change B (u.val + v.val) w.val = _; simp
      map_smul' := by intro c v; ext w; change B (c • v.val) w.val = _; simp }
  have bi : Function.Injective b := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    apply nondeg v.val v.property
    intro w hw
    exact LinearMap.congr_fun hv (⟨w,hw⟩ : H)
  have bs : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp bi
  let c := i.dualMap.comp b
  have cs : Function.Surjective c := (LinearMap.dualMap_surjective_of_injective hi).comp bs
  have hiSub : LinearMap.range i ≤ c.ker := by
    rintro _ ⟨t,rfl⟩
    exact LinearMap.ext fun u => iso t u
  have hk : LinearMap.range i = c.ker := by
    apply Submodule.eq_of_le_of_finrank_eq hiSub
    have hH := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    have hr := LinearMap.finrank_range_add_finrank_ker c
    rw [LinearMap.range_eq_top.mpr cs,finrank_top] at hr
    rw [LinearMap.finrank_range_of_inj hi]
    have dimE : finrank ℂ (Fin 5 → ℂ) = 5 := by simp
    have dimT : finrank ℂ (ℂ × ℂ) = 2 := by simp [Module.finrank_prod]
    change finrank ℂ H + 1 = _ at hH
    rw [Subspace.dual_finrank_eq] at hr
    omega
  let k : H →ₗ[ℂ] out.ker := (K.mkQ.comp H.subtype).codRestrict out.ker (fun v => v.property)
  have ks : Function.Surjective k := by
    intro y
    obtain ⟨v,hv⟩ := K.mkQ_surjective y.val
    have z : l v = 0 := by change out (K.mkQ v) = 0; rw [hv]; exact y.property
    exact ⟨⟨v,z⟩,Subtype.ext hv⟩
  have same : k.ker = c.ker := by
    rw [← hk]
    ext u
    change k u = 0 ↔ ∃ t, i t = u
    constructor
    · intro h
      have hh : K.mkQ u.val = 0 := congrArg Subtype.val h
      obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero K).mp hh
      exact ⟨t,Subtype.ext ht⟩
    · rintro ⟨t,rfl⟩
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero K).mpr ⟨t,rfl⟩
  let e := ((k.quotKerEquivOfSurjective ks).symm.trans
    (Submodule.quotEquivOfEq _ _ same)).trans (c.quotKerEquivOfSurjective cs)
  refine ⟨out,surOut,fun _ => rfl,e,?_⟩
  intro v h t
  let w : H := ⟨v,h⟩
  have ev : e (k w) = c w := by
    change e ((k.quotKerEquivOfSurjective ks) (Submodule.Quotient.mk w)) = _
    simp [e]
  exact LinearMap.congr_fun ev t
end ProjectiveTwistorEinsteinGerms.Cards
