module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_passive_chart_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_cocycle_chart_v4

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Asymptotics
open scoped Topology

set_option maxHeartbeats 900000

theorem S_h_3_passive_chart_v4_v1 (chart : T_h_3_cocycle_chart_v4) :
    T_h_3_passive_chart_v4 := by
  intro W P E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f L b hf hf0 hL hD hb
  let D := fderiv ℂ f 0
  let B : W × E →L[ℂ] W × P := (ContinuousLinearMap.id ℂ W).prodMap b
  have ker : ∀ x, L (D x) = 0 := by
    have ht : (fun x : W × E => ‖x‖) =o[𝓝 0] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).mpr (by simpa using
        (continuous_norm.tendsto (0 : W × E)))
    have hg : (fun x => ‖f x‖) =O[𝓝 0] fun x => ‖x‖ := by
      simpa only [hf0, sub_zero] using hf.differentiableAt.isBigO_sub.norm_left.norm_right
    have hz : HasFDerivAt (fun x => L (f x)) (0 : W × E →L[ℂ] G) 0 := by
      rw [hasFDerivAt_iff_isLittleO]
      apply Asymptotics.IsLittleO.of_norm_right
      simpa only [hf0,map_zero,sub_zero,zero_apply,one_mul] using
        hL.trans_isLittleO (ht.mul_isBigO hg)
    exact fun x => DFunLike.congr_fun
      ((L.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).unique hz) x
  have ran : ∀ y, L y = 0 ↔ ∃ x, D x = y := by
    intro y
    constructor
    · intro h
      obtain ⟨x,hx⟩ := (hD y).mp h
      exact ⟨(0,x),hx⟩
    · rintro ⟨x,rfl⟩
      exact ker _
  have both : ∀ t, ∃! x, D x = 0 ∧ B x = t := by
    rintro ⟨w,t⟩
    obtain ⟨u,hu⟩ := (hD _).mp (show L (-D (w,0)) = 0 from by rw [map_neg,ker,neg_zero])
    change D (0,u) = -D (w,0) at hu
    obtain ⟨x,⟨hx,hbx⟩,uniq⟩ := hb (t - b u)
    change D (0,x) = 0 at hx
    refine ⟨(w,x+u), ⟨?_,?_⟩,?_⟩
    · rw [show (w,x+u) = (w,0) + (0,x) + (0,u) from by simp,
        map_add,map_add,hx,hu,add_zero,add_neg_cancel]
    · change (w,b (x+u)) = (w,t)
      rw [map_add,hbx,sub_add_cancel]
    · rintro ⟨w',y⟩ ⟨hd,he⟩
      change (w',b y) = (w,t) at he
      obtain ⟨rfl,hby⟩ := Prod.mk.inj he
      have hy := uniq (y - u) (by
        refine ⟨?_,by rw [map_sub,hby]⟩
        change D (0,y-u) = 0
        rw [show (0,y-u) = (w',y) - (w',0) - (0,u) from by simp,
          map_sub,map_sub,hd,hu,zero_sub,sub_self])
      rw [← hy,sub_add_cancel]
  obtain ⟨q,hq,hz,der,hsol,he,_⟩ := chart f L B hf hf0 hL ran both
  let out := ContinuousLinearMap.snd ℂ W E
  refine ⟨out ∘ q,(out.analyticAt _).comp hq,by simp [hz],?_,?_,?_⟩
  · intro t
    have h := der t
    have e : (fderiv ℂ q 0 t).1 = t.1 := congrArg Prod.fst h.2
    rw [(out.hasFDerivAt.comp 0 hq.differentiableAt.hasFDerivAt).fderiv]
    change D (t.1, (fderiv ℂ q 0 t).2) = 0 ∧ b (fderiv ℂ q 0 t).2 = t.2
    exact ⟨by rw [← e, Prod.mk.eta]; exact h.1,congrArg Prod.snd h.2⟩
  · filter_upwards [hsol] with t ht
    have e : (q t).1 = t.1 := congrArg Prod.fst ht.2
    change f (t.1,(q t).2) = 0 ∧ b (q t).2 = t.2
    exact ⟨by rw [← e, Prod.mk.eta]; exact ht.1,congrArg Prod.snd ht.2⟩
  · filter_upwards [he] with x hx h
    exact congrArg Prod.snd (hx h)

end ProjectiveTwistorEinsteinGerms.Cards
