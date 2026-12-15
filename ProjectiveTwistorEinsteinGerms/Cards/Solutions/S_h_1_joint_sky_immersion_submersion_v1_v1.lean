module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_sky_immersion_submersion_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical


private lemma js_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (h : ‖L - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2) :
    Function.Injective L := by
  intro x y he
  by_contra hn
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hb := ((L - ContinuousLinearMap.id ℂ E).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [show (L - ContinuousLinearMap.id ℂ E) (x - y) = L (x - y) - ContinuousLinearMap.id ℂ E (x - y) from rfl, map_sub, he,sub_self,ContinuousLinearMap.id_apply,
    zero_sub,norm_neg] at hb
  linarith

private lemma js_surj {T E G : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (L : T → E →L[ℂ] G) (t : T) (hc : ContinuousAt L t) (h : Function.Surjective (L t)) :
    ∀ᶠ u in 𝓝 t, Function.Surjective (L u) := by
  have hr : LinearMap.range (L t).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr h
  obtain ⟨D,hD⟩ := (L t).toLinearMap.exists_rightInverse_of_surjective hr
  let R : G →L[ℂ] E := D.toContinuousLinearMap
  have hR : (L t).comp R = ContinuousLinearMap.id ℂ G :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hD v
  have hh : ContinuousAt (fun u => ‖(L u).comp R - ContinuousLinearMap.id ℂ G‖) t :=
    ((hc.clm_comp continuousAt_const).sub continuousAt_const).norm
  have ht : ‖(L t).comp R - ContinuousLinearMap.id ℂ G‖ < 1 / 2 := by
    rw [hR,sub_self,norm_zero]; linarith
  filter_upwards [hh.eventually (gt_mem_nhds ht)] with u hu
  have hin : Function.Injective ((L u).comp R).toLinearMap :=
    js_small ((L u).comp R) (le_of_lt hu)
  intro v
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hin v
  exact ⟨R w,hw⟩

private lemma js_lower (f : (ℂ × ℂ) → P9Pt) (π : P9Pt →L[ℂ] (ℂ × ℂ)) (r : ℝ)
    (hd : ∀ q ∈ closedBall (0 : ℂ × ℂ) r, DifferentiableAt ℂ f q)
    (hn : ∀ q ∈ closedBall (0 : ℂ × ℂ) r,
      ‖π.comp (fderiv ℂ f q) - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ < 1 / 2) :
    InjOn f (closedBall 0 r) := by
  let g := π ∘ f
  have hgd : ∀ q ∈ closedBall (0 : ℂ × ℂ) r, DifferentiableAt ℂ g q :=
    fun q hq => π.differentiableAt.comp q (hd q hq)
  have hgn : ∀ q ∈ closedBall (0 : ℂ × ℂ) r,
      ‖fderiv ℂ g q - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 2 := by
    intro q hq
    rw [show fderiv ℂ g q = π.comp (fderiv ℂ f q) from
      (π.hasFDerivAt.comp q (hd q hq).hasFDerivAt).fderiv]
    exact (hn q hq).le
  intro x hx y hy he
  by_contra hn'
  have hb := (convex_closedBall (0 : ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le' hgd hgn hy hx
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn')
  rw [show g x = g y from congrArg π he,sub_self,zero_sub,norm_neg,
    ContinuousLinearMap.id_apply] at hb
  linarith

set_option maxHeartbeats 1200000 in
theorem S_h_1_joint_sky_immersion_submersion_v1_v1 :
    T_h_1_joint_sky_immersion_submersion_v1 := by
  intro A _ _ M W r π Y I hM hW hMW han hcenter
  let Q := ℂ × ℂ
  let E := (A × MPt) × Q
  let F (i : K5Chart) (t : E) := Y i t.1 t.2
  let S := W ×ˢ I
  let ang : Q →L[ℂ] E := ContinuousLinearMap.inr ℂ (A × MPt) Q
  let row : (MPt × Q) →L[ℂ] E :=
    ((0 : (MPt × Q) →L[ℂ] A).prod (ContinuousLinearMap.fst ℂ MPt Q)).prod
      (ContinuousLinearMap.snd ℂ MPt Q)
  have hda (i : K5Chart) (t : E) (ht : t ∈ S) :
      HasFDerivAt (Y i t.1) ((fderiv ℂ (F i) t).comp ang) t.2 := by
    have he : HasFDerivAt (fun q : Q => (t.1,q)) ang t.2 :=
      (hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2)
    exact (han i _ ht.1 _ ht.2).differentiableAt.hasFDerivAt.comp t.2 he
  have hdr (i : K5Chart) (t : E) (ht : t ∈ S) :
      fderiv ℂ (fun v : MPt × Q => Y i (t.1.1,v.1) v.2) (t.1.2,t.2) =
        (fderiv ℂ (F i) t).comp row := by
    have he : HasFDerivAt (fun v : MPt × Q => ((t.1.1,v.1),v.2)) row (t.1.2,t.2) :=
      ((hasFDerivAt_const t.1.1 (t.1.2,t.2)).prodMk
        (ContinuousLinearMap.fst ℂ MPt Q).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℂ MPt Q).hasFDerivAt
    exact ((han i _ ht.1 _ ht.2).differentiableAt.hasFDerivAt.comp (t.1.2,t.2) he).fderiv
  let T (i : K5Chart) : Set E := {t |
    ‖π.comp ((fderiv ℂ (F i) t).comp ang) - ContinuousLinearMap.id ℂ Q‖ < 1 / 2 ∧
    Function.Surjective ((fderiv ℂ (F i) t).comp row)}
  let M₀ := M ×ˢ {(0 : MPt)}
  have hcore (i : K5Chart) : M₀ ×ˢ I ⊆ interior (T i) := by
    rintro ⟨⟨p,x⟩,q⟩ ⟨⟨hp,hx⟩,hq⟩
    obtain rfl : x = 0 := hx
    let t : E := ((p,0),q)
    have hs : t ∈ S := ⟨hMW ⟨hp,rfl⟩,hq⟩
    have hc : ContinuousAt (fderiv ℂ (F i)) t := (han i _ hs.1 _ hs.2).fderiv.continuousAt
    have hsu := (hcenter i p hp q hq).2
    have hsur : Function.Surjective ((fderiv ℂ (F i) t).comp row) := by
      rw [← hdr i t hs]
      exact hsu
    have heq : π.comp ((fderiv ℂ (F i) t).comp ang) = ContinuousLinearMap.id ℂ Q := by
      have eq : (π ∘ Y i (p,0)) =ᶠ[𝓝 q] id := (hcenter i p hp q hq).1
      exact (π.hasFDerivAt.comp q (hda i t hs)).unique
        ((hasFDerivAt_id q).congr_of_eventuallyEq eq)
    have hlt : ‖π.comp ((fderiv ℂ (F i) t).comp ang) - ContinuousLinearMap.id ℂ Q‖ < 1 / 2 := by
      rw [heq,sub_self,norm_zero]; linarith
    have hn : ContinuousAt (fun u : E => ‖π.comp ((fderiv ℂ (F i) u).comp ang) -
        ContinuousLinearMap.id ℂ Q‖) t :=
      ((continuousAt_const.clm_comp (hc.clm_comp continuousAt_const)).sub continuousAt_const).norm
    rw [mem_interior_iff_mem_nhds]
    exact (hn.eventually (gt_mem_nhds hlt)).and
      (js_surj (fun u : E => (fderiv ℂ (F i) u).comp row) t
        (hc.clm_comp continuousAt_const) hsur)
  have hi : IsCompact I := isCompact_closedBall _ _
  let G := ⋂ i, interior (T i)
  have hg : IsOpen G := isOpen_iInter_of_finite fun _ => isOpen_interior
  have hgi : M₀ ×ˢ I ⊆ G := fun _ h => mem_iInter.mpr fun i => hcore i h
  obtain ⟨B,V,hB,_,hb,hv,hbv⟩ := generalized_tube_lemma (hM.prod isCompact_singleton) hi hg hgi
  refine ⟨W ∩ B,hW.inter hB,subset_inter hMW hb,inter_subset_left,?_⟩
  intro s hs i
  have ht (q : Q) (hq : q ∈ I) : (s,q) ∈ T i :=
    interior_subset (mem_iInter.mp (show (s,q) ∈ G from hbv ⟨hs.2,hv hq⟩) i)
  have hn (q : Q) (hq : q ∈ I) :
      ‖π.comp (fderiv ℂ (Y i s) q) - ContinuousLinearMap.id ℂ Q‖ < 1 / 2 := by
    rw [(hda i (s,q) ⟨hs.1,hq⟩).fderiv]; exact (ht q hq).1
  refine ⟨js_lower _ π r (fun q hq => (hda i (s,q) ⟨hs.1,hq⟩).differentiableAt) hn,?_⟩
  intro q hq
  constructor
  · intro x y he
    exact js_small _ (hn q hq).le (congrArg π he)
  · rw [hdr i (s,q) ⟨hs.1,hq⟩]
    exact (ht q hq).2

end ProjectiveTwistorEinsteinGerms.Cards
end
