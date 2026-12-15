module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_inverse_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_segre_v6
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter Module
open scoped Topology

private abbrev TrDomain := MPt × (ℂ × ℂ)

/-- Rank-nullity in one incidence fibre, in the labelled old chart. -/
private theorem trChoose (L : TrDomain →L[ℂ] P9Pt) (hs : Function.Surjective L)
    (hv : ∀ w : ℂ × ℂ, L (0,w) = 0 → w = 0) :
    ∃ j : Index, ∀ v : TrDomain, L v = 0 → v.1 j = 0 → v = 0 := by
  let K := LinearMap.ker L.toLinearMap
  have hdim : finrank ℂ K = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_prod, finrank_prod,
      finrank_self, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    change finrank ℂ (LinearMap.ker L.toLinearMap) = 1
    omega
  obtain ⟨k, hk⟩ : ∃ k : K, k ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank ℂ K)
  have hb : (k : TrDomain).1 ≠ 0 := by
    intro he
    have he2 : (k : TrDomain).2 = 0 := hv _ (by rw [← he]; exact k.property)
    exact hk (Subtype.ext (Prod.ext he he2))
  obtain ⟨j,hj⟩ : ∃ j, (k : TrDomain).1 j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  refine ⟨j, fun v hL hj' => ?_⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hk (⟨v,hL⟩ : K)
  have h := congrArg (fun t : K => (t : TrDomain).1 j) hc
  change c * (k : TrDomain).1 j = v.1 j at h
  have hc0 := (mul_eq_zero.mp (h.trans hj')).resolve_right hj
  simpa [hc0] using (congrArg (fun t : K => (t : TrDomain)) hc).symm

/-- Keep the parameter unchanged. The differential of the parameter
component kills a putative kernel vector's horizontal component. -/
private theorem trInvert (inv : T_6_3_compact_sky_analytic_inverse)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] [FiniteDimensional ℂ B]
    (y : B × TrDomain → P9Pt) (r₀ : B × TrDomain)
    (hy : AnalyticAt ℂ y r₀)
    (hs : Function.Surjective (fderiv ℂ (fun n => y (r₀.1,n)) r₀.2))
    (hv : Function.Injective (fderiv ℂ (fun z => y (r₀.1,r₀.2.1,z)) r₀.2.2)) :
    ∃ (j : Index) (J : B × P9Pt × ℂ → TrDomain),
      let A := fun r : B × TrDomain => (r.1,y r,r.2.1 j)
      AnalyticAt ℂ J (A r₀) ∧ J (A r₀) = r₀.2 ∧
      (∀ᶠ r in 𝓝 r₀, J (A r) = r.2) ∧
      (∀ᶠ t in 𝓝 (A r₀), y (t.1,J t) = t.2.1 ∧ (J t).1 j = t.2.2) := by
  have hd := hy.differentiableAt.hasFDerivAt
  have vert := hd.comp r₀.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) r₀.1 r₀.2)
  let L := fderiv ℂ (fun n => y (r₀.1,n)) r₀.2
  have hvor : HasFDerivAt (fun n => y (r₀.1,n)) L r₀.2 :=
    vert.differentiableAt.hasFDerivAt
  have hres := hvor.comp r₀.2.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) r₀.2.1 r₀.2.2)
  have hvert : ∀ w : ℂ × ℂ, L (0,w) = 0 → w = 0 := by
    intro w hw
    apply hv
    rw [map_zero]
    change fderiv ℂ ((fun n : TrDomain => y (r₀.1,n)) ∘
      (fun t : ℂ × ℂ => (r₀.2.1,t))) r₀.2.2 w = 0
    rw [hres.fderiv]
    exact hw
  obtain ⟨j,hj⟩ := trChoose L hs hvert
  let A := fun r : B × TrDomain => (r.1,y r,r.2.1 j)
  let pr : B × TrDomain →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ B TrDomain))
  let M := (ContinuousLinearMap.fst ℂ B TrDomain).prod ((fderiv ℂ y r₀).prod pr)
  have dA : HasFDerivAt A M r₀ := hasFDerivAt_fst.prodMk (hd.prodMk pr.hasFDerivAt)
  have hinj : Function.Injective M := by
    intro a b hab
    have h : M (a-b) = 0 := by rw [map_sub,hab,sub_self]
    have hf : (a-b).1 = 0 := congrArg Prod.fst h
    have hm : fderiv ℂ y r₀ (a-b) = 0 := congrArg (fun t => t.2.1) h
    have hp : (a-b).2.1 j = 0 := congrArg (fun t => t.2.2) h
    apply sub_eq_zero.mp
    refine Prod.ext hf (hj (a-b).2 ?_ hp)
    rw [show L = _ from vert.fderiv]
    change fderiv ℂ y r₀ (0,(a-b).2) = 0
    rw [show ((0 : B),(a-b).2) = a-b by exact Prod.ext hf.symm rfl]
    exact hm
  have heq : finrank ℂ (B × TrDomain) = finrank ℂ (B × P9Pt × ℂ) := by
    simp [TrDomain, P9Pt, MPt, FixedTangent.Index, finrank_prod]
  have hsurM : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.toLinearMap) heq).mp hinj
  let el := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurM)
  have hA : AnalyticAt ℂ A r₀ := analyticAt_fst.prod (hy.prod (pr.analyticAt r₀))
  have hA' : HasFDerivAt A (el : _ →L[ℂ] _) r₀ := by
    rw [show (el : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact dA
  obtain ⟨U,V,G,ho,hU,hp,hV,_,_,hl,hr,ha⟩ :=
    inv A {r₀} isCompact_singleton (Set.injOn_singleton _ _)
      (fun r h => by rw [Set.mem_singleton_iff.mp h]; exact hA)
      (fun r h => by rw [Set.mem_singleton_iff.mp h]; exact ⟨el,hA'⟩)
  have h₀ := hU (Set.mem_singleton r₀)
  have h₁ := hV (Set.mem_image_of_mem A (Set.mem_singleton r₀))
  refine ⟨j,fun t => (G t).2,analyticAt_snd.comp (ha _ h₁),congrArg Prod.snd (hl h₀),?_,?_⟩
  · filter_upwards [ho.mem_nhds h₀] with r h
    exact congrArg Prod.snd (hl h)
  · filter_upwards [hp.mem_nhds h₁] with t h
    have he : A (G t) = t := hr h
    have h1 : (G t).1 = t.1 := congrArg Prod.fst he
    have h2 : y (G t) = t.2.1 := congrArg (fun t => t.2.1) he
    have h3 : (G t).2.1 j = t.2.2 := congrArg (fun t => t.2.2) he
    exact ⟨by rw [← h1]; exact h2,h3⟩

/-- Pull the chart readout back by reassociation. The sky axioms at the
chosen site give precisely the two rank conditions on this fibre. -/
theorem S_h_4_relative_inverse_chart_v6_v1
    (hSegre : T_h_4_relative_segre_v6)
    (hInv : T_6_3_compact_sky_analytic_inverse) :
    T_h_4_relative_inverse_chart_v6 := by
  intro E ι _ _ _ Ω P C Qh h o ho a b z₀ i hvis N y r₀
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨hw,ha,_⟩ := (hSegre Ω P C Qh h o ho).1 a b z₀ i ⟨ho,hvis⟩
  let read := fun r : E × N => ((r.1,r.2.1),r.2.2)
  have hr : AnalyticAt ℂ read r₀ := by
    have hs : AnalyticAt ℂ (fun r : E × N => r.2) r₀ := analyticAt_snd
    exact (analyticAt_fst.prod (analyticAt_fst.comp hs)).prod (analyticAt_snd.comp hs)
  have hy : AnalyticAt ℂ y r₀ := ha.comp_of_eq hr rfl
  have hsky := h.sky o ho
  obtain ⟨j,J,hJ,hJ₀,hleft,hright⟩ := trInvert hInv y r₀ hy
    (hsky.2.2.2.2.2.2 a b z₀ i hvis) (hsky.2.1.2 a b z₀ i hvis)
  exact ⟨j,J,hy,hJ,hJ₀,hleft,hright,hr.continuousAt.preimage_mem_nhds hw⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
