module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_rooted_relative_transversal_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_polarization_application_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Module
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

/-- Read the actual incidence from the five old actions divided by the
nonzero principal coefficient. Invert it together with the selected
coordinate. The D.7 lift and the Kodaira rows restrict to that same germ. -/
theorem S_9_12_rooted_relative_transversal_v1_projective_v1_v1
    (hRead : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (hSky : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hPolar : T_h_1_relative_sky_polarization_application_v1)
    (hInv : T_6_3_compact_sky_analytic_inverse) :
    T_9_12_rooted_relative_transversal_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F B N C₀
  obtain ⟨hcover,hdata⟩ := hRead a Tin R D L O sites F.base
  constructor
  · intro s hs a₀ b₀ z
    obtain ⟨c,q,hq,he⟩ := hcover s hs a₀ b₀ z
    exact ⟨c,q,hq,he⟩
  intro c s q hq i σ y r₀
  obtain ⟨hlabel,hX,hV⟩ := F.base.rootCore_actual c hq
  obtain ⟨hs,hM⟩ := F.base.labelledCore_actual i _ hlabel
  have hvis : AtlasInChart (O s.1.1 s.1.2).OY
      ((O s.1.1 s.1.2).Q s.2 σ.1 σ.2 (q 0,q 1)) i :=
    (((F.base.locally_standard s (F.base.rootParent_inside c hX)).2.1 i (q 0,q 1) 1).mp hM).2
  have hsky := F.sky_at s (F.skyParent_core hs)
  obtain ⟨P,_,hP,_,hS,_⟩ := hSky a Tin R D L O sites F
  obtain ⟨P',_,_,ho',hp',_,_,_,hKod,_,_,T,hT,hLift,hTau⟩ :=
    hPolar F.param P (fun p => opToCalibratedAffine (O p.1 p.2))
      (h1CanonicalHomogeneousSkyV1 O) hS s (hP hs)
  let read := fun r : B × N =>
    ((r.1,r.2.1),(![r.2.2.1, r.2.2.2] : H3ModQ))
  have hqvec : (![q 0,q 1] : H3ModQ) = q := by ext l; fin_cases l <;> rfl
  have hr₀ : read r₀ = (s,q) := Prod.ext rfl hqvec
  have hr : AnalyticAt ℂ read r₀ := by
    have h1 : AnalyticAt ℂ (fun r : B × N => r.2.1) r₀ :=
      analyticAt_fst.comp (analyticAt_snd : AnalyticAt ℂ Prod.snd r₀)
    have h2 : AnalyticAt ℂ (fun r : B × N => r.2.2) r₀ :=
      analyticAt_snd.comp (analyticAt_snd : AnalyticAt ℂ Prod.snd r₀)
    refine (analyticAt_fst.prod h1).prod (AnalyticAt.pi fun l => ?_)
    fin_cases l
    · exact analyticAt_fst.comp h2
    · exact analyticAt_snd.comp h2
  have hd := (hdata c).2.1
  have hmem : read r₀ ∈ F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c := by
    rw [hr₀]; exact ⟨hX,hV⟩
  have hE : ∀ᶠ r in 𝓝 r₀, read r ∈ F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c :=
    hr.continuousAt.preimage_mem_nhds
      (((F.base.rootAtlas.open_base c).prod (F.base.rootAtlas.open_angle c)).mem_nhds hmem)
  have hu : ContinuousAt (fun r : B × N => (r.1,r.2.1)) r₀ := hr.continuousAt.fst
  have hpatch : ∀ᶠ r : B × N in 𝓝 r₀, (O r.1.1 r.1.2).modPatch i = σ :=
    hu.eventually (F.modPatch_locally_constant c s hX)
  have hy : AnalyticAt ℂ y r₀ := by
    refine AnalyticAt.pi fun l => ?_
    have ha := ((F.coord_action_an c l _ hmem).div (hd.1 _ hmem) (hd.2 _ hmem).1).comp
      (f := read) hr
    refine ha.congr ?_
    filter_upwards [hE,hpatch] with r hmem' hpa
    simpa only [Function.comp_apply, Pi.div_apply, y, read, i, h1CoordSymbolActionReadV2, hpa] using!
      (hd.2 (read r) hmem').2 l
  obtain ⟨j,J,hJ,hJ₀,hleft,hright⟩ := trInvert hInv y r₀ hy
    (hsky.2.2.2.2.2.2 σ.1 σ.2 _ i hvis) (hsky.2.1.2 σ.1 σ.2 _ i hvis)
  refine ⟨j,J,T,hy,hJ,hJ₀,hleft,hright,?_⟩
  filter_upwards [hE,hpatch,hu.preimage_mem_nhds (ho'.mem_nhds hp'),
    hu.preimage_mem_nhds (F.skyParent_open.mem_nhds (F.skyParent_core hs))] with r hmem' hpa hp hs'
  let u := (r.1,r.2.1)
  let Z := O r.1.1 r.1.2
  have hmod := F.base.locally_standard u (F.base.rootParent_inside c hmem'.1)
  have hm (t : ℂ) (ht : t ≠ 0) : (r.2.2,t) ∈ Z.modDom u.2 i := by
    obtain ⟨_,_,_,_,_,_,hSt⟩ := F.base.atlas_standard c u hmem'.1
    exact hSt.2.2.2.2.2.1 (read r).2 hmem'.2 t ht
  have hvi : AtlasInChart Z.OY (Z.Q u.2 σ.1 σ.2 r.2.2) i := by
    rw [← hpa]
    exact ((hmod.2.1 i r.2.2 1).mp (hm 1 one_ne_zero)).2
  refine ⟨hs',hmem'.1,hmem'.2,hpa,hvi,(hd.2 _ hmem').1,?_,?_,?_,?_,hLift u hp,?_⟩
  · intro l
    simpa only [y, read, i, h1CoordSymbolActionReadV2, hpa] using!
      (hd.2 (read r) hmem').2 l
  · intro t ht
    refine ⟨hm t ht,?_⟩
    change f1ContactToPhase (atlasCoord Z.phiY (Z.Q u.2 σ.1 σ.2 r.2.2) i) t ∈ Z.UOp i
    rw [← hpa]
    exact hmod.2.2.1 i (r.2.2,t) (hm t ht)
  · exact fun l => hKod σ.1 σ.2 i l (u,r.2.2) ⟨hp,hvi⟩
  · exact hT σ.1 σ.2 i (u,r.2.2) ⟨hp,hvi⟩
  · exact fun hv => hTau u hp hv σ.1 σ.2 r.2.2 i hvi

end ProjectiveTwistorEinsteinGerms.Cards
end
