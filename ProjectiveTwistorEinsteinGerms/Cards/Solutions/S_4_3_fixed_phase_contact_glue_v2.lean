module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_phase_contact_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_finite_comparison_cores
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_biholomorphic_patches
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_patch_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_patch_center
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_chart_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_contact_change_target_chart

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private theorem contact_global_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem contact_global_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

theorem S_4_3_fixed_phase_contact_glue_v2 (hfinite : T_4_3_finite_comparison_cores)
    (hshrink : T_4_3_compact_biholomorphic_patches) (hglue : T_4_3_atlas_patch_inverse)
    (hread : T_4_3_incidence_patch_center) (hline : T_4_3_segre_chart_lines)
    (hcontact : T_4_3_contact_change_target_chart) : T_4_3_fixed_phase_contact_glue := by
  intro Λ ι U O φ α c Q G H I Y T hobj g κ U' O' φ' α' c' Q' G' H' I' Y' T' hobj'
    F lab B hF Rel hB sur proj boxes compat
  classical
  obtain ⟨A,inst,P,K,D,hD,actual,cover⟩ := hfinite ι κ g U O φ α Q U' O' φ' α' Q' F lab boxes
  let i := fun a : A => (P a).sourceChart
  let j := fun a : A => (P a).targetChart
  let f₀ := fun a : A => (P a).forward
  let b₀ := fun a : A => (P a).backward
  obtain ⟨D₁,D₂,core,region,fr,br,hpair⟩ := @hshrink ι κ A inst U O φ U' O' φ' i j K D f₀ b₀
    (by
      intro a
      obtain ⟨kc,op,sub,um,d,loc⟩ := hD a
      refine ⟨kc,op,sub,um,d,?_⟩
      intro x hx
      obtain ⟨u,inv,db,hr,_⟩ := loc x hx
      exact ⟨u,inv,db,hr⟩)
    (by
      intro a b x hx y hy
      obtain ⟨z,hp,rfl⟩ := actual a x hx
      obtain ⟨z',hp',rfl⟩ := actual b y hy
      exact compat (P a) (P b) z z' hp hp')
  let V := fun s => ⋃ a : {a : A // i a = s}, D₁ a.val
  let W := fun s => ⋃ a : {a : A // j a = s}, D₂ a.val
  obtain ⟨f,bk,hV,hW,mf,mb,rf,_,inv⟩ := hglue ι κ A (Q 0 false false (0,0)).1
    (Q' 0 false false (0,0)).1 U O φ U' O' φ' i j D₁ D₂ f₀ b₀ hobj.1.1.1 hobj'.1.1.1 region fr br hpair
  let sky := fun s : Bool × Bool => Q 0 s.1 s.2
  let sky' := fun d : Bool × Bool => Q' 0 d.1 d.2
  have fw (s : Bool × Bool) (z : ℂ × ℂ) : ∃ d w, Rel s z d w ∧
      AtlasMapsTo O φ O' φ' V f (sky s z) (sky' d w) := by
    obtain ⟨a,za,ss,valid,hx⟩ := cover s z
    let P₁ := P a
    let y := atlasCoord φ (sky P₁.sourceSpin za) (i a)
    obtain ⟨sp,tp,v,hpol,hvel⟩ := hread ι κ g U O φ α Q U' O' φ' α' Q' F lab P₁ za hF valid
    let d := lab (j a)
    let w := hitDir (f₀ a y)
    obtain ⟨t,ht,he⟩ := hB P₁.sourceSpin.1 P₁.sourceSpin.2 za (i a) sp.1 d w v hpol hvel
    obtain ⟨b,hb,hzs⟩ := (hline.1 s P₁.sourceSpin z za).mp ss
    have hy : y ∈ D₁ a := (core a).1 hx
    refine ⟨d,w,⟨b*t,mul_ne_zero hb ht,?_⟩,(i a,y),?_,mem_iUnion.mpr ⟨⟨a,rfl⟩,hy⟩,?_⟩
    · rw [hzs,map_smul,he,smul_smul]
    · exact contact_global_trans hobj.1.1.1 (hobj.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ ss) sp
    · exact contact_global_trans hobj'.1.1.1 (rf a y hy) tp
  have bw (d : Bool × Bool) (w : ℂ × ℂ) : ∃ s z, Rel s z d w ∧
      AtlasMapsTo O' φ' O φ W bk (sky' d w) (sky s z) := by
    obtain ⟨s,z,rel⟩ := sur d w
    obtain ⟨d₁,w₁,rel₁,m⟩ := fw s z
    have hss : P1P1Same s.1 s.2 z s.1 s.2 z := ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    have hdd := (proj s z d₁ w₁ s z d w rel₁ rel).1 hss
    have eq := hobj'.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hdd
    obtain ⟨p,hp,hm,hq⟩ := m
    exact ⟨s,z,rel,(inv _ _).mp ⟨p,hp,hm,contact_global_trans hobj'.1.1.1 hq eq⟩⟩
  refine ⟨V,W,f,bk,⟨hV,?_⟩,⟨hW,?_⟩,mf,mb,inv,?_,?_,?_,?_⟩
  · rintro _ ⟨a,b,z,rfl⟩
    obtain ⟨_,_,_,p,hp,hm,_⟩ := fw (a,b) z
    exact ⟨p,hp,hm⟩
  · rintro _ ⟨a,b,z,rfl⟩
    obtain ⟨_,_,_,p,hp,hm,_⟩ := bw (a,b) z
    exact ⟨p,hp,hm⟩
  · intro idx y l hy hl
    change y ∈ ⋃ b : {a : A // i a = idx}, D₁ b.val at hy
    obtain ⟨⟨a,hi⟩,hyPatch⟩ := mem_iUnion.mp hy
    change y ∈ D₁ a at hyPatch
    rw [← hi] at hl ⊢
    have hyD := (core a).2.1 hyPatch
    obtain ⟨_,_,_,_,d,h⟩ := hD a
    obtain ⟨_,_,_,_,μ,hμ,he⟩ := h y hyD
    have hyNear : ∀ᶠ y' in 𝓝 y, y' ∈ D₁ a := (region a).1.mem_nhds hyPatch
    have hm : ∀ᶠ y' in 𝓝 y, AtlasSame O' φ' (f (i a,y')) (j a,f₀ a y') :=
      hyNear.mono fun y' h' => rf a y' h'
    obtain ⟨_,hne,hline'⟩ := hcontact κ U' O' φ' α' c' hobj'.1.1.1 hobj'.1.1.2.1
      (fun x => f (i a,x)) (f₀ a) y (j a) (α (i a) y) μ
      (d.differentiableAt ((hD a).2.1.mem_nhds hyD)) hm hμ he l hl
    exact ⟨_,hne,hline'⟩
  · intro s z
    obtain ⟨d,w,⟨t,ht,he⟩,h⟩ := fw s z
    exact ⟨d,w,t,ht,he,h⟩
  · intro d w
    obtain ⟨s,z,⟨t,ht,he⟩,h⟩ := bw d w
    exact ⟨s,z,t,ht,he,h⟩

  · intro p z valid
    obtain ⟨a,w,ss,selected,coreHit⟩ := cover p.sourceSpin z
    let u₀ := ((0 : MPt),z)
    let Qp := fun u : MPt × (ℂ × ℂ) => Q u.1 p.sourceSpin.1 p.sourceSpin.2 u.2
    let q := fun u => atlasCoord φ (Qp u) p.sourceChart
    let y := atlasCoord φ (sky (P a).sourceSpin w) (i a)
    let Y := fun u => φ p.sourceChart (i a) (q u)
    have src := hobj.1.1.1
    have dst := hobj'.1.1.1
    have hp := (hread ι κ g U O φ α Q U' O' φ' α' Q' F lab p z hF valid).1
    have hp' := (hread ι κ g U O φ α Q U' O' φ' α' Q' F lab (P a) w hF selected).1
    have hs := hobj.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ ss
    have center : AtlasSame O φ (p.sourceChart,q u₀) (i a,y) :=
      contact_global_trans src (contact_global_symm src hp) (contact_global_trans src hs hp')
    have hy : Y u₀ = y := center.2
    have op : IsOpen (O p.sourceChart (i a)) := (src.2.1 _ _).1
    have hq_eq : q = fun u => (p.box u).1 := by
      funext u
      exact (congrArg Prod.fst (valid.2.1 u)).symm
    have dq : DifferentiableAt ℂ q u₀ := by
      rw [hq_eq]
      exact valid.2.2.1.fst.differentiableAt (by decide)
    have dY : DifferentiableAt ℂ Y u₀ :=
      ((src.2.2.2.1 _ _).differentiableAt (op.mem_nhds center.1)).comp u₀ dq
    have tY : Tendsto Y (𝓝 u₀) (𝓝 y) := by rw [← hy]; exact dY.continuousAt.tendsto
    have tpair : Tendsto (fun u => (Y u,q u)) (𝓝 u₀) (𝓝 (y,q u₀)) :=
      tY.prodMk_nhds dq.continuousAt.tendsto
    have oy := dq.continuousAt.tendsto.eventually (op.mem_nhds center.1)
    have my := tY.eventually ((region a).1.mem_nhds ((core a).1 coreHit))
    have eq := tpair.eventually (compat (P a) p w z selected valid)
    filter_upwards [oy,my,eq,valid.2.2.2.2.1] with u ho hm hEq hChart
    have a₁ : AtlasSame O φ (Qp u) (p.sourceChart,q u) := ⟨hChart,rfl⟩
    have a₂ : AtlasSame O φ (p.sourceChart,q u) (i a,Y u) := ⟨ho,rfl⟩
    exact ⟨(i a,Y u),contact_global_trans src a₁ a₂,mem_iUnion.mpr ⟨⟨a,rfl⟩,hm⟩,
      contact_global_trans dst (rf a (Y u) hm) (hEq.mp (contact_global_symm src a₂))⟩

end ProjectiveTwistorEinsteinGerms.Cards
