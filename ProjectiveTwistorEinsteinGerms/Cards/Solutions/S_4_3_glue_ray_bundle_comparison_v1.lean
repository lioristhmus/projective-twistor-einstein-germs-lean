module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_glue_ray_bundle_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_fiber_map_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

private theorem glue_atlas_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 p.1 q.1 hm,he ▸ ha.2.2.2.2.2.1 p.1 q.1 p.2 hm⟩

private theorem glue_atlas_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h₁
  obtain ⟨hn,hf⟩ := h₂
  obtain ⟨ho,hco⟩ := ha.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hm (by rwa [he])
  exact ⟨ho,hco.symm.trans (by rwa [he])⟩

private theorem glue_bundle_cocycle {ι : Type} {U O φ G}
    (hG : IsHoloBundle (ι := ι) (n := 5) U O φ 6 G)
    {p q r : ι × (Fin 5 → ℂ)} (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    G q.1 r.1 q.2 * G p.1 q.1 p.2 = G p.1 r.1 p.2 := by
  have hc := hG.2.2 p.1 q.1 r.1 p.2 hpq.1 (by rw [hpq.2]; exact hqr.1)
  simpa only [hpq.2] using hc

private theorem glue_bundle_transition {ι : Type} {U O φ G H I Y T}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) (hG : IsHoloBundle U O φ 6 G)
    (hH : IsBundleQuadForm U O φ G H) (hI : IsBundleSectionOn O φ G U I)
    (hA : IsAffineLineSubbundle U O φ G Y T)
    {p q : ι × (Fin 5 → ℂ)} (hpq : AtlasSame O φ p q) :
    IsRayFiberMap (G p.1 q.1 p.2) (H p.1 p.2) (H q.1 q.2)
      (I p.1 p.2) (Y p.1 p.2) (T p.1 p.2) (I q.1 q.2) (Y q.1 q.2) (T q.1 q.2) := by
  have hqp := glue_atlas_symm ha hpq
  have hp := (ha.2.1 p.1 q.1).2 hpq.1
  have hq := (ha.2.1 q.1 p.1).2 hqp.1
  have hg : G q.1 p.1 q.2 * G p.1 q.1 p.2 = 1 :=
    (glue_bundle_cocycle hG hpq hqp).trans (hG.2.1 p.1 p.2 hp)
  have hd : (G p.1 q.1 p.2).det ≠ 0 := by
    intro hz
    have hv := congrArg Matrix.det hg
    rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hv
    exact zero_ne_one hv
  obtain ⟨t,s,hs,hT,hY⟩ := hA.2.2 p.1 q.1 p.2 hpq.1
  refine ⟨?_,hd,?_,⟨s,hs,?_⟩,⟨t,?_⟩⟩
  · simpa only [hpq.2] using hH.2.2 p.1 q.1 p.2 hpq.1
  · have hi := hI.2 p.1 q.1 p.2 hpq.1 hp (by rw [hpq.2]; exact hq)
    simpa only [hpq.2] using hi.symm
  · simpa only [hpq.2] using hT
  · simpa only [hpq.2] using hY

private theorem glue_matrix_product_diff {A B : (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {y : Fin 5 → ℂ} (hA : ∀ l k, DifferentiableAt ℂ (fun u => A u l k) y)
    (hB : ∀ l k, DifferentiableAt ℂ (fun u => B u l k) y) (l k : Fin 6) :
    DifferentiableAt ℂ (fun u => (A u * B u) l k) y := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun m _ => (hA l m).mul (hB m k)

theorem S_4_3_glue_ray_bundle_comparison_v1 (hAlg : T_4_3_ray_fiber_map_algebra)
    (hChart : T_4_2_ray_atlas_chart) (hInv : T_matrix_inv_differentiableAt) :
    T_4_3_glue_ray_bundle_comparison := by
  classical
  intro ι κ A U O φ G H I Y T U' O' φ' G' H' I' Y' T' V f i j D w C
    ha ha' hG hG' hH hH' hI hI' hA hA' hV hf hD hLocal hPair hCover
  let src (p q : ι × (Fin 5 → ℂ)) := G p.1 q.1 p.2
  let dst (p q : κ × (Fin 5 → ℂ)) := G' p.1 q.1 p.2
  let cut (p : ι × (Fin 5 → ℂ)) a := (i a,atlasCoord φ p (i a))
  let image (p : ι × (Fin 5 → ℂ)) a := (j a,w a (cut p a).2)
  let target (p : ι × (Fin 5 → ℂ)) l := (l,atlasCoord φ' (f p) l)
  let formula (p : ι × (Fin 5 → ℂ)) l a :=
    dst (image p a) (target p l) * (C a (cut p a).2)⁻¹ * src p (cut p a)
  have hCut {p a} (hp : AtlasPatchContains O φ i D a p) : AtlasSame O φ p (cut p a) :=
    ⟨hp.1,rfl⟩
  have hImage {p a} (hp : p.2 ∈ V p.1) (hc : AtlasPatchContains O φ i D a p) :
      AtlasSame O' φ' (f p) (image p a) := by
    obtain ⟨q,hq,hvq,hfx⟩ := (hLocal a (cut p a).2 hc.2).2.1
    exact glue_atlas_trans ha' (hf.1 p q hp hvq (glue_atlas_trans ha (hCut hc) hq)) hfx
  have hTarget {p l} (hl : AtlasInChart O' (f p) l) :
      AtlasSame O' φ' (f p) (target p l) := ⟨hl,rfl⟩
  have hOverlap {p l a} (hp : p.2 ∈ V p.1) (hl : AtlasInChart O' (f p) l)
      (hc : AtlasPatchContains O φ i D a p) :
      AtlasSame O' φ' (image p a) (target p l) :=
    glue_atlas_trans ha' (glue_atlas_symm ha' (hImage hp hc)) (hTarget hl)
  have hFormulaIndep {p l a b} (hp : p.2 ∈ V p.1) (hl : AtlasInChart O' (f p) l)
      (hc₁ : AtlasPatchContains O φ i D a p) (hc₂ : AtlasPatchContains O φ i D b p) :
      formula p l a = formula p l b := by
    have hs := glue_atlas_trans ha (glue_atlas_symm ha (hCut hc₁)) (hCut hc₂)
    obtain ⟨hs',hC⟩ := hPair a b (cut p a).2 (cut p b).2 hc₁.2 hc₂.2 hs
    change AtlasSame O' φ' (image p a) (image p b) at hs'
    change C b (cut p b).2 * dst (image p a) (image p b) =
      src (cut p a) (cut p b) * C a (cut p a).2 at hC
    have hu₁ := isUnit_iff_ne_zero.mpr (hLocal a (cut p a).2 hc₁.2).2.2.2.2.1
    have hu₂ := isUnit_iff_ne_zero.mpr (hLocal b (cut p b).2 hc₂.2).2.2.2.2.1
    have hCinv : (C b (cut p b).2)⁻¹ * src (cut p a) (cut p b) =
        dst (image p a) (image p b) * (C a (cut p a).2)⁻¹ := by
      have hh := congrArg (fun Z => (C b (cut p b).2)⁻¹ * Z * (C a (cut p a).2)⁻¹) hC
      change _ * (C b (cut p b).2 * _) * _ = _ * (_ * C a (cut p a).2) * _ at hh
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu₂,
        ← mul_assoc (C b (cut p b).2)⁻¹ (src (cut p a) (cut p b)) (C a (cut p a).2),
        Matrix.mul_nonsing_inv_cancel_right _ _ hu₁] at hh
      exact hh.symm
    have hS : src (cut p a) (cut p b) * src p (cut p a) = src p (cut p b) :=
      glue_bundle_cocycle hG (hCut hc₁) hs
    have hS' : dst (image p b) (target p l) * dst (image p a) (image p b) =
        dst (image p a) (target p l) := glue_bundle_cocycle hG' hs' (hOverlap hp hl hc₂)
    change dst (image p a) (target p l) * (C a (cut p a).2)⁻¹ * src p (cut p a) =
      dst (image p b) (target p l) * (C b (cut p b).2)⁻¹ * src p (cut p b)
    calc
      _ = dst (image p b) (target p l) *
          (dst (image p a) (image p b) * (C a (cut p a).2)⁻¹) * src p (cut p a) := by
        rw [← hS']
        simp only [mul_assoc]
      _ = dst (image p b) (target p l) *
          ((C b (cut p b).2)⁻¹ * src (cut p a) (cut p b)) * src p (cut p a) := by
        rw [hCinv]
      _ = _ := by
        rw [← hS]
        simp only [mul_assoc]
  let B := fun k l y =>
    if hc : ∃ a, AtlasPatchContains O φ i D a (k,y) then formula (k,y) l (Classical.choose hc) else 0
  have hFormula {p l a} (hp : p.2 ∈ V p.1) (hl : AtlasInChart O' (f p) l)
      (hc : AtlasPatchContains O φ i D a p) : B p.1 l p.2 = formula p l a := by
    have he : ∃ b, AtlasPatchContains O φ i D b p := ⟨a,hc⟩
    have h := hFormulaIndep hp hl (Classical.choose_spec he) hc
    simpa only [B,dite_eq_left he] using h
  refine ⟨B,⟨?_,?_,?_⟩,fun k l y a hv hl hc => hFormula (p := (k,y)) hv hl hc⟩
  · intro k l m n y hy
    obtain ⟨hv,hl⟩ := hy
    obtain ⟨a,hc⟩ := hCover k y hv
    let u := φ k (i a)
    have huOpen : O k (i a) ∈ 𝓝 y := (ha.2.1 k (i a)).1.mem_nhds hc.1
    have hud : DifferentiableAt ℂ u y := (ha.2.2.2.1 k (i a)).differentiableAt huOpen
    have hNear : ∀ᶠ y' in 𝓝 y, u y' ∈ D a :=
      hud.continuousAt.eventually_mem ((hD a).mem_nhds hc.2)
    obtain ⟨b,hb⟩ := hf.2 (k,y) hv
    have hNearTarget := (hChart _ κ 5 U' O' φ' (fun y' => f (k,y')) y l b ha' hb hl).1.1
    have he : (fun y' => B k l y' m n) =ᶠ[𝓝 y] (fun y' => formula (k,y') l a m n) := by
      filter_upwards [(hV k).mem_nhds hv,huOpen,hNear,hNearTarget] with y' hv' ho' hc' hl'
      exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M m n)
        (hFormula (p := (k,y')) hv' hl' (a := a) ⟨ho',hc'⟩)
    obtain ⟨hwd,_,hCd,hCmap⟩ := hLocal a (u y) hc.2
    have hGw : ∀ r s, DifferentiableAt ℂ (fun y' => G' (j a) l (w a (u y')) r s) y := by
      intro r s
      have hgo := (ha'.2.1 (j a) l).1.mem_nhds (hOverlap (p := (k,y)) hv hl hc).1
      exact ((hG'.1 (j a) l r s).differentiableAt hgo).comp y (hwd.comp y hud)
    have hCi : ∀ r s, DifferentiableAt ℂ (fun y' => (C a (u y'))⁻¹ r s) y :=
      fun r s => (hInv _ (Fin 6) (C a) (u y) hCd hCmap.2.1 r s).comp y hud
    have hGu : ∀ r s, DifferentiableAt ℂ (fun y' => G k (i a) y' r s) y :=
      fun r s => (hG.1 k (i a) r s).differentiableAt huOpen
    have hd : DifferentiableAt ℂ (fun y' => formula (k,y') l a m n) y :=
      glue_matrix_product_diff (glue_matrix_product_diff hGw hCi) hGu m n
    exact (hd.congr_of_eventuallyEq he).differentiableWithinAt
  · intro k k₂ l l₂ y y₂ hp hq hs hl hl₂
    let p := (k,y)
    let q := (k₂,y₂)
    obtain ⟨a,hpc⟩ := hCover k y hp
    have hqCut : AtlasSame O φ q (cut p a) :=
      glue_atlas_trans ha (glue_atlas_symm ha hs) (hCut hpc)
    have hCoord : atlasCoord φ q (i a) = atlasCoord φ p (i a) := hqCut.2
    have hqc : AtlasPatchContains O φ i D a q := ⟨hqCut.1,hCoord.symm ▸ hpc.2⟩
    have hCutEq : cut q a = cut p a := Prod.ext rfl hqCut.2
    have hImageEq : image q a = image p a := congrArg (fun v => (j a,w a v.2)) hCutEq
    have hsrc : src q (cut p a) * src p q = src p (cut p a) := glue_bundle_cocycle hG hs hqCut
    have hTargetSame : AtlasSame O' φ' (target p l) (target q l₂) :=
      glue_atlas_trans ha' (glue_atlas_symm ha' (hTarget hl))
        (glue_atlas_trans ha' (hf.1 p q hp hq hs) (hTarget hl₂))
    have hdst : dst (target p l) (target q l₂) * dst (image p a) (target p l) =
        dst (image p a) (target q l₂) := glue_bundle_cocycle hG' (hOverlap hp hl hpc) hTargetSame
    change B q.1 l₂ q.2 * src p q = dst (target p l) (target q l₂) * B p.1 l p.2
    rw [hFormula hp hl hpc,hFormula hq hl₂ hqc]
    dsimp only [formula]
    rw [hImageEq,hCutEq,← hsrc,← hdst]
    simp only [mul_assoc,p,q]
  · intro k l y hp hl
    let p := (k,y)
    obtain ⟨a,hpc⟩ := hCover k y hp
    have hs := glue_bundle_transition ha hG hH hI hA (hCut hpc)
    have hd := glue_bundle_transition ha' hG' hH' hI' hA' (hOverlap hp hl hpc)
    have hc := (hLocal a (cut p a).2 hpc.2).2.2.2
    have hci := hAlg.1 _ _ _ _ _ _ _ _ _ hc
    have hFirst := hAlg.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hci
    have hall := hAlg.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFirst hd
    dsimp only
    rw [hFormula hp hl hpc]
    simpa only [formula,src,dst,mul_assoc] using hall

end ProjectiveTwistorEinsteinGerms.Cards
