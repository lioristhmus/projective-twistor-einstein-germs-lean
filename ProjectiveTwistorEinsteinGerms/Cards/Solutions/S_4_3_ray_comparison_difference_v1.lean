module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_difference
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private abbrev DiffMat := Matrix (Fin 6) (Fin 6) ℂ
private abbrev DiffVec := Fin 6 → ℂ

private theorem difference_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem difference_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r} (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

private theorem difference_rep {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (hs : AtlasSame O φ p q) {j : ι} (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hj' := difference_trans ha (difference_symm ha hs)
    (show AtlasSame O φ p (j,atlasCoord φ p j) from ⟨hj,rfl⟩)
  exact ⟨hj'.1,hj'.2.symm⟩

private theorem difference_cocycle {ι : Type} {U O φ G}
    (hG : IsHoloBundle (ι := ι) (n := 5) U O φ 6 G)
    {p q r} (hp : AtlasSame O φ p q) (hq : AtlasSame O φ q r) :
    G q.1 r.1 q.2 * G p.1 q.1 p.2 = G p.1 r.1 p.2 := by
  have he : φ p.1 q.1 p.2 = q.2 := hp.2
  have hmem : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [he]; exact hq.1
  simpa only [he] using hG.2.2 p.1 q.1 r.1 p.2 hp.1 hmem

private theorem difference_unit {ι : Type} {U O φ G}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) (hG : IsHoloBundle U O φ 6 G)
    {p q} (h : AtlasSame O φ p q) :
    IsUnit (G p.1 q.1 p.2).det :=
  Matrix.isUnit_det_of_left_inverse
    ((difference_cocycle hG h (difference_symm ha h)).trans
      (hG.2.1 p.1 p.2 ((ha.2.1 p.1 q.1).2 h.1)))

private def difference_carries (M : DiffMat) (I Y T I' Y' T' : DiffVec) : Prop :=
  M.mulVec I = I' ∧
  (∃ s : ℂ, s ≠ 0 ∧ M.mulVec T = s • T') ∧
  (∃ t : ℂ, M.mulVec Y = Y' + t • T')

private theorem difference_carries_comp {A B : DiffMat}
    {I Y T I' Y' T' I'' Y'' T'' : DiffVec}
    (hA : difference_carries A I Y T I' Y' T')
    (hB : difference_carries B I' Y' T' I'' Y'' T'') :
    difference_carries (B * A) I Y T I'' Y'' T'' := by
  obtain ⟨haI,⟨s,hs,haT⟩,⟨t,haY⟩⟩ := hA
  obtain ⟨hbI,⟨r,hr,hbT⟩,⟨u,hbY⟩⟩ := hB
  refine ⟨?_,⟨s*r,mul_ne_zero hs hr,?_⟩,⟨u+t*r,?_⟩⟩
  · rw [← Matrix.mulVec_mulVec,haI,hbI]
  · rw [← Matrix.mulVec_mulVec,haT,Matrix.mulVec_smul,hbT,smul_smul]
  · rw [← Matrix.mulVec_mulVec,haY,Matrix.mulVec_add,Matrix.mulVec_smul,hbY,hbT,
      smul_smul,add_assoc,add_smul]

private theorem difference_carries_cancel {A B K : DiffMat}
    {I Y T I' Y' T' : DiffVec} (he : A * K = B) (hu : IsUnit A.det)
    (hA : difference_carries A I Y T I' Y' T')
    (hB : difference_carries B I Y T I' Y' T') :
    K.mulVec I = I ∧ (∃ s : ℂ, K.mulVec T = s • T) ∧
      (∃ t : ℂ, K.mulVec Y = Y + t • T) := by
  obtain ⟨haI,⟨s,hs,haT⟩,⟨t,haY⟩⟩ := hA
  obtain ⟨hbI,⟨r,_,hbT⟩,⟨u,hbY⟩⟩ := hB
  have hInj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).2 hu)
  refine ⟨hInj ?_,⟨r/s,hInj ?_⟩,⟨(u-t)/s,hInj ?_⟩⟩
  · rw [Matrix.mulVec_mulVec,he,hbI,haI]
  · rw [Matrix.mulVec_mulVec,he,hbT,Matrix.mulVec_smul,haT,smul_smul,div_mul_cancel₀ _ hs]
  · rw [Matrix.mulVec_mulVec,he,hbY,Matrix.mulVec_add,Matrix.mulVec_smul,haY,haT,smul_smul,
      div_mul_cancel₀ _ hs,add_assoc,← add_smul]
    have htu : t + (u - t) = u := by ring
    rw [htu]

private theorem difference_entries_mul {F G : (Fin 5 → ℂ) → DiffMat} {x}
    (hF : ∀ a b, DifferentiableAt ℂ (fun y => F y a b) x)
    (hG : ∀ a b, DifferentiableAt ℂ (fun y => G y a b) x) (a b : Fin 6) :
    DifferentiableAt ℂ (fun y => (F y * G y) a b) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hF a k).fun_mul (hG k b)

theorem S_4_3_ray_comparison_difference_v1 (hChart : T_4_2_ray_atlas_chart)
    (hInv : T_matrix_inv_differentiableAt) : T_4_3_ray_comparison_difference := by
  classical
  intro Λ ι κ S S' h₁ h₂ hS hS' hC₁ hC₂
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases S' with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  rcases h₁ with ⟨ψ₁,V₁,W₁,f₁,g₁,B₁⟩
  rcases h₂ with ⟨ψ₂,V₂,W₂,f₂,g₂,B₂⟩
  change IsRayObject Λ U O φ α c Q G H I Y T at hS
  change IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' at hS'
  have hD : IsRayData Λ U O φ α c Q G H I Y T := hS.1
  have hD' : IsRayData Λ U' O' φ' α' c' Q' G' H' I' Y' T' := hS'.1
  let ha := hD.1.1
  let hb := hD'.1.1
  have hG := hD.2.1
  have hG' := hD'.2.1
  rcases hC₁ with ⟨_,_,_,hV₁,_,hf₁,_,_,_,_,_,hd₁,ht₁,hb₁⟩
  rcases hC₂ with ⟨_,_,_,hV₂,_,hf₂,_,_,_,_,_,hd₂,ht₂,hb₂⟩
  intro W hW hpairs
  choose p₁ p₂ hrep₁ hv₁ hrep₂ hv₂ hsame using hpairs
  let j (p : ι × (Fin 5 → ℂ)) (hp : p.2 ∈ W p.1) := (f₁ (p₁ p hp)).1
  let src (p q : ι × (Fin 5 → ℂ)) := G p.1 q.1 p.2
  let L (B : ι → κ → (Fin 5 → ℂ) → DiffMat) (p q : ι × (Fin 5 → ℂ)) (k : κ) :=
    B q.1 k q.2 * src p q
  have hj₁ p hp : AtlasInChart O' (f₁ (p₁ p hp)) (j p hp) := by
    change (f₁ (p₁ p hp)).2 ∈ O' (j p hp) (j p hp)
    rw [(hb.2.2.1 (j p hp)).1]
    exact (hb.2.1 _ _).2 (hsame p hp).1
  have hj₂ p hp : AtlasInChart O' (f₂ (p₂ p hp)) (j p hp) :=
    (difference_rep hb (hsame p hp) (hj₁ p hp)).1
  have hdet {p q} {k} (hpq : AtlasSame O φ p q) (hv : q.2 ∈ V₁ q.1)
      (hk : AtlasInChart O' (f₁ q) k) : IsUnit (L B₁ p q k).det := by
    change IsUnit (B₁ q.1 k q.2 * G p.1 q.1 p.2).det
    rw [Matrix.det_mul]
    exact (isUnit_iff_ne_zero.2 (hb₁ q.1 k q.2 hv hk).2.1).mul (difference_unit ha hG hpq)
  let K (i : ι) (y : Fin 5 → ℂ) : DiffMat :=
    if hp : y ∈ W i then
      (L B₁ (i,y) (p₁ (i,y) hp) (j (i,y) hp))⁻¹ * L B₂ (i,y) (p₂ (i,y) hp) (j (i,y) hp)
    else 1
  have hK₀ p (hp : p.2 ∈ W p.1) :
      L B₁ p (p₁ p hp) (j p hp) * K p.1 p.2 = L B₂ p (p₂ p hp) (j p hp) := by
    rcases p with ⟨i,y⟩
    dsimp only [K]
    rw [dite_eq_left hp, Matrix.mul_nonsing_inv_cancel_left _ _ (hdet (hrep₁ (i,y) hp)
      (hv₁ (i,y) hp) (hj₁ (i,y) hp))]
  have hTr (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
      (B : ι → κ → (Fin 5 → ℂ) → DiffMat)
      (hB : ∀ i i₂ j j₂ y y₂, y ∈ V i → y₂ ∈ V i₂ →
        AtlasSame O φ (i,y) (i₂,y₂) → AtlasInChart O' (f (i,y)) j →
        AtlasInChart O' (f (i₂,y₂)) j₂ →
        B i₂ j₂ y₂ * G i i₂ y = G' j j₂ (atlasCoord φ' (f (i,y)) j) * B i j y)
      {p q r k k'} (hpq : AtlasSame O φ p q) (hpr : AtlasSame O φ p r)
      (hq : q.2 ∈ V q.1) (hr : r.2 ∈ V r.1)
      (hk : AtlasInChart O' (f q) k) (hk' : AtlasInChart O' (f r) k') :
      L B p r k' = G' k k' (atlasCoord φ' (f q) k) * L B p q k := by
    have hqr := difference_trans ha (difference_symm ha hpq) hpr
    have hCo := difference_cocycle hG hpq hqr
    change B r.1 k' r.2 * G p.1 r.1 p.2 =
      G' k k' (atlasCoord φ' (f q) k) * (B q.1 k q.2 * G p.1 q.1 p.2)
    rw [← hCo, ← mul_assoc, hB q.1 r.1 k k' q.2 r.2 hq hr hqr hk hk',mul_assoc]
  have hCommon {p q r} (hp : p.2 ∈ W p.1) (hq : q.2 ∈ V₁ q.1) (hr : r.2 ∈ V₂ r.1)
      (hpq : AtlasSame O φ p q) (hpr : AtlasSame O φ p r) :
      AtlasSame O' φ' (f₁ q) (f₂ r) := by
    have hq₀ := difference_trans ha (difference_symm ha hpq) (hrep₁ p hp)
    have hr₀ := difference_trans ha (difference_symm ha (hrep₂ p hp)) hpr
    exact difference_trans hb (hf₁.1 _ _ hq (hv₁ p hp) hq₀)
      (difference_trans hb (hsame p hp) (hf₂.1 _ _ (hv₂ p hp) hr hr₀))
  have hFormula (p q r) (k : κ) (hp : p.2 ∈ W p.1) (hq : q.2 ∈ V₁ q.1) (hr : r.2 ∈ V₂ r.1)
      (hpq : AtlasSame O φ p q) (hpr : AtlasSame O φ p r) (hk : AtlasInChart O' (f₁ q) k) :
      L B₁ p q k * K p.1 p.2 = L B₂ p r k := by
    have hkr := (difference_rep hb (hCommon hp hq hr hpq hpr) hk).1
    have hB₁ := hTr V₁ f₁ B₁ ht₁ (hrep₁ p hp) hpq (hv₁ p hp) hq (hj₁ p hp) hk
    have hB₂ := hTr V₂ f₂ B₂ ht₂ (hrep₂ p hp) hpr (hv₂ p hp) hr (hj₂ p hp) hkr
    have hCoord := (difference_rep hb (hsame p hp) (hj₁ p hp)).2
    rw [hB₁,hB₂,← hCoord,mul_assoc,hK₀ p hp]
  refine ⟨K,?_,?_,?_,hFormula⟩
  · intro i a b y hy
    let p := (i,y)
    let q := p₁ p hy
    let r := p₂ p hy
    let k := j p hy
    let q' := fun u => (q.1,φ i q.1 u)
    let r' := fun u => (r.1,φ i r.1 u)
    have hq₀ : q' y = q := Prod.ext rfl (hrep₁ p hy).2
    have hr₀ : r' y = r := Prod.ext rfl (hrep₂ p hy).2
    have hD₁ : ∀ᶠ u in 𝓝 y, u ∈ O i q.1 := (ha.2.1 i q.1).1.mem_nhds (hrep₁ p hy).1
    have hD₂ : ∀ᶠ u in 𝓝 y, u ∈ O i r.1 := (ha.2.1 i r.1).1.mem_nhds (hrep₂ p hy).1
    have hφ₁ := (ha.2.2.2.1 i q.1 y (hrep₁ p hy).1).differentiableAt hD₁
    have hφ₂ := (ha.2.2.2.1 i r.1 y (hrep₂ p hy).1).differentiableAt hD₂
    obtain ⟨kq,hkq⟩ := hf₁.2 q (hv₁ p hy)
    obtain ⟨kr,hkr⟩ := hf₂.2 r (hv₂ p hy)
    have hJ₁ := (hChart _ κ 5 U' O' φ' (fun u => f₁ (q.1,u)) q.2 k kq hb hkq (hj₁ p hy)).1.1
    have hJ₂ := (hChart _ κ 5 U' O' φ' (fun u => f₂ (r.1,u)) r.2 k kr hb hkr (hj₂ p hy)).1.1
    have hN₁ := (show ∀ᶠ u in 𝓝 q.2, u ∈ V₁ q.1 from
      (hV₁.1 q.1).1.mem_nhds (hv₁ p hy)).and hJ₁
    have hN₂ := (show ∀ᶠ u in 𝓝 r.2, u ∈ V₂ r.1 from
      (hV₂.1 r.1).1.mem_nhds (hv₂ p hy)).and hJ₂
    have hqB (s t : Fin 6) : DifferentiableAt ℂ (fun u => B₁ (q' u).1 k (q' u).2 s t) y := by
      have h := (hd₁ q.1 k s t q.2 ⟨hv₁ p hy,hj₁ p hy⟩).differentiableAt hN₁
      have h0 : φ i q.1 y = q.2 := (hrep₁ p hy).2
      rw [← h0] at h
      exact h.comp y hφ₁
    have hrB (s t : Fin 6) : DifferentiableAt ℂ (fun u => B₂ (r' u).1 k (r' u).2 s t) y := by
      have h := (hd₂ r.1 k s t r.2 ⟨hv₂ p hy,hj₂ p hy⟩).differentiableAt hN₂
      have h0 : φ i r.1 y = r.2 := (hrep₂ p hy).2
      rw [← h0] at h
      exact h.comp y hφ₂
    have hl₁ (s t : Fin 6) : DifferentiableAt ℂ (fun u => L B₁ (i,u) (q' u) k s t) y :=
      difference_entries_mul hqB (fun s' t' => (hG.1 i q.1 s' t' y (hrep₁ p hy).1).differentiableAt hD₁) s t
    have hl₂ (s t : Fin 6) : DifferentiableAt ℂ (fun u => L B₂ (i,u) (r' u) k s t) y :=
      difference_entries_mul hrB (fun s' t' => (hG.1 i r.1 s' t' y (hrep₂ p hy).1).differentiableAt hD₂) s t
    have hdu : (L B₁ (i,y) (q' y) k).det ≠ 0 := by
      rw [hq₀]
      exact (hdet (hrep₁ p hy) (hv₁ p hy) (hj₁ p hy)).ne_zero
    have hInvD := hInv _ (Fin 6) (fun u => L B₁ (i,u) (q' u) k) y hl₁ hdu
    have hLocal : ∀ᶠ u in 𝓝 y, K i u = (L B₁ (i,u) (q' u) k)⁻¹ * L B₂ (i,u) (r' u) k := by
      have hWn : ∀ᶠ u in 𝓝 y, u ∈ W i := (hW i).1.mem_nhds hy
      have ht₁' : Tendsto (φ i q.1) (𝓝 y) (𝓝 q.2) :=
        (congrArg (fun v => 𝓝 v) (hrep₁ p hy).2) ▸ hφ₁.continuousAt.tendsto
      have ht₂' : Tendsto (φ i r.1) (𝓝 y) (𝓝 r.2) :=
        (congrArg (fun v => 𝓝 v) (hrep₂ p hy).2) ▸ hφ₂.continuousAt.tendsto
      filter_upwards [hWn,hD₁,hD₂,ht₁'.eventually hN₁,ht₂'.eventually hN₂] with u hu ho₁ ho₂ hn₁ hn₂
      have hs₁ : AtlasSame O φ (i,u) (q' u) := ⟨ho₁,rfl⟩
      have hs₂ : AtlasSame O φ (i,u) (r' u) := ⟨ho₂,rfl⟩
      have hE := hFormula (i,u) (q' u) (r' u) k hu hn₁.1 hn₂.1 hs₁ hs₂ hn₁.2
      rw [← hE,Matrix.nonsing_inv_mul_cancel_left _ _ (hdet hs₁ hn₁.1 hn₁.2)]
    exact ((difference_entries_mul hInvD hl₂ a b).congr_of_eventuallyEq
      (hLocal.mono fun u h => congrArg (fun M : DiffMat => M a b) h)).differentiableWithinAt
  · intro i k y hO hy hz
    let p := (i,y)
    let s := (k,φ i k y)
    let q := p₁ s hz
    let r := p₂ s hz
    let l := j s hz
    have hpS : AtlasSame O φ p s := ⟨hO,rfl⟩
    have hQ := difference_cocycle hG hpS (hrep₁ s hz)
    have hR := difference_cocycle hG hpS (hrep₂ s hz)
    have hqL : L B₁ s q l * src p s = L B₁ p q l := by
      dsimp only [L,src]
      rw [mul_assoc,hQ]
    have hrL : L B₂ s r l * src p s = L B₂ p r l := by
      dsimp only [L,src]
      rw [mul_assoc,hR]
    have hEq := hFormula p q r l hy (hv₁ s hz) (hv₂ s hz)
      (difference_trans ha hpS (hrep₁ s hz)) (difference_trans ha hpS (hrep₂ s hz)) (hj₁ s hz)
    have hU := (Matrix.isUnit_iff_isUnit_det _).2 (hdet (hrep₁ s hz) (hv₁ s hz) (hj₁ s hz))
    change K s.1 s.2 * src p s = src p s * K p.1 p.2
    apply hU.mul_left_cancel
    rw [← mul_assoc,hK₀ s hz,hrL,← mul_assoc,hqL,hEq]
  · intro i y hy
    let p := (i,y)
    let q := p₁ p hy
    let r := p₂ p hy
    let k := j p hy
    let w := atlasCoord φ' (f₁ q) k
    have hsrc {v : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p v) :
        difference_carries (src p v) (I i y) (Y i y) (T i y) (I v.1 v.2) (Y v.1 v.2) (T v.1 v.2) := by
      have hpU := (hW i).2 hy
      have hvU := (ha.2.1 _ _).2 (difference_symm ha h).1
      have he : φ i v.1 y = v.2 := h.2
      have hI := hD.2.2.2.1.2 i v.1 y h.1 hpU (by rw [he]; exact hvU)
      obtain ⟨a,c,hc,ht,hY⟩ := hD.2.2.2.2.1.2.2 i v.1 y h.1
      rw [he] at hI ht hY
      exact ⟨hI.symm,⟨c,hc,ht⟩,⟨a,hY⟩⟩
    have hOrg₁ : difference_carries (B₁ q.1 k q.2) (I q.1 q.2) (Y q.1 q.2) (T q.1 q.2)
        (I' k w) (Y' k w) (T' k w) := (hb₁ q.1 k q.2 (hv₁ p hy) (hj₁ p hy)).2.2
    have hOrg₂ : difference_carries (B₂ r.1 k r.2) (I r.1 r.2) (Y r.1 r.2) (T r.1 r.2)
        (I' k w) (Y' k w) (T' k w) := by
      have hw : w = atlasCoord φ' (f₂ r) k := (difference_rep hb (hsame p hy) (hj₁ p hy)).2
      unfold difference_carries
      rw [hw]
      exact (hb₂ r.1 k r.2 (hv₂ p hy) (hj₂ p hy)).2.2
    exact difference_carries_cancel (hK₀ p hy) (hdet (hrep₁ p hy) (hv₁ p hy) (hj₁ p hy))
      (difference_carries_comp (hsrc (hrep₁ p hy)) hOrg₁)
      (difference_carries_comp (hsrc (hrep₂ p hy)) hOrg₂)

end ProjectiveTwistorEinsteinGerms.Cards
