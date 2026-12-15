module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_common_affine_torsor_from_fibre_germs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_calibrated_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_central_sky_core_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c1_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private lemma h4c1_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩
private lemma model_vector {z : P9Pt} (hz : CompactModelSky z) : ![0, 0, z 2, 0, z 4] = z := by
  have h0 := hz.1.1
  have h1 := hz.1.2.1
  have h3 := hz.1.2.2
  funext i
  fin_cases i <;> simp [h0, h1, h3]

private lemma germToCommonBall {A : Type} [TopologicalSpace A]
    {p : A} {z : P9Pt} {f g : A → P9Pt → ℂ}
    (h : ∀ᶠ t in 𝓝 (p,z), AnalyticAt ℂ (f t.1) t.2 ∧ AnalyticAt ℂ (g t.1) t.2)
    (he : ∀ᶠ p' in 𝓝 p, f p' =ᶠ[𝓝 z] g p') :
    ∀ᶠ t in 𝓝 (p,z), f t.1 t.2 = g t.1 t.2 := by
  obtain ⟨H,hH,W,hW,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [continuousAt_fst.preimage_mem_nhds (x := (p,z)) hH,
    continuousAt_snd.preimage_mem_nhds (x := (p,z)) (Metric.ball_mem_nhds z hr),
    (show ContinuousAt Prod.fst (p,z) from continuousAt_fst).eventually he] with u hu hu' heq
  have hf : AnalyticOnNhd ℂ (f u.1) (Metric.ball z r) :=
    fun v hv => (hsub (a := (u.1,v)) ⟨hu,hrW hv⟩).1
  have hg : AnalyticOnNhd ℂ (g u.1) (Metric.ball z r) :=
    fun v hv => (hsub (a := (u.1,v)) ⟨hu,hrW hv⟩).2
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hr) heq hu'

set_option maxHeartbeats 1200000 in
theorem S_h_1_common_affine_torsor_from_fibre_germs_v1_v1
    (hbuffer : T_h_1_uniform_calibrated_contact_atlas_v1)
    (hcore : T_9_7_stored_central_sky_core_v1) :
    T_h_1_common_affine_torsor_from_fibre_germs_v1 := by
  intro A _ M Ω V₀ D U O φ α c a G K hM hΩ hMΩ hne hV₀ hKV₀ hD hDdiag
    hfull hdom hφ hJ hG han hcal
  have hPoint (p : A) (hp : p ∈ Ω) (i j : K5Chart) (z y : P9Pt)
      (hz : z ∈ K) (hy : y ∈ K) :
      (z ∈ O p i j ∧ φ p i j z = y ↔
        P1P1Same i.2 i.1 (z 2,z 4) j.2 j.1 (y 2,y 4)) ∧
      (z ∈ O p i j → φ p i j z = y → CompactModelSkyOverlap i j z) := by
    obtain ⟨Λ,C,hC,hX,hc,hO,_,hm⟩ := hcal p hp
    obtain ⟨_,hU,_,hover⟩ := hcore Λ C hC hm
    have hAt := hC.1.1
    have hSky := hC.1.2.2.2.self_of_nhds
    have hv (k : K5Chart) (v : P9Pt) (hv' : CompactModelSky v) :
        AtlasSame C.O C.phi (C.Q 0 k.2 k.1 (v 2,v 4)) (k,v) := by
      have hvq := hm k (v 2,v 4) hv'.2.1 hv'.2.2
      exact ⟨hvq.1,hvq.2.trans (model_vector hv')⟩
    have he (ho : z ∈ O p i j) (e : φ p i j z = y) :
        AtlasSame C.O C.phi (i,z) (j,y) := by
      constructor
      · change z ∈ C.O i j
        rw [hO]
        exact ⟨⟨ho,hU i z hz⟩,show φ p i j z ∈ C.U j from e.symm ▸ hU j y hy⟩
      · change C.phi i j z = y
        rw [hX,e]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨ho,e⟩
      exact hSky.2.1.1 _ _ _ _ _ _
        (h4c1_atlas_same_trans hAt (hv i z hz) (h4c1_atlas_same_trans hAt
          (he ho e) (h4c1_atlas_same_symm hAt (hv j y hy))))
    · intro hs
      have h' := h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt (hv i z hz))
        (h4c1_atlas_same_trans hAt (hSky.1 _ _ _ _ _ _ hs) (hv j y hy))
      have h1 : z ∈ C.O i j := h'.1
      have h2 : C.phi i j z = y := h'.2
      rw [hO] at h1
      rw [hX] at h2
      exact ⟨h1.1.1,h2⟩
    · intro ho e
      have h' := he ho e
      exact hover i j z hz h'.1 (show C.phi i j z ∈ K from by rw [hX,e];exact hy)
  obtain ⟨b,hb⟩ := hne
  have hk : IsCompact K := by
    obtain ⟨Λ,C,hC,_,_,_,_,hm⟩ := hcal b (hMΩ hb)
    exact (hcore Λ C hC hm).1
  refine hbuffer M Ω K V₀ D U O φ α c a G hM hΩ hMΩ hk hV₀ hKV₀ hD hDdiag
    hfull hdom hφ (fun i j p hp => (han i j p hp).2.1.differentiableOn) ?_
  intro i j l m p hp z hz x hx y hy w hw h₁ e₁ h₂ e₂ h₃ e₃
  have hpo := hMΩ hp
  have h₁' := hdom i j p hpo h₁
  have h₂' := hdom j l p hpo h₂
  have h₃' := hdom i m p hpo h₃
  obtain ⟨h₄',e₄⟩ : z ∈ O p i l ∧ φ p i l z = y := by
    have h := (hfull p hpo).1.2.2.2.2.2.2.1 i j l z h₁' (by rw [e₁];exact h₂')
    exact ⟨h.1,h.2.symm.trans (by rw [e₁,e₂])⟩
  have hji := (hfull p hpo).1.2.2.2.2.1 i j h₁'
  have eji := (hfull p hpo).1.2.2.2.2.2.1 i j z h₁'
  rw [e₁] at hji eji
  have hj1 := (hPoint p hpo i j z x hz hx).2 h₁' e₁
  have hj2 := (hPoint p hpo j l x y hx hy).2 h₂' e₂
  have hj3 := (hPoint p hpo i m z w hz hw).2 h₃' e₃
  have hj4 := (hPoint p hpo i l z y hz hy).2 h₄' e₄
  have hjr := (hPoint p hpo j i x z hx hz).2 hji eji

  have hzx : ∀ t ∈ Ω, z ∈ O t i j ∧ φ t i j z = x :=
    fun t ht => (hPoint t ht i j z x hz hx).1.mpr ((hPoint p hpo i j z x hz hx).1.mp ⟨h₁',e₁⟩)
  have hxy : ∀ t ∈ Ω, x ∈ O t j l ∧ φ t j l x = y :=
    fun t ht => (hPoint t ht j l x y hx hy).1.mpr ((hPoint p hpo j l x y hx hy).1.mp ⟨h₂',e₂⟩)
  have hOp : ∀ᶠ s in 𝓝 (p,z), s.1 ∈ Ω ∧ s.2 ∈ D i j ∧ φ s.1 i j s.2 ∈ D j i ∧
      s.2 ∈ D i l ∧ s ∈ G i j l m ∧ φ s.1 i j s.2 ∈ D j l :=
    have hf := hφ i j p hpo z h₁
    (continuousAt_fst.eventually (hΩ.eventually_mem hpo)).and
      ((continuousAt_snd.eventually ((hD i j).eventually_mem (hJ _ _ _ hj1))).and
       ((hf.eventually ((hD j i).eventually_mem (by change φ p i j z ∈ _; rw [e₁];exact hJ _ _ _ hjr))).and
        ((continuousAt_snd.eventually ((hD i l).eventually_mem (hJ _ _ _ hj4))).and
         (((hG i j l m).1.eventually_mem ((hG i j l m).2 _ hp _ hj1 hj4 hj3)).and
          (hf.eventually ((hD j l).eventually_mem (by change φ p i j z ∈ _; rw [e₁];exact hJ _ _ _ hj2)))))))
  let g : A → P9Pt → ℂ := fun t v =>
    a t j l (φ t i j v) + (c t j l (φ t i j v))⁻¹ * a t i j v
  have hprop : ∀ᶠ t in 𝓝 (p,z), a t.1 i l t.2 = g t.1 t.2 := by
    refine germToCommonBall (f := fun t => a t i l) (g := g) ?_ ?_
    · filter_upwards [hOp] with s hs
      obtain ⟨hsΩ,hd,_,hl,_,hl'⟩ := hs
      have hA := han i j s.1 hsΩ
      have hB := han j l s.1 hsΩ
      have hInv : c s.1 j l (φ s.1 i j s.2) ≠ 0 := by
        obtain ⟨hsat,hsco⟩ := hfull _ hsΩ
        have hid := hdom j l _ hsΩ (subset_closure hl')
        have hrel := hsco.1.2.2 j l j _ hid (hsat.2.2.2.2.1 j l hid)
        rw [hsco.1.2.1 j _ ((hsat.2.1 j l).2 hid)] at hrel
        exact right_ne_zero_of_mul_eq_one hrel
      refine ⟨(han i l _ hsΩ).2.1 _ hl,?_⟩
      exact ((hB.2.1 _ hl').comp (hA.1 _ hd)).add
        ((((hB.2.2 _ hl').comp (hA.1 _ hd)).inv hInv).mul (hA.2.1 _ hd))
    · filter_upwards [hΩ.eventually_mem hpo] with t ht
      obtain ⟨Λ,C,hC,hX,hc,hO,ha,hm⟩ := hcal t ht
      have hcU := (hcore Λ C hC hm).2.1
      have hij : z ∈ C.O i j := by
        rw [hO]
        refine ⟨⟨(hzx t ht).1,hcU i z hz⟩,?_⟩
        change φ t i j z ∈ C.U j
        rw [(hzx t ht).2];exact hcU j x hx
      have hjl : x ∈ C.O j l := by
        rw [hO]
        refine ⟨⟨(hxy t ht).1,hcU j x hx⟩,?_⟩
        change φ t j l x ∈ C.U l
        rw [(hxy t ht).2];exact hcU l y hy
      have hcont := (hC.1.1.2.2.2.1 i j).continuousOn.continuousAt
        ((hC.1.1.2.1 i j).1.mem_nhds hij)
      have hh : C.phi i j z ∈ C.O j l := by rw [hX,(hzx t ht).2];exact hjl
      filter_upwards [((hC.1.1.2.1 i j).1.eventually_mem hij),
        hcont.eventually ((hC.1.1.2.1 j l).1.eventually_mem hh)] with v hv hv'
      have hvl := (hC.1.1.2.2.2.2.2.2.1 i j l _ hv hv').1
      change a t i l v = a t j l (φ t i j v) + (c t j l (φ t i j v))⁻¹ * a t i j v
      rw [← hX,← hc,ha i l hvl,ha j l hv',ha i j hv]
      exact hC.2.2.2.1.2.2 i j l _ hv hv'
  filter_upwards [hOp,hprop] with t ht he
  exact ⟨ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,he⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
