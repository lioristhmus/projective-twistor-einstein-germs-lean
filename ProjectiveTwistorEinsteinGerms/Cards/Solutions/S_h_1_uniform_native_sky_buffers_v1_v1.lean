module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_native_sky_buffers_v1
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical



private lemma h1_buf_graph {A E : Type} [TopologicalSpace A] [TopologicalSpace E]
    {p : E} {B : E → A} {x y : E → P9Pt} {F : A → P9Pt → P9Pt} {U : Set P9Pt}
    (hB : ContinuousAt B p) (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hF : x p ∈ closure U → ContinuousAt (fun s : A × P9Pt => F s.1 s.2) (B p,x p))
    (h : ∃ᶠ s in 𝓝 p, x s ∈ closure U ∧ F (B s) (x s) = y s) :
    x p ∈ closure U ∧ F (B p) (x p) = y p := by
  have hu : x p ∈ closure U := by
    by_contra hn
    obtain ⟨s,⟨hs,_⟩,hs'⟩ := (h.and_eventually (hx.eventually
      (isClosed_closure.isOpen_compl.eventually_mem hn))).exists
    exact hs' hs
  refine ⟨hu,?_⟩
  have hf : ContinuousAt (fun s => F (B s) (x s)) p := (hF hu).comp (f := fun s => (B s,x s)) (x := p) (hB.prodMk hx)
  by_contra hne
  have he : ∀ᶠ s in 𝓝 p, F (B s) (x s) ≠ y s :=
    (hf.prodMk hy).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem hne)
  obtain ⟨s,⟨_,hs⟩,hs'⟩ := (h.and_eventually he).exists
  exact hs' hs
private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h4c1_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q' = p1p1Coord σ τ q := by
  have h1 : (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ q'.1 = (p1p1Coord σ τ q).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q'.2 = (p1p1Coord σ τ q).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩
private lemma au_closed (a b : Bool) : IsClosed {p : ℂ × ℂ | P1Same a p.1 b p.2} := by
  by_cases h : a = b
  · simpa only [P1Same, h, ne_eq, not_true_eq_false, false_and, true_and, or_false] using
      (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)) continuous_snd)
  have he : {p : ℂ × ℂ | P1Same a p.1 b p.2} = {p : ℂ × ℂ | p.1 * p.2 = 1} := by
    ext p
    change P1Same a p.1 b p.2 ↔ p.1 * p.2 = 1
    constructor
    · rintro (⟨hh,_⟩|⟨_,hn,hp⟩)
      · exact (h hh).elim
      · rw [hp, mul_inv_cancel₀ hn]
    · intro hp
      have hn : p.1 ≠ 0 := fun e => by rw [e,zero_mul] at hp; exact zero_ne_one hp
      exact Or.inr ⟨h, hn, (mul_left_cancel₀ hn (hp.trans (mul_inv_cancel₀ hn).symm))⟩
  rw [he]
  exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

private lemma au_extend (i j : K5Chart) (q q' : ℂ × ℂ) {r : ℝ}
    (hq' : q' ∈ ball 0 r) (hs : P1P1Same i.2 i.1 q j.2 j.1 q') :
    ∀ᶠ z in 𝓝 q, ∃ w ∈ ball (0 : ℂ × ℂ) r, P1P1Same i.2 i.1 z j.2 j.1 w := by
  obtain ⟨h1,h2,rfl⟩ := h4c1_p1p1Same_eq_coord (σ := (i.2,i.1)) (τ := (j.2,j.1)) hs
  have h0 {a b : Bool} {f : (ℂ × ℂ) → ℂ} (hf : ContinuousAt f q) (hn : a ≠ b → f q ≠ 0) :
      ContinuousAt (fun z => p1FactorCoord a b (f z)) q ∧
        (∀ᶠ z in 𝓝 q, a ≠ b → f z ≠ 0) := by
    by_cases e : a = b
    · simpa [p1FactorCoord,e] using hf
    · refine ⟨by simp [p1FactorCoord,e]; exact hf.inv₀ (hn e), ?_⟩
      filter_upwards [hf.eventually (isClosed_singleton.isOpen_compl.eventually_mem (show f q ∈ ({0} : Set ℂ)ᶜ from hn e))] with z hz
      exact fun _ => hz
  obtain ⟨hc1,he1⟩ := h0 continuousAt_fst h1
  obtain ⟨hc2,he2⟩ := h0 continuousAt_snd h2
  have hc : ContinuousAt (p1p1Coord (i.2,i.1) (j.2,j.1)) q := hc1.prodMk hc2
  filter_upwards [he1,he2,hc.eventually (isOpen_ball.eventually_mem hq')] with z h h' hq
  exact ⟨_,hq,h4c1_p1p1Same_coord (i.2,i.1) (j.2,j.1) z h h'⟩

set_option maxHeartbeats 1200000 in
theorem S_h_1_uniform_native_sky_buffers_v1_v1 : T_h_1_uniform_native_sky_buffers_v1 := by
  intro A _ M K V U Y L φ I hM hK ho hkv hY hφ hcomp hrev
  classical
  let Q := ℂ × ℂ
  let E := A × (Q × Q)
  let Test (i j : K5Chart) : Set E := {t |
    (t.1,t.2.1) ∈ U i ∧ (P1P1Same i.2 i.1 t.2.1 j.2 j.1 t.2.2 →
      Y i t.1 t.2.1 ∈ L i j ∧ φ i j t.1 (Y i t.1 t.2.1) = Y j t.1 t.2.2)}
  have core (i j : K5Chart) : M ×ˢ (I ×ˢ I) ⊆ interior (Test i j) := by
    rintro ⟨s,q,q'⟩ ⟨hs,hq,hq'⟩
    rw [mem_interior_iff_mem_nhds]
    have hm : ∀ᶠ t : E in 𝓝 (s,q,q'), (t.1,t.2.1) ∈ U i :=
      by
        have hi : (s,q) ∈ U i := (hY i).2.1 ⟨hs,hq⟩
        have hf : ContinuousAt (fun t : E => (t.1,t.2.1)) (s,q,q') :=
          (continuous_fst.prodMk continuous_snd.fst).continuousAt
        exact hf.preimage_mem_nhds ((hY i).1.mem_nhds hi)
    by_cases he : P1P1Same i.2 i.1 q j.2 j.1 q'
    · exact hm.and (hcomp i j s hs q hq q' hq' he)
    · have hc : IsClosed {t : E | P1P1Same i.2 i.1 t.2.1 j.2 j.1 t.2.2} :=
        ((au_closed i.2 j.2).preimage
          (show Continuous (fun t : E => (t.2.1.1,t.2.2.1)) from
           continuous_snd.fst.fst.prodMk continuous_snd.snd.fst)).inter
          ((au_closed i.1 j.1).preimage
          (show Continuous (fun t : E => (t.2.1.2,t.2.2.2)) from
           continuous_snd.fst.snd.prodMk continuous_snd.snd.snd))
      have hnon : ∀ᶠ t : E in 𝓝 (s,q,q'), ¬ P1P1Same i.2 i.1 t.2.1 j.2 j.1 t.2.2 :=
        hc.isOpen_compl.eventually_mem he
      exact (hm.and hnon).mono fun _ h => ⟨h.1,fun he' => (h.2 he').elim⟩
  have hI : IsCompact I := isCompact_closedBall _ _
  let good := ⋂ i, ⋂ j, interior (Test i j)
  have hg : IsOpen good := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_interior
  have hg' : M ×ˢ (I ×ˢ I) ⊆ good := fun _ h =>
    mem_iInter.mpr fun i => mem_iInter.mpr fun j => core i j h
  obtain ⟨B,H,hBo,hHo,hB,hH,hBH⟩ := generalized_tube_lemma hM (hI.prod hI) hg hg'
  obtain ⟨H₁,H₂,ho₁,ho₂,h₁,h₂,hHH⟩ := generalized_tube_lemma hI hI hHo hH
  obtain ⟨d,hd,hsub⟩ := hI.exists_cthickening_subset_open (ho₁.inter ho₂) (subset_inter h₁ h₂)
  let r := d+1
  have hr : 1 < r := lt_add_of_pos_left _ hd
  have hb : closedBall (0 : Q) r ⊆ H₁ ∩ H₂ := by
    rw [show closedBall (0 : Q) r = cthickening d I from
      (cthickening_closedBall hd.le zero_le_one (0 : Q)).symm]
    exact hsub
  have hbtest (i j : K5Chart) (s : A) (hs : s ∈ B) (q q' : Q)
      (hq : q ∈ closedBall 0 r) (hq' : q' ∈ closedBall 0 r) : (s,q,q') ∈ Test i j := by
    have h : (s,q,q') ∈ good := hBH ⟨hs,hHH ⟨(hb hq).1,(hb hq').2⟩⟩
    exact interior_subset (mem_iInter.mp (mem_iInter.mp h i) j)
  let F := (A × Q) × P9Pt
  let Rev (i j : K5Chart) : Set F :=
    {t | Y i t.1.1 t.1.2 ∈ closure (L i j) → φ i j t.1.1 (Y i t.1.1 t.1.2) = t.2 →
      ∃ q' ∈ ball (0 : Q) r, P1P1Same i.2 i.1 t.1.2 j.2 j.1 q'}
  have rev (i j : K5Chart) : (M ×ˢ I) ×ˢ K ⊆ interior (Rev i j) := by
    rintro ⟨⟨s,q⟩,y⟩ ⟨⟨hs,hq⟩,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_contra hn
    have hneg : ∃ᶠ t : F in 𝓝 ((s,q),y), t ∉ Rev i j := by
      exact fun h => hn (h.mono fun _ ht => Classical.byContradiction ht)
    have hfreq : ∃ᶠ t : F in 𝓝 ((s,q),y),
        Y i t.1.1 t.1.2 ∈ closure (L i j) ∧ φ i j t.1.1 (Y i t.1.1 t.1.2) = t.2 :=
      hneg.mono fun _ h => ⟨Classical.byContradiction fun e => h fun a _ => (e a).elim,
        Classical.byContradiction fun e => h fun _ b => (e b).elim⟩
    obtain ⟨hc,he⟩ := h1_buf_graph (p := ((s,q),y)) (B := fun t : F => t.1.1)
      (x := fun t : F => Y i t.1.1 t.1.2) (y := Prod.snd)
      (F := φ i j) (U := L i j) continuous_fst.fst.continuousAt
      (((hY i).2.2 s hs q hq).2.comp (f := fun t : F => t.1) (g := fun t : A × Q => Y i t.1 t.2) (x := ((s,q),y)) continuousAt_fst)
      continuousAt_snd (hφ i j s hs (Y i s q)) hfreq
    have hK' : φ i j s (Y i s q) ∈ K := by change φ i j s (Y i s q) = y at he; rwa [he]
    obtain ⟨w,hw,hes⟩ := hrev i j s hs q hq hc hK'
    have hev : ∀ᶠ t : F in 𝓝 ((s,q),y),
        ∃ w ∈ ball (0 : Q) r, P1P1Same i.2 i.1 t.1.2 j.2 j.1 w :=
      (show ContinuousAt (fun t : F => t.1.2) ((s,q),y) from continuous_fst.snd.continuousAt).eventually
        (au_extend i j q w (closedBall_subset_ball hr hw) hes)
    exact hn (hev.mono fun _ h _ _ => h)
  let valid := ⋂ i, ⋂ j, interior (Rev i j)
  have hv : IsOpen valid := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_interior
  have hv' : (M ×ˢ I) ×ˢ K ⊆ valid := fun _ h =>
    mem_iInter.mpr fun i => mem_iInter.mpr fun j => rev i j h
  obtain ⟨B',V₁,hB'o,hVo,hB',hV,hBV⟩ := generalized_tube_lemma (hM.prod hI) hK hv hv'
  let V' := V₁ ∩ V
  have hVo' : IsOpen V' := hVo.inter ho
  have hKV : K ⊆ V' := subset_inter hV hkv
  let S := B' ∩ ⋂ i, interior {t : A × Q | Y i t.1 t.2 ∈ V'}
  have hS : IsOpen S := hB'o.inter (isOpen_iInter_of_finite fun _ => isOpen_interior)
  have hSI : M ×ˢ I ⊆ S := by
    rintro ⟨s,q⟩ ⟨hs,hq⟩
    refine ⟨hB' ⟨hs,hq⟩, mem_iInter.mpr fun i => ?_⟩
    rw [mem_interior_iff_mem_nhds]
    exact ((hY i).2.2 s hs q hq).2.preimage_mem_nhds
      (hVo'.mem_nhds (hKV ((hY i).2.2 s hs q hq).1))
  obtain ⟨W,D,hWo,_,hW,hD,hWD⟩ := generalized_tube_lemma hM hI hS hSI
  refine ⟨B ∩ W,V',r,hBo.inter hWo,subset_inter hB hW,hVo',hKV,inter_subset_right,hr,?_⟩
  intro s hs i
  have hs' (q : Q) (hq : q ∈ I) : (s,q) ∈ S := hWD ⟨hs.2,hD hq⟩
  refine ⟨fun q hq => (hbtest i i s hs.1 q q hq hq).1,
    fun q hq => (interior_subset (mem_iInter.mp (hs' q hq).2 i) : (s,q) ∈ {t : A × Q | Y i t.1 t.2 ∈ V'}),
    fun j q hq q' hq' => (hbtest i j s hs.1 q q' (ball_subset_closedBall hq) (ball_subset_closedBall hq')).2,?_⟩
  intro j q hq hy hvj
  have h : ((s,q),φ i j s (Y i s q)) ∈ valid := hBV ⟨(hs' q hq).1,hvj.1⟩
  exact (interior_subset (mem_iInter.mp (mem_iInter.mp h i) j) :
    ((s,q),φ i j s (Y i s q)) ∈ Rev i j) (subset_closure hy) rfl

end ProjectiveTwistorEinsteinGerms.Cards
end
