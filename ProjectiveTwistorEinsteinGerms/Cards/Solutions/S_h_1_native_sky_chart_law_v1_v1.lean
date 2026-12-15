module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_chart_law_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

private lemma h4c1_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' w := by
  have h1 : ∀ (a : Bool) (ζ : ℂ), ∃ (a' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same a ζ a' ξ := fun a ζ => by
    by_cases h : ‖ζ‖ ≤ 1
    · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h
      have hne : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
      refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
      rw [norm_inv, inv_le_one_iff₀]; exact Or.inr h.le
  obtain ⟨ab1', w1, hw1, hs1⟩ := h1 ab1 z.1
  obtain ⟨ab2', w2, hw2, hs2⟩ := h1 ab2 z.2
  exact ⟨ab1', ab2', (w1, w2), hw1, hw2, hs1, hs2⟩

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


private lemma h4c1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩


private lemma h4c1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {u1 u2 u3 : Bool} {x1 x2 x3 : ℂ},
      P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := by
    intro u1 u2 u3 x1 x2 x3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hx1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hx1, rfl⟩
      · have heq : u1 = u3 := by cases u1 <;> cases u2 <;> cases u3 <;> simp_all
        exact Or.inl ⟨heq, (inv_inv x1).symm⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩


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
private lemma qrChange (a b : Bool) (i : K5Chart) (q w : ℂ × ℂ)
    (h : P1P1Same a b q i.2 i.1 w) :
    let f := p1p1Coord (a,b) (i.2,i.1)
    f q = w ∧ AnalyticAt ℂ f q ∧ ∀ᶠ z in 𝓝 q, P1P1Same a b z i.2 i.1 (f z) := by
  obtain ⟨h1,h2,he⟩ := h4c1_p1p1Same_eq_coord (σ := (a,b)) (τ := (i.2,i.1)) h
  have h0 {c d : Bool} {f : (ℂ × ℂ) → ℂ} (hf : AnalyticAt ℂ f q) (hn : c ≠ d → f q ≠ 0) :
      AnalyticAt ℂ (fun z => p1FactorCoord c d (f z)) q ∧
        (∀ᶠ z in 𝓝 q, c ≠ d → f z ≠ 0) := by
    by_cases e : c = d
    · simpa [p1FactorCoord,e] using hf
    · refine ⟨by simp [p1FactorCoord,e]; exact hf.inv (hn e), ?_⟩
      filter_upwards [hf.continuousAt.eventually
        (isClosed_singleton.isOpen_compl.eventually_mem (show f q ∈ ({0} : Set ℂ)ᶜ from hn e))] with z hz
      exact fun _ => hz
  obtain ⟨hc1,he1⟩ := h0 analyticAt_fst h1
  obtain ⟨hc2,he2⟩ := h0 analyticAt_snd h2
  refine ⟨he.symm,hc1.prod hc2,?_⟩
  filter_upwards [he1,he2] with z hz hz'
  exact h4c1_p1p1Same_coord (a,b) (i.2,i.1) z hz hz'

set_option maxHeartbeats 1300000 in
theorem S_h_1_native_sky_chart_law_v1_v1 : T_h_1_native_sky_chart_law_v1 := by
  intro A _ _ W V r Y L φ I J O hW hV hr hY
  classical
  have hIJ : I ⊆ J := closedBall_subset_ball hr
  have bounded (a b : Bool) (q : ℂ × ℂ) :
      ∃ (i : K5Chart) (w : ℂ × ℂ), w ∈ I ∧ P1P1Same a b q i.2 i.1 w := by
    obtain ⟨c,d,w,h1,h2,he⟩ := h4c1_p1p1_unit_rep a b q
    exact ⟨(d,c),w,by
      change w ∈ closedBall 0 1
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le h1 h2, he⟩
  choose i w hw hSame using bounded
  let Q (p : A) (x : MPt) (a b : Bool) (q : ℂ × ℂ) :=
    (i a b q,Y (i a b q) (p,x) (w a b q))
  have hlink {s : A × MPt} (hs : s ∈ W) (a b : Bool) (q : ℂ × ℂ)
      (j : K5Chart) (u : ℂ × ℂ) (hu : u ∈ J) (he : P1P1Same a b q j.2 j.1 u) :
      Y (i a b q) s (w a b q) ∈ L (i a b q) j ∧
      φ s.1 (i a b q) j (Y (i a b q) s (w a b q)) = Y j s u :=
    (hY s hs _).2.2.1 j _ (hIJ (hw a b q)) u hu
      (h4c1_p1p1Same_trans (h4c1_p1p1Same_symm (hSame a b q)) he)
  have hiff {s : A × MPt} (hs : s ∈ W) (a b : Bool) (q : ℂ × ℂ) (j : K5Chart) :
      AtlasInChart (O s.1) (Q s.1 s.2 a b q) j ↔
      ∃ u ∈ J, P1P1Same a b q j.2 j.1 u ∧ Y j s u ∈ V := by
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := (hY s hs (i a b q)).2.2.2 j _ (hw a b q) h.2.1 h.2.2
      have h' := h4c1_p1p1Same_trans (hSame a b q) he
      exact ⟨u,hu,h',by rw [← (hlink hs a b q j u hu h').2]; exact h.2.2⟩
    · rintro ⟨u,hu,he,hy⟩
      have h := hlink hs a b q j u hu he
      exact ⟨(hY s hs _).2.1 _ (hw a b q), h.1,by rw [h.2]; exact hy⟩
  have hcoord {s : A × MPt} (hs : s ∈ W) (a b : Bool) (q : ℂ × ℂ) (j : K5Chart)
      (u : ℂ × ℂ) (he : P1P1Same a b q j.2 j.1 u)
      (h : AtlasInChart (O s.1) (Q s.1 s.2 a b q) j) :
      u ∈ J ∧ Y j s u ∈ V ∧ atlasCoord (φ s.1) (Q s.1 s.2 a b q) j = Y j s u := by
    obtain ⟨v,hv,hv',hy⟩ := (hiff hs a b q j).mp h
    have huv : u = v := (qrChange a b j q u he).1.symm.trans (qrChange a b j q v hv').1
    subst v
    exact ⟨hv,hy,(hlink hs a b q j u hv he).2⟩
  refine ⟨Q,?_,?_⟩
  · intro s hs
    refine ⟨?_,fun a b q => ⟨(hY s hs _).2.1 _ (hw a b q),_,hw a b q,hSame a b q,rfl⟩,hiff hs,hcoord hs⟩
    intro a b q c d z hz
    have h := h4c1_p1p1Same_trans hz (hSame c d z)
    have hv := (hY s hs (i c d z)).2.1 _ (hw c d z)
    exact ⟨(hiff hs a b q _).mpr ⟨_,hIJ (hw c d z),h,hv⟩,
      (hlink hs a b q _ _ (hIJ (hw c d z)) h).2⟩
  intro a b j D
  let E := (A × MPt) × (ℂ × ℂ)
  have hloc (t : E) (ht : t ∈ D) :
      D ∈ 𝓝 t ∧ AnalyticAt ℂ
        (fun z : E => atlasCoord (φ z.1.1) (Q z.1.1 z.1.2 a b z.2) j) t := by
    obtain ⟨u,hu,he,hy⟩ := (hiff ht.1 a b t.2 j).mp ht.2
    let f := p1p1Coord (a,b) (j.2,j.1)
    obtain ⟨hu',ha,hnear⟩ := qrChange a b j t.2 u he
    change f t.2 = u at hu'
    let g (z : E) := (z.1,f z.2)
    have hg : AnalyticAt ℂ g t := analyticAt_fst.prod (ha.comp analyticAt_snd)
    have hJ : f t.2 ∈ J := by rw [hu']; exact hu
    have hY' : Y j t.1 (f t.2) ∈ V := by rw [hu']; exact hy
    have han : AnalyticAt ℂ (fun z : E => Y j z.1 (f z.2)) t :=
      ((hY _ ht.1 j).1 _ hJ).comp (f := g) hg
    have heq : ∀ᶠ z : E in 𝓝 t, z ∈ D ∧
        Y j z.1 (f z.2) = atlasCoord (φ z.1.1) (Q z.1.1 z.1.2 a b z.2) j := by
      filter_upwards [continuousAt_fst.eventually (hW.eventually_mem ht.1),
        continuousAt_snd.eventually hnear,
        (show ContinuousAt (fun z : E => f z.2) t from (ha.comp (f := Prod.snd) analyticAt_snd).continuousAt).eventually
          (isOpen_ball.eventually_mem hJ), han.continuousAt.eventually (hV.eventually_mem hY')]
        with z hz hz' hzJ hzY
      have hi := (hiff hz a b z.2 j).mpr ⟨_,hzJ,hz',hzY⟩
      exact ⟨⟨hz,hi⟩,(hcoord hz a b z.2 j _ hz' hi).2.2.symm⟩
    exact ⟨heq.mono fun _ h => h.1,han.congr (heq.mono fun _ h => h.2)⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun t ht => (hloc t ht).1,fun t ht => (hloc t ht).2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
