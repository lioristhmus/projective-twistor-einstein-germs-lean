module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_geometry_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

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
private lemma h4c1_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩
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


private theorem geom_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → E} {q : E} (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g (f q))
    (h : (g ∘ f) =ᶠ[𝓝 q] id) : Function.LeftInverse (fderiv ℂ g (f q)) (fderiv ℂ f q) := by
  intro v
  have he : (fderiv ℂ g (f q)).comp (fderiv ℂ f q) = ContinuousLinearMap.id ℂ E :=
    (hg.hasFDerivAt.comp q hf.hasFDerivAt).unique ((hasFDerivAt_id q).congr_of_eventuallyEq h)
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 1500000 in
theorem S_h_1_native_sky_geometry_v1_v1 : T_h_1_native_sky_geometry_v1 := by
  intro V O φ α Q Y x r K hAt hcov hnear hchart hY
  have inj (a b : Bool) (q : ℂ × ℂ) (c d : Bool) (w : ℂ × ℂ)
      (he : AtlasSame O φ (Q x a b q) (Q x c d w)) : P1P1Same a b q c d w := by
    obtain ⟨i,hi⟩ := hcov c d w
    have hi' : AtlasSame O φ (Q x a b q) (i,atlasCoord φ (Q x c d w) i) :=
      h4c1_atlas_same_trans hAt he ⟨hi,rfl⟩
    have hc : atlasCoord φ (Q x a b q) i = atlasCoord φ (Q x c d w) i := hi'.2
    obtain ⟨u,hu,he1,hy⟩ := hchart.self_of_nhds a b q i hi'.1
    obtain ⟨v,hv,he2,hy'⟩ := hchart.self_of_nhds c d w i hi
    have hev : u = v := (hY i).1 hu hv (hy.symm.trans (hc.trans hy'))
    subst v
    exact h4c1_p1p1Same_trans he1 (h4c1_p1p1Same_symm he2)
  let D := ℂ × ℂ
  let E := MPt × D
  suffices h : ∀ (a b : Bool) (z : D) (i : K5Chart), AtlasInChart O (Q x a b z) i →
      Function.Injective (fderiv ℂ (fun v => atlasCoord φ (Q x a b v) i) z) ∧
      (∀ u, α i (atlasCoord φ (Q x a b z) i)
        (fderiv ℂ (fun v => atlasCoord φ (Q x a b v) i) z u) = 0) ∧
      Function.Surjective (fderiv ℂ (fun y : E => atlasCoord φ (Q y.1 a b y.2) i) (x,z)) from
    ⟨⟨inj,fun a b z i hi => (h a b z i hi).1⟩,
      fun a b z i hi => (h a b z i hi).2.1,fun a b z i hi => (h a b z i hi).2.2⟩
  intro a b z i hi
  obtain ⟨w,hw,hSame,he⟩ := hchart.self_of_nhds a b z i hi
  let f := p1p1Coord (a,b) (i.2,i.1)
  let g := p1p1Coord (i.2,i.1) (a,b)
  obtain ⟨hfz,hf,hf'⟩ := qrChange a b i z w hSame
  obtain ⟨hgw,hg,hg'⟩ := qrChange i.2 i.1 (b,a) w z (h4c1_p1p1Same_symm hSame)
  change f z = w at hfz
  change g w = z at hgw
  have hgf : (g ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [hf'] with u hu
    exact (qrChange i.2 i.1 (b,a) (f u) u (h4c1_p1p1Same_symm hu)).1
  have hfg : (f ∘ g) =ᶠ[𝓝 w] id := by
    filter_upwards [hg'] with u hu
    exact (qrChange a b i (g u) u (h4c1_p1p1Same_symm hu)).1
  have hfi : Function.Injective (fderiv ℂ f z) :=
    (geom_left (f := f) (g := g) hf.differentiableAt
      (by rw [hfz]; exact hg.differentiableAt) hgf).injective
  let F : E → E := fun t => (t.1,f t.2)
  let G : E → E := fun t => (t.1,g t.2)
  have hz : F (x,z) = (x,w) := Prod.ext rfl hfz
  have hG : DifferentiableAt ℂ G (x,w) :=
    differentiableAt_fst.prodMk (hg.differentiableAt.comp (f := Prod.snd) (g := g) (x,w) differentiableAt_snd)
  have hF : DifferentiableAt ℂ F (x,z) :=
    differentiableAt_fst.prodMk (hf.differentiableAt.comp (f := Prod.snd) (g := f) (x,z) differentiableAt_snd)
  have hFs : Function.Surjective (fderiv ℂ F (x,z)) := by
    have heG : G (x,w) = (x,z) := Prod.ext rfl hgw
    have hi' : (F ∘ G) =ᶠ[𝓝 (x,w)] id := by
      filter_upwards [continuousAt_snd.eventually hfg] with u hu
      exact Prod.ext rfl hu
    have h := geom_left (f := G) (g := F) hG (by rw [heG]; exact hF) hi'
    rw [heG] at h
    exact h.surjective
  have hEq : (fun t : E => atlasCoord φ (Q t.1 a b t.2) i) =ᶠ[𝓝 (x,z)]
      ((fun t : E => Y i t.1 t.2) ∘ F) := by
    filter_upwards [hnear a b z i hi,continuousAt_fst.eventually hchart] with t ht ht'
    obtain ⟨u,_,hu,hy⟩ := ht' a b t.2 i ht
    exact hy.trans (congrArg (Y i t.1) (qrChange a b i _ u hu).1.symm)
  have hEq' : (fun v => atlasCoord φ (Q x a b v) i) =ᶠ[𝓝 z] ((Y i x) ∘ f) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hEq
  obtain ⟨hd,hd',hind,hsur,hleg⟩ := (hY i).2 w hw
  have hg1 : DifferentiableAt ℂ (Y i x) (f z) := by rw [hfz]; exact hd
  have hg2 : DifferentiableAt ℂ (fun t : E => Y i t.1 t.2) (F (x,z)) := by rw [hz]; exact hd'
  rw [hEq'.fderiv_eq,hEq.fderiv_eq,fderiv_comp z hg1 hf.differentiableAt,
    fderiv_comp (x,z) hg2 hF,hz,hfz,he]
  exact ⟨hind.comp hfi,fun u => hleg _,hsur.comp hFs⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
