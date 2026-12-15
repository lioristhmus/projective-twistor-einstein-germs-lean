module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_native_sky_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_native_sky_buffers_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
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
    {p : A} {z : MPt} {f g : A → MPt → P9Pt} {R : A → Prop}
    (h : ∀ᶠ t in 𝓝 (p,z), AnalyticAt ℂ (f t.1) t.2 ∧ AnalyticAt ℂ (g t.1) t.2)
    (he : ∀ᶠ p' in 𝓝 p, R p' → f p' =ᶠ[𝓝 z] g p') :
    ∀ᶠ t in 𝓝 (p,z), R t.1 → f t.1 t.2 = g t.1 t.2 := by
  obtain ⟨H,hH,W,hW,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [continuousAt_fst.preimage_mem_nhds (x := (p,z)) hH,
    continuousAt_snd.preimage_mem_nhds (x := (p,z)) (Metric.ball_mem_nhds z hr),
    (show ContinuousAt Prod.fst (p,z) from continuousAt_fst).eventually he] with u hu hu' heq
  intro hrq
  have hf : AnalyticOnNhd ℂ (f u.1) (Metric.ball z r) :=
    fun v hv => (hsub (a := (u.1,v)) ⟨hu,hrW hv⟩).1
  have hg : AnalyticOnNhd ℂ (g u.1) (Metric.ball z r) :=
    fun v hv => (hsub (a := (u.1,v)) ⟨hu,hrW hv⟩).2
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hr) (heq hrq) hu'

set_option maxHeartbeats 1500000 in
theorem S_h_1_joint_native_sky_descent_v1_v1 (hbuf : T_h_1_uniform_native_sky_buffers_v1) :
    T_h_1_joint_native_sky_descent_v1 := by
  intro A _ M Ω V U Y L φ D O Q I K hM hΩ hMΩ hK ho hKV hU hL hQ
  classical
  let M₀ : Set (A × MPt) := M ×ˢ {(0 : MPt)}
  let H := ℂ × ℂ
  have hmk (p : A) (hp : p ∈ M) (q : H) (hq : q ∈ I) (i : K5Chart) :
      Y i (p,0) q ∈ K := by
    rw [((hU i).2.2 (p,0) q ((hU i).2.1 ⟨⟨hp,rfl⟩,hq⟩)).2.2.1 rfl]
    have hn : max ‖q.1‖ ‖q.2‖ ≤ 1 := by
      have hpq : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq
      exact hpq
    exact ⟨⟨rfl,rfl,rfl⟩,(max_le_iff.mp hn).1,(max_le_iff.mp hn).2⟩
  have hchart (i j : K5Chart) (p : A) (hp : p ∈ Ω) (x : MPt) (q q' : H)
      (hi : ((p,x),q) ∈ U i) (hj : ((p,x),q') ∈ U j)
      (hx : IsSkyChartCompatible (O p) (fun i j => φ i j p) (Q p x))
      (he : P1P1Same i.2 i.1 q j.2 j.1 q') :
      AtlasSame (O p) (fun i j => φ i j p) (i,Y i (p,x) q) (j,Y j (p,x) q') := by
    have hat := (hQ p hp).1
    exact h4c1_atlas_same_trans hat (h4c1_atlas_same_symm hat ((hU i).2.2 _ _ hi).2.2.2)
      (h4c1_atlas_same_trans hat (hx _ _ _ _ _ _ he) ((hU j).2.2 _ _ hj).2.2.2)
  let F := A × (H × H)
  have hloc (i j : K5Chart) (s : A × MPt) (hs : s ∈ M₀)
      (q : H) (hq : q ∈ I) (q' : H) (hq' : q' ∈ I)
      (he : P1P1Same i.2 i.1 q j.2 j.1 q') :
      ∀ᶠ t : (A × MPt) × (H × H) in 𝓝 (s,q,q'),
        P1P1Same i.2 i.1 t.2.1 j.2 j.1 t.2.2 →
        Y i t.1 t.2.1 ∈ L i j ∧ φ i j t.1.1 (Y i t.1 t.2.1) = Y j t.1 t.2.2 := by
    obtain ⟨p,x⟩ := s
    obtain ⟨hp,(hx : x = 0)⟩ := hs
    subst x
    have hpΩ := hMΩ hp
    have hi : ((p,0),q) ∈ U i := (hU i).2.1 ⟨⟨hp,rfl⟩,hq⟩
    have hj : ((p,0),q') ∈ U j := (hU j).2.1 ⟨⟨hp,rfl⟩,hq'⟩
    have hjoint := hchart i j p hpΩ 0 q q' hi hj (hQ p hpΩ).2.1.self_of_nhds he
    have heq : φ i j p (Y i (p,0) q) = Y j (p,0) q' := hjoint.2
    have hmem := (hL i j).2.1 ((hQ p hpΩ).2.2.2 i j _ (hmk p hp q hq i) hjoint.1
      (by rw [heq]; exact hmk p hp q' hq' j))
    let l : F × MPt → (A × MPt) × H := fun t => ((t.1.1,t.2),t.1.2.1)
    let r : F × MPt → (A × MPt) × H := fun t => ((t.1.1,t.2),t.1.2.2)
    have cl : Continuous l := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd.fst
    have cr : Continuous r := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd.snd
    let t₀ : F := (p,q,q')
    have hev : ∀ᶠ t : F × MPt in 𝓝 (t₀,0),
        t.1.1 ∈ Ω ∧ l t ∈ U i ∧ r t ∈ U j ∧ Y i (l t).1 (l t).2 ∈ L i j := by
      exact (continuous_fst.fst.continuousAt.eventually (hΩ.eventually_mem hpΩ)).and
        ((cl.continuousAt.eventually ((hU i).1.eventually_mem hi)).and
        ((cr.continuousAt.eventually ((hU j).1.eventually_mem hj)).and
        ((cl.continuousAt (x := (t₀,(0 : MPt)))).preimage_mem_nhds (((hU i).2.2 (p,0) q hi).1.preimage_mem_nhds ((hL i j).1.mem_nhds hmem)))))
    let R (t : F) := P1P1Same i.2 i.1 t.2.1 j.2 j.1 t.2.2
    let f (t : F) (x : MPt) := φ i j t.1 (Y i (t.1,x) t.2.1)
    let g (t : F) (x : MPt) := Y j (t.1,x) t.2.2
    have han : ∀ᶠ t : F × MPt in 𝓝 (t₀,0), AnalyticAt ℂ (f t.1) t.2 ∧
        AnalyticAt ℂ (g t.1) t.2 := by
      filter_upwards [hev] with t ht
      exact ⟨((hL i j).2.2 _ ht.1 _ (subset_closure ht.2.2.2)).2.2.comp
        (f := fun x => Y i (t.1.1,x) t.1.2.1) ((hU i).2.2 _ _ ht.2.1).2.1,
        ((hU j).2.2 _ _ ht.2.2.1).2.1⟩
    have hevg : ∀ᶠ t in 𝓝 t₀, R t → f t =ᶠ[𝓝 0] g t := by
      obtain ⟨P,hP,X,hX,hPX⟩ := mem_nhds_prod_iff.mp hev
      filter_upwards [hP] with t ht
      intro hr
      have hp' := (hPX (a := (t,0)) ⟨ht,mem_of_mem_nhds hX⟩).1
      filter_upwards [hX,(hQ _ hp').2.1] with x hx hcx
      have ht' := hPX (a := (t,x)) ⟨ht,hx⟩
      exact (hchart i j _ hp' x _ _ ht'.2.1 ht'.2.2.1 hcx hr).2
    let switch : (A × MPt) × (H × H) → F × MPt := fun t => ((t.1.1,t.2),t.1.2)
    have cs : Continuous switch :=
      (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
    have hswitch : ContinuousAt switch ((p,(0 : MPt)),q,q') := cs.continuousAt
    filter_upwards [hswitch.eventually hev,hswitch.eventually (germToCommonBall han hevg)] with t ht ht'
    exact fun eq => ⟨ht.2.2.2,ht' eq⟩
  have hrev (i j : K5Chart) (s : A × MPt) (hs : s ∈ M₀) (q : H) (hq : q ∈ I)
      (hi : Y i s q ∈ closure (L i j)) (hj : φ i j s.1 (Y i s q) ∈ K) :
      ∃ q' ∈ I, P1P1Same i.2 i.1 q j.2 j.1 q' := by
    obtain ⟨p,x⟩ := s
    obtain ⟨hp,(hx : x = 0)⟩ := hs
    subst x
    have hpΩ := hMΩ hp
    let y := φ i j p (Y i (p,0) q)
    let w : H := (y 2,y 4)
    have hw : w ∈ I := by
      rw [show I = closedBall (0 : ℂ × ℂ) 1 from rfl,mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le_iff.mpr ⟨hj.2.1,hj.2.2⟩
    have hwu : ((p,0),w) ∈ U j := (hU j).2.1 ⟨⟨hp,rfl⟩,hw⟩
    have hwj : Y j (p,0) w = y :=
      (((hU j).2.2 _ _ hwu).2.2.1 rfl).trans (model_vector hj)
    have ha := (hQ p hpΩ).1
    have hy : AtlasSame (O p) (fun i j => φ i j p) (i,Y i (p,0) q) (j,Y j (p,0) w) :=
      ⟨((hL i j).2.2 p hpΩ _ hi).1,hwj.symm⟩
    have hqu : ((p,0),q) ∈ U i := (hU i).2.1 ⟨⟨hp,rfl⟩,hq⟩
    exact ⟨w,hw,(hQ p hpΩ).2.2.1.1 _ _ _ _ _ _ (h4c1_atlas_same_trans ha
      ((hU i).2.2 _ _ hqu).2.2.2 (h4c1_atlas_same_trans ha hy
      (h4c1_atlas_same_symm ha ((hU j).2.2 _ _ hwu).2.2.2)))⟩
  have hc (i : K5Chart) := (hU i).2.1
  have hu (i : K5Chart) (s : A × MPt) (hs : s ∈ M₀) (q : H) (hq : q ∈ I) : Y i s q ∈ K := by
    obtain ⟨p,x⟩ := s
    obtain ⟨hp,(hx : x = 0)⟩ := hs
    subst x
    exact hmk p hp q hq i
  obtain ⟨W,V',r,hWo,hMW,hVo,hKV',hV'V,hr,hres⟩ :=
    hbuf M₀ K V U Y L (fun i j s => φ i j s.1) (hM.prod isCompact_singleton) hK ho hKV
      (fun i => ⟨(hU i).1,hc i,fun s hs q hq =>
        ⟨hu i s hs q hq,((hU i).2.2 _ _ (hc i ⟨hs,hq⟩)).1⟩⟩)
      (fun i j s hs z hz => ((hL i j).2.2 _ (hMΩ hs.1) z hz).2.1.comp
        (f := fun t : (A × MPt) × P9Pt => (t.1.1,t.2)) (x := (s,z))
        (continuous_fst.fst.prodMk continuous_snd).continuousAt) hloc hrev
  exact ⟨W ∩ (Ω ×ˢ univ),V',r,hWo.inter (hΩ.prod isOpen_univ),
    fun s hs => ⟨hMW hs,hMΩ hs.1,trivial⟩,inter_subset_right,hVo,hKV',hV'V,hr,
    fun s hs => hres s hs.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
