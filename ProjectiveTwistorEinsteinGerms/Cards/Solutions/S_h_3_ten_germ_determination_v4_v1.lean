module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_ten_germ_determination_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_ten_marking_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev Y := Fin 5 → ℂ
private abbrev Z := ℂ × ℂ
private abbrev M := Fin 4 ⊕ Fin 6
private abbrev Sky (ι : Type) := Bool → Bool → Z → ι × Y

section Derivatives
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem jetMap [CompleteSpace E] (L : E →L[ℂ] F) {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (L ∘ f) 0 = L (iteratedDeriv n f 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

private theorem jetPair [CompleteSpace E] [CompleteSpace F] {f : ℂ → E} {g : ℂ → F} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (fun t => (f t,g t)) 0 = (iteratedDeriv n f 0,iteratedDeriv n g 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt le_rfl]
  rfl

private theorem smallParts {n : ℕ} (c : OrderedFinpartition n) (hc : c.length ≠ 1)
    (i : Fin c.length) : c.partSize i < n := by
  refine lt_of_le_of_ne (c.partSize_le i) ?_
  intro he
  have hs := ((Fintype.bijective_iff_injective_and_card (c.emb i)).mpr
    ⟨(c.emb_strictMono i).injective,by simp [he]⟩).2
  have allEq (j : Fin c.length) : i = j := by
    let k : Fin (c.partSize j) := ⟨0,c.partSize_pos j⟩
    obtain ⟨u,hu⟩ := hs (c.emb j k)
    exact Classical.byContradiction fun h => c.emb_ne_emb_of_ne h hu
  let : Subsingleton (Fin c.length) := ⟨fun j k => (allEq j).symm.trans (allEq k)⟩
  have hle := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin c.length))
  rw [Fintype.card_fin] at hle
  exact hc (le_antisymm hle (Nat.zero_lt_of_lt i.isLt))

private theorem jetComp [CompleteSpace E] [CompleteSpace F] (n : ℕ) {f : ℂ → E} {P : E → F}
    (hp : AnalyticAt ℂ P (f 0)) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (P ∘ f) 0 =
      ∑ c : OrderedFinpartition n, iteratedFDeriv ℂ c.length P (f 0)
        (fun j => iteratedDeriv (c.partSize j) f 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_comp hp.contDiffAt hf.contDiffAt le_rfl]
  simp [FormalMultilinearSeries.taylorComp, ftaylorSeries, iteratedDeriv,
    OrderedFinpartition.applyOrderedFinpartition_apply, Function.comp_def]

/-- When the differential vanishes, the term involving the highest
derivative of the inner map vanishes from the chain rule. -/
private theorem jetStationary [CompleteSpace E] [CompleteSpace F] {n : ℕ} (hn : 0 < n) {f g : ℂ → E}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ k < n, iteratedDeriv k f 0 = iteratedDeriv k g 0)
    {P : E → F} (hp : AnalyticAt ℂ P (f 0)) (hd : fderiv ℂ P (f 0) = 0) :
    iteratedDeriv n (P ∘ f) 0 = iteratedDeriv n (P ∘ g) 0 := by
  have h0 : f 0 = g 0 := by simpa using he 0 hn
  have hg' : AnalyticAt ℂ P (g 0) := h0 ▸ hp
  rw [jetComp n hp hf,
      jetComp n hg' hg, ← h0]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.length = 1
  · have z (m : Fin c.length → E) : iteratedFDeriv ℂ c.length P (f 0) m = 0 := by
      generalize c.length = l at hc m ⊢
      subst l
      rw [iteratedFDeriv_one_apply,hd]
      rfl
    rw [z,z]
  · exact congrArg (fun m : Fin c.length → E => iteratedFDeriv ℂ c.length P (f 0) m)
      (funext fun j => he _ (smallParts c hc j))

/-- The first difference of unequal Taylor coefficients is tensorial. -/
private theorem jetChange [CompleteSpace E] [CompleteSpace F] {n : ℕ} (hn : 0 < n) {f g : ℂ → E}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ k < n, iteratedDeriv k f 0 = iteratedDeriv k g 0)
    {P : E → F} (hp : AnalyticAt ℂ P (f 0)) :
    iteratedDeriv n (P ∘ f) 0 - iteratedDeriv n (P ∘ g) 0 =
      fderiv ℂ P (f 0) (iteratedDeriv n f 0 - iteratedDeriv n g 0) := by
  let L := fderiv ℂ P (f 0)
  have h0 : f 0 = g 0 := by simpa using he 0 hn
  have hg' : AnalyticAt ℂ P (g 0) := h0 ▸ hp
  have d : fderiv ℂ (fun y => P y - L y) (f 0) = 0 := by
    exact (hp.differentiableAt.hasFDerivAt.sub L.hasFDerivAt).fderiv.trans (sub_self L)
  have h := jetStationary hn hf hg he (hp.fun_sub (L.analyticAt _)) d
  change iteratedDeriv n (fun t => (P ∘ f) t - (L ∘ f) t) 0 =
    iteratedDeriv n (fun t => (P ∘ g) t - (L ∘ g) t) 0 at h
  rw [iteratedDeriv_fun_sub (hp.comp hf).contDiffAt ((L.analyticAt _).comp hf).contDiffAt,
      iteratedDeriv_fun_sub (hg'.comp hg).contDiffAt ((L.analyticAt _).comp hg).contDiffAt,
      jetMap L hf, jetMap L hg] at h
  rw [map_sub]
  apply sub_eq_zero.mp
  have e := sub_eq_zero.mpr h
  calc
    _ = (iteratedDeriv n (P ∘ f) 0 - L (iteratedDeriv n f 0)) -
        (iteratedDeriv n (P ∘ g) 0 - L (iteratedDeriv n g 0)) := by
      unfold L
      abel
    _ = 0 := e

/-- Analyticity of the Taylor coefficient in the other variables uses
only the joint germ, with no common radius prescribed in advance. -/
private theorem angularJet (n : ℕ) {F : ℂ × Z → Y} {z : Z}
    (h : AnalyticAt ℂ F (0,z)) :
    AnalyticAt ℂ (fun y => iteratedDeriv n (fun t => F (t,y)) 0) z := by
  induction n generalizing F with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact h.comp (analyticAt_const.prod analyticAt_id)
  | succ n ih =>
    let D := fun u : ℂ × Z => fderiv ℂ F u (1,0)
    have hD : AnalyticAt ℂ D (0,z) :=
      ((ContinuousLinearMap.apply ℂ Y ((1,0) : ℂ × Z)).analyticAt _).comp h.fderiv
    apply (ih hD).congr
    have hz : Tendsto (fun y : Z => ((0 : ℂ),y)) (𝓝 z) (𝓝 (0,z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hz.eventually h.eventually_analyticAt] with y hy
    rw [iteratedDeriv_succ']
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have ht : Tendsto (fun t : ℂ => (t,y)) (𝓝 0) (𝓝 (0,y)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hy.eventually_analyticAt] with t hd
    have he := (hd.differentiableAt.hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) t y)).fderiv
    exact (congrArg (fun T : ℂ →L[ℂ] Y => T 1) he).symm

private theorem jetUnique {f g : ℂ → Y} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) : f =ᶠ[𝓝 0] g := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨q,u,hq⟩ := hg
  filter_upwards [Metric.eball_mem_nhds _ hp.r_pos, Metric.eball_mem_nhds _ hq.r_pos] with x hx hy
  have h (n : ℕ) : iteratedFDeriv ℂ n f 0 = iteratedFDeriv ℂ n g 0 := by
    rw [iteratedFDeriv_eq_equiv_comp,iteratedFDeriv_eq_equiv_comp,Function.comp_apply,
      Function.comp_apply,he]
  have e := hp.hasSum_iteratedFDeriv hx
  simp_rw [h] at e
  simpa only [zero_add] using e.unique (hq.hasSum_iteratedFDeriv hy)

end Derivatives

variable {B ι R : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

private abbrev ray (v : R) := (ContinuousLinearMap.id ℂ ℂ).smulRight v

private theorem rayZero (v : R) : ray v 0 = 0 := map_zero _

private theorem rayDiff (v : R) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : R → E} (h : AnalyticAt ℂ f 0) :
    iteratedDeriv 1 (f ∘ ray v) 0 = fderiv ℂ f 0 v := by
  have h' : DifferentiableAt ℂ f (ray v 0) := by rw [rayZero]; exact h.differentiableAt
  rw [iteratedDeriv_one, ← fderiv_apply_one_eq_deriv, fderiv_comp _ h' (ray v).differentiableAt,
      (ray v).fderiv, rayZero, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℂ f 0) (one_smul ℂ v)

private theorem rayAnalytic (v : R) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : R → E} (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (f ∘ ray v) 0 := by
  apply AnalyticAt.comp _ ((ray v).analyticAt _)
  rw [rayZero]
  exact h

private theorem rayIdentity {F G : R × Z → Y} {z : Z}
    (hf : AnalyticAt ℂ F (0,z)) (hg : AnalyticAt ℂ G (0,z))
    (he : ∀ᶠ w in 𝓝 z, ∀ v : R, ∀ᶠ t in 𝓝 (0 : ℂ), F (ray v t,w) = G (ray v t,w)) :
    F =ᶠ[𝓝 (0,z)] G := by
  have h : ∀ᶠ p in 𝓝 ((0 : R),z), AnalyticAt ℂ F p ∧ AnalyticAt ℂ G p :=
    hf.eventually_analyticAt.and hg.eventually_analyticAt
  obtain ⟨U,hu,V,hv,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds _ hr) (inter_mem hv he)] with p hp
  rcases p with ⟨v,w⟩
  have hvm : ‖v‖ < r := by simpa using (show v ∈ Metric.ball (0 : R) r from hp.1)
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, 1 < d ∧ d * ‖v‖ < r := by
    have c : ContinuousAt (fun d : ℝ => d * ‖v‖) 1 := continuousAt_id.mul continuousAt_const
    have near : ∀ᶠ d in 𝓝[>] (1 : ℝ), d * ‖v‖ < r :=
      mem_nhdsWithin_of_mem_nhds (c.tendsto.eventually
        (show ∀ᶠ a in 𝓝 ((1 : ℝ) * ‖v‖), a < r from isOpen_Iio.mem_nhds (by simpa using hvm : (1 : ℝ) * ‖v‖ < r)))
    have pos : ∀ᶠ d in 𝓝[>] (1 : ℝ), 1 < d := self_mem_nhdsWithin
    exact (pos.and near).exists
  let lin := fun t : ℂ => (ray v t,w)
  have ha : AnalyticOnNhd ℂ (F ∘ lin) (Metric.ball 0 d) ∧
      AnalyticOnNhd ℂ (G ∘ lin) (Metric.ball 0 d) := by
    have an (t : ℂ) : AnalyticAt ℂ lin t := ((ray v).analyticAt _).prod analyticAt_const
    have both (t : ℂ) (ht : t ∈ Metric.ball 0 d) :
        AnalyticAt ℂ F (lin t) ∧ AnalyticAt ℂ G (lin t) := by
      refine hs (show lin t ∈ U ×ˢ V from ⟨hb ?_,hp.2.1⟩)
      change t • v ∈ Metric.ball (0 : R) r
      rw [Metric.mem_ball, dist_zero_right,norm_smul]
      rw [Metric.mem_ball,dist_zero_right] at ht
      exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)).trans_lt hd'
    exact ⟨fun t ht => (both t ht).1.comp (an t),fun t ht => (both t ht).2.comp (an t)⟩
  have h0 : (F ∘ lin) =ᶠ[𝓝 0] G ∘ lin := hp.2.2 v
  have e := ha.1.eqOn_of_preconnected_of_eventuallyEq ha.2
    (convex_ball (0 : ℂ) d).isPreconnected (Metric.mem_ball_self (zero_lt_one.trans hd)) h0
    (show (1 : ℂ) ∈ Metric.ball 0 d by simpa using hd)
  change F ((1 : ℂ) • v,w) = G ((1 : ℂ) • v,w) at e
  simpa using e

private theorem sameRead {b : B} (s : RelativeContactSeed B ι) (hb : b ∈ s.V)
    {p q : ι × Y} {i : ι} (h : AtlasSame (s.O b) (s.phi b) p q)
    (v : AtlasInChart (s.O b) q i) :
    AtlasInChart (s.O b) p i ∧ atlasCoord (s.phi b) p i = atlasCoord (s.phi b) q i := by
  have n : s.phi b p.1 q.1 p.2 ∈ s.O b q.1 i := by rw [h.2]; exact v
  obtain ⟨m,e⟩ := (s.atlas b hb).2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨m,e.symm.trans (congrArg (s.phi b q.1 i) h.2)⟩

private theorem sameTrans {b : B} (s : RelativeContactSeed B ι) (hb : b ∈ s.V)
    {p q : ι × Y} {i j : ι} (h : AtlasSame (s.O b) (s.phi b) p q)
    (vi : AtlasInChart (s.O b) p i) (vj : AtlasInChart (s.O b) q j) :
    atlasCoord (s.phi b) p i ∈ s.O b i j ∧
      s.phi b i j (atlasCoord (s.phi b) p i) = atlasCoord (s.phi b) q j := by
  have d := s.atlas b hb
  obtain ⟨v,e⟩ := sameRead s hb h vj
  obtain ⟨w,f⟩ := sameRead s hb (p := (i,atlasCoord (s.phi b) p i)) (q := p)
    ⟨d.2.2.2.2.1 _ _ vi,d.2.2.2.2.2.1 _ _ _ vi⟩ v
  exact ⟨w,f.trans e⟩

private theorem sameOfEq {b : B} (s : RelativeContactSeed B ι) (hb : b ∈ s.V)
    {p q : ι × Y} {i : ι} (vi : AtlasInChart (s.O b) p i) (vj : AtlasInChart (s.O b) q i)
    (h : atlasCoord (s.phi b) p i = atlasCoord (s.phi b) q i) :
    AtlasSame (s.O b) (s.phi b) p q := by
  have d := s.atlas b hb
  change s.phi b p.1 i p.2 = s.phi b q.1 i q.2 at h
  have hv := d.2.2.2.2.1 _ _ vj
  rw [← h] at hv
  obtain ⟨m,e⟩ := d.2.2.2.2.2.2.1 _ _ _ _ vi hv
  rw [h,d.2.2.2.2.2.1 _ _ _ vj] at e
  exact ⟨m,e.symm⟩

variable (s : RelativeContactSeed B ι) (ρ : R → B)

private abbrev Vis (a b : Bool) (z : Z) (i : ι) :=
  AtlasInChart (s.O 0) (s.sky a b z) i
private abbrev rd (F : R → Sky ι) (a b : Bool) (z : Z) (i : ι) (r : R) :=
  atlasCoord (s.phi (ρ r)) (F r a b z) i

private def Adm (F : R → Sky ι) : Prop :=
  (∀ a b z, AtlasSame (s.O 0) (s.phi 0) (F 0 a b z) (s.sky a b z)) ∧
  (∀ a b z i, Vis s a b z i →
    (∀ᶠ p in 𝓝 ((0 : R),z), AtlasInChart (s.O (ρ p.1)) (F p.1 a b p.2) i) ∧
    AnalyticAt ℂ (fun p : R × Z => rd s ρ F a b p.2 i p.1) (0,z)) ∧
  ∀ a b z c d w, P1P1Same a b z c d w →
    ∀ᶠ r in 𝓝 0, AtlasSame (s.O (ρ r)) (s.phi (ρ r)) (F r a b z) (F r c d w)

private theorem visNear (hr : T_4_2_ray_atlas_chart) {a b : Bool} {z : Z} {i : ι}
    (h : Vis s a b z i) : ∀ᶠ w in 𝓝 z, Vis s a b w i := by
  obtain ⟨j,hj⟩ := s.holomorphic a b z (Set.mem_univ z)
  exact (hr _ _ _ _ _ _ _ _ _ j (s.atlas 0 s.zero) hj h).1.1

private theorem rdAnalytic {F : R → Sky ι} (h : Adm s ρ F) {a b : Bool} {z : Z} {i : ι}
    (v : Vis s a b z i) : AnalyticAt ℂ (rd s ρ F a b z i) 0 :=
  (h.2.1 a b z i v).2.comp (f := fun t : R => (t,z)) (analyticAt_id.prod analyticAt_const)

private theorem atZero (h0 : ρ 0 = 0) {F : R → Sky ι} (h : Adm s ρ F)
    {a b : Bool} {z : Z} {i : ι} (v : Vis s a b z i) :
    rd s ρ F a b z i 0 = atlasCoord (s.phi 0) (s.sky a b z) i := by
  unfold rd
  rw [h0]
  exact (sameRead s s.zero (h.1 _ _ _) v).2

private abbrev curve (F : R → Sky ι) (v : R) (a b : Bool) (z : Z) (i : ι) :=
  rd s ρ F a b z i ∘ ray v

private theorem curveChange (hρ : AnalyticAt ℂ ρ 0) (h0 : ρ 0 = 0)
    {F : R → Sky ι} (hf : Adm s ρ F) (v : R)
    {a b c d : Bool} {z w : Z} {i j : ι} (he : P1P1Same a b z c d w)
    (h : Vis s a b z i) (k : Vis s c d w j) :
    curve s ρ F v c d w j =ᶠ[𝓝 0]
      s.changeChart i j ∘ (fun t => ((ρ ∘ ray v) t,curve s ρ F v a b z i t)) := by
  have hV : ∀ᶠ r in 𝓝 0, ρ r ∈ s.V :=
    hρ.continuousAt.preimage_mem_nhds (s.op.mem_nhds (by rw [h0]; exact s.zero))
  have h1 : Tendsto (fun r : R => (r,z)) (𝓝 0) (𝓝 (0,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun r : R => (r,w)) (𝓝 0) (𝓝 (0,w)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h3 : Tendsto (ray v) (𝓝 0) (𝓝 0) := by simpa using (ray v).continuous.tendsto 0
  refine h3.eventually (p := fun r => rd s ρ F c d w j r = s.phi (ρ r) i j (rd s ρ F a b z i r)) ?_
  filter_upwards [hV, hf.2.2 _ _ _ _ _ _ he, h1.eventually (hf.2.1 _ _ _ _ h).1,
    h2.eventually (hf.2.1 _ _ _ _ k).1] with r hv hs hi hj
  exact (sameTrans s hv hs hi hj).2.symm

private abbrev delta (F G : R → Sky ι) (v : R) (n : ℕ) (a b : Bool) (z : Z) (i : ι) :=
  iteratedDeriv n (curve s ρ F v a b z i) 0 - iteratedDeriv n (curve s ρ G v a b z i) 0

private theorem deltaChange [CompleteSpace B] (hρ : AnalyticAt ℂ ρ 0) (h0 : ρ 0 = 0)
    {F G : R → Sky ι} (hf : Adm s ρ F) (hg : Adm s ρ G)
    (v : R) {n : ℕ} (hn : 0 < n) {a b c d : Bool} {z w : Z} {i j : ι}
    (he : P1P1Same a b z c d w) (h : Vis s a b z i) (k : Vis s c d w j)
    (prev : ∀ m < n, delta s ρ F G v m a b z i = 0) :
    fderiv ℂ (s.phi 0 i j) (atlasCoord (s.phi 0) (s.sky a b z) i)
      (delta s ρ F G v n a b z i) = delta s ρ F G v n c d w j := by
  let p := atlasCoord (s.phi 0) (s.sky a b z) i
  let P := s.changeChart i j
  let f := curve s ρ F v a b z i
  let g := curve s ρ G v a b z i
  let u := ρ ∘ ray v
  have af : AnalyticAt ℂ f 0 := rayAnalytic v (rdAnalytic s ρ hf h)
  have ag : AnalyticAt ℂ g 0 := rayAnalytic v (rdAnalytic s ρ hg h)
  have au : AnalyticAt ℂ u 0 := rayAnalytic v hρ
  have hP : AnalyticAt ℂ P (0,p) :=
    s.transition i j (0,p) ⟨s.zero,(sameTrans s s.zero (s.compatible _ _ _ _ _ _ he) h k).1⟩
  have hbase : (u 0,f 0) = (0,p) := by
    unfold u f curve
    simp only [Function.comp_apply, rayZero,h0,atZero s ρ h0 hf h,p]
  have hP' : AnalyticAt ℂ P (u 0,f 0) := hbase.symm ▸ hP
  have hj := jetChange hn (au.prod af) (au.prod ag) (by
    intro m hm
    rw [jetPair au af,jetPair au ag]
    exact congrArg (fun y => (iteratedDeriv m u 0,y)) (sub_eq_zero.mp (prev m hm))) hP'
  have d : fderiv ℂ (s.phi 0 i j) p =
      (fderiv ℂ P (0,p)).comp (ContinuousLinearMap.inr ℂ B Y) :=
    (hP.differentiableAt.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B) p)).fderiv
  rw [jetPair au af,jetPair au ag,hbase,Prod.mk_sub_mk,sub_self] at hj
  unfold delta
  rw [d,(curveChange s ρ hρ h0 hf v he h k).iteratedDeriv_eq n,
    (curveChange s ρ hρ h0 hg v he h k).iteratedDeriv_eq n]
  exact hj.symm

private theorem deltaSection [CompleteSpace B] (hr : T_4_2_ray_atlas_chart)
    (hρ : AnalyticAt ℂ ρ 0) (h0 : ρ 0 = 0)
    {F G : R → Sky ι} (hf : Adm s ρ F) (hg : Adm s ρ G)
    (v : R) {n : ℕ} (hn : 0 < n)
    (prev : ∀ m < n, ∀ a b z i, Vis s a b z i → delta s ρ F G v m a b z i = 0) :
    ∃ W, IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) (s.O 0) (s.phi 0) s.sky W ∧
      ∀ a b z i, Vis s a b z i → W a b z i = delta s ρ F G v n a b z i := by
  classical
  let W := fun a b z i => if Vis s a b z i then delta s ρ F G v n a b z i else 0
  have read (a b : Bool) (z : Z) (i : ι) (h : Vis s a b z i) :
      W a b z i = delta s ρ F G v n a b z i := ite_eq_left h
  refine ⟨W,⟨?_,?_,?_⟩,read⟩
  · intro a b z i h
    exact ite_eq_right (fun k => h ⟨Set.mem_univ _,k⟩)
  · intro a b z i _ h
    have an (H : R → Sky ι) (hh : Adm s ρ H) :
        AnalyticAt ℂ (fun y => iteratedDeriv n (curve s ρ H v a b y i) 0) z := by
      let m := fun p : ℂ × Z => (ray v p.1,p.2)
      have hm : AnalyticAt ℂ m (0,z) :=
        (((ray v).analyticAt _).comp analyticAt_fst).prod analyticAt_snd
      refine angularJet n (F := fun p => rd s ρ H a b p.2 i (ray v p.1)) ?_
      have eh : m (0,z) = (0,z) := Prod.ext (rayZero v) rfl
      have e := (hh.2.1 _ _ _ _ h).2
      rw [← eh] at e
      exact e.comp hm
    apply ((an F hf).fun_sub (an G hg)).differentiableAt.congr_of_eventuallyEq
    exact (visNear s hr h).mono fun y hy => read _ _ y _ hy
  · intro a b z c d w i j _ he hi hj
    rw [read _ _ _ _ hi,read _ _ _ _ hj]
    exact deltaChange s ρ hρ h0 hf hg v hn he hi hj (fun m hm => prev m hm _ _ _ _ hi)

private abbrev obs (a b : M → Bool) (z : M → Z) (i : M → ι) (L : M → Y →L[ℂ] ℂ)
    (F : R → Sky ι) (m : M) := L m ∘ rd s ρ F (a m) (b m) (z m) (i m)

private theorem determinedJet [CompleteSpace B] (hr : T_4_2_ray_atlas_chart)
    (hρ : AnalyticAt ℂ ρ 0) (h0 : ρ 0 = 0)
    {F G : R → Sky ι} (hf : Adm s ρ F) (hg : Adm s ρ G)
    {a b : M → Bool} {z : M → Z} {i : M → ι} {L : M → Y →L[ℂ] ℂ}
    (hv : ∀ m, Vis s (a m) (b m) (z m) (i m))
    (hb : ∀ t : M → ℂ, ∃! w,
      IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) (s.O 0) (s.phi 0) s.sky w ∧
      ∀ m, L m (w (a m) (b m) (z m) (i m)) = t m)
    (v : R) (n : ℕ)
    (he : ∀ k, 0 < k → k ≤ n → ∀ m,
      iteratedDeriv k (obs s ρ a b z i L F m ∘ ray v) 0 =
      iteratedDeriv k (obs s ρ a b z i L G m ∘ ray v) 0) :
    ∀ a b z i, Vis s a b z i → delta s ρ F G v n a b z i = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 0 < n
    · obtain ⟨w,hw,ew⟩ := deltaSection s ρ hr hρ h0 hf hg v hn
        (fun m hm => ih m hm (fun k hk hkm => he k hk (hkm.trans hm.le)))
      have hz : w = 0 := by
        apply (hb 0).unique
        · refine ⟨hw,fun m => ?_⟩
          have e := he n hn le_rfl m
          change iteratedDeriv n (L m ∘ curve s ρ F v (a m) (b m) (z m) (i m)) 0 =
            iteratedDeriv n (L m ∘ curve s ρ G v (a m) (b m) (z m) (i m)) 0 at e
          rw [jetMap _ (rayAnalytic v (rdAnalytic s ρ hf (hv m))),
              jetMap _ (rayAnalytic v (rdAnalytic s ρ hg (hv m)))] at e
          rw [ew _ _ _ _ (hv m)]
          exact (map_sub (L m) _ _).trans (sub_eq_zero.mpr e)
        · exact ⟨⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => differentiableAt_const _,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => map_zero _⟩,fun m => map_zero (L m)⟩
      intro u w' p j hj
      rw [← ew _ _ _ _ hj,hz]
      rfl
    · obtain rfl := Nat.eq_zero_of_not_pos hn
      intro u w p j hj
      simp only [delta,iteratedDeriv_zero,curve,Function.comp_apply,rayZero,
        atZero s ρ h0 hf hj,atZero s ρ h0 hg hj,sub_self]

theorem S_h_3_ten_germ_determination_v4_v1
    (ten : T_h_3_raw_ten_marking_v4) (hr : T_4_2_ray_atlas_chart) :
    T_h_3_ten_germ_determination_v4 := by
  intro B ι _ _ _ s _
  obtain ⟨a,b,z,i,L,hv,hb,_⟩ := ten ι s.central
  refine ⟨a,b,z,i,L,hv,?_⟩
  intro R _ _ ρ hρ h0 _ _ _ _ F G hf hg
  have an (H : R → Sky ι) (hh : Adm s ρ H) (m : M) :
      AnalyticAt ℂ (obs s ρ a b z i L H m) 0 :=
    ((L m).analyticAt _).comp (rdAnalytic s ρ hh (hv m))
  constructor
  · intro v he c d w j hj
    have h := determinedJet s ρ hr hρ h0 hf hg hv hb v 1 (by
      intro k hk hk' m
      have k1 : k = 1 := le_antisymm hk' hk
      rw [k1,rayDiff v (an F hf m),rayDiff v (an G hg m)]
      exact he m) c d w j hj
    change Vis s c d w j at hj
    unfold delta curve at h
    rw [rayDiff v (rdAnalytic s ρ hf hj),rayDiff v (rdAnalytic s ρ hg hj)] at h
    exact sub_eq_zero.mp h
  · intro he c d w
    let j := (s.sky c d w).1
    have hj : Vis s c d w j :=
      (s.compatible c d w c d w ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    obtain ⟨vf,af⟩ := hf.2.1 c d w j hj
    obtain ⟨vg,ag⟩ := hg.2.1 c d w j hj
    have same := rayIdentity af ag (by
      filter_upwards [visNear s hr hj] with y hy
      intro v
      apply jetUnique (rayAnalytic v (rdAnalytic s ρ hf hy)) (rayAnalytic v (rdAnalytic s ρ hg hy))
      intro n
      apply sub_eq_zero.mp
      apply determinedJet s ρ hr hρ h0 hf hg hv hb v n _ c d y j hy
      intro k _ _ m
      have ht : Tendsto (ray v) (𝓝 0) (𝓝 0) := by simpa using (ray v).continuous.tendsto 0
      exact ((he m).comp_tendsto ht).iteratedDeriv_eq k)
    have hV : ∀ᶠ p in 𝓝 ((0 : R),w), ρ p.1 ∈ s.V :=
      (hρ.continuousAt.comp (f := @Prod.fst R Z) (x := ((0 : R),w)) continuousAt_fst).preimage_mem_nhds
        (s.op.mem_nhds (by change ρ 0 ∈ s.V; rw [h0]; exact s.zero))
    filter_upwards [vf,vg,same,hV] with p h1 h2 h3 h4
    exact sameOfEq s h4 h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
