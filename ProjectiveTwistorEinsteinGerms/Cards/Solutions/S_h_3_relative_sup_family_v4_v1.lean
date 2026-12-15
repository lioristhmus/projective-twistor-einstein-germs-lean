module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_sup_complete_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_norming_analytic_v4
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.MeanValue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_sup_exact_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_ten_marking_v4
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_sup_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_passive_chart_v4
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace Topology Filter Asymptotics H3SkySup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev Vec5 := Fin 5 → ℂ

private def triCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c : E →L[ℂ] Vec5) := a - (b+c)

private theorem ballBound {E : Type} [NormedAddCommGroup E] (u : E) {r : ℝ}
    (hu : u ∈ Metric.ball 0 r) : ‖u‖ < r := mem_ball_zero_iff.mp hu

private theorem scaledSmall (E : Type) [NormedAddCommGroup E] (M r : ℝ) (hr : 0 < r) :
    ∀ᶠ u : E in 𝓝 0, (M+1)*‖u‖ < r := by
  have hh : Continuous (fun u : E => (M+1)*‖u‖) := continuous_const.mul continuous_norm
  exact (hh.tendsto 0).eventually ((isOpen_Iio (a := r)).mem_nhds (by simpa using hr))

private theorem residualReadD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (hf : AnalyticAt ℂ f 0)
    (L : F →L[ℂ] Vec5) (A B : E →L[ℂ] Vec5) (c d : Vec5) (g : Vec5 → Vec5)
    (hg : AnalyticAt ℂ g c)
    (he : ∀ᶠ t in 𝓝 (0 : E), L (f t) = g (c + A t) - (d + B t)) (u : E) :
    L (fderiv ℂ f 0 u) = fderiv ℂ g c (A u) - B u := by
  have h : HasFDerivAt g (fderiv ℂ g c) (c + A 0) := by
    rw [map_zero,add_zero]
    exact hg.differentiableAt.hasFDerivAt
  have h₁ := (h.comp (f := fun t => c + A t) 0
    (A.hasFDerivAt.const_add c)).sub (B.hasFDerivAt.const_add d)
  have h₂ := L.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt
  have eq := h₂.unique (h₁.congr_of_eventuallyEq he)
  exact DFunLike.congr_fun eq u

private abbrev edges {I : Type} (U : I → Opens SkySpinPoint) (p : I × I) := U p.1 ⊓ U p.2
private abbrev faces {I : Type} (U : I → Opens SkySpinPoint) (p : I × I × I) :=
  U p.1 ⊓ U p.2.1 ⊓ U p.2.2

/-- Two-point remainder with a fixed linearization center. -/
private theorem supResidualDiff {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → Vec5) (c : X) (r M : ℝ)
    (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ y ∈ Metric.ball c r, AnalyticAt ℂ g y ∧ ‖fderiv ℂ (fderiv ℂ g) y‖ ≤ M)
    (R : ℝ) (hR : R < r) (y z : X) (hy : ‖y-c‖ ≤ R) (hz : ‖z-c‖ ≤ R) :
    ‖g y - (g z + fderiv ℂ g c (y-z))‖ ≤ M * R * ‖y-z‖ := by
  have sub := Metric.closedBall_subset_ball (x := c) hR
  rw [← sub_sub]
  refine (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le'
    (fun t ht => (h t (sub ht)).1.differentiableAt) ?_ ?_ ?_
  · intro t ht
    have he := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (h p hp).1.fderiv.differentiableAt) (fun p hp => (h p hp).2)
      (Metric.mem_ball_self hr) (sub ht)
    rw [Metric.mem_closedBall,dist_eq_norm] at ht
    exact he.trans (mul_le_mul_of_nonneg_left ht hM)
  · rwa [Metric.mem_closedBall,dist_eq_norm]
  · rwa [Metric.mem_closedBall,dist_eq_norm]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

private abbrev vertical (B E : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℂ] B × E :=
  (0 : E →L[ℂ] B).prod (ContinuousLinearMap.id ℂ E)

private theorem verticalD (g : B × Vec5 → Vec5) (c : Vec5) (h : AnalyticAt ℂ g (0,c)) :
    fderiv ℂ (fun y => g (0,y)) c = (fderiv ℂ g (0,c)).comp (vertical B Vec5) := by
  exact (h.differentiableAt.hasFDerivAt.comp (f := fun y : Vec5 => ((0 : B),y)) c
    ((hasFDerivAt_const (0 : B) c (𝕜 := ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) c))).fderiv

private theorem vertNorm (g : B × Vec5 → Vec5) (c : Vec5)
    (h : AnalyticAt ℂ g (0,c)) (M : ℝ) (hm : 0 ≤ M) (hd : ‖fderiv ℂ g (0,c)‖ ≤ M) :
    ‖fderiv ℂ (fun y => g (0,y)) c‖ ≤ M := by
  rw [verticalD g c h]
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  change ‖fderiv ℂ g (0,c) (0,x)‖ ≤ M * ‖x‖
  refine ((fderiv ℂ g (0,c)).le_opNorm (0,x)).trans ?_
  rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)


private abbrev MarkSpace := (Fin 4 ⊕ Fin 6) → ℂ

private def markIn (e : Fin 4 ≃ FixedTangent.Index) : MPt →L[ℂ] MarkSpace :=
  ContinuousLinearMap.pi (Sum.elim
    (fun j => (ContinuousLinearMap.proj (e j) : MPt →L[ℂ] ℂ)) (fun _ => 0))

private theorem markIn_eq (e : Fin 4 ≃ FixedTangent.Index) (t : MPt) :
    markIn e t = Sum.elim (fun j => t (e j)) (fun _ => 0) := by
  funext j
  cases j <;> rfl

section Marks

variable {I : Type} (U : I → Opens SkySpinPoint)
  (c : I → SkySpinPoint → Fin 5 → ℂ)

private def familyIn (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : Fin 4 ≃ FixedTangent.Index) : B × MPt →L[ℂ] B × MarkSpace :=
  (ContinuousLinearMap.id ℂ B).prodMap (markIn e)

private def familyRead (p : B × MarkSpace → H3SkySup U 5) (e : Fin 4 ≃ FixedTangent.Index)
    (t : B × MPt) (i : I) (x : SkySpinPoint) :=
  c i x + ev U 5 i x (p (familyIn B e t))

private theorem familyDComp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] (Fin 5 → ℂ)) (c : Fin 5 → ℂ)
    (p : B × MarkSpace → E) (e : Fin 4 ≃ FixedTangent.Index)
    (hp : AnalyticAt ℂ p 0) (v : MPt) :
    fderiv ℂ (fun t => c + A (p (0,markIn e t))) 0 v =
      A (fderiv ℂ p 0 (0,markIn e v)) := by
  let i := (vertical B MarkSpace).comp (markIn e)
  have h : HasFDerivAt p (fderiv ℂ p 0) (i 0) := by
    rw [map_zero]
    exact hp.differentiableAt.hasFDerivAt
  have hp' := h.comp 0 i.hasFDerivAt
  have hd := (A.hasFDerivAt.comp 0 hp').const_add c
  exact DFunLike.congr_fun hd.fderiv v

private theorem familyJoint (complete : T_h_3_sky_sup_complete_v5)
    (hc : ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun y => c i (skySpinChart a b y)) z)
    (p : B × MarkSpace → H3SkySup U 5) (e : Fin 4 ≃ FixedTangent.Index)
    (hp : AnalyticAt ℂ p 0) :
    ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun y : (B × MPt) × (ℂ × ℂ) =>
        familyRead U c p e y.1 i (skySpinChart a b y.2)) (t,z) := by
  let : CompleteSpace (H3SkySup U 5) := (complete I U 5).1
  have he : Tendsto (familyIn B e) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (familyIn B e).continuous.tendsto 0
  filter_upwards [he.eventually hp.eventually_analyticAt] with t ht
  intro i a b z hz
  have h := ht.differentiableAt.comp t (familyIn B e).differentiableAt
  have h1 := (hc i a b z hz).comp (f := (Prod.snd : (B × MPt) × (ℂ × ℂ) → ℂ × ℂ)) (t,z) differentiableAt_snd
  have hpair : DifferentiableAt ℂ
      (fun y : (B × MPt) × (ℂ × ℂ) => (p (familyIn B e y.1),y.2)) (t,z) :=
    (h.comp (f := (Prod.fst : (B × MPt) × (ℂ × ℂ) → B × MPt)) (t,z) differentiableAt_fst).prodMk differentiableAt_snd
  have h2 := ((complete I U 5).2 i a b (p (familyIn B e t)) z hz).comp
    (f := fun y : (B × MPt) × (ℂ × ℂ) => (p (familyIn B e y.1),y.2)) (t,z) hpair
  exact h1.add h2

private theorem familyD (p : B × MarkSpace → H3SkySup U 5) (e : Fin 4 ≃ FixedTangent.Index)
    (hp : AnalyticAt ℂ p 0) (i : I) (x : SkySpinPoint) (v : MPt) :
    fderiv ℂ (fun t => familyRead U c p e (0,t) i x) 0 v =
      ev U 5 i x (fderiv ℂ p 0 (0,markIn e v)) := by
  exact familyDComp (E := H3SkySup U 5) (ev U 5 i x) (c i x) p e hp v


private theorem parameterClassification {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (sol : B → E → Prop) (p : B × MarkSpace → E) (mark : E →L[ℂ] MarkSpace)
    (hs : ∀ᶠ t in 𝓝 (0 : B × MarkSpace), sol t.1 (p t) ∧ mark (p t) = t.2)
    (hu : ∀ᶠ u in 𝓝 (0 : B × E), sol u.1 u.2 → p (u.1,mark u.2) = u.2)
    {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
    (b : R → B) (u : R → E) (hb : AnalyticAt ℂ b 0) (ha : AnalyticAt ℂ u 0)
    (hb0 : b 0 = 0) (h0 : u 0 = 0) (h : ∀ᶠ z in 𝓝 0, sol (b z) (u z)) :
    AnalyticAt ℂ (mark ∘ u) 0 ∧ (mark ∘ u) 0 = 0 ∧
    (∀ᶠ z in 𝓝 0, p (b z,mark (u z)) = u z) ∧
    ∀ v : R → MarkSpace, ContinuousAt v 0 → v 0 = 0 →
      (∀ᶠ z in 𝓝 0, p (b z,v z) = u z) → v =ᶠ[𝓝 0] mark ∘ u := by
  have ht : Tendsto (fun z => (b z,u z)) (𝓝 0) (𝓝 0) := by
    have ht := (hb.continuousAt.prodMk ha.continuousAt).tendsto
    rw [hb0,h0] at ht
    exact ht
  refine ⟨(mark.analyticAt _).comp ha,by simp [h0],?_,?_⟩
  · filter_upwards [h,ht.eventually hu] with z hz hsol
    exact hsol hz
  · intro v hv hv0 he
    have ht' : Tendsto (fun z => (b z,v z)) (𝓝 0) (𝓝 0) := by
      have ht := (hb.continuousAt.prodMk hv).tendsto
      rw [hb0,hv0] at ht
      exact ht
    filter_upwards [he,ht'.eventually hs] with z hz hz'
    change v z = mark (u z)
    rw [← hz]
    exact hz'.2.symm


end Marks

private abbrev H3CoverV := Fin 5 → ℂ

variable {ι : Type}

private theorem h3cover_same (s : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (c d : Bool) (w : ℂ × ℂ)
    (he : skySpinChart a b z = skySpinChart c d w) (A : ι)
    (hv : AtlasInChart s.O (s.sky c d w) A) :
    AtlasInChart s.O (s.sky a b z) A ∧
      atlasCoord s.phi (s.sky a b z) A = atlasCoord s.phi (s.sky c d w) A := by
  obtain ⟨ho,ht⟩ := s.compatible a b z c d w (Quotient.exact (s := skySpinSetoid) he)
  have hi : s.phi (s.sky a b z).1 (s.sky c d w).1 (s.sky a b z).2 ∈
      s.O (s.sky c d w).1 A := ht.symm ▸ hv
  obtain ⟨h,e⟩ := s.atlas.2.2.2.2.2.2.1 _ _ _ _ ho hi
  rw [ht] at e
  exact ⟨h,e.symm⟩

private theorem h3cover_hol (hr : T_4_2_ray_atlas_chart)
    (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (h : AtlasInChart s.O (s.sky a b z) A) : IsAtlasHolAt s.O s.phi (s.sky a b) z A := by
  obtain ⟨j,hj⟩ := s.holomorphic a b z (Set.mem_univ z)
  exact (hr _ _ _ _ _ _ _ _ _ j s.atlas hj h).1

private theorem h3cover_patch (hr : T_4_2_ray_atlas_chart)
    (s : RawCentralContactSeed ι) (x : SkySpinPoint) :
    ∃ (U : Opens SkySpinPoint) (A : ι) (K : Set H3CoverV) (q : SkySpinPoint → H3CoverV),
      x ∈ U ∧ IsCompact K ∧ K ⊆ s.U A ∧ (∀ y ∈ U, q y ∈ K) ∧
      ∀ a b z, skySpinChart a b z ∈ U → AtlasInChart s.O (s.sky a b z) A ∧
        q (skySpinChart a b z) = atlasCoord s.phi (s.sky a b z) A ∧
        DifferentiableAt ℂ (fun t => q (skySpinChart a b t)) z := by
  classical
  obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
  let A := (s.sky a b z).1
  let p := atlasCoord s.phi (s.sky a b z) A
  have hv : AtlasInChart s.O (s.sky a b z) A :=
    (s.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have hp : p ∈ s.U A := (s.atlas.2.1 A A).2 (s.atlas.2.2.2.2.1 A A hv)
  obtain ⟨r,hr0,hball⟩ := Metric.isOpen_iff.mp (s.atlas.1 A) p hp
  let W := Metric.ball p (r/2)
  let K := Metric.closedBall p (r/2)
  let V := {x : SkySpinPoint | ∃ c d t, skySpinChart c d t = x ∧
    AtlasInChart s.O (s.sky c d t) A ∧ atlasCoord s.phi (s.sky c d t) A ∈ W}
  have read (c d : Bool) (t : ℂ × ℂ) (h : skySpinChart c d t ∈ V) :
      AtlasInChart s.O (s.sky c d t) A ∧ atlasCoord s.phi (s.sky c d t) A ∈ W := by
    obtain ⟨e,g,u,eq,hu,hw⟩ := h
    obtain ⟨h1,h2⟩ := h3cover_same s c d t e g u eq.symm A hu
    exact ⟨h1,h2.symm ▸ hw⟩
  have op : IsOpen V := by
    intro c d
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨h1,h2⟩ := read c d t ht
    obtain ⟨h3,h4⟩ := h3cover_hol hr s c d t A h1
    filter_upwards [h3, h4.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h2)] with u hu hw
    exact ⟨c,d,u,rfl,hu,hw⟩
  have hrep : ∀ y ∈ V, ∃ q ∈ W, ∀ c d t, skySpinChart c d t = y →
      q = atlasCoord s.phi (s.sky c d t) A := by
    rintro y ⟨c,d,t,rfl,hv',hw⟩
    refine ⟨_,hw,?_⟩
    intro e g u he
    exact (h3cover_same s e g u c d t he A hv').2.symm
  choose! q hq hq' using hrep
  refine ⟨⟨V,op⟩,A,K,q,⟨a,b,z,rfl,hv,Metric.mem_ball_self (half_pos hr0)⟩,
    isCompact_closedBall _ _, (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hball,
    fun y hy => Metric.ball_subset_closedBall (hq y hy), ?_⟩
  intro c d t ht
  have h := (read c d t ht).1
  refine ⟨h,hq' _ ht c d t rfl,?_⟩
  apply (h3cover_hol hr s c d t A h).2.congr_of_eventuallyEq
  filter_upwards [(op c d).mem_nhds ht] with u hu
  exact hq' _ hu c d u rfl

/-- The closed-graph condition on the atlas is essential here. Restrict the transition
graph to two compact sets inside the respective chart domains. Its
projection is compact and stays in the genuine transition domain. -/
private theorem h3cover_pair (s : RawCentralContactSeed ι)
    (i j : ι) (K L : Set H3CoverV) (hK : IsCompact K) (hL : IsCompact L)
    (hi : K ⊆ s.U i) (hj : L ⊆ s.U j) :
    ∃ P : Set H3CoverV, IsCompact P ∧ P ⊆ s.O i j ∧
      ∀ x ∈ K, x ∈ s.O i j → s.phi i j x ∈ L → x ∈ P := by
  let G := {p : H3CoverV × H3CoverV | p.1 ∈ K ∧ p.2 ∈ L ∧
    p.1 ∈ s.O i j ∧ s.phi i j p.1 = p.2}
  have hG : IsClosed G := by
    apply isSeqClosed_iff_isClosed.mp
    intro u p hu h
    have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp h
    have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp h
    have hp1 := hK.isClosed.mem_of_tendsto h1 (Eventually.of_forall fun n => (hu n).1)
    have hp2 := hL.isClosed.mem_of_tendsto h2 (Eventually.of_forall fun n => (hu n).2.1)
    refine ⟨hp1,hp2,s.atlas.2.2.2.2.2.2.2 i j _ (hi hp1) _ (hj hp2)
      ⟨fun n => (u n).1,fun n => (hu n).2.2.1,h1,?_⟩⟩
    exact h2.congr' (Eventually.of_forall fun n => (hu n).2.2.2.symm)
  have hGc : IsCompact G := (hK.prod hL).of_isClosed_subset hG
    (fun _ hp => ⟨hp.1,hp.2.1⟩)
  refine ⟨Prod.fst '' G, hGc.image continuous_fst, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hp.2.2.1
  · intro x hx ho hy
    exact ⟨(x,s.phi i j x),⟨hx,hy,ho,rfl⟩,rfl⟩


private theorem relativeDiff (g : B × Vec5 → Vec5) (c : Vec5) (r M : ℝ)
    (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ y ∈ Metric.ball ((0 : B),c) r,
      AnalyticAt ℂ g y ∧ ‖fderiv ℂ (fderiv ℂ g) y‖ ≤ M)
    (R : ℝ) (hR : R < r) (b : B) (y z : Vec5)
    (hb : ‖b‖ ≤ R) (hy : ‖y-c‖ ≤ R) (hz : ‖z-c‖ ≤ R) :
    ‖g (b,y) - (g (b,z) + fderiv ℂ (fun a => g (0,a)) c (y-z))‖ ≤ M * R * ‖y-z‖ := by
  have hp (x : Vec5) (hx : ‖x-c‖ ≤ R) : ‖(b,x) - ((0 : B),c)‖ ≤ R := by
    change ‖(b-0,x-c)‖ ≤ R
    rw [sub_zero,Prod.norm_mk]
    exact max_le hb hx
  have he := supResidualDiff g (0,c) r M hr hM h R hR (b,y) (b,z) (hp y hy) (hp z hz)
  rw [show (b,y) - (b,z) = ((0 : B),y-z) from Prod.ext (sub_self _) rfl,
    Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] at he
  rw [verticalD g c (h _ (Metric.mem_ball_self hr)).1]
  exact he

private theorem verticalReadD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B × E → F) (hf : AnalyticAt ℂ f 0)
    (L : F →L[ℂ] Vec5) (A A' : E →L[ℂ] Vec5) (c d : Vec5) (g : B × Vec5 → Vec5)
    (hg : AnalyticAt ℂ g (0,c))
    (he : ∀ᶠ t in 𝓝 (0 : B × E), L (f t) = g (t.1,c + A t.2) - (d + A' t.2)) (u : E) :
    L (fderiv ℂ f 0 (0,u)) = fderiv ℂ (fun y => g (0,y)) c (A u) - A' u := by
  let i := vertical B E
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using i.continuous.tendsto 0
  have h : AnalyticAt ℂ f (i 0) := by rw [map_zero]; exact hf
  have hr := residualReadD (f ∘ i) (h.comp (i.analyticAt _)) L A A' c d
    (fun y => g (0,y)) hg.curry_right (hi.eventually he) u
  rw [(h.differentiableAt.hasFDerivAt.comp 0 i.hasFDerivAt).fderiv] at hr
  rw [ContinuousLinearMap.comp_apply,map_zero] at hr
  exact hr

omit [NormedSpace ℂ B] in
private theorem shiftDistance {I : Type} (U : I → Opens SkySpinPoint)
    (q : I → SkySpinPoint → Fin 5 → ℂ) (u : B × H3SkySup U 5)
    (i : I) (x : SkySpinPoint) :
    ‖(u.1,q i x + ev U 5 i x u.2) - ((0 : B),q i x)‖ ≤ ‖u‖ := by
  change ‖(u.1-0,q i x + ev U 5 i x u.2 - q i x)‖ ≤ ‖u‖
  rw [sub_zero,add_sub_cancel_left,Prod.norm_mk]
  exact max_le (norm_fst_le u) ((ev_le i x u.2).trans (norm_snd_le u))

private theorem jointThickening [FiniteDimensional ℂ B]
    (G : B × Vec5 → Vec5) (W : Set (B × Vec5)) (hw : IsOpen W)
    (hg : AnalyticOnNhd ℂ G W) (P : Set Vec5) (hp : IsCompact P)
    (hs : ∀ x ∈ P, ((0 : B),x) ∈ W) :
    ∃ r M : ℝ, 0 < r ∧ ∀ x ∈ P, ∀ y ∈ Metric.ball ((0 : B),x) r,
      y ∈ W ∧ AnalyticAt ℂ G y ∧ ‖fderiv ℂ G y‖ ≤ M ∧
        ‖fderiv ℂ (fderiv ℂ G) y‖ ≤ M := by
  let : ProperSpace B := FiniteDimensional.proper ℂ B
  let K := (({0} : Set B) ×ˢ P)
  have hk : IsCompact K := isCompact_singleton.prod hp
  have sub : K ⊆ W := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b = 0 at hb
    subst b
    exact hs x hx
  obtain ⟨r,hr,hrP⟩ := hk.exists_cthickening_subset_open hw sub
  have hcp : IsCompact (Metric.cthickening r K) := hk.cthickening
  have han : AnalyticOnNhd ℂ G (Metric.cthickening r K) := fun y hy => hg y (hrP hy)
  obtain ⟨m,hm⟩ := hcp.exists_bound_of_continuousOn
    (f := fderiv ℂ G) (fun y hy => (han y hy).fderiv.continuousAt.continuousWithinAt)
  obtain ⟨n,hn⟩ := hcp.exists_bound_of_continuousOn
    (f := fderiv ℂ (fderiv ℂ G))
    (fun y hy => (han y hy).fderiv.fderiv.continuousAt.continuousWithinAt)
  refine ⟨r,max m n,hr,?_⟩
  intro x hx y hy
  have h := Metric.thickening_subset_cthickening r K
    (Metric.ball_subset_thickening (show ((0 : B),x) ∈ K from ⟨rfl,hx⟩) r hy)
  exact ⟨hrP h,han y h,(hm y h).trans (le_max_left _ _),(hn y h).trans (le_max_right _ _)⟩

section Residual

variable {J : Type} (U : J → Opens SkySpinPoint)
  (G : J → J → B × (Fin 5 → ℂ) → (Fin 5 → ℂ))
  (q : J → SkySpinPoint → Fin 5 → ℂ) (r M : ℝ)
  (hr : 0 < r) (hM : 0 ≤ M)
  (hq : ∀ i a b z, skySpinChart a b z ∈ U i →
    DifferentiableAt ℂ (fun y => q i (skySpinChart a b y)) z)
  (geom : ∀ i j x, x ∈ U i → x ∈ U j →
    G i j (0,q i x) = q j x ∧
    ∀ y ∈ Metric.ball ((0 : B),q i x) r, AnalyticAt ℂ (G i j) y ∧
      ‖fderiv ℂ (G i j) y‖ ≤ M ∧ ‖fderiv ℂ (fderiv ℂ (G i j)) y‖ ≤ M)

private abbrev shiftQ (u : B × H3SkySup U 5) (i : J) (x : SkySpinPoint) :=
  q i x + ev U 5 i x u.2

private abbrev rawDefect (u : B × H3SkySup U 5) (ij : J × J) (x : SkySpinPoint) :=
  G ij.1 ij.2 (u.1,shiftQ U q u ij.1 x) - shiftQ U q u ij.2 x

private abbrev jacQ (i j : J) (x : SkySpinPoint) :=
  fderiv ℂ (fun y => G i j (0,y)) (q i x)

omit [NormedSpace ℂ B] in
private theorem shift_mem (u : B × H3SkySup U 5) (hu : u ∈ Metric.ball 0 r)
    (i : J) (x : SkySpinPoint) :
    (u.1,shiftQ U q u i x) ∈ Metric.ball ((0 : B),q i x) r := by
  rw [Metric.mem_ball,dist_eq_norm]
  exact (shiftDistance U q u i x).trans_lt (ballBound u hu)

include hr hM geom in
private theorem shift_bound (u : B × H3SkySup U 5) (hu : u ∈ Metric.ball 0 r)
    (i j : J) (x : SkySpinPoint) (hi : x ∈ U i) (hj : x ∈ U j) :
    ‖G i j (u.1,shiftQ U q u i x) - q j x‖ ≤ M * ‖u‖ := by
  obtain ⟨e,h⟩ := geom i j x hi hj
  have he := (convex_ball ((0 : B),q i x) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h y hy).1.differentiableAt) (fun y hy => (h y hy).2.1)
    (Metric.mem_ball_self hr) (shift_mem U q r u hu i x)
  rw [e] at he
  exact he.trans (mul_le_mul_of_nonneg_left (shiftDistance U q u i x) hM)

include hr hM geom hq in
private theorem residual_exists :
    ∃ f : B × H3SkySup U 5 → H3SkySup (edges U) 5, ∀ u ∈ Metric.ball 0 r,
      ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) 5 (i,j) x (f u) = rawDefect U G q u (i,j) x ∧
        ‖ev (edges U) 5 (i,j) x (f u)‖ ≤ (M+1)*r := by
  classical
  have lift (u : B × H3SkySup U 5) (hu : u ∈ Metric.ball 0 r) :
      ∃ w : H3SkySup (edges U) 5, ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) 5 (i,j) x w = rawDefect U G q u (i,j) x ∧
        ‖ev (edges U) 5 (i,j) x w‖ ≤ (M+1)*r := by
    have bd (i j : J) (x : SkySpinPoint) (hi : x ∈ U i) (hj : x ∈ U j) :
        ‖rawDefect U G q u (i,j) x‖ ≤ (M+1)*r := by
      dsimp only [rawDefect,shiftQ]
      rw [← sub_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul,one_mul]
      have hun : ‖u‖ < r := ballBound (E := B × H3SkySup U 5) u hu
      have h := hun.le
      exact add_le_add ((shift_bound U G q r M hr hM geom u hu i j x hi hj).trans
        (mul_le_mul_of_nonneg_left h hM)) (((ev_le j x u.2).trans (norm_snd_le u)).trans h)
    have dh (i : J) (a b : Bool) (z : ℂ × ℂ) (hz : skySpinChart a b z ∈ U i) :
        DifferentiableAt ℂ (fun y => shiftQ U q u i (skySpinChart a b y)) z :=
      (hq i a b z hz).add (H3SkySup.hol i a b z hz u.2)
    have dh' (ij : J × J) (a b : Bool) (z : ℂ × ℂ) (hz : skySpinChart a b z ∈ edges U ij) :
        DifferentiableAt ℂ (fun y => rawDefect U G q u ij (skySpinChart a b y)) z := by
      have an := ((geom ij.1 ij.2 _ hz.1 hz.2).2 _ (shift_mem U q r u hu ij.1 _)).1
      exact (an.curry_right.differentiableAt.comp z (dh ij.1 a b z hz.1)).sub (dh ij.2 a b z hz.2)
    obtain ⟨w,hw⟩ := H3SkySup.realize (edges U) (rawDefect U G q u) dh'
      (C := (M+1)*r) (by positivity) (fun ij x hx => bd ij.1 ij.2 x hx.1 hx.2)
    refine ⟨w,?_⟩
    intro i j x hi hj
    rw [hw (i,j) x ⟨hi,hj⟩]
    exact ⟨rfl,bd i j x hi hj⟩
  choose! f hf using lift
  exact ⟨f,hf⟩

include hr hM geom hq in
private theorem triple_test :
    ∃ L : H3SkySup (edges U) 5 →L[ℂ] H3SkySup (faces U) 5,
      ∀ w i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
        ev (faces U) 5 (i,j,k) x (L w) = ev (edges U) 5 (i,k) x w -
          (ev (edges U) 5 (j,k) x w + jacQ G q j k x (ev (edges U) 5 (i,j) x w)) := by
  let F (p : J × J × J) (x : SkySpinPoint) :=
    triCLM (E := H3SkySup (edges U) 5) (ev (edges U) 5 (p.1,p.2.2) x)
      (ev (edges U) 5 (p.2.1,p.2.2) x)
      ((jacQ G q p.2.1 p.2.2 x).comp (ev (edges U) 5 (p.1,p.2.1) x))
  have hhol (w : H3SkySup (edges U) 5) (p : J × J × J) (a b : Bool) (z : ℂ × ℂ)
      (hz : skySpinChart a b z ∈ faces U p) :
      DifferentiableAt ℂ (fun y => F p (skySpinChart a b y) w) z := by
    obtain ⟨i,j,k⟩ := p
    obtain ⟨⟨hi,hj⟩,hk⟩ := hz
    have an := ((geom j k _ hj hk).2 _ (Metric.mem_ball_self hr)).1
    have d := an.curry_right.fderiv.differentiableAt.comp z (hq j a b z hj)
    exact (H3SkySup.hol (U := edges U) (i,k) a b z ⟨hi,hk⟩ w).sub
      ((H3SkySup.hol (U := edges U) (j,k) a b z ⟨hj,hk⟩ w).add (d.clm_apply (H3SkySup.hol (U := edges U) (i,j) a b z ⟨hi,hj⟩ w)))
  have bd (p : J × J × J) (x : SkySpinPoint) (hx : x ∈ faces U p)
      (w : H3SkySup (edges U) 5) : ‖F p x w‖ ≤ (1+(1+M))*‖w‖ := by
    obtain ⟨i,j,k⟩ := p
    have h0 := (geom j k x hx.1.2 hx.2).2 _ (Metric.mem_ball_self hr)
    have hJ : ‖jacQ G q j k x‖ ≤ M := vertNorm (G j k) (q j x) h0.1 M hM h0.2.1
    change ‖ev (edges U) 5 (i,k) x w -
      (ev (edges U) 5 (j,k) x w + jacQ G q j k x (ev (edges U) 5 (i,j) x w))‖ ≤ _
    rw [add_mul,one_mul,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ev_le _ _ w)
      ((norm_add_le _ _).trans (add_le_add (ev_le _ _ w)
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hJ (ev_le _ _ w) (norm_nonneg _) hM)))))
  obtain ⟨L,hL⟩ := H3SkySup.liftCLM (faces U) F hhol (C := 1+(1+M)) (by positivity) bd
  exact ⟨L,fun w i j k x hi hj hk => hL (i,j,k) x ⟨⟨hi,hj⟩,hk⟩ w⟩

variable (f : B × H3SkySup U 5 → H3SkySup (fun ij : J × J => U ij.1 ⊓ U ij.2) 5)
  (hf : ∀ u ∈ Metric.ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
    ev (fun ij : J × J => U ij.1 ⊓ U ij.2) 5 (i,j) x (f u) = G i j (u.1,q i x + ev U 5 i x u.2) - (q j x + ev U 5 j x u.2) ∧
    ‖ev (fun ij : J × J => U ij.1 ⊓ U ij.2) 5 (i,j) x (f u)‖ ≤ (M+1)*r)

include hr hM hf geom in
private theorem residual_analytic (complete : T_h_3_sky_sup_complete_v5)
    (weak : T_h_3_norming_analytic_v4) : AnalyticAt ℂ f 0 := by
  let : CompleteSpace (H3SkySup (edges U) 5) := (complete _ _ _).1
  let T := {p : (J × J) × SkySpinPoint × Fin 5 // p.2.1 ∈ edges U p.1}
  let obs : T → H3SkySup (edges U) 5 →L[ℂ] ℂ := fun p =>
    (ContinuousLinearMap.proj p.val.2.2 : Vec5 →L[ℂ] ℂ).comp
      (ev (edges U) 5 p.val.1 p.val.2.1)
  refine weak obs ?_ f r ((M+1)*r) hr (by positivity) ?_ ?_
  · intro w C hC hw
    apply H3SkySup.bound w hC
    intro ij x hx
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro k
    exact hw ⟨(ij,x,k),hx⟩
  · rintro ⟨⟨⟨i,j⟩,x,k⟩,hx⟩ u hu
    have hshift (i : J) : AnalyticAt ℂ (fun t => shiftQ U q t i x) u :=
      (analyticAt_const (v := q i x)).add (((ev U 5 i x).analyticAt u.2).comp
        (f := Prod.snd) analyticAt_snd)
    have an := ((geom i j x hx.1 hx.2).2 _ (shift_mem U q r u hu i x)).1
    have hv : AnalyticAt ℂ (fun t => rawDefect U G q t (i,j) x) u :=
      (an.comp₂ (f := Prod.fst) (g := fun t => shiftQ U q t i x) analyticAt_fst (hshift i)).sub (hshift j)
    have hw := ((ContinuousLinearMap.proj k : Vec5 →L[ℂ] ℂ).analyticAt _).comp hv
    apply hw.congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with t ht
    exact congrFun (hf t ht i j x hx.1 hx.2).1.symm k
  · rintro ⟨⟨⟨i,j⟩,x,k⟩,hx⟩ u hu
    exact (norm_le_pi_norm (ev (edges U) 5 (i,j) x (f u)) k).trans
      (hf u hu i j x hx.1 hx.2).2

include hr hf geom in
private theorem residual_deriv (an : AnalyticAt ℂ f 0)
    (u : H3SkySup U 5) (i j : J) (x : SkySpinPoint) (hi : x ∈ U i) (hj : x ∈ U j) :
    ev (edges U) 5 (i,j) x (fderiv ℂ f 0 (0,u)) =
      jacQ G q i j x (ev U 5 i x u) - ev U 5 j x u := by
  refine verticalReadD (E := H3SkySup U 5) (F := H3SkySup (edges U) 5)
    f an (ev (edges U) 5 (i,j) x) (ev U 5 i x) (ev U 5 j x) (q i x) (q j x)
    (G i j) (((geom i j x hi hj).2 _ (Metric.mem_ball_self hr)).1) ?_ u
  filter_upwards [Metric.ball_mem_nhds (0 : B × H3SkySup U 5) hr] with t ht
  exact (hf t ht i j x hi hj).1

include hr hM hf geom in
/-- In a triple overlap the two middle-chart inputs have exactly equal
base coordinates. Their vertical difference is the first residual. -/
private theorem residual_remainder
    (hC : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ∀ t ∈ Metric.ball ((0 : B),q i x) r,
        (t.1,G i j t) ∈ Metric.ball ((0 : B),q j x) r →
        G j k (t.1,G i j t) = G i k t)
    (L : H3SkySup (edges U) 5 →L[ℂ] H3SkySup (faces U) 5)
    (hL : ∀ w i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ev (faces U) 5 (i,j,k) x (L w) = ev (edges U) 5 (i,k) x w -
        (ev (edges U) 5 (j,k) x w + jacQ G q j k x (ev (edges U) 5 (i,j) x w))) :
    ((fun u => L (f u)) =O[𝓝 0] fun u => ‖u‖ * ‖f u‖) := by
  apply IsBigO.of_bound (M*(M+1))
  have hsmall := scaledSmall (B × H3SkySup U 5) M r hr
  filter_upwards [hsmall,Metric.ball_mem_nhds (0 : B × H3SkySup U 5) hr] with u hR hu
  rw [Real.norm_of_nonneg (show 0 ≤ ‖u‖ * ‖f u‖ from mul_nonneg (norm_nonneg u) (norm_nonneg (f u)))]
  apply H3SkySup.bound _ (by positivity)
  rintro ⟨i,j,k⟩ x ⟨⟨hi,hj⟩,hk⟩
  let y := G i j (u.1,shiftQ U q u i x)
  let z := shiftQ U q u j x
  have hy : ‖y - q j x‖ ≤ (M+1)*‖u‖ :=
    (shift_bound U G q r M hr hM geom u hu i j x hi hj).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u))
  have hz : ‖z - q j x‖ ≤ (M+1)*‖u‖ := by
    rw [show z = q j x + ev U 5 j x u.2 from rfl,add_sub_cancel_left, add_mul,one_mul]
    exact ((ev_le j x u.2).trans (norm_snd_le u)).trans (le_add_of_nonneg_left (by positivity))
  have hb : ‖u.1‖ ≤ (M+1)*‖u‖ := by
    rw [add_mul,one_mul]
    exact (norm_fst_le u).trans (le_add_of_nonneg_left (by positivity))
  have hmem : (u.1,y) ∈ Metric.ball ((0 : B),q j x) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(u.1-0,y-q j x)‖ < r
    rw [sub_zero,Prod.norm_mk]
    exact (max_le hb hy).trans_lt hR
  have coc : G j k (u.1,y) = G i k (u.1,shiftQ U q u i x) :=
    hC i j k x hi hj hk _ (shift_mem U q r u hu i x) hmem
  have hdiff : ev (edges U) 5 (i,j) x (f u) = y-z := (hf u hu i j x hi hj).1
  have ht := relativeDiff (G j k) (q j x) r M hr hM
    (fun t ht => ⟨((geom j k x hj hk).2 t ht).1, ((geom j k x hj hk).2 t ht).2.2⟩)
    _ hR u.1 y z hb hy hz
  rw [hL _ i j k x hi hj hk, (hf u hu i k x hi hk).1, (hf u hu j k x hj hk).1,hdiff]
  change ‖(G i k (u.1,shiftQ U q u i x) - shiftQ U q u k x) -
    ((G j k (u.1,z) - shiftQ U q u k x) + jacQ G q j k x (y-z))‖ ≤ _
  rw [← coc, ← sub_sub,sub_sub_sub_cancel_right,sub_sub]
  refine ht.trans ?_
  rw [← hdiff,← mul_assoc M, mul_assoc (M*(M+1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ev_le (i,j) x (f u))
    (norm_nonneg u)) (by positivity)

end Residual


private theorem relBounds [FiniteDimensional ℂ B] (s : RelativeContactSeed B ι)
    (i j : ι) (K L : Set H3CoverV) (hK : IsCompact K) (hL : IsCompact L)
    (hi : K ⊆ s.U 0 i) (hj : L ⊆ s.U 0 j) :
    ∃ r M : ℝ, 0 < r ∧ ∀ x ∈ K, x ∈ s.O 0 i j → s.phi 0 i j x ∈ L →
      ∀ y ∈ Metric.ball ((0 : B),x) r,
        (y.1 ∈ s.V ∧ y.2 ∈ s.O y.1 i j) ∧ AnalyticAt ℂ (s.changeChart i j) y ∧
        ‖fderiv ℂ (s.changeChart i j) y‖ ≤ M ∧
        ‖fderiv ℂ (fderiv ℂ (s.changeChart i j)) y‖ ≤ M := by
  obtain ⟨P,hP,hO,hmem⟩ := h3cover_pair s.central i j K L hK hL hi hj
  obtain ⟨r,M,hr,h⟩ := jointThickening (s.changeChart i j) _ (s.overlap i j)
    (s.transition i j) P hP (fun _ hx => ⟨s.zero,hO hx⟩)
  exact ⟨r,M,hr,fun x hx hv hy => h _ (hmem x hx hv hy)⟩

private theorem relCover [FiniteDimensional ℂ B] (hc : T_4_2_spin_sky_compact_homeomorph)
    (hr : T_4_2_ray_atlas_chart) (seed : RelativeContactSeed B ι) :
    ∃ (I : Type) (_ : Fintype I) (U : I → Opens SkySpinPoint)
      (A : I → ι) (q : I → SkySpinPoint → Fin 5 → ℂ) (r M : ℝ),
      0 < r ∧ 0 ≤ M ∧
      (∀ x, ∃ i, x ∈ U i) ∧
      (∀ i a b z, skySpinChart a b z ∈ U i →
        AtlasInChart (seed.O 0) (seed.sky a b z) (A i) ∧
        q i (skySpinChart a b z) = atlasCoord (seed.phi 0) (seed.sky a b z) (A i) ∧
        DifferentiableAt ℂ (fun y => q i (skySpinChart a b y)) z) ∧
      ∀ i j x, x ∈ U i → x ∈ U j →
        let g := seed.changeChart (A i) (A j)
        g (0,q i x) = q j x ∧
        ∀ y ∈ Metric.ball ((0 : B),q i x) r,
          (y.1 ∈ seed.V ∧ y.2 ∈ seed.O y.1 (A i) (A j)) ∧ AnalyticAt ℂ g y ∧
          ‖fderiv ℂ g y‖ ≤ M ∧ ‖fderiv ℂ (fderiv ℂ g) y‖ ≤ M := by
  classical
  let s := seed.central
  choose U A K q hU hK hi hq hread using h3cover_patch hr s
  obtain ⟨t,ht⟩ := hc.1.elim_finite_subcover (fun x => (U x : Set SkySpinPoint))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hU x⟩)
  choose r M hr' hbound using fun i j : ↥t =>
    relBounds seed (A i.val) (A j.val) (K i.val) (K j.val)
      (hK i.val) (hK j.val) (hi i.val) (hi j.val)
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, δ < r i j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    exact mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (hr' i j))
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (small.and pos).exists
  have large : ∀ᶠ N in atTop, ∀ i j, M i j ≤ N :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨N,hN,hN'⟩ := (large.and (eventually_ge_atTop 0)).exists
  refine ⟨↥t,inferInstance,fun i => U i.val,fun i => A i.val,fun i => q i.val,δ,N,
    hδ',hN',?_,fun i => hread i.val,?_⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,hxy⟩
  intro i j x hxi hxj
  have base : q i.val x ∈ s.O (A i.val) (A j.val) ∧
      s.phi (A i.val) (A j.val) (q i.val x) = q j.val x := by
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    change skySpinChart a b z ∈ U i.val at hxi
    change skySpinChart a b z ∈ U j.val at hxj
    obtain ⟨vi,ei,_⟩ := hread i.val a b z hxi
    obtain ⟨vj,ej,_⟩ := hread j.val a b z hxj
    change q i.val (skySpinChart a b z) ∈ _ ∧
      s.phi _ _ (q i.val (skySpinChart a b z)) = q j.val (skySpinChart a b z)
    rw [ei,ej]
    let p := s.sky a b z
    have h1 := s.atlas.2.2.2.2.1 p.1 (A i.val) vi
    have h2 := s.atlas.2.2.2.2.2.1 p.1 (A i.val) _ vi
    have h3 : s.phi (A i.val) p.1 (s.phi p.1 (A i.val) p.2) ∈ s.O p.1 (A j.val) := by
      rw [h2]
      exact vj
    obtain ⟨ho,he⟩ := s.atlas.2.2.2.2.2.2.1 _ _ _ _ h1 h3
    rw [h2] at he
    exact ⟨ho,he.symm⟩
  refine ⟨base.2,?_⟩
  intro y hy
  obtain ⟨ho,ha,h₁,h₂⟩ := hbound i j _ (hq i.val _ hxi) base.1
    (by change s.phi (A i.val) (A j.val) (q i.val x) ∈ K j.val; rw [base.2]; exact hq j.val _ hxj) y (Metric.ball_subset_ball (hδ i j).le hy)
  exact ⟨ho,ha,h₁.trans (hN i j),h₂.trans (hN i j)⟩


theorem S_h_3_relative_sup_family_v4_v1 (hcpt : T_4_2_spin_sky_compact_homeomorph)
    (hray : T_4_2_ray_atlas_chart)
    (complete : T_h_3_sky_sup_complete_v5) (weak : T_h_3_norming_analytic_v4)
    (lin : T_h_3_raw_sup_exact_v4) (ten : T_h_3_raw_ten_marking_v4)
    (chart : T_h_3_passive_chart_v4) : T_h_3_relative_sup_family_v4 := by
  intro B ι _ _ _ seed grid
  let s := seed.central
  let : ProperSpace B := FiniteDimensional.proper ℂ B
  obtain ⟨I,hI,U,A,c,r,M,hr,hM,hcov,hc,hg⟩ := relCover hcpt hray seed
  let G := fun i j => seed.changeChart (A i) (A j)
  have hc' := fun i a b z hz => (hc i a b z hz).2.2
  have geom : ∀ i j x, x ∈ U i → x ∈ U j →
      G i j (0,c i x) = c j x ∧
      ∀ y ∈ Metric.ball ((0 : B),c i x) r, AnalyticAt ℂ (G i j) y ∧
        ‖fderiv ℂ (G i j) y‖ ≤ M ∧ ‖fderiv ℂ (fderiv ℂ (G i j)) y‖ ≤ M :=
    fun i j x hi hj => ⟨(hg i j x hi hj).1,fun t ht => ((hg i j x hi hj).2 t ht).2⟩
  obtain ⟨f,hf⟩ := residual_exists U G c r M hr hM hc' geom
  obtain ⟨L,hL⟩ := triple_test U G c r M hr hM hc' geom
  have an := residual_analytic U G c r M hr hM geom f hf complete weak
  have hf0 : f 0 = 0 := by
    apply H3SkySup.ext
    rintro ⟨i,j⟩ x hx
    rw [(hf 0 (Metric.mem_ball_self hr) i j x hx.1 hx.2).1, map_zero]
    change G i j (0,c i x + ev U 5 i x 0) - (c j x + ev U 5 j x 0) = 0
    rw [map_zero,map_zero,add_zero,add_zero,(geom i j x hx.1 hx.2).1,sub_self]
  have hO := residual_remainder U G c r M hr hM geom f hf (by
    intro i j k x hi hj hk t ht ht'
    have h1 := ((hg i j x hi hj).2 t ht).1
    have h2 := ((hg j k x hj hk).2 _ ht').1
    exact ((seed.atlas _ h1.1).2.2.2.2.2.2.1 _ _ _ _ h1.2 h2.2).2) L hL
  let D := (fderiv ℂ f 0).comp (vertical B (H3SkySup U 5))
  obtain ⟨hex,hker⟩ := lin s U A c M hM hcov
    (fun i a b z hz => ⟨(hc i a b z hz).1,(hc i a b z hz).2.1⟩)
    (fun i j x hi hj => by
      have h0 := (geom i j x hi hj).2 _ (Metric.mem_ball_self hr)
      exact vertNorm (G i j) (c i x) h0.1 M hM h0.2.1)
    D (residual_deriv U G c r M hr geom f hf an)
  have hlin : ∀ w, L w = 0 ↔ ∃ u, D u = w := by
    intro w
    rw [← hex]
    constructor
    · intro hw i j k x hi hj hk
      have he := hL w i j k x hi hj hk
      rw [hw,map_zero] at he
      exact sub_eq_zero.mp he.symm
    · intro hw
      apply H3SkySup.ext
      rintro ⟨i,j,k⟩ x ⟨⟨hi,hj⟩,hk⟩
      rw [hL w i j k x hi hj hk,map_zero]
      exact sub_eq_zero.mpr (hw i j k x hi hj hk)
  obtain ⟨a,b,z,C,ell,hvis,hbij,hgrid,hquot⟩ := ten ι s
  obtain ⟨mark,hm,hw⟩ := hker _ a b z C ell hvis hbij
  let : CompleteSpace (H3SkySup U 5) := (complete _ U 5).1
  let : CompleteSpace (H3SkySup (fun ij : I × I => U ij.1 ⊓ U ij.2) 5) :=
    (complete _ _ 5).1
  let : CompleteSpace
      (H3SkySup (fun ijk : I × I × I => U ijk.1 ⊓ U ijk.2.1 ⊓ U ijk.2.2) 5) :=
    (complete _ _ 5).1
  have hm' : ∀ t : MarkSpace, ∃! x, fderiv ℂ f 0 (0,x) = 0 ∧ mark x = t := by
    intro t
    exact hm t
  obtain ⟨p,hp,hp0,hpd,hsol,huniq⟩ := chart (W := B) (P := MarkSpace)
    (E := H3SkySup U 5)
    (F := H3SkySup (fun ij : I × I => U ij.1 ⊓ U ij.2) 5)
    (G := H3SkySup (fun ijk : I × I × I => U ijk.1 ⊓ U ijk.2.1 ⊓ U ijk.2.2) 5)
    f L mark an hf0 hO hlin hm'
  let e : Fin 4 ≃ FixedTangent.Index := Fintype.equivOfCardEq (by
    change Fintype.card (Fin 4) = Fintype.card (Fin 2 × Fin 2)
    simp)
  let q := familyRead U c p e
  have hq : q 0 = c := by
    funext i x
    simp only [q,familyRead,map_zero,hp0,add_zero]
  let sol := fun (b : B) (u : H3SkySup U 5) => ∀ i j x, x ∈ U i → x ∈ U j →
    c i x + ev U 5 i x u ∈ seed.O b (A i) (A j) ∧
    seed.phi b (A i) (A j) (c i x + ev U 5 i x u) = c j x + ev U 5 j x u
  have real : ∀ᶠ u in 𝓝 (0 : B × H3SkySup U 5), sol u.1 u.2 ↔ f u = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : B × H3SkySup U 5) hr] with u hu
    constructor
    · intro h
      apply H3SkySup.ext
      rintro ⟨i,j⟩ x ⟨hi,hj⟩
      rw [map_zero,(hf u hu i j x hi hj).1]
      exact sub_eq_zero.mpr (h i j x hi hj).2
    · intro h i j x hi hj
      have he := (hf u hu i j x hi hj).1
      rw [h,map_zero] at he
      exact ⟨((hg i j x hi hj).2 _ (shift_mem U c r u hu i x)).1.2,sub_eq_zero.mp he.symm⟩
  have hp' : Tendsto (fun t : B × MarkSpace => (t.1,p t)) (𝓝 0) (𝓝 0) := by
    have ht := (continuous_fst.tendsto (0 : B × MarkSpace)).prodMk_nhds hp.continuousAt.tendsto
    rw [hp0] at ht
    exact ht
  have hsol' : ∀ᶠ t in 𝓝 (0 : B × MarkSpace), sol t.1 (p t) ∧ mark (p t) = t.2 := by
    filter_upwards [hsol,hp'.eventually real] with t ht he
    exact ⟨he.mpr ht.1,ht.2⟩
  have huniq' : ∀ᶠ u in 𝓝 (0 : B × H3SkySup U 5), sol u.1 u.2 → p (u.1,mark u.2) = u.2 := by
    filter_upwards [huniq,real] with u hu he
    exact fun h => hu (he.mp h)
  have hg1 (j : Fin 4) : a (.inl j) = false := (hgrid j).1
  have hg2 (j : Fin 4) : b (.inl j) = false := (hgrid j).2.1
  have hg3 (j : Fin 4) : z (.inl j) = grid j := (hgrid j).2.2.1
  have hg4 (j : Fin 4) : ell (.inl j) =
      s.alpha (C (.inl j)) (atlasCoord s.phi (s.sky false false (grid j)) (C (.inl j))) :=
    (hgrid j).2.2.2
  refine ⟨I,hI,U,A,q,fun j => C (.inl j),e,hcov,?_,?_,?_,?_,?_,?_⟩
  · rw [hq]
    exact fun i a b z hz => ⟨(hc i a b z hz).1,(hc i a b z hz).2.1⟩
  · have he : Tendsto (familyIn B e) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (familyIn B e).continuous.tendsto 0
    filter_upwards [familyJoint U c complete hc' p e hp, he.eventually hsol'] with t ht ht'
    exact ⟨ht,ht'.1⟩
  · intro j
    have h := hvis (.inl j)
    rw [hg1,hg2,hg3] at h
    exact h
  · intro v
    obtain ⟨w,hg',hread,hmarks⟩ := hw (fderiv ℂ p 0 (0,markIn e v)) (hpd (0,markIn e v)).1
    refine ⟨w,hg',fun i a b z hz => (familyD U c p e hp i _ v).trans (hread i a b z hz),?_⟩
    intro j
    have h := hmarks (.inl j)
    rw [hg1,hg2,hg3,hg4] at h
    exact h.trans (congrFun (hpd (0,markIn e v)).2 (.inl j))
  · intro w hw'
    have h := hquot w hw'
    simp only [hg1,hg2,hg3,hg4] at h
    exact h
  · rw [hq]
    refine ⟨p,mark,hp,hp0,?_,hsol',huniq',?_⟩
    · intro t i x
      change c i x + ev U 5 i x (p (t.1,markIn e t.2)) = _
      rw [markIn_eq]
    · intro R _ _
      exact parameterClassification (B := B) (E := H3SkySup U 5) (R := R) sol p mark hsol' huniq'

end ProjectiveTwistorEinsteinGerms.Cards
