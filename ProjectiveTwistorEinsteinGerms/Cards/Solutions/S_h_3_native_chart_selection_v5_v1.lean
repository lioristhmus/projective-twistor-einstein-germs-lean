module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_chart_selection_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_incidence_cover_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_vertex_germs_v5
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

private lemma foldPair {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y,g y)) x := by
  have heq : (fun y => (f y,g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) :=
    funext fun y => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma frozen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {X : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    (h : AnalyticOnNhd ℂ (fun t : E × F1PhasePt => f t.1 t.2) (W ×ˢ X))
    (p : E) (hp : p ∈ W) : AnalyticOnNhd ℂ (f p) X := by
  intro z hz
  exact AnalyticAt.comp (f := fun t : F1PhasePt => (p,t))
    (g := fun t : E × F1PhasePt => f t.1 t.2)
    (h _ ⟨hp,hz⟩) (foldPair analyticAt_const analyticAt_id)

private lemma h3edge_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h3edge_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3edge_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma inverseForm {f g : F1PhasePt → F1PhasePt} {q : F1PhasePt}
    (af : AnalyticAt ℂ f (g q)) (ag : AnalyticAt ℂ g q)
    (h : ∀ᶠ z in 𝓝 q, f (g z) = z)
    (e : ∀ v : F1PhasePt, ∑ k : Fin 3, (f (g q)).2 k * (fderiv ℂ f (g q) v).1 k =
      ∑ k : Fin 3, (g q).2 k * v.1 k) :
    ∀ v : F1PhasePt, ∑ k : Fin 3, (g q).2 k * (fderiv ℂ g q v).1 k =
      ∑ k : Fin 3, q.2 k * v.1 k := by
  intro v
  have hi : f ∘ g =ᶠ[𝓝 q] id := h
  have d := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp q af.differentiableAt ag.differentiableAt, fderiv_id] at d
  have D : fderiv ℂ f (g q) (fderiv ℂ g q v) = v :=
    DFunLike.congr_fun d v
  have ht := e (fderiv ℂ g q v)
  rw [D,h.self_of_nhds] at ht
  exact ht.symm

theorem S_h_3_native_chart_selection_v5_v1 (cover : T_h_3_native_incidence_cover_v5)
    (germs : T_h_3_native_vertex_germs_v5) :
    T_h_3_native_chart_selection_v5 := by
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift oΩ zΩ sub eq val J O₀ O P op zp pin loc pt Native
  obtain ⟨V,oV,zV,γ,lab,dom,up,down,real,_,cov⟩ :=
    cover s Q geom Ω L S A τ c lift oΩ zΩ sub eq val P op zp pin loc pt
  have selectN : ∀ j : γ, ∃ x : H3JointVertexV5 (D × MPt), x.W ×ˢ x.V = dom j ∧
      H3VertexRealizesV5 O (lab j) x ∧ Native (lab j) (x.W ×ˢ x.V) x.up x.down := by
    intro j
    obtain ⟨b,q,W,U,N,r,z,t,X,Y,f,g,_,_,_,_,_,hd,h⟩ := real j
    have gg := germs O b (lab j) q W U N r z t X Y f g (up j) (down j) h
    obtain ⟨on',_,_,patch,_,charts,hz,ht,subY,_,_,_,oy,cy,ys,af,ag,rel,_⟩ := h
    let V' := Metric.ball q r
    let R := h3Tube V' z t
    let x : H3JointVertexV5 (D × MPt) := ⟨N,V',z,t,Y,f,g,up j,down j⟩
    have ox : IsOpen R := h3edge_isOpen_h3Tube Metric.isOpen_ball _ _
    have cx : f1IsConic R := h3edge_isConic_h3Tube _ _ _
    refine ⟨x,hd.symm,⟨Metric.isOpen_ball,hz,ht,?_,fun p hp => ys.trans (subY p hp),
      fun p hp => (rel p hp).1,?_⟩,?_⟩
    · refine ⟨on',ox,oy,cx,cy,af,ag,fun p hp => (rel p hp).2.2.2.1,
        fun p hp => (rel p hp).2.2.2.2.1,?_,?_,?_,?_,?_⟩
      · intro p hp u hu _
        have m := rel p hp
        exact ⟨m.2.1 u hu,gg.1 p hp u hu,m.2.2.2.2.2.1 u hu⟩
      · intro p hp u hu m
        have r0 := rel p hp
        refine ⟨r0.2.2.1 u hu,gg.2 p hp u hu m,?_⟩
        exact inverseForm (frozen af _ hp _ m) (frozen ag _ hp _ hu)
          (Filter.eventually_of_mem (oy.mem_nhds hu) fun t h => r0.2.2.1 t h)
          (r0.2.2.2.2.2.1 _ m)
      · intro p hp S' T' os cs ss ot ct st m
        exact (rel p hp).2.2.2.2.2.2.2.1 S' T' os cs
          (ss.trans (ys.trans (subY p hp))) ot ct st m
      · intro p hp S' T' os cs ss ot ct st m
        exact (rel p hp).2.2.2.2.2.2.2.2.1 S' T' os cs ss ot ct
          (fun a ha => ⟨st ha,ss (m ha)⟩) m
      · intro p hp S' T' os cs ss ot ct st _ m
        have r0 := (rel p hp).2.2.2.2.2.2.2.2.2
        exact ⟨r0.1 S' os cs (fun a ha => ⟨ss ha,st (m ha)⟩),r0.2 T' ot ct st⟩
    · intro p hp u hu t' hn
      have σ := patch p hp
      have m : ((![0,u 0,u 1], ![t',0,0]) : F1PhasePt) ∈ R ∩ h3Lambda0Set :=
        ⟨h3edge_axis_mem hu hz ht hn,rfl,rfl,rfl,hn⟩
      refine ⟨?_,(rel p hp).2.2.2.2.2.2.1 _ m⟩
      have hq := charts p hp u hu
      rw [← σ] at hq
      exact hq
    · change Native (lab j) (N ×ˢ Metric.ball q r) (up j) (down j)
      rw [← hd]
      exact real j
  choose N ok using selectN
  refine ⟨V,oV,zV,γ,lab,N,fun j => (ok j).2,?_⟩
  intro b hb i u h
  obtain ⟨j,hj,h'⟩ := cov b hb i u h
  rw [← (ok j).1] at h'
  exact ⟨j,hj,h'⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
