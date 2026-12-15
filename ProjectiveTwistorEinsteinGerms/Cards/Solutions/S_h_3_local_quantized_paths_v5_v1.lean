module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_quantized_paths_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_operator_paths_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_paired_quantization_parents_v5
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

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

private lemma composed {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {p : D × MPt} {z : F1PhasePt}
    (f h : (D × MPt) → F1PhasePt → F1PhasePt)
    (g : D → F1PhasePt → F1PhasePt)
    (hf : AnalyticAt ℂ (fun t : (D × MPt) × F1PhasePt => f t.1 t.2) (p,z))
    (hg : AnalyticAt ℂ (fun t : D × F1PhasePt => g t.1 t.2) (p.1,f p z))
    (hh : AnalyticAt ℂ (fun t : (D × MPt) × F1PhasePt => h t.1 t.2) (p,g p.1 (f p z))) :
    AnalyticAt ℂ (fun t : (D × MPt) × F1PhasePt =>
      h t.1 (g t.1.1 (f t.1 t.2))) (p,z) := by
  have hp : AnalyticAt ℂ (fun t : (D × MPt) × F1PhasePt => t.1.1) (p,z) :=
    analyticAt_fst.comp analyticAt_fst
  have hg' : AnalyticAt ℂ (fun t : (D × MPt) × F1PhasePt =>
      g t.1.1 (f t.1 t.2)) (p,z) :=
    AnalyticAt.comp (f := fun t : (D × MPt) × F1PhasePt => (t.1.1,f t.1 t.2))
      (g := fun t : D × F1PhasePt => g t.1 t.2) hg (foldPair hp hf)
  exact AnalyticAt.comp (f := fun t : (D × MPt) × F1PhasePt =>
    (t.1,g t.1.1 (f t.1 t.2))) (g := fun t : (D × MPt) × F1PhasePt =>
    h t.1 t.2) hh (foldPair analyticAt_fst hg')


private lemma pathNear {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {W W' : Set (D × MPt)} {Δ : Set D} {X F A B G : Set F1PhasePt}
    {f r : (D × MPt) → F1PhasePt → F1PhasePt}
    {g s : D → F1PhasePt → F1PhasePt} {k j : (D × MPt) → F1ZSym → F1ZSym}
    {k' j' : D → F1ZSym → F1ZSym}
    {p : D × MPt} {v : F1PhasePt}
    (a : H3ConicPairV5 W X F f r k j)
    (e : H3ConicPairV5 Δ A B g s k' j')
    (ow : IsOpen W') (og : IsOpen G)
    (m : p ∈ W) (m' : p ∈ W') (mp : p.1 ∈ Δ)
    (mv : v ∈ X) (mf : f p v ∈ A ∩ F) (mg : g p.1 (f p v) ∈ B ∩ G) :
    ∀ᶠ t : (D × MPt) × F1PhasePt in 𝓝 (p,v),
      (t.1 ∈ W ∧ t.1 ∈ W' ∧ t.1.1 ∈ Δ) ∧ t.2 ∈ X ∧
      f t.1 t.2 ∈ A ∩ F ∧ g t.1.1 (f t.1 t.2) ∈ B ∩ G := by
  have l := (a.analytic (p,v) ⟨m,mv⟩).continuousAt
  have c : ContinuousAt (fun t : (D × MPt) × F1PhasePt => (t.1.1,f t.1 t.2)) (p,v) :=
    continuousAt_fst.fst.prodMk l
  have d := (e.analytic _ ⟨mp,mf.1⟩).continuousAt.comp (f :=
    fun t : (D × MPt) × F1PhasePt => (t.1.1,f t.1 t.2)) c
  have r₀ := (a.base.inter (ow.inter (e.base.preimage continuous_fst))).prod a.first
  filter_upwards [r₀.mem_nhds (show (p,v) ∈ (W ∩ (W' ∩ Prod.fst ⁻¹' Δ)) ×ˢ X from
    ⟨⟨m,m',mp⟩,mv⟩), l ((e.first.inter a.second).mem_nhds mf),
    d ((e.second.inter og).mem_nhds mg)] with t t1 t2 t3
  exact ⟨t1.1,t1.2,t2,t3⟩

private lemma exchangeLeg {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {W : Set D} {A B : Set F1PhasePt} {g s : D → F1PhasePt → F1PhasePt}
    {k j : D → F1ZSym → F1ZSym} (m : H3ConicPairV5 W A B g s k j) :
    H3ConicPairV5 W B A s g j k :=
  ⟨m.base,m.second,m.first,m.cone',m.cone,m.analytic',m.analytic,m.scales',m.scales,
    m.regular',m.regular,m.localize',m.localize,fun p hp V U o c sv o' c' su f r =>
      (m.cancel p hp U V o' c' su o c sv r f).symm⟩

theorem S_h_3_local_quantized_paths_v5_v1
    (compose : T_h_3_operator_paths_v5)
    (shrink : T_h_3_paired_quantization_parents_v5) :
    T_h_3_local_quantized_paths_v5 := by
  classical
  intro D _ _ _ a b Δ A B g s old back T Φ Ψ send rev ha hb h
    p v w Y Z u t ax ma mb md iv kw m n m' n' nt eq cu eu oy oz
  let F := fun (μ : D × MPt) (z : F1PhasePt) =>
    (μ ∈ a.W ∧ μ ∈ b.W ∧ μ.1 ∈ Δ) ∧ z ∈ T a ∧
    a.f μ z ∈ A ∩ a.old ∧ g μ.1 (a.f μ z) ∈ B ∩ b.old
  let G := fun (μ : D × MPt) (z : F1PhasePt) =>
    (μ ∈ b.W ∧ μ ∈ a.W ∧ μ.1 ∈ Δ) ∧ z ∈ T b ∧
    b.f μ z ∈ B ∩ b.old ∧ s μ.1 (b.f μ z) ∈ A ∩ a.old
  have F0 : ∀ᶠ q in 𝓝 (p,ax v), F q.1 q.2 := pathNear ha h hb.base hb.second ma mb md iv m n
  have G0 : ∀ᶠ q in 𝓝 (p,ax w), G q.1 q.2 :=
    pathNear hb (exchangeLeg h) ha.base ha.second mb ma md kw m' n'
  have fc : ∀ μ z, F μ z → ∀ c : ℂ, c ≠ 0 → F μ (z.1,c • z.2) := by
    rintro μ z ⟨⟨ma',mb',md'⟩,hz,⟨h₁,h₂⟩,h₃,h₄⟩ c hc
    refine ⟨⟨ma',mb',md'⟩,ha.cone z hz c hc,?_⟩
    rw [ha.scales μ ma' z hz c hc,h.scales _ md' _ h₁ c hc]
    exact ⟨⟨h.cone _ h₁ c hc,ha.cone' _ h₂ c hc⟩,h.cone' _ h₃ c hc,hb.cone' _ h₄ c hc⟩
  have gc : ∀ μ z, G μ z → ∀ c : ℂ, c ≠ 0 → G μ (z.1,c • z.2) := by
    rintro μ z ⟨⟨mb',ma',md'⟩,hz,⟨h₁,h₂⟩,h₃,h₄⟩ c hc
    refine ⟨⟨mb',ma',md'⟩,hb.cone z hz c hc,?_⟩
    rw [hb.scales μ mb' z hz c hc,h.scales' _ md' _ h₁ c hc]
    exact ⟨⟨h.cone' _ h₁ c hc,hb.cone' _ h₂ c hc⟩,h.cone _ h₃ c hc,ha.cone' _ h₄ c hc⟩
  have φc : ∀ μ z, F μ z → ∀ c : ℂ, c ≠ 0 →
      Φ μ (z.1,c • z.2) = ((Φ μ z).1,c • (Φ μ z).2) := by
    intro μ z hz c hc
    dsimp only [Φ]
    rw [ha.scales μ hz.1.1 z hz.2.1 c hc,h.scales _ hz.1.2.2 _ hz.2.2.1.1 c hc,
      hb.scales' μ hz.1.2.1 _ hz.2.2.2.2 c hc]
  have φ₀ := composed a.f b.r g (p := p) (z := ax v)
    (ha.analytic _ ⟨ma,iv⟩) (h.analytic _ ⟨md,m.1⟩) (hb.analytic' _ ⟨mb,n.2⟩)
  obtain ⟨Ω,R,r,ow,hp,R₀,r₀,cond⟩ :=
    shrink p v w F G Y Z Φ u t F0 G0 oy oz fc gc φ₀.continuousAt φc nt eq cu eu
  let U := h3Tube (ball v r) r r
  let S := h3Tube (ball w R) R R
  have origin : ax v ∈ U :=
    ⟨one_ne_zero, by simpa [ax,h3BaseQ,show (![v 0,v 1] : H3ModQ) = v from funext fun i => by fin_cases i <;> rfl] using (mem_ball_self r₀ : v ∈ ball v r), by simpa [ax] using r₀, by simpa [ax] using r₀, by simpa [ax] using r₀⟩
  have base := fun μ (hμ : μ ∈ Ω) => ((cond μ hμ).2.2.1 _ origin).1.1
  have u0 : U ⊆ T a := fun z hz => ((cond p hp).2.2.1 z hz).1.2.1
  have s0 : S ⊆ T b := fun z hz => ((cond p hp).1 z hz).2.1
  have put := fun μ (hμ : μ ∈ Ω) z (hz : z ∈ U) => ((cond μ hμ).2.2.1 z hz).1.2.2
  have get := fun μ (hμ : μ ∈ Ω) z (hz : z ∈ S) => ((cond μ hμ).1 z hz).2.2
  exact ⟨Ω,R,r,ow,hp,R₀,r₀,base,u0,s0,put,get,
    fun μ hμ => (cond μ hμ).2.2.2,fun μ hμ => (cond μ hμ).2.1,
    compose a b Δ A B g s old back ha hb h Ω U S base u0 s0
      (fun μ hμ z hz => ⟨(put μ hμ z hz).1,(put μ hμ z hz).2,((cond μ hμ).2.2.1 z hz).2⟩) get⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
