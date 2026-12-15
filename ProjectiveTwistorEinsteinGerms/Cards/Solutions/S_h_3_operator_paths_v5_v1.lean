module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_operator_paths_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quantized_transition_v5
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

private lemma restrictLocal {X Y X' Y' : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    {k : F1ZSym → F1ZSym} (h : f1IsSheafLocalOpMap Y X k f)
    (v : Y' ⊆ Y) (u : X' ⊆ X) : f1IsSheafLocalOpMap Y' X' k f :=
  fun V U o c sub o' c' sub' => h V U o c (sub.trans v) o' c' (sub'.trans u)

private lemma preserveForm (f g h : F1PhasePt → F1PhasePt)
    (z : F1PhasePt) (af : AnalyticAt ℂ f z) (ag : AnalyticAt ℂ g (f z))
    (ah : AnalyticAt ℂ h (g (f z)))
    (hf : ∀ v : F1PhasePt, ∑ a : Fin 3, (f z).2 a * (fderiv ℂ f z v).1 a =
      ∑ a : Fin 3, z.2 a * v.1 a)
    (hg : ∀ v : F1PhasePt, ∑ a : Fin 3, (g (f z)).2 a * (fderiv ℂ g (f z) v).1 a =
      ∑ a : Fin 3, (f z).2 a * v.1 a)
    (hh : ∀ v : F1PhasePt, ∑ a : Fin 3, (h (g (f z))).2 a * (fderiv ℂ h (g (f z)) v).1 a =
      ∑ a : Fin 3, (g (f z)).2 a * v.1 a) :
    ∀ v : F1PhasePt, ∑ a : Fin 3, (h (g (f z))).2 a * (fderiv ℂ (h ∘ g ∘ f) z v).1 a =
      ∑ a : Fin 3, z.2 a * v.1 a := by
  intro v
  have d := (ag.differentiableAt.comp z af.differentiableAt)
  rw [fderiv_comp z ah.differentiableAt d, fderiv_comp z ag.differentiableAt af.differentiableAt]
  exact (hh _).trans ((hg _).trans (hf v))

theorem S_h_3_operator_paths_v5_v1 (assemble : T_h_3_quantized_transition_v5) :
    T_h_3_operator_paths_v5 := by
  classical
  intro D _ _ _ a b Δ A B g s old back T Φ Ψ send rev ha hb h Ω U S base u v pa pb
  have verified (p : D × MPt) (hp : p ∈ Ω) :
      f1IsSheafLocalOpMap S U (send p) (Φ p) ∧ f1IsSheafLocalOpMap U S (rev p) (Ψ p) ∧
      ∀ V W, IsOpen V → f1IsConic V → V ⊆ S → IsOpen W → f1IsConic W → W ⊆ U →
        MapsTo (Φ p) W V → MapsTo (Ψ p) V W →
        (∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (rev p (send p P)) P) ∧
        ∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W (send p (rev p Q)) Q := by
    obtain ⟨qa,qb,qΔ⟩ := base p hp
    have ga := frozen h.analytic _ qΔ
    have sa := frozen h.analytic' _ qΔ
    have ra := frozen ha.analytic' _ qa
    have rb := frozen hb.analytic' _ qb
    have ca : f1IsConic (A ∩ a.old) := fun z hz c hc =>
      ⟨h.cone _ hz.1 c hc,ha.cone' _ hz.2 c hc⟩
    have cb : f1IsConic (B ∩ b.old) := fun z hz c hc =>
      ⟨h.cone' _ hz.1 c hc,hb.cone' _ hz.2 c hc⟩
    have q := assemble S U (A ∩ a.old) (B ∩ b.old)
      (a.up p) (a.down p) (old p.1) (back p.1) (b.down p) (b.up p)
      (a.f p) (a.r p) (g p.1) (s p.1) (b.r p) (b.f p) (Φ p) (Ψ p)
      (h.first.inter ha.second) ca (h.second.inter hb.second) cb
      ⟨ra.continuousOn.mono inter_subset_right, fun z hz => ha.scales' p qa z hz.2⟩
      ⟨ga.continuousOn.mono inter_subset_left, fun z hz => h.scales _ qΔ z hz.1⟩
      ⟨sa.continuousOn.mono inter_subset_left, fun z hz => h.scales' _ qΔ z hz.1⟩
      ⟨rb.continuousOn.mono inter_subset_right, fun z hz => hb.scales' p qb z hz.2⟩
      (fun z hz _ => ⟨(pa p hp z hz).1,(pa p hp z hz).2.1,rfl,
        (ha.regular p qa z (u hz) (pa p hp z hz).1.2).1⟩)
      (fun z hz _ => ⟨(pb p hp z hz).1,(pb p hp z hz).2,rfl,
        (hb.regular p qb z (v hz) (pb p hp z hz).1.2).1⟩)
      (fun z hz hz' => (h.regular _ qΔ z hz.1 hz'.1).1)
      (fun z hz hz' => (h.regular' _ qΔ z hz.1 hz'.1).1)
      ⟨restrictLocal (ha.localize p qa) inter_subset_right u,
       restrictLocal (ha.localize' p qa) u inter_subset_right,
       fun V U' o c sv o' c' su => ha.cancel p qa V U' o c (sv.trans inter_subset_right)
          o' c' (su.trans u)⟩
      ⟨restrictLocal (h.localize _ qΔ) inter_subset_left inter_subset_left,
       restrictLocal (h.localize' _ qΔ) inter_subset_left inter_subset_left,
       fun V U' o c sv o' c' su => h.cancel _ qΔ V U' o c (sv.trans inter_subset_left)
          o' c' (su.trans inter_subset_left)⟩
      ⟨restrictLocal (hb.localize' p qb) v inter_subset_right,
       restrictLocal (hb.localize p qb) inter_subset_right v,
       fun V U' o c sv o' c' su m m' =>
          (hb.cancel p qb U' V o' c' (su.trans inter_subset_right) o c (sv.trans v) m' m).symm⟩
    exact q
  refine ⟨?_,?_,?_,fun p hp => (verified p hp).1,fun p hp => (verified p hp).2.1,
    fun p hp => (verified p hp).2.2,?_,?_⟩
  · rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain ⟨qa,qb,qΔ⟩ := base p hp
    obtain ⟨m,n,_⟩ := pa p hp z hz
    exact composed a.f b.r g (ha.analytic _ ⟨qa,u hz⟩) (h.analytic _ ⟨qΔ,m.1⟩)
      (hb.analytic' _ ⟨qb,n.2⟩)
  · rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain ⟨qa,qb,qΔ⟩ := base p hp
    obtain ⟨m,n⟩ := pb p hp z hz
    exact composed b.f a.r s (hb.analytic _ ⟨qb,v hz⟩) (h.analytic' _ ⟨qΔ,m.1⟩)
      (ha.analytic' _ ⟨qa,n.2⟩)
  · intro p hp
    obtain ⟨qa,qb,qΔ⟩ := base p hp
    refine ⟨fun z hz => (pa p hp z hz).2.2,?_,?_,?_⟩
    · intro z hz
      obtain ⟨m,n,r⟩ := pa p hp z hz
      dsimp only [Ψ, Φ]
      rw [(hb.regular' p qb _ n.2 (v r)).1,(h.regular _ qΔ _ m.1 n.1).1,
        (ha.regular p qa z (u hz) m.2).1]
    · intro z hz c hc
      obtain ⟨m,n,_⟩ := pa p hp z hz
      dsimp only [Φ]
      rw [ha.scales p qa z (u hz) c hc, h.scales _ qΔ _ m.1 c hc,
        hb.scales' p qb _ n.2 c hc]
    · intro z hz
      obtain ⟨m,n,r⟩ := pa p hp z hz
      exact preserveForm _ _ _ z (frozen ha.analytic p qa _ (u hz))
        (frozen h.analytic _ qΔ _ m.1) (frozen hb.analytic' p qb _ n.2)
        (ha.regular p qa _ (u hz) m.2).2.2 (h.regular _ qΔ _ m.1 n.1).2.2
        (hb.regular' p qb _ n.2 (v r)).2.2
  · intro p hp z hz hr
    obtain ⟨qa,qb,qΔ⟩ := base p hp
    obtain ⟨m,n,_⟩ := pa p hp z hz
    exact ⟨_,_,(ha.regular p qa _ (u hz) m.2).2.1,(h.regular _ qΔ _ m.1 n.1).2.1,
      (hb.regular' p qb _ n.2 (v hr)).2.1⟩
  · intro p hp z hz hr
    obtain ⟨qa,qb,qΔ⟩ := base p hp
    obtain ⟨m,n⟩ := pb p hp z hz
    exact ⟨_,_,(hb.regular p qb _ (v hz) m.2).2.1,(h.regular' _ qΔ _ m.1 n.1).2.1,
      (ha.regular' p qa _ n.2 (u hr)).2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
