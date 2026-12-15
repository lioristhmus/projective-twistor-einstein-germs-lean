module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_incidence_section_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix




set_option maxHeartbeats 950000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

private abbrev Pair := MPt × R4Z

private theorem over {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [CompleteSpace P] (f : P × Pair → R4Y) (p : P) (w : Pair)
    (hf : AnalyticAt ℂ f (p,w)) (hs : Function.Surjective (fderiv ℂ (fun y => f (p,y)) w)) :
    ∃ s : P × R4Y → Pair, AnalyticAt ℂ s (p,f (p,w)) ∧ s (p,f (p,w)) = w ∧
      (∀ᶠ q in 𝓝 p, s (q,f (q,w)) = w) ∧
      ∀ᶠ t : P × R4Y in 𝓝 (p,f (p,w)), f (t.1,s t) = t.2 := by
  let D := fderiv ℂ (fun y => f (p,y)) w
  have onto : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨s,hs⟩ := D.toLinearMap.exists_rightInverse_of_surjective onto
  let R : R4Y →L[ℂ] Pair := s.toContinuousLinearMap
  have eq (y : R4Y) : D (R y) = y := LinearMap.congr_fun hs y
  let o : P × R4Y := (p,0)
  let u (y : P × R4Y) := w + R y.2
  have u0 (q : P) : u (q,0) = w := by simp [u]
  let A (t : P × R4Y) := (t.1,f (t.1,u t))
  have hu : AnalyticAt ℂ u o :=
    analyticAt_const.add ((R.analyticAt _).comp_of_eq analyticAt_snd rfl)
  have e0 : (o.1,u o) = (p,w) := Prod.ext rfl (u0 _)
  have ha : AnalyticAt ℂ A o :=
    analyticAt_fst.prod (hf.comp_of_eq (analyticAt_fst.prod hu) e0)
  let L := fderiv ℂ A o
  have vertical (v : R4Y) : L (0,v) = (0,v) := by
    have hv : HasFDerivAt (fun y : R4Y => u (p,y)) R 0 := R.hasFDerivAt.const_add w
    have hdf : HasFDerivAt (fun y => f (p,y)) D (u (p,0)) := by
      rw [u0]
      exact (hf.differentiableAt.comp w (f := fun y => (p,y))
        (differentiableAt_const _ |>.prodMk differentiableAt_id)).hasFDerivAt
    have hh := (hasFDerivAt_const (𝕜 := ℂ) p (0 : R4Y)).prodMk
      (hdf.comp 0 (f := fun y : R4Y => u (p,y)) hv)
    have ht := HasFDerivAt.comp (g := A) (g' := L) (f := fun y : R4Y => (p,y))
      0 ha.differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_right p 0)
    exact (congrArg (fun H : R4Y →L[ℂ] P × R4Y => H v) (ht.unique hh)).trans
      (Prod.ext rfl (eq v))
  have first (t : P × R4Y) : (L t).1 = t.1 := by
    have hh := hasFDerivAt_fst.comp o (f := A) ha.differentiableAt.hasFDerivAt
    have tt : HasFDerivAt (fun t : P × R4Y => t.1) (ContinuousLinearMap.fst ℂ P R4Y) o :=
      hasFDerivAt_fst
    exact congrArg (fun H : P × R4Y →L[ℂ] P => H t) (hh.unique tt)
  have inj : Function.Injective L := by
    intro t t' he
    have eq1 : t.1 = t'.1 := by rw [← first,he,first]
    have e : t - t' = (0,(t - t').2) := Prod.ext (sub_eq_zero.mpr eq1) rfl
    apply sub_eq_zero.mp
    exact (show t-t' = L (t-t') from by rw [e,vertical]).trans (by rw [map_sub,he,sub_self])
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have ed : HasFDerivAt A e.toContinuousLinearMap o := by
    exact ha.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A e.toContinuousLinearMap o :=
    ed.fderiv ▸ ha.hasStrictFDerivAt
  let g := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ g.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ g.symm (A o) := g.analyticAt_symm' h0 ha ed.fderiv
  have hg0 : g.symm (A o) = o := g.left_inv h0
  have a0 : A o = (p,f (p,w)) := congrArg (fun t : P × Pair => (t.1,f t)) e0
  rw [← a0]
  refine ⟨u ∘ g.symm,hu.comp_of_eq hg hg0,by rw [Function.comp_apply,hg0]; exact u0 _,?_,?_⟩
  · have ht : Tendsto (fun q : P => (q,(0 : R4Y))) (𝓝 p) (𝓝 o) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually (g.open_source.mem_nhds h0)] with q hq
    have eq : (q,f (q,w)) = g (q,0) := by change _ = A (q,0); simp [A,u0]
    rw [Function.comp_apply,eq,g.left_inv hq,u0]
  · filter_upwards [g.open_target.mem_nhds (g.map_source h0)] with t ht
    have he : A (g.symm t) = t := g.right_inv ht
    have e : (g.symm t).1 = t.1 := by
      have e' := congrArg Prod.fst he
      exact e'
    change f (t.1,u (g.symm t)) = t.2
    rw [← e]
    have e' := congrArg Prod.snd he
    exact e'

theorem S_8_1_incidence_section_v4_v1 : T_8_1_incidence_section_v4 := by
  intro ι k Ω L S h p hp a b z i hi
  let y := r4Coord (S p) 0 a b z i
  let f (t : GenerationParam k × Pair) := r4Chart S a b i ((t.1,t.2.1),t.2.2)
  have hc := (h.2.2.2 _ hp).2 _ _ _ _ hi
  have inc : IsSkyIncidence (r4U (S p)) (r4O (S p)) (r4Phi (S p))
      (r4Alpha (S p)) (r4C (S p)) (r4Q (S p)) := by
    have obj := h.2.2.1 p hp
    generalize S p = t at *
    rcases t with ⟨U,O,φ,α,c,Q,G,F,I,Y,T⟩
    exact obj.1.1
  have ass : AnalyticAt ℂ (fun t : GenerationParam k × Pair => ((t.1,t.2.1),t.2.2)) (p,(0,z)) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_snd.comp analyticAt_snd)
  have af : AnalyticAt ℂ f (p,(0,z)) := hc.2.1.comp_of_eq ass rfl
  obtain ⟨s,hs,h0,hq,he⟩ := over f p (0,z) af (inc.2.2.2.self_of_nhds.2.2.2.2.2.2 _ _ _ _ hi)
  have aS : AnalyticAt ℂ (fun t : GenerationParam k × R4Y => (t.1,s t)) (p,y) :=
    analyticAt_fst.prod hs
  have ha := ass.comp_of_eq aS (show ((p,y).1,s (p,y)) = (p,(0,z)) by rw [h0])
  refine ⟨s,hs,h0,hq,?_⟩
  have ht : Tendsto (fun t : GenerationParam k × R4Y => ((t.1,(s t).1),(s t).2))
      (𝓝 (p,y)) (𝓝 ((p,(0 : MPt)),z)) := by
    have ht := ha.continuousAt.tendsto
    change Tendsto _ _ (𝓝 ((p,(s (p,y)).1),(s (p,y)).2)) at ht
    have h0' : s (p,y) = (0,z) := h0
    rw [h0'] at ht
    exact ht
  exact (ht.eventually hc.1).and he

end ProjectiveTwistorEinsteinGerms.Cards
