module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_fibrewise_cochain_identity_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_product_cochain_identity_v4
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 3200000
set_option maxRecDepth 5300

private theorem ojc_spread {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : E} {z : F} {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] {f g : E × F → A}
    (hf : AnalyticAt ℂ f (p,z)) (hg : AnalyticAt ℂ g (p,z))
    (e : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 z, f (q,y) = g (q,y)) :
    ∀ᶠ u in 𝓝 (p,z), f u = g u := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hf.eventually_analyticAt hg.eventually_analyticAt)
  have cv : IsPreconnected (ball z δ) := (convex_ball _ _).isPreconnected
  have eq (q) (hq : q ∈ ball p δ) (h : ∀ᶠ y in 𝓝 z, f (q,y) = g (q,y)) :
      Set.EqOn (fun y => f (q,y)) (fun y => g (q,y)) (ball z δ) := by
    have hd (y : F) (hy : y ∈ ball z δ) : AnalyticAt ℂ f (q,y) ∧ AnalyticAt ℂ g (q,y) :=
      hb (show (q,y) ∈ ball (p,z) δ by rw [mem_ball,Prod.dist_eq];exact max_lt hq hy)
    have af : AnalyticOnNhd ℂ (fun y => f (q,y)) (ball z δ) := fun y hy =>
      (hd y hy).1.comp (analyticAt_const.prod analyticAt_id)
    have ag : AnalyticOnNhd ℂ (fun y => g (q,y)) (ball z δ) := fun y hy =>
      (hd y hy).2.comp (analyticAt_const.prod analyticAt_id)
    exact af.eqOn_of_preconnected_of_eventuallyEq ag cv (mem_ball_self hδ) h
  have pt : Tendsto (@Prod.fst E F) (𝓝 (p,z)) (𝓝 p) := continuousAt_fst
  filter_upwards [pt.eventually e,ball_mem_nhds (p,z) hδ] with u he hu
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hu
  exact eq u.1 hu.1 he hu.2


theorem S_7_4_product_cochain_identity_v4_v1
    (hFibre : T_7_4_fibrewise_cochain_identity_v4) :
    T_7_4_product_cochain_identity_v4 := by
  intro k ι Ω U W l g hW hU hsub hg hd hw Z hn E' ρ' R' r' ε' H' Γ' ψ hnZ hcomp G
    hsplit p hp hψ hcen
  obtain ⟨X,B,m,hX,hB,hcal,r,F,b,V,hr,hV,hcv,hF,hb,R,hRa,hRe,hc,hread₀,hfd⟩ :=
    hFibre W l g hW hU hsub hg hd hw Z hn E' ρ' R' r' ε' H' Γ'
      (fun q => e1CurvedContour2Chart (hn q) (E' q) (H' q) (Γ' q) ((Z q).β false true))
      hnZ hcomp (fun _ _ => EventuallyEq.rfl) p hp
  have hread : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
      ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i := by
    filter_upwards [hψ,hread₀] with q hq e
    filter_upwards [hq,e] with x hx he
    exact fun i => (congrFun hx i).trans (he i)
  refine ⟨X,B,m,hX,hB,hcal,r,F,b,V,hr,hV,hcv,hF,hb,R,hRa,hRe,hc,hread,?_⟩
  intro hit Y Yc
  obtain ⟨δ,hδ,hδr,_,hJ,v,hv,_,hsp,ha,_⟩ := hsplit p hp r F hr hF hread
  refine ⟨δ,v,hδ,hJ,hv,hsp,?_⟩
  intro D d
  have anHit (a : Bool) (u : GenerationParam k × (Fin 3 → ℂ)) :
      AnalyticAt ℂ (fun t : GenerationParam k × (Fin 3 → ℂ) =>
        ((t.1,(e1AlphaSection a t.2).1),(e1AlphaSection a t.2).2)) u := by
    have co (j : Fin 3) : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => u.2 j) u :=
      ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
    have h₁ : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (e1AlphaSection a u.2).1) u := by
      refine AnalyticAt.pi ?_
      rintro ⟨i,j⟩
      cases a <;> fin_cases i <;> fin_cases j <;>
        first | exact analyticAt_const | exact co 0 | exact co 1
    have h₂ : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (e1AlphaSection a u.2).2) u := by cases a <;> exact co 2
    exact (analyticAt_fst.prod h₁).prod h₂
  have op : IsOpen (e1QuotientBox δ (11/10 : ℝ)) :=
    (isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (1 : Fin 3)).norm continuous_const).inter
        (isOpen_lt (continuous_apply (2 : Fin 3)).norm continuous_const))
  have props (a i) : IsOpen (D a i) ∧
      AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2) (D a i) ∧
      AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => R a i (hit a u.1 u.2)) (D a i) ∧
      AnalyticOnNhd ℂ (d a i) (D a i) ∧
      ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ u ∈ C, ‖d a i u‖ ≤ M := by
    have ct : Continuous (fun u : GenerationParam k × (Fin 3 → ℂ) => hit a u.1 u.2) :=
      continuous_iff_continuousAt.mpr (fun u => (anHit a u).continuousAt)
    refine ⟨(isOpen_ball.prod op).inter ((hV a i).1.preimage ct),?_,?_,
      ha a (b a i) (V a i) (hV a i).1 (hb a i)⟩
    · intro u hu
      exact ((hRa a i).1 _ hu.2).comp (f := fun u : GenerationParam k × (Fin 3 → ℂ) =>
        hit a u.1 u.2) (anHit a u)
    · intro u hu
      exact ((hRa a i).2 _ hu.2).comp (f := fun u : GenerationParam k × (Fin 3 → ℂ) =>
        hit a u.1 u.2) (anHit a u)
  refine ⟨props,?_,?_⟩
  · intro a u h
    have hnorm : ‖(e1AlphaSection a u.2).1‖ < δ := by
      rw [pi_norm_lt_iff hδ]
      intro idx
      rcases idx with ⟨i,j⟩
      cases a <;> fin_cases i <;> fin_cases j <;>
        simp [e1AlphaSection,e1AlphaMkPoint,h.2.1,h.2.2.1,hδ]
    have hz : (e1AlphaSection a u.2).2 = u.2 2 := by cases a <;> rfl
    have hm : (u.1,(e1AlphaSection a u.2).1) ∈ ball (p,(0 : MPt)) r := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le h.1 hδr) (lt_of_lt_of_le (mem_ball_zero_iff.mpr hnorm) hδr)
    obtain ⟨i,hi⟩ := hcv a _ hm _ (show ‖(e1AlphaSection a u.2).2‖ < 4/3 by
      rw [hz]
      exact lt_trans h.2.2.2 (by norm_num : (11/10 : ℝ) < 4/3))
    exact ⟨i,h,hi⟩
  intro z hz i j hi hj
  let y₀ : Fin 3 → ℂ := ![0,0,z]
  let y₁ : Fin 3 → ℂ := ![0,0,z⁻¹]
  let f := fun w : GenerationParam k × (Fin 3 → ℂ) => (Z w.1).φ false true w.2
  let t := fun w : GenerationParam k × (Fin 3 → ℂ) => (w.1,f w)
  let Y₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc false i u.1 u.2
  let Y₁ := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc true j u.1 u.2
  let X₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,Y₀ u)
  let L := fun u : GenerationParam k × (Fin 3 → ℂ) => R false i (hit false u.1 u.2)
  let T := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).lam false true u.2
  let BB := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).β false true u.2
  let cm := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).β i j u.2
  let cf := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).φ i j u.2
  obtain ⟨hf,hT,hBB,hO⟩ := hcen z hz
  have ht : AnalyticAt ℂ t (p,y₀) := analyticAt_fst.prod hf
  have ht₀ : t (p,y₀) = (p,y₁) := by
    have hE := (hnZ p hp).2.2.2.2.2.2.1
    exact Prod.ext rfl (hE.2.2.2.2.2.2.2.2.2.2 z (by rw [hz];norm_num) (by rw [hz];norm_num)).2
  have hj₀ : t (p,y₀) ∈ D true j := ht₀.symm ▸ hj
  have hDom : ∀ᶠ u in 𝓝 (p,y₀), u.1 ∈ U ∧ u.2 ∈ (Z u.1).O false true ∧
      u ∈ D false i ∧ t u ∈ D true j := by
    have hn' : Tendsto (@Prod.fst (GenerationParam k) (Fin 3 → ℂ)) (𝓝 (p,y₀)) (𝓝 p) :=
      continuousAt_fst
    filter_upwards [hn'.eventually (hU.eventually_mem hp),hO,(props false i).1.eventually_mem hi,
      ht.continuousAt.tendsto.eventually ((props true j).1.eventually_mem hj₀)] with u hu hzo h1 h2
    exact ⟨hu,hzo,h1,h2⟩
  have hB0 : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 y₀,
      Y₀ (q,y) ∈ (W q).O i j ∧
      cf (X₀ (q,y)) = Y₁ (t (q,y)) ∧
      BB (q,y) - L (q,y) * cm (X₀ (q,y)) =
        T (q,y)^6 * d true j (t (q,y)) - d false i (q,y) := by
    obtain ⟨η,hη,hST⟩ := Metric.mem_nhds_iff.mp hDom
    filter_upwards [hfd,ball_mem_nhds p hδ,ball_mem_nhds p hη] with q hq hq' hqS
    have hh := hq v (by
      filter_upwards [ball_mem_nhds (0 : MPt) hδ] with x hx
      refine ⟨?_,hsp (q,x) ⟨hq',hx⟩⟩
      intro a
      exact (hv a).differentiableOn.comp
        ((differentiableOn_const (q,x)).prodMk differentiableOn_id)
        (fun _ hw => ⟨⟨hq',hx⟩,hw⟩)) z hz
    filter_upwards [hh,ball_mem_nhds y₀ hη] with y hy hy'
    have hxy : (q,y) ∈ D false i ∧ t (q,y) ∈ D true j :=
      (hST (show (q,y) ∈ ball (p,y₀) η by rw [mem_ball,Prod.dist_eq];exact max_lt hqS hy')).2.2
    exact hy.2 i j hxy.1.2 hxy.2.2
  let Tdom := {z : GenerationParam k × (Fin 3 → ℂ) | z.1 ∈ Ω ∧ z.2 ∈ (W z.1).O i j}
  have h₀ : X₀ (p,y₀) ∈ Tdom := ⟨hsub hp,hB0.self_of_nhds.self_of_nhds.1⟩
  have hX₀ : AnalyticAt ℂ X₀ (p,y₀) :=
    analyticAt_fst.prod ((props false i).2.1 _ hi)
  obtain ⟨ho,hcf,-,hcm⟩ := hW.2.2.1 i j
  have e₁ := ojc_spread
    (f := fun u => cf (X₀ u)) (g := fun u => Y₁ (t u))
    ((hcf _ h₀).comp (f := X₀) hX₀) (((props true j).2.1 _ hj₀).comp (f := t) ht)
    (hB0.mono (fun _ h => h.mono (fun _ e => e.2.1)))
  have e₂ := ojc_spread
    (f := fun u => BB u - L u * cm (X₀ u))
    (g := fun u => T u ^ 6 * d true j (t u) - d false i u)
    (hBB.sub (((props false i).2.2.1 _ hi).mul ((hcm _ h₀).comp (f := X₀) hX₀)))
    (((hT.pow 6).mul (((props true j).2.2.2.1 _ hj₀).comp (f := t) ht)).sub
      ((props false i).2.2.2.1 _ hi))
    (hB0.mono (fun _ h => h.mono (fun _ e => e.2.2)))
  filter_upwards [hDom,hX₀.continuousAt.tendsto.eventually (ho.eventually_mem h₀),
    e₁,e₂] with u hu hm e1 e2
  exact ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hm.2,e1,e2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
