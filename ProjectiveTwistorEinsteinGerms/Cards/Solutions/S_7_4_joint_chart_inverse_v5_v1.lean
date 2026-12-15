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

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Tactic.LinearCombination
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_chart_inverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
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

private theorem ojApply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {L : X → (E →L[ℂ] F)} {u : X → E}
    (hl : AnalyticAt ℂ L x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => L t (u t)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (L x,u x)).comp
    (f := fun t => (L t, u t)) (hl.prod hu)

private theorem six_eq {X : Type} [TopologicalSpace X] {x : X} {a b : X → ℂ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (he : a x = b x) (hn : b x ≠ 0) :
    ∀ᶠ t in 𝓝 x, a t ^ 6 = b t ^ 6 → a t = b t := by
  have h₁ : ContinuousAt (fun t => a t ^ 3 + b t ^ 3) x := (ha.pow 3).add (hb.pow 3)
  have h₂ : ContinuousAt (fun t => a t ^ 2 + a t * b t + b t ^ 2) x :=
    ((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)
  have n₁ : a x ^ 3 + b x ^ 3 ≠ 0 := by
    rw [he,← two_mul]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have n₂ : a x ^ 2 + a x * b x + b x ^ 2 ≠ 0 := by
    rw [he,show b x ^ 2 + b x * b x + b x ^ 2 = 3 * b x ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  filter_upwards [h₁.eventually_ne n₁,h₂.eventually_ne n₂] with t ht hs
  intro eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a t - b t) *
      ((a t ^ 2 + a t * b t + b t ^ 2) * (a t ^ 3 + b t ^ 3)) = 0 by
        linear_combination eq)).resolve_right
  exact mul_ne_zero hs ht

private theorem chart_root (hroot : T_7_1_holo_root_near_one)
    {k : ℕ} {p : GenerationParam k} {y : Fin 3 → ℂ}
    {c : GenerationParam k → ℂ} {R : GenerationParam k × (Fin 3 → ℂ) → ℂ}
    {N : GenerationParam k → (Fin 3 → ℂ) → ℂ}
    (hc : AnalyticAt ℂ c p) (hr : AnalyticAt ℂ R (p,y))
    (h : ∀ᶠ q in 𝓝 p, N q y = c q ∧ N q y ≠ 0 ∧ ContinuousAt (N q) y ∧
      ∀ᶠ v in 𝓝 y, R (q,v) = N q v ^ 6) :
    ∃ L : GenerationParam k × (Fin 3 → ℂ) → ℂ,
      AnalyticAt ℂ L (p,y) ∧ L (p,y) ≠ 0 ∧
      (∀ᶠ u in 𝓝 (p,y), L u ^ 6 = R u) ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ v in 𝓝 y, L (q,v) = N q v := by
  obtain ⟨δ,rt,hδ,_,e₀,ha,he⟩ := hroot 6 (by decide) 1 one_pos
  have ec := h.self_of_nhds
  have hn : c p ≠ 0 := ec.1 ▸ ec.2.1
  let A := fun u : GenerationParam k × (Fin 3 → ℂ) => R u / c u.1 ^ 6
  have hA : AnalyticAt ℂ A (p,y) := hr.div ((hc.comp analyticAt_fst).pow 6) (pow_ne_zero 6 hn)
  have eA : A (p,y) = 1 := by
    dsimp only [A]; rw [ec.2.2.2.self_of_nhds,ec.1,div_self (pow_ne_zero 6 hn)]
  let L := fun u : GenerationParam k × (Fin 3 → ℂ) => c u.1 * rt (A u)
  have hl : AnalyticAt ℂ L (p,y) := (hc.comp analyticAt_fst).mul
    ((ha 1 (mem_ball_self hδ)).comp_of_eq hA eA)
  have hpw : ∀ᶠ u in 𝓝 (p,y), L u ^ 6 = R u := by
    have hd : ∀ᶠ u in 𝓝 (p,y), A u ∈ ball 1 δ :=
      hA.continuousAt.eventually (isOpen_ball.eventually_mem (show A (p,y) ∈ ball 1 δ by rw [eA];exact mem_ball_self hδ))
    have hcc : ContinuousAt (fun u : GenerationParam k × (Fin 3 → ℂ) => c u.1) (p,y) :=
      (hc.comp analyticAt_fst).continuousAt
    filter_upwards [hd,hcc.eventually_ne hn]
      with u hu hn'
    dsimp only [L]
    rw [mul_pow,(he _ hu).1]
    exact mul_div_cancel₀ _ (pow_ne_zero 6 hn')
  refine ⟨L,hl,by simpa only [L,eA,e₀,mul_one] using hn,hpw,?_⟩
  obtain ⟨r,hr₀,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hpw hl.eventually_analyticAt)
  filter_upwards [h,hc.continuousAt.eventually_ne hn,ball_mem_nhds p hr₀] with q hq hcn hqr
  have hm : ∀ᶠ v in 𝓝 y, L (q,v)^6 = R (q,v) ∧ AnalyticAt ℂ L (q,v) := by
    filter_upwards [ball_mem_nhds y hr₀] with v hv
    exact hb (show (q,v) ∈ ball (p,y) r by rw [mem_ball,Prod.dist_eq]; exact max_lt hqr hv)
  have ecq : L (q,y) = N q y := by
    dsimp only [L,A]
    rw [hq.2.2.2.self_of_nhds,hq.1,div_self (pow_ne_zero 6 hcn),e₀,mul_one]
  have hcq : ContinuousAt (fun v => L (q,v)) y :=
    (hm.self_of_nhds.2.comp (analyticAt_const.prod analyticAt_id)).continuousAt
  filter_upwards [six_eq hcq hq.2.2.1 ecq hq.2.1,hm,hq.2.2.2] with v h' h1 h2
  exact h' (h1.1.trans h2)

private lemma inverse_derivative {F : (Fin 3 → ℂ) → (Fin 3 → ℂ)} {z₀ : Fin 3 → ℂ}
    (hAn : AnalyticAt ℂ F z₀) (hdet : (transJac F z₀).det ≠ 0) :
    ∃ L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ), HasFDerivAt F L.toContinuousLinearMap z₀ := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := transJac F z₀
  have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let linEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearEquiv.ofLinearMap (fderiv ℂ F z₀).toLinearMap (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => by
        change (fderiv ℂ F z₀).toLinearMap (M⁻¹.mulVec v) = v
        rw [← LinearMap.toMatrix'_mulVec (fderiv ℂ F z₀).toLinearMap,
          show LinearMap.toMatrix' (fderiv ℂ F z₀).toLinearMap = M from rfl,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hUnit, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change M⁻¹.mulVec ((fderiv ℂ F z₀).toLinearMap v) = v
        rw [← LinearMap.toMatrix'_mulVec (fderiv ℂ F z₀).toLinearMap,
          show LinearMap.toMatrix' (fderiv ℂ F z₀).toLinearMap = M from rfl,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hUnit, Matrix.one_mulVec])
  let dfEquiv : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) := linEquiv.toContinuousLinearEquiv
  have hEqCLM : (dfEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) = fderiv ℂ F z₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  exact ⟨dfEquiv,by rw [hEqCLM]; exact hAn.differentiableAt.hasFDerivAt⟩

private abbrev Tri := Fin 3 → ℂ
private abbrev PX (k : ℕ) := GenerationParam k × Tri

private theorem dv {k : ℕ} {F : PX k → Tri} {u : PX k} (h : AnalyticAt ℂ F u)
    (w : Tri) : fderiv ℂ (fun x => F (u.1,x)) u.2 w = fderiv ℂ F u (0,w) := by
  have he := (h.differentiableAt.hasFDerivAt.comp u.2
    (f := fun x => (u.1,x)) (hasFDerivAt_prodMk_right u.1 u.2)).fderiv
  exact congrArg (fun L : Tri →L[ℂ] Tri => L w) he

private theorem det_an {k : ℕ} {F : PX k → Tri} {u : PX k} (h : AnalyticAt ℂ F u) :
    AnalyticAt ℂ (fun t : PX k => (transJac (fun x => F (t.1,x)) t.2).det) u := by
  apply AnalyticMatrixInverse.analyticAt_det (fun t : PX k => transJac (fun x => F (t.1,x)) t.2)
  intro i j
  have hd := ojApply h.fderiv (analyticAt_const (v := (((0 : GenerationParam k),Pi.single j (1 : ℂ)) : PX k)))
  apply (((ContinuousLinearMap.proj i : Tri →L[ℂ] ℂ).analyticAt _).comp hd).congr
  filter_upwards [h.eventually_analyticAt] with t ht
  exact (congrFun (dv ht (Pi.single j 1)) i).symm

private theorem smul_basis (S T : Tri →L[ℂ] ℂ) (f : Tri →L[ℂ] Tri) (a : ℂ)
    (h : ∀ j : Fin 3, S (f (Pi.single j 1)) = a * T (Pi.single j 1)) (w : Tri) :
    S (f w) = a * T w := by
  have e : ∑ j, w j • Pi.single j (1 : ℂ) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e]
  conv_rhs => rw [← e]
  simp only [map_sum,map_smul,smul_eq_mul,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem S_7_4_joint_chart_inverse_v5_v1
    (hroot : T_7_1_holo_root_near_one) (hinv : T_6_2_compact_parameter_inverse) :
    T_7_4_joint_chart_inverse_v5 := by
  intro k p y F c R d A B T S N hf hc hr hd ha hb hn ht hs h
  obtain ⟨L,hl,hln,hl6,hlN⟩ := chart_root (N := N) hroot hc hr (by
    filter_upwards [h] with q hq
    exact ⟨hq.1,hq.2.self_of_nhds.2.1,hq.2.self_of_nhds.1.continuousAt,
      hq.2.mono fun _ hv => hv.2.2.1⟩)
  let J := fun u : PX k => transJac (fun x => F (u.1,x)) u.2
  have volume : ∀ᶠ u in 𝓝 (p,y), B u * (J u).det = L u ^ 4 * A u := by
    refine ojc_spread (hb.mul (det_an hf)) ((hl.pow 4).mul ha) ?_
    filter_upwards [h,hlN] with q hq he
    filter_upwards [hq.2,he] with v hv hev
    rw [hev]
    exact hv.2.2.2.1
  have form : ∀ᶠ u in 𝓝 (p,y), ∀ j : Fin 3,
      S u (fderiv ℂ (fun v => F (u.1,v)) u.2 (Pi.single j 1)) = L u ^ 2 * T u (Pi.single j 1) := by
    refine eventually_all.mpr fun j => ?_
    have hdx : AnalyticAt ℂ (fun u : PX k =>
        fderiv ℂ (fun v => F (u.1,v)) u.2 (Pi.single j 1)) (p,y) := by
      apply (ojApply hf.fderiv (analyticAt_const (v := (((0 : GenerationParam k),Pi.single j (1 : ℂ)) : PX k)))).congr
      exact hf.eventually_analyticAt.mono fun _ hv => (dv hv (Pi.single j 1)).symm
    refine ojc_spread (ojApply hs hdx) ((hl.pow 2).mul (ht j)) ?_
    filter_upwards [h,hlN] with q hq he
    filter_upwards [hq.2,he] with v hv hev
    rw [hev]
    exact hv.2.2.2.2 j
  have hdet : (J (p,y)).det ≠ 0 := by
    intro h0
    have he := volume.self_of_nhds
    rw [h0,mul_zero] at he
    exact (mul_ne_zero (pow_ne_zero 4 hln) hn) he.symm
  let o := (p,y)
  let f := fun u : PX k => (u.1,F u)
  obtain ⟨U,V,I,hu,huo,hv,hvo,hmap,hi,hj,hI⟩ := hinv F {o} isCompact_singleton
    (by intro x hx z hz _; rw [mem_singleton_iff.mp hx,mem_singleton_iff.mp hz])
    (by simp only [forall_mem_singleton]; exact hf)
    (by
      simp only [forall_mem_singleton]
      exact inverse_derivative (hf.comp (analyticAt_const.prod analyticAt_id)) hdet)
  let g := fun u : PX k => (u.1,I u)
  have hfo : f o ∈ V := hvo ⟨o,rfl,rfl⟩
  obtain ⟨P,hP,hPo,hP₁⟩ := _root_.mem_nhds_iff.mp
    ((hu.eventually_mem (huo (mem_singleton o))).and
    (hf.eventually_analyticAt.and (hl.eventually_analyticAt.and (hd.eventually_analyticAt.and
    ((hl.continuousAt.eventually_ne hln).and (hl6.and (volume.and form)))))))
  have hfg' : ∀ u ∈ P, AnalyticAt ℂ f u := fun u h => analyticAt_fst.prod (hP h).2.1
  have hgg : ∀ u ∈ V, AnalyticAt ℂ g u := fun u h => analyticAt_fst.prod (hI u h)
  let U₀ := P ∩ f ⁻¹' V
  let V₀ := V ∩ g ⁻¹' P
  have li (u) (h : u ∈ U) : g (f u) = u := Prod.ext rfl (hi u h)
  have ri (u) (h : u ∈ V) : f (g u) = u := Prod.ext rfl (hj u h)
  have hoU : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun u hu =>
    inter_mem (hPo.mem_nhds hu.1) ((hfg' u hu.1).continuousAt.preimage_mem_nhds (hv.mem_nhds hu.2))
  have hoV : IsOpen V₀ := isOpen_iff_mem_nhds.mpr fun u hu =>
    inter_mem (hv.mem_nhds hu.1) ((hgg u hu.1).continuousAt.preimage_mem_nhds (hPo.mem_nhds hu.2))
  have gf : MapsTo g V₀ U₀ := fun u h => ⟨h.2,show f (g u) ∈ V by rw [ri u h.1]; exact h.1⟩
  have fg : MapsTo f U₀ V₀ := fun u h => ⟨h.2,show g (f u) ∈ P by rw [li u (hP h.1).1]; exact h.1⟩
  have hUo : o ∈ U₀ := ⟨hP₁,hfo⟩
  have hLa : AnalyticOnNhd ℂ L U₀ := fun u h => (hP h.1).2.2.1
  have hda : AnalyticOnNhd ℂ d U₀ := fun u h => (hP h.1).2.2.2.1
  have hLa' : AnalyticOnNhd ℂ (fun u => (L (g u))⁻¹) V₀ := fun u h =>
    ((hLa _ (gf h)).comp (f := g) (hgg u h.1)).fun_inv (hP h.2).2.2.2.2.1
  refine ⟨L,I,U₀,V₀,hlN,hoU,hUo,hoV,fg hUo,fg,gf,
    fun u h => li u (hP h.1).1,fun u h => ri u h.1,fun u h => (hP h.1).2.1,
    hLa,hda,fun u h => hI u h.1,hLa',?_,?_⟩
  · exact fun u h => ((hLa' u h).pow 6).mul ((hda _ (gf h)).comp (f := g) (hgg u h.1))
  · intro u h
    obtain ⟨hn,he,hd,hf⟩ := (hP h.1).2.2.2.2
    exact ⟨hn,he,hd,smul_basis _ _ _ _ hf⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
