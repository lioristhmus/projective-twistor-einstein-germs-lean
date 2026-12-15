module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_scaled_negative_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_normal_cochain_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_product_cochain_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_incidence_quotient_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_cochain_family_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 3800000
set_option maxRecDepth 6200

theorem S_7_4_ordinary_cochain_family_v5_v1
    (hT : T_7_4_ordinary_normal_cochain_v5)
    (hprod : T_7_4_product_cochain_forms_v5)
    (hfield : T_7_4_joint_incidence_quotient_v4)
    (hbg : T_7_1_ordinary_background_einstein) :
    T_7_4_ordinary_cochain_family_v5 := by
  classical
  intro P k ι Ω W₀ hw K hK he hs
  obtain ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,hout⟩ := hT P W₀ hw K hK he hs
  refine ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,?_⟩
  intro Wc hc Tc ht hT' W K' Λ g E ψ
  obtain ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,rX,X,hx,hX,hbX,
    ⟨R₀,r₁,ε,H,Γ,hε,hn,hH,hG,hsplit⟩,hreg⟩,hforms⟩ := hout Wc hc Tc ht hT'
  refine ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,rX,X,hx,hX,hbX,
    ⟨R₀,r₁,ε,H,Γ,hε,hn,hH,hG,hsplit,?_⟩,hreg⟩,hforms⟩
  intro p₀ hp₀
  have hsJ : J ⊆ Ω := hJa.trans (subset_closure.trans hcl)
  have hstd (q) (hq : q ∈ a.base) := (hobj q hq).2.2.2.1
  have hz : (0 : MPt) ∈ ball 0 r := mem_ball_self hr
  have hdet (p) (hp : p ∈ J) : ∀ᶠ t : GenerationParam k × MPt in 𝓝 (p,0),
      (g₀ t.1 t.2).det ≠ 0 ∧ ∀ i j, g₀ t.1 t.2 i j = g₀ t.1 t.2 j i := by
    have hpa := hJa hp
    have h0 : (g₀ p 0).det ≠ 0 := by
      rw [(hstd p hpa).2.2.1]
      intro hdet
      have hm : (FixedTangent.metric * FixedTangent.metric).det = 1 := by
        rw [metric_mul_self,Matrix.det_one]
      rw [Matrix.det_mul,hdet,zero_mul] at hm
      exact zero_ne_one hm
    have hag (i j) := hg i j (p,0) ⟨hpa,hz⟩
    have hdet := (AnalyticMatrixInverse.analyticAt_det
      (fun t : GenerationParam k × MPt => g₀ t.1 t.2) hag).continuousAt.eventually_ne h0
    have hs : ∀ᶠ t : GenerationParam k × MPt in 𝓝 (p,0),
        (g₀ t.1 t.2).det ≠ 0 ∧ ∀ i j, g₀ t.1 t.2 i j = g₀ t.1 t.2 j i := by
      filter_upwards [hdet,(ha.1.prod isOpen_ball).mem_nhds
        (show (p,(0 : MPt)) ∈ a.base ×ˢ ball 0 r from ⟨hpa,hz⟩)] with t ht hu
      refine ⟨ht,?_⟩
      intro i j
      have an (a b) : AnalyticOnNhd ℂ (fun x => g₀ t.1 x a b) (ball (0 : MPt) r) :=
        fun x hx => (hg a b (t.1,x) ⟨hu.1,hx⟩).comp (analyticAt_const.prod analyticAt_id)
      exact (an i j).eqOn_of_preconnected_of_eventuallyEq (an j i)
        (convex_ball _ _).isPreconnected hz
        ((hstd t.1 hu.1).2.1.mono fun _ hy => hy i j) hu.2
    exact hs
  have han (q) (hq : q ∈ J) (i j) := hg i j (q,0) ⟨hJa hq,hz⟩
  have hphys (q) (hq : q ∈ J) :
      IsOrdinaryTuple (a.label q) (W₀ q) ∧ IsMarkedEinsteinGerm (a.label q) (g₀ q) ∧
      ∀ h : MetricField, IsOrdinaryPhysicalScale (W₀ q).O (W₀ q).φ (W₀ q).ℓ
        (W₀ q).lam (W₀ q).aK (W₀ q).τ h → h =ᶠ[𝓝 (0 : MPt)] g₀ q := by
    have ho := hobj q (hJa hq)
    exact ⟨ho.1,hstd q (hJa hq), ((hbg.2.1 ho.1).2 _ ho.2.1).2.2.2.1⟩
  have hcomp (q) (hq : q ∈ J) : OrdinaryTupleComparable (Z (q,1)) (W₀ q) :=
    (hreg q hq).2.2.2.2.2.2.2.2.2.2.1
  refine hprod W₀ a.label g₀ hw hJ hsJ han hdet hphys
    (fun q => Z (q,1)) (fun q => g (q,1) 0) (fun q => E (q,1) 0) Wc.radius R₀ r₁ ε H Γ
    ψ₀ hn hcomp hsplit p₀ (hKJ hp₀) ?_ ?_ X (hX _ ⟨hKJ hp₀,mem_ball_self hx⟩)
    ?_ ?_ (hH p₀ (hKJ hp₀)) ?_
  · obtain ⟨Φ,_,hΦ,_⟩ := hfield W₀ a.label g₀ hw hJ hsJ han hdet hphys
    obtain ⟨V,R,s₁,t₁,r₂,M,Ψ,H₂,Γ₂,_,_,hVW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      I,ε₂,_,O_in,hKI,hIV,hε₂,_,hFam,hβin,_,_,hZp⟩ := hZ
    have hpi : (p₀,(1:ℂ)) ∈ I :=
      hKI ⟨hp₀,by simpa only [mem_closedBall,dist_zero_right,norm_one] using ht⟩
    have hc1 : ContinuousAt (fun q => (q,(1 : ℂ))) p₀ := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hJ.eventually_mem (hKJ hp₀),hc1.tendsto.eventually
      (hFam.1.eventually_mem hpi)] with q hq hq'
    obtain ⟨-, -, hφ, hℓ, hΛ, -, hN₁, -, -, hCF, -⟩ := hZp (q,1) hq'
    dsimp only at hN₁ hΛ hφ hℓ
    simp only [one_mul] at hN₁
    rw [← hφ] at hΛ
    have h₁ := hΦ q hq _ _ _ _ _ _ _ _ _ hN₁ hℓ hΛ (hcomp q hq)
    obtain ⟨hℓ',hΛ',hN'⟩ := hn q hq
    have h₂ := hΦ q hq _ _ _ _ _ _ _ _ _ hN' hℓ' hΛ' (hcomp q hq)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, heq,_⟩ := hreg q hq
    refine EventuallyEq.trans ?_ (h₁.symm.trans h₂)
    filter_upwards [ball_mem_nhds (0 : MPt) (lt_min hs₀ hN₁.1.1),ball_mem_nhds (0 : MPt) hε₂]
      with x hx hx'
    exact (heq x hx).trans (funext fun i => (hCF x hx' i).symm)
  · obtain ⟨I,_,T,hI,hKI,_,_,hT₀,_,hΩ,hsub,hφ,hΛ,hB,_⟩ := hforms
    intro z hz y Q L b
    have hpi : (p₀,(1:ℂ)) ∈ I :=
      hKI ⟨hp₀,by simpa only [mem_closedBall,dist_zero_right,norm_one] using ht⟩
    have hi : y ∈ T := hΩ z (by rw [hz];norm_num) (by rw [hz];norm_num)
    let d := fun t : GenerationParam k × (Fin 3 → ℂ) => ((t.1,(1:ℂ)),t.2)
    have hd : AnalyticAt ℂ d (p₀,y) := (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    refine ⟨(hφ _ ⟨hpi,hi⟩).comp (f := d) hd,(hΛ _ ⟨hpi,hi⟩).comp (f := d) hd,
      (hB _ ⟨hpi,hi⟩).comp (f := d) hd,?_⟩
    filter_upwards [hd.continuousAt.tendsto.eventually ((hI.prod hT₀).eventually_mem
      (show d (p₀,y) ∈ I ×ˢ T from ⟨hpi,hi⟩))] with t ht'
    exact (hsub _ ht'.1).2.1 ht'.2

  · filter_upwards [hJ.eventually_mem (hKJ hp₀)] with q hq
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hiso, -⟩ := hreg q hq
    exact hiso
  · have hc1 : ContinuousAt (fun q => (q,(1 : ℂ))) p₀ := continuousAt_id.prodMk continuousAt_const
    exact hc1.tendsto.eventually (hκ (p₀,1)
      ⟨hp₀,by simpa only [mem_closedBall,dist_zero_right,norm_one] using ht⟩)
  · obtain ⟨I,U,_,hI,hKI,_,hU,_,hcov,_,hsub,_,_,_,hfo⟩ := hforms
    intro b z hz y
    have hpi : (p₀,(1:ℂ)) ∈ I :=
      hKI ⟨hp₀,by simpa only [mem_closedBall,dist_zero_right,norm_one] using ht⟩
    have hi : y ∈ U b := hcov b z (by rw [mem_closedBall,dist_zero_right]; linarith)
    let d := fun t : GenerationParam k × (Fin 3 → ℂ) => ((t.1,(1:ℂ)),t.2)
    have hd : AnalyticAt ℂ d (p₀,y) := (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    refine ⟨fun j => ((hfo b).2.1 j _ ⟨hpi,hi⟩).comp (f := d) hd,
      ((hfo b).2.2 _ ⟨hpi,hi⟩).comp (f := d) hd,?_⟩
    filter_upwards [hd.continuousAt.tendsto.eventually ((hI.prod (hU b)).eventually_mem
      (show d (p₀,y) ∈ I ×ˢ U b from ⟨hpi,hi⟩))] with t ht'
    exact ⟨(hsub _ ht'.1).1 b ht'.2,(hfo b).1 _ ht'.1 _ ht'.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
