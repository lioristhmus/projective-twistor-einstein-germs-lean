module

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
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_family_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_common_parameter_germ_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_joint_negative_field_bound_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_restrict_decoded_representative_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_scaled_negative_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_bounded_input_registration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_registered_forms_joint_v1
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
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_incidence_quotient_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_ordinary_comparison_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


private lemma odgEq {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ}
    (heq : ψ₁ =ᶠ[𝓝 (0 : Point)] ψ₂) :
    negMasslessFreeRecord ψ₁ = negMasslessFreeRecord ψ₂ := by
  funext r
  unfold negMasslessFreeRecord
  congr 1
  funext u p
  unfold negMasslessArray
  have hev : (fun x => ψ₁ x (fun i => u (Sum.inr i))) =ᶠ[𝓝 (0 : Point)]
      fun x => ψ₂ x (fun i => u (Sum.inr i)) :=
    heq.mono fun x hx => congrFun hx _
  rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]

private lemma odgRep (c : T_7_4_ordinary_counits_and_cross_inverses)
    {ι : Type} (Z : OrdinaryTuple ι) {Λ : ℂ} (hz : IsOrdinaryTuple Λ Z) :
    let d := ordinaryTupleDecodeInput Λ Z
    IsOriginalInput d ∧ d.1.2.2 = residueEncoderPlus (generationPlus d) ∧
      d.2.2.2 = residueEncoderMinus (generationMinus d) := by
  obtain ⟨_,_,hi,ep,em⟩ := c.1 Λ ι Z hz
  refine ⟨hi,?_,?_⟩
  · rw [ep]
    unfold ordinaryTupleDecodeInput ordinaryDecodeInput ordinaryEncodePlusRep
    split <;> rfl
  · rw [em]
    unfold ordinaryTupleDecodeInput ordinaryDecodeInput ordinaryEncodeMinusRep
    split <;> rfl

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4000 in
theorem S_7_4_joint_ordinary_comparison_v4_v1
    (hE : T_7_1_ordinary_family_einstein_v1)
    (hL : T_7_4_joint_incidence_quotient_v4)
    (hP : T_4_1_common_parameter_germ_gluing_v1)
    (hN : T_7_1_joint_negative_field_bound_v4)
    (hR : T_2_4_restrict_decoded_representative_family_v4)
    (hC : T_7_4_ordinary_counits_and_cross_inverses)
    (hD : T_7_3_ordinary_registration)
    (hReg : T_7_3_bounded_input_registration_v1)
    (hJ : T_7_3_registered_forms_joint_v1) :
    T_7_4_joint_ordinary_comparison_v4 := by
  classical
  intro P k ι Ω W hW K hK he hsub
  obtain ⟨a,r,g,ha,hb,hrK,hcl,_,hr,hl,hg,_,hd,hw,C,R,hC₀,hR₀,hB,hpos⟩ :=
    hE W hW.1 K hK he hsub
  have hK₀ : K ⊆ a.base := hrK ▸ ha.2.2.2.1
  have hsub₀ : a.base ⊆ Ω := subset_closure.trans hcl
  have hb0 : (0 : MPt) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨φ,hrc,hlook,hFit⟩ := hL W a.label g hW ha.1 hsub₀
    (fun q h i j => hg i j _ ⟨h,hb0⟩)
    (fun q h => eventually_of_mem ((ha.1.prod isOpen_ball).mem_nhds
      (show (q,(0 : MPt)) ∈ a.base ×ˢ ball 0 r from ⟨h,hb0⟩))
        (fun z hz => hd _ hz.1 _ hz.2))
    (fun q h => ⟨(hw q h).1,(hw q h).2.2.2.2.2.1,(hw q h).2.2.1⟩)
  obtain ⟨V,s,H,hV,hKV,hV₀,hs,hH,hφ⟩ := hP φ (Ω := a.base) (fun p hp => by
    obtain ⟨F,hF,heq,_⟩ := hFit p hp
    exact ⟨F,hF,heq⟩) K hK hK₀
  obtain ⟨U,hU,hKU,hUV,hUc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  have h₁ : U ⊆ V := subset_closure.trans hUV
  have h₂ : U ⊆ a.base := h₁.trans hV₀
  let ψ := fun p x => H (p,x)
  let d := fun p => ordinaryTupleDecodeInput (a.label p) (W p)
  have hrecords (p) (hp : p ∈ U) :
      generationPlus (d p) = germPlusRecord (a.label p) (g p) ∧
      generationMinus (d p) = negMasslessFreeRecord (ψ p) := by
    obtain ⟨e,f⟩ := hrc p (h₂ hp)
    exact ⟨e,f.trans (odgEq (hφ p (h₁ hp))).symm⟩
  obtain ⟨hminus,C',R',hc',hr',hnb⟩ := hN ψ hUc hUV hs hH
  have an (n b j) :
      AnalyticOnNhd ℂ (fun p => residuePlusComp n (generationPlus (d p) n) b j) U ∧
      AnalyticOnNhd ℂ (fun p => residueMinusComp n (generationMinus (d p) n) b j) U := by
    constructor
    · intro p hp
      apply (hpos n b j p (h₂ hp)).congr
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [(hrecords q hq).1]
    · intro p hp
      apply (hminus n b j p (h₁ hp)).congr
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [(hrecords q hq).2]
  have hplus : IsResidueHoloPlusFamily k U (fun p => generationPlus (d p)) := by
    refine ⟨hU,⟨C,R,hC₀,hR₀,?_⟩,fun n b j => (an n b j).1.differentiableOn⟩
    intro p hp n
    have h := h₂ hp
    obtain ⟨_,_,_,_,_,_,ep,_⟩ := hw p h
    change residueEvNormPlus n (generationPlus (d p) n) ≤ _
    rw [(hrecords p hp).1,← ep]
    exact hB p h n
  have hm : IsResidueHoloMinusFamily k U (fun p => generationMinus (d p)) := by
    refine ⟨hU,⟨C',R',hc',hr',?_⟩,fun n b j => (an n b j).2.differentiableOn⟩
    intro p hp n
    change residueEvNormMinus n (generationMinus (d p) n) ≤ _
    rw [(hrecords p hp).2]
    exact hnb p (subset_closure hp) n
  have hcl₀ := hUV.trans hV₀
  obtain ⟨δ,ρ,hgen,hbd,heq⟩ := hR U K a.label d hK he hKU
    (hl.differentiableOn.mono h₂)
    (by
      obtain ⟨M,hM⟩ := hUc.exists_bound_of_continuousOn (hl.continuousOn.mono hcl₀)
      exact ⟨M,fun p hp => hM p (subset_closure hp)⟩)
    (fun p hp => odgRep hC (W p) (hw p (h₂ hp)).1) hplus hm
  let b : GenerationInput k := ⟨U,K,a.label,fun p => ((δ,ρ,(d p).1.2.2),
    (δ,ρ,(d p).2.2.2)),fun _ _ => 1,fun _ _ => 1⟩
  refine ⟨b,r,s,g,ψ,hgen,hbd,rfl,hcl₀.trans hsub₀,hUc,hr,hs,hl.mono h₂,
    fun i j => (hg i j).mono (prod_mono h₂ Subset.rfl),
    fun i => (hH i).mono (prod_mono h₁ Subset.rfl),hplus,hm,an,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hz,hs₀,_,el,_,ein,_⟩ := hw p (h₂ hp)
    refine ⟨hz,hs₀,el,ein,rfl,rfl,(heq p hp).1,(heq p hp).2,(hrecords p hp).1,(hrecords p hp).2,?_⟩
    intro τ A hA ea
    have hi := (hC.1 _ _ A hA).2.2.1
    have hj := (hC.1 _ _ _ hz).2.2.1
    have e := (hD.1 _ _ hi (hgen.2.2.2.2.1 _ hp)).mp ea
    exact ⟨(hC.2.2.2.1 _ _ _ _ _ hA hz).mpr ((hD.1 _ _ hi hj).mpr e),
      (hC.2.2.2.1 _ _ _ _ _ hz hA).mpr ((hD.1 _ _ hj hi).mpr ⟨e.1.symm,e.2.symm⟩)⟩
  · intro p hp
    obtain ⟨-, -, -, X,B,l,hX,hB,hc,r₀,F,d₀,V₀,hr₀,hv,he₀,hF,hd₀,hC₁,hgerm⟩ :=
      hFit p (h₂ hp)
    refine ⟨X,B,l,hX,hB,hc,r₀,F,d₀,V₀,hr₀,hv,he₀,hF,hd₀,hC₁,?_⟩
    filter_upwards [hgerm,hU.mem_nhds hp] with q hq hq₀
    filter_upwards [hq,hφ q (h₁ hq₀)] with x hx hx₀
    exact fun i => (congrFun hx₀ i).trans (hx i)
  obtain ⟨e,ha₁,hb₁,hd₁,hWc₀,ht⟩ := hReg P k b hgen hbd
  refine ⟨e,ha₁,hb₁,hd₁,hWc₀,?_⟩
  intro Wc hWc Tc h1 hc
  obtain ⟨hsp,han,hlw,Z,hZ,J,O,hJ₀,hret₀,hsubJ,hO,hcov,hβ,hM,hj⟩ :=
    ht Wc hWc Tc h1 hc
  refine ⟨hsp,han,hlw,Z,hZ,?_,hJ _ _ _ _ _ _ _ _ _ hZ⟩
  obtain ⟨V₁,R₁,s₁,t₁,r₁,M₁,Ψ,H₁,Γ,_,_,hVW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    I,ε,_,_,hKI,hIV,hεp,_,hFam,_,_,_,hZp⟩ := hZ
  let U₁ := J ∩ (fun p : GenerationParam k => (p,(1:ℂ))) ⁻¹' I
  have hJK : b.retained ⊆ U₁ := by
    intro p hp
    exact ⟨hret₀ hp,hKI ⟨hp,by simpa only [mem_closedBall,dist_zero_right,norm_one] using h1⟩⟩
  have hJU : U₁ ⊆ J := inter_subset_left
  refine ⟨U₁,O,hJ₀.inter (hFam.1.preimage (continuous_id.prodMk continuous_const)),
    hJK,hJU.trans hsubJ,hO,hcov,hβ.mono (prod_mono hJU Subset.rfl),hM,?_⟩
  intro p hp
  obtain ⟨hO₁,hA,hreg,hi,hp₁,hm₁,hf,hb₂,hf₀,hb₀⟩ := hj p hp.1
  have hpU : p ∈ U := hsubJ hp.1
  have hz := (hw p (h₂ hpU)).1
  have hi' := (hC.1 _ _ _ hz).2.2.1
  have eq₂ := (hD.1 _ _ hi (hgen.2.2.2.2.1 _ hpU)).mp hf
  have ef := (hD.1 _ _ hi hi').mpr eq₂
  have eb := (hD.1 _ _ hi' hi).mpr ⟨eq₂.1.symm,eq₂.2.symm⟩
  have eAZ := (hC.2.2.2.1 _ _ _ _ _ hA hz).mpr ef
  have eZA := (hC.2.2.2.1 _ _ _ _ _ hz hA).mpr eb
  refine ⟨hO₁,hA,hreg,hi,hp₁,hm₁,hf,hb₂,hf₀,hb₀,eAZ,eZA,?_⟩
  have hpI : (p,(1:ℂ)) ∈ I := hp.2
  have hpW := hVW (hIV hpI)
  obtain ⟨-, -, hphi, hℓ, hLam, -, hN₁, -, -, hCF, -⟩ := hZp (p,1) hpI
  have η := hN₁
  dsimp only at η hLam hphi
  simp only [one_mul] at η
  rw [← hphi] at hLam
  have econt := hlook p (h₂ hpU) (Z (p,1)) _ _ _ _ _ _ _ _ η hℓ hLam eAZ
  let Ψ₁ := linearizedNegWeyl ((1:ℂ) * b.label p)
    (fun t => Wc.metric (e.symm (p,t)) 1) (fun t => Wc.frame (e.symm (p,t)) 1)
  have heqg : ψ p =ᶠ[𝓝 (0 : Point)] Ψ₁ := by
    refine ((hφ p (h₁ hpU)).trans econt).trans ?_
    exact eventually_of_mem (ball_mem_nhds _ hεp)
      (fun x hx => funext fun j => hCF x hx j)
  let D := ball (0 : Point) (min s Wc.radius)
  have hd₀ : (0 : Point) ∈ D := mem_ball_self (lt_min hs (hlw (p,1) hpW).2.1.1)
  intro x hx
  funext i
  have a₁ : AnalyticOnNhd ℂ (fun x => ψ p x i) D := by
    intro y hy
    exact (hH i (p,y) ⟨h₁ hpU,ball_subset_ball (min_le_left s Wc.radius) hy⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have a₂ : AnalyticOnNhd ℂ (fun x => Ψ₁ x i) D := by
    intro y hy
    exact (han i ((p,1),y) ⟨hpW,ball_subset_ball (min_le_right s Wc.radius) hy⟩).comp
      (analyticAt_const.prod analyticAt_id)
  exact a₁.eqOn_of_preconnected_of_eventuallyEq a₂ (convex_ball _ _).isPreconnected hd₀
    (heqg.mono (fun _ hy => congrFun hy i)) hx

end ProjectiveTwistorEinsteinGerms.Cards
end
