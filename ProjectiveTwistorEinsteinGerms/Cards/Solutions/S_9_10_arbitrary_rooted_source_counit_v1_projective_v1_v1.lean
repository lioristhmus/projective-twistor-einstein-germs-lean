module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_original_unit_for_same_generated_source_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_arbitrary_rooted_source_counit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_original_local_root_finite_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_stored_vertical_transport_through_refinements_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_optical_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_optical_mark_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_rooted_module_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_physical_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_trial_selected_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_corrected_root_from_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_counit_shared_ray_selected_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_density_evaluation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_counit_whole_auxiliary_section_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
import ProjectiveTwistorEinsteinGerms.Analysis.ActualTensorCoordinateNaturality
import ProjectiveTwistorEinsteinGerms.Formal.OriginalCompletedCurvature

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix



private theorem h5_p1_scalar_agrees (A : Bool → ℂ → Prop) (f : Bool → ℂ → ℂ)
    (h : ∀ z, z ≠ 0 → A false z → A true z⁻¹ → f false z = f true z⁻¹)
    {a b : Bool} {z w : ℂ} (ha : A a z) (hb : A b w)
    (he : P1Same a z b w) : f a z = f b w := by
  rcases he with ⟨rfl,rfl⟩ | ⟨hab,hz,rfl⟩
  · rfl
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact h z hz ha hb
  · have h' := h z⁻¹ (inv_ne_zero hz) hb
    rw [inv_inv] at h'
    exact (h' ha).symm
  · exact (hab rfl).elim

private theorem h5_tau_same_angles (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    {κ : Type} (D : CalibratedAffineTuple κ) (x : MPt) (j : κ)
    (hAt : IsHoloAtlas 5 D.U D.O D.phi) (hSky : IsSkyAt D.O D.phi D.alpha D.c D.Q x)
    (hTau : (∀ (b : Bool) (z : ℂ × ℂ) (i : κ), z.1 ≠ 0 →
      AtlasInChart D.O (D.Q x false b z) i →
      AtlasInChart D.O (D.Q x true b (z.1⁻¹,z.2)) i →
      D.tau x false b z i = D.tau x true b (z.1⁻¹,z.2) i) ∧
      (∀ (a : Bool) (z : ℂ × ℂ) (i : κ), z.2 ≠ 0 →
        AtlasInChart D.O (D.Q x a false z) i →
        AtlasInChart D.O (D.Q x a true (z.1,z.2⁻¹)) i →
        D.tau x a false z i = D.tau x a true (z.1,z.2⁻¹) i))
    {a b a' b' : Bool} {z w : ℂ × ℂ}
    (he : AtlasSame D.O D.phi (D.Q x a b z) (D.Q x a' b' w))
    (hz : AtlasInChart D.O (D.Q x a b z) j)
    (hw : AtlasInChart D.O (D.Q x a' b' w) j) :
    D.tau x a b z j = D.tau x a' b' w j := by
  have hp := hSky.2.1.1 a b z a' b' w he
  have hi := hSky.1 a b z a' b (w.1,z.2) ⟨hp.1,Or.inl ⟨rfl,rfl⟩⟩
  have hj : AtlasInChart D.O (D.Q x a' b (w.1,z.2)) j :=
    (hTrans hAt (hSymm hAt hi) (show AtlasSame D.O D.phi (D.Q x a b z)
      (j,atlasCoord D.phi (D.Q x a b z) j) from ⟨hz,rfl⟩)).1
  calc
    D.tau x a b z j = D.tau x a' b (w.1,z.2) j :=
      h5_p1_scalar_agrees (fun e t => AtlasInChart D.O (D.Q x e b (t,z.2)) j)
        (fun e t => D.tau x e b (t,z.2) j)
        (fun t ht h1 h2 => hTau.1 b (t,z.2) j ht h1 h2) hz hj hp.1
    _ = D.tau x a' b' w j :=
      h5_p1_scalar_agrees (fun e t => AtlasInChart D.O (D.Q x a' e (w.1,t)) j)
        (fun e t => D.tau x a' e (w.1,t) j)
        (fun t ht h1 h2 => hTau.2 a' (w.1,t) j ht h1 h2) hj hw hp.2

private theorem h5_root_lift_on_same_clock (s₀ u : ℂ)
    (τ₁ τ₂ : ℂ → ℂ)
    (hd : (fun s => (deriv τ₂ s)⁻¹) =ᶠ[𝓝 s₀] fun s => u * (deriv τ₁ s)⁻¹)
    (β₁ β₂ : ℂ) (σ₁ σ₂ : ℂ → ℂ)
    (hβ : β₂ ≠ 0) (hσ₁ : ContinuousAt σ₁ s₀) (hσ₂ : ContinuousAt σ₂ s₀)
    (h₁ : σ₁ s₀ ≠ 0) (h₂ : σ₂ s₀ ≠ 0)
    (hSq : ∀ᶠ s in 𝓝 s₀, β₁ * σ₁ s ^ 2 = (deriv τ₁ s)⁻¹ ∧
      β₂ * σ₂ s ^ 2 = (deriv τ₂ s)⁻¹) :
    let m := fun s => σ₂ s / σ₁ s
    (∀ᶠ s in 𝓝 s₀, m s ≠ 0 ∧ m s * σ₁ s = σ₂ s ∧ β₂ * m s ^ 2 = u * β₁) ∧
    ∀ m' : ℂ → ℂ, ContinuousAt m' s₀ → m' s₀ = m s₀ →
      (∀ᶠ s in 𝓝 s₀, β₂ * m' s ^ 2 = u * β₁) → m' =ᶠ[𝓝 s₀] m := by
  intro m
  have hm : ContinuousAt m s₀ := hσ₂.div hσ₁ h₁
  have hm0 : m s₀ ≠ 0 := div_ne_zero h₂ h₁
  have hnz₁ : ∀ᶠ s in 𝓝 s₀, σ₁ s ≠ 0 := hσ₁.eventually_ne h₁
  have hNZ : ∀ᶠ s in 𝓝 s₀, m s ≠ 0 := hm.eventually_ne hm0
  have hRoot : ∀ᶠ s in 𝓝 s₀, β₂ * m s ^ 2 = u * β₁ := by
    filter_upwards [hSq,hd,hnz₁] with s hS hD hN
    have hprod : β₂ * σ₂ s ^ 2 = u * (β₁ * σ₁ s ^ 2) := by rw [hS.2,hD,←hS.1]
    change β₂ * (σ₂ s / σ₁ s) ^ 2 = u * β₁
    rw [div_pow, ← mul_div_assoc, hprod, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hN)]
  refine ⟨?_,?_⟩
  · filter_upwards [hNZ,hnz₁,hRoot] with s hms h1s hRs
    exact ⟨hms,div_mul_cancel₀ _ h1s,hRs⟩
  · intro m' hm' hc hSq'
    have hh : m' s₀ + m s₀ ≠ 0 := by
      rw [hc,←two_mul]
      exact mul_ne_zero (by norm_num) hm0
    have hUnit : ∀ᶠ s in 𝓝 s₀, m' s + m s ≠ 0 :=
      (hm'.add hm).eventually_ne hh
    filter_upwards [hSq',hRoot,hUnit] with s hS hR hU
    have he := mul_left_cancel₀ hβ (hS.trans hR.symm)
    have hprod : (m' s - m s) * (m' s + m s) = 0 := by
      linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hU)

private theorem h5_clock_in_charts (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans) {ι κ : Type} {Λ : ℂ}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    (hCmp : IsCalibratedAffineComparison C D h) : HasH5MatchedRayClockInCharts C D h := by
  intro i j y s₀ x a b A B q Q hy hj hx hx₀ hPoints u τ₁ τ₂
  obtain ⟨hBase, hBase0, _, _, _, hF, _, _, _, _, hCtc, _, hSkyRule⟩ := hCmp
  have hSource : Tendsto x (𝓝 s₀) (𝓝 0) := by simpa only [hx₀] using hx.tendsto
  have hBaseT : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hBase0] using hBase.continuousAt.tendsto
  have hTarget : Tendsto (fun s => h.base (x s)) (𝓝 s₀) (𝓝 0) := hBaseT.comp hSource
  have hU : u ≠ 0 := (hCtc i y j hy hj).1
  have hEv : τ₂ =ᶠ[𝓝 s₀] fun s => u⁻¹ * τ₁ s + h.shift i j y := by
    filter_upwards [hPoints, hSource.eventually hSkyRule, hTarget.eventually hD.1.2.2.2,
      hTarget.eventually hD.2.2.2.2.1] with s hAt hR hSky hTau
    obtain ⟨r₁,r₂,hR⟩ := hR
    let A' := (r₁ a (q s).1).1
    let B' := (r₂ b (q s).2).1
    let w := ((r₁ a (q s).1).2,(r₂ b (q s).2).2)
    let img := D.Q (h.base (x s)) A' B' w
    obtain ⟨k,hk,hkV,hImg⟩ := (hR a b (q s)).1
    have hImgY : AtlasSame D.O D.phi (h.f (i,y)) img :=
      hTrans hD.1.1 (hF.1 (i,y) k hy hkV (hTrans hC.1.1 (hSymm hC.1.1 hAt.1) hk)) hImg
    have hImgJ : AtlasSame D.O D.phi img (j,atlasCoord D.phi (h.f (i,y)) j) :=
      hTrans hD.1.1 (hSymm hD.1.1 hImgY) ⟨hj,rfl⟩
    have hSame : AtlasSame D.O D.phi (D.Q (h.base (x s)) A B (Q s)) img :=
      hTrans hD.1.1 hAt.2 (hSymm hD.1.1 hImgJ)
    have hEq := h5_tau_same_angles hSymm hTrans D (h.base (x s)) j hD.1.1 hSky
      ⟨hTau.2.1,hTau.2.2.1⟩ hSame hAt.2.1 hImgJ.1
    have hY : atlasCoord C.phi (C.Q (x s) a b (q s)) i = y := hAt.1.2
    have hτ := (hR a b (q s)).2 i j hAt.1.1 (by rwa [hY]) (by rwa [hY]) hImgJ.1
    rw [hY] at hτ
    exact hEq.trans hτ
  have hDer : (fun s => deriv τ₂ s) =ᶠ[𝓝 s₀] fun s => u⁻¹ * deriv τ₁ s := by
    filter_upwards [eventually_eventually_nhds.2 hEv] with s hs
    rw [Filter.EventuallyEq.deriv_eq hs]
    rw [show (fun t => u⁻¹ * τ₁ t + h.shift i j y) =
      (fun t => h.shift i j y + u⁻¹ * τ₁ t) from funext (fun _ => add_comm _ _)]
    rw [deriv_const_add, deriv_const_mul_field]
  have hInvDer : (fun s => (deriv τ₂ s)⁻¹) =ᶠ[𝓝 s₀] fun s => u * (deriv τ₁ s)⁻¹ := by
    filter_upwards [hDer] with s hs
    rw [hs,mul_inv_rev,inv_inv,mul_comm]
  exact ⟨hU,hEv,hDer,hInvDer,h5_root_lift_on_same_clock s₀ u τ₁ τ₂ hInvDer⟩


private theorem h5_clock_from_affine (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans) (hAngular : T_4_3_incidence_angular_lift)
    (hLocalLift : T_5_7_d78_metric_ricci_bridge_v1)
    {ι κ : Type} {Λ : ℂ}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    (hCmp : IsCalibratedAffineComparison C D h) : HasH5MatchedRayClock C D h := by
  have hClock := h5_clock_in_charts hSymm hTrans hC hD hCmp
  refine ⟨hClock,?_⟩
  intro i j y s₀ x a b A B q Q₀ hy hJ hx hx0 hSrc Y hAt
  have hMaps := hCmp.2.2.2.2.2.1
  have hSkyRule := hCmp.2.2.2.2.2.2.2.2.2.2.2.2
  have hSource : Tendsto x (𝓝 s₀) (𝓝 0) := by simpa only [hx0] using hx.tendsto
  have hBaseT : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hCmp.2.1] using hCmp.1.continuousAt.tendsto
  have hTarget : Tendsto (fun s => h.base (x s)) (𝓝 s₀) (𝓝 0) := hBaseT.comp hSource
  have hTargetPair : Tendsto (fun s => (h.base (x s),Y)) (𝓝 s₀) (𝓝 (0,Y)) :=
    hTarget.prodMk_nhds tendsto_const_nhds
  have hAtY : atlasCoord D.phi (D.Q 0 A B Q₀) j = Y := hAt.2
  obtain ⟨L,hL0,hL,hLmatch⟩ :=
    (hAngular κ D.U D.O D.phi D.alpha D.c D.Q hD.1).self_of_nhds A B Q₀ j hAt.1
  rw [hAtY] at hL0 hL hLmatch
  let Q := fun s => L (h.base (x s),Y)
  have hQ0 : Q s₀ = Q₀ := by simpa only [Q,hx0,hCmp.2.1] using hL0
  have hQ : ContinuousAt Q s₀ := by
    change Tendsto Q (𝓝 s₀) (𝓝 (Q s₀))
    rw [hQ0, ← hL0]
    exact hL.continuousAt.tendsto.comp hTargetPair
  have hQAlign : ∀ᶠ s in 𝓝 s₀, AtlasSame D.O D.phi (D.Q (h.base (x s)) A B (Q s)) (j,Y) := by
    filter_upwards [hSrc,hSource.eventually hSkyRule,hTargetPair.eventually hLmatch] with s hs hS hL'
    apply hL'
    obtain ⟨r₁,r₂,hS⟩ := hS
    obtain ⟨p,hp,hpV,hImg⟩ := (hS a b (q s)).1
    have hToP : AtlasSame C.O C.phi (i,y) p := hTrans hC.1.1 (hSymm hC.1.1 hs) hp
    have hToImg := hTrans hD.1.1 (hMaps.1 (i,y) p hy hpV hToP) hImg
    exact ⟨(r₁ a (q s).1).1,(r₂ b (q s).2).1,((r₁ a (q s).1).2,(r₂ b (q s).2).2),
      hTrans hD.1.1 (hSymm hD.1.1 hToImg) ⟨hJ,rfl⟩⟩
  refine ⟨Q,hQ0,hQ,hQAlign,?_⟩
  intro hτ
  have hBoth : ∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (x s) a b (q s)) (i,y) ∧
      AtlasSame D.O D.phi (D.Q (h.base (x s)) A B (Q s)) (j,Y) := hSrc.and hQAlign
  have hClockEq := (hClock i j y s₀ x a b A B q Q hy hJ hx hx0 hBoth).2.1
  obtain ⟨_,_,e,heIn,he,_,_,_,h1,h2⟩ :=
    (hLocalLift.2.1 κ D hD.1 hD.2.2.2.2.1).self_of_nhds A B Q₀ j hAt.1
  let V := fun s => (h.base (x s),Q s)
  let W := fun s => (Y,(h.unit i j y)⁻¹ * C.tau (x s) a b (q s) i + h.shift i j y)
  have hV : Tendsto V (𝓝 s₀) (𝓝 (0,Q₀)) :=
    hTarget.prodMk_nhds (by simpa only [hQ0] using hQ.tendsto)
  have hY : AnalyticAt ℂ (fun _ : ℂ => Y) s₀ := analyticAt_const
  have hShift : AnalyticAt ℂ (fun _ : ℂ => h.shift i j y) s₀ := analyticAt_const
  have hSlope : AnalyticAt ℂ (fun _ : ℂ => (h.unit i j y)⁻¹) s₀ := analyticAt_const
  have hW : AnalyticAt ℂ W s₀ := hY.prod ((hSlope.mul hτ).add hShift)
  have hEV : (fun s => e (V s)) =ᶠ[𝓝 s₀] W := by
    filter_upwards [hQAlign,hClockEq] with s hs ht
    rw [he]
    exact Prod.ext hs.2 ht
  have hW₀ := hEV.self_of_nhds
  have hEs : (fun s => e.symm (W s)) =ᶠ[𝓝 s₀] V := by
    filter_upwards [hEV,hV.eventually (e.open_source.mem_nhds heIn)] with s he' hs
    rw [← he',e.left_inv hs]
  have heW : e (0,Q₀) = W s₀ := by simpa only [V,hx0,hCmp.2.1,hQ0] using hW₀
  rw [← he (0,Q₀),heW] at h1 h2
  exact ⟨(h1.comp hW).congr (hEs.mono fun s hs => congrArg (fun p => p.2.1) hs),
    (h2.comp hW).congr (hEs.mono fun s hs => congrArg (fun p => p.2.2) hs)⟩

private theorem h5_physical_to_fixed {ι κ : Type} {C : CalibratedAffineTuple ι}
    {D : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ}
    {phi psi : Point → Point} {h : CalibratedAffineHom ι κ}
    (hP : IsCalibratedAffinePhysicalArrow C D rho E phi psi h 1)
    (hMark : h.base 0 = 0)
    (hDerivative : HasFDerivAt h.base (ContinuousLinearMap.id ℂ MPt) 0) :
    IsCalibratedAffineComparison C D h := by
  obtain ⟨ha,_,_,_,hs,ht,hf,hi,hFI,hIF,hd,hC,hT,hQ⟩ := hP
  rw [hMark] at ht
  exact ⟨ha,hMark,hDerivative,hs,ht,hf,hi,hFI,hIF,hd,hC,hT,hQ⟩

private theorem h5_rooted_lifts
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hLift : T_h_4c2c_fixed_mark_rooted_module_lifts_v1)
    (hAngular : T_4_3_incidence_angular_lift) (hLocalLift : T_5_7_d78_metric_ricci_bridge_v1)
    {ι κ : Type} {Λ : ℂ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    (hO1 : IsIndependentOperatorObjectV2 Λ O1) (hO2 : IsIndependentOperatorObjectV2 Λ O2)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hg : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) g)
    (hBack : (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id)
    (hThere : (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id) :
    HasH5RootedCounitLifts Λ O1 O2 h g := by
  intro rho E phi psi hr hPsi hPhi hE hd α β _ _ C D rs rt Cs Ct hs ht hlS hlT hfS hfT
  obtain ⟨m,n,ref1,ref2,U1,U2,R1,R2,hTo,hFrom,kTo,kFrom,TTo,TFrom,
    hRef1,hRef2,hQTo,hQFrom,hTTo,hTFrom,hBaseTo,hBaseFrom,hGermTo,hGermFrom,hId1,hId2,hMods⟩ :=
    hLift Λ ι κ α β O1 O2 rho E phi psi h g hO1 hO2
      hr hPsi hPhi hE hd hh hg hBack hThere Cs Ct hs ht hlS hlT hfS hfT
  have hFixedTo := h5_physical_to_fixed hQTo.1
    (by simpa only [hBaseTo] using hh.2.1) (by simpa only [hBaseTo] using hh.2.2.1)
  have hFixedFrom := h5_physical_to_fixed hQFrom.1
    (by simpa only [hBaseFrom] using hg.2.1) (by simpa only [hBaseFrom] using hg.2.2.1)
  have hc := R1.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd := R2.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨m,n,ref1,ref2,U1,U2,R1,R2,hTo,hFrom,kTo,kFrom,TTo,TFrom,
    hRef1,hRef2,hQTo,hQFrom,hTTo,hTFrom,hBaseTo,hBaseFrom,hGermTo,hGermFrom,hId1,hId2,
    h5_clock_from_affine hSymm hTrans hAngular hLocalLift hc hd hFixedTo,
    h5_clock_from_affine hSymm hTrans hAngular hLocalLift hd hc hFixedFrom,hMods⟩


private theorem cartan_at_presentation
    (h61 : T_6_1_cartan_family_uniform_geometry_v1)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (Tb Tin : ℝ) (hTb : 1 < Tb) (hTbTin : Tb < Tin) (ha : IsGenerationInput a) :
    ∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, W, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _,
    _, _, _, _,
    hWTb, hWTin, hW, hWt, _, _, hGeo, hPar, _⟩ :=
    h61 Tb Tin hTb hTbTin P k a ha
  exact ⟨W, hTb, hTbTin, hWTb, hWTin, hW, hWt, hGeo, hPar⟩

private theorem injective_actual_derivative {ι κ : Type}
    (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι)
    (hh : AnalyticAt ℂ h.base 0) (hh₀ : h.base 0 = 0)
    (hi : AnalyticAt ℂ hInv.base 0)
    (hLeft : (hInv.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id) :
    ∀ᶠ x in 𝓝 (0 : MPt), Function.Injective (fderiv ℂ h.base x) := by
  have ht : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hh₀] using hh.continuousAt.tendsto
  filter_upwards [hh.eventually_analyticAt, ht.eventually hi.eventually_analyticAt,
    hLeft.eventually_nhds] with x hX hY hL
  have hEq : (hInv.base ∘ h.base) =ᶠ[𝓝 x] id := hL
  have hDiff := (hY.differentiableAt.hasFDerivAt.comp x hX.differentiableAt.hasFDerivAt).fderiv
  rw [hEq.fderiv_eq,fderiv_id] at hDiff
  have hInn (v : MPt) : fderiv ℂ hInv.base (h.base x) (fderiv ℂ h.base x v) = v :=
    (congrArg (fun A : MPt →L[ℂ] MPt => A v) hDiff).symm
  intro u v he
  rw [← hInn u,← hInn v,he]

private theorem selected_root_germ {ι κ : Type} {Λ : ℂ}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι)
    (hD : IsCalibratedAffineObject Λ D) (hCmp : IsCalibratedAffineComparison C D h)
    (hCmpInv : IsCalibratedAffineComparison D C hInv)
    (hBack : (hInv.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id)
    (hForth : (h.base ∘ hInv.base) =ᶠ[𝓝 (0 : MPt)] id)
    (σ : MPt → ℂ) (hσ : AnalyticAt ℂ σ 0) (hσ0 : σ 0 = 1) :
    HasH5TransportedAuxiliaryRootGerm D h hInv σ := by
  unfold HasH5TransportedAuxiliaryRootGerm
  intro ρ
  have hσInv : AnalyticAt ℂ σ (hInv.base 0) := by rwa [hCmpInv.2.1]
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_const.fun_mul (hσInv.comp hCmpInv.1)
  have hρ0 : ρ 0 = D.e0 := by simp only [ρ,hCmpInv.2.1,hσ0,mul_one]
  have hh : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hCmp.2.1] using hCmp.1.continuousAt.tendsto
  have hhi : Tendsto hInv.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hCmpInv.2.1] using hCmpInv.1.continuousAt.tendsto
  have hPow := hD.2.2.2.2.2.2.2.1
  have hMarkNe := hD.2.2.2.2.2.1
  have hBetaNe := hD.2.2.2.2.2.2.1
  have hEq : (ρ ∘ h.base) =ᶠ[𝓝 (0 : MPt)] (fun x => D.e0 * σ x) := by
    filter_upwards [hBack] with x hx
    change hInv.base (h.base x) = x at hx
    simp only [Function.comp_apply,ρ,hx]
  have hSq : ∀ᶠ x in 𝓝 (0 : MPt), D.beta0 * ρ (h.base x) ^ 2 = σ x ^ 2 := by
    filter_upwards [hEq] with x hx
    change ρ (h.base x) = D.e0 * σ x at hx
    rw [hx,mul_pow,← mul_assoc,hPow,one_mul]
  refine ⟨hρ,hρ0,hEq,?_,?_⟩
  · filter_upwards [hSq,hEq.eventually_nhds,hCmp.1.eventually_analyticAt,
      hh.eventually hρ.eventually_analyticAt,hσ.eventually_analyticAt] with x hx he hA hB hΓ
    refine ⟨hx,?_⟩
    have he' : (ρ ∘ h.base) =ᶠ[𝓝 x] (fun y => D.e0 * σ y) := he
    calc
      _ = fderiv ℂ (ρ ∘ h.base) x :=
        (hB.differentiableAt.hasFDerivAt.comp x hA.differentiableAt.hasFDerivAt).fderiv.symm
      _ = fderiv ℂ (fun y => D.e0 * σ y) x := he'.fderiv_eq
      _ = _ := (hΓ.differentiableAt.hasFDerivAt.const_smul D.e0).fderiv
  · intro f hf hf0 hSqF
    have hFcont : ContinuousAt f (h.base 0) := by rwa [hCmp.2.1]
    have hRcont : ContinuousAt ρ (h.base 0) := by rw [hCmp.2.1]; exact hρ.continuousAt
    have hAdd : ContinuousAt (fun x => f (h.base x) + ρ (h.base x)) 0 :=
      (hFcont.comp hCmp.1.continuousAt).add (hRcont.comp hCmp.1.continuousAt)
    have hAdd0 : f (h.base 0) + ρ (h.base 0) ≠ 0 := by
      rw [hCmp.2.1,hf0,hρ0,← two_mul]
      exact mul_ne_zero (by norm_num) hMarkNe
    have hFρ : (f ∘ h.base) =ᶠ[𝓝 (0 : MPt)] (ρ ∘ h.base) := by
      filter_upwards [hSqF,hSq,hAdd.eventually_ne hAdd0] with x hF hR hUnit
      have he := mul_left_cancel₀ hBetaNe (hF.trans hR.symm)
      have hZ : (f (h.base x) - ρ (h.base x)) * (f (h.base x) + ρ (h.base x)) = 0 := by
        linear_combination he
      exact sub_eq_zero.mp ((mul_eq_zero.mp hZ).resolve_right hUnit)
    filter_upwards [hhi.eventually hFρ,hForth] with y he hy
    change h.base (hInv.base y) = y at hy
    change f (h.base (hInv.base y)) = ρ (h.base (hInv.base y)) at he
    rwa [hy] at he

private theorem transported_square_in_target_incidence
    {ι κ : Type} (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (gC gD : MetricField) (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι)
    (σ : MPt → ℂ) (hσ : AnalyticAt ℂ σ 0) (hσ0 : σ 0 = 1)
    (hNat : HasH5VerticalPhysicalNaturality C D gC gD h)
    (hRoot : HasH5TransportedAuxiliaryRootGerm D h hInv σ) :
    HasH5RootSquareOnActualIncidence C D gC gD h hInv σ := by
  have hσnz : σ 0 ≠ 0 := by rw [hσ0]; exact one_ne_zero
  filter_upwards [hNat,hRoot.2.2.2.1,hσ.continuousAt.eventually_ne hσnz] with x hN hR hs
  intro a b q i hi y f hy A B Q j hQ hj u V₁ V₂ ρ D₂
  obtain ⟨hu,η,v,v',hη,hΨ,hEq,hP,hτ,hv,hP',hτ',hv',hVert,hPhysical,hContact⟩ :=
    hN a b q i hi hy A B Q j hQ hj
  have hPush : u • fderiv ℂ h.base x V₁ = V₂ := by
    rw [show fderiv ℂ h.base x V₁ = u⁻¹ • V₂ from hPhysical,smul_smul,mul_inv_cancel₀ hu,one_smul]
  have hAux : D₂ = (σ x ^ 2)⁻¹ • V₂ := by
    change u • fderiv ℂ h.base x ((σ x ^ 2)⁻¹ • V₁) = _
    rw [map_smul,smul_comm u,hPush]
  refine ⟨hu,hPush,hAux,?_,hContact⟩
  rw [hAux,show D.beta0 * ρ (h.base x) ^ 2 = σ x ^ 2 from hR.1,
    smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hs),one_smul]

private theorem reconcile_given_root_frame
    (hEval : T_h_5_vertical_density_evaluation_v1)
    (hFrame : T_d_1_marked_density_frame_comparison)
    {ι κ : Type} {Λ : ℂ} (D : CalibratedAffineTuple κ) (gD : MetricField)
    (hInv : CalibratedAffineHom κ ι) (σ : MPt → ℂ)
    (hD : IsCalibratedAffineObject Λ D) (hRec : CalibratedAffineRecovers D gD)
    (hInvAnalytic : AnalyticAt ℂ hInv.base 0) (hInv0 : hInv.base 0 = 0)
    (hσ : AnalyticAt ℂ σ 0) (hσ0 : σ 0 = 1) :
    HasH5ComparisonToGivenLocalRootFrame D gD hInv σ := by
  refine ⟨?_,?_⟩
  · filter_upwards [hEval Λ D gD hD hRec] with y h
    refine ⟨?_,h.2.1,h.2.2.1⟩
    intro a b q i hy
    exact ⟨(h.1 a b q i hy).1,(h.1 a b q i hy).2.1⟩
  intro β' e' hβ' hSquare η β ρ
  have hDne := hD.2.2.2.2.2.1
  have hDmark := hD.2.2.2.2.2.2.2.1
  have hβne : β' 0 ≠ 0 := by
    intro h
    rw [h,zero_mul] at hSquare
    exact zero_ne_one hSquare
  have he' : e' ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hSquare
    exact zero_ne_one hSquare
  have hη0 : η 0 = 1 := by
    change σ (hInv.base 0) = 1
    rwa [hInv0]
  have hηA : AnalyticAt ℂ η 0 :=
    (show AnalyticAt ℂ σ (hInv.base 0) from by rwa [hInv0]).comp hInvAnalytic
  have hβA : AnalyticAt ℂ β 0 := analyticAt_const.div (hηA.pow 2) (by rw [hη0,one_pow]; exact one_ne_zero)
  have hβ0 : β 0 = D.beta0 := by simp only [β,hη0,one_pow,div_one]
  have hMatch : (e' / D.e0) ^ 2 * β' 0 = β 0 := by
    rw [hβ0,div_pow,div_mul_eq_mul_div,mul_comm (e' ^ 2),hSquare]
    exact (div_eq_iff (pow_ne_zero _ hDne)).2 hDmark.symm
  obtain ⟨r,hr,hr0,hSq,hUni⟩ :=
    hFrame (0 : MPt) β β' (e' / D.e0) hβA hβ' hβne (div_ne_zero he' hDne) hMatch
  have hρA : AnalyticAt ℂ ρ 0 := analyticAt_const.fun_mul hηA
  have hρ0 : ρ 0 = D.e0 := by simp only [ρ,hη0,mul_one]
  have hηnz : η 0 ≠ 0 := by rw [hη0]; exact one_ne_zero
  refine ⟨r,hr,hr0,hSq,hUni,hr.mul hρA,?_,?_⟩
  · change r 0 * ρ 0 = e'
    rw [hr0,hρ0,div_mul_cancel₀ _ hDne]
  · filter_upwards [hSq,hηA.continuousAt.eventually_ne hηnz] with y hR hN
    have hNorm : β y * ρ y ^ 2 = 1 := by
      change D.beta0 / η y ^ 2 * (D.e0 * η y) ^ 2 = 1
      calc
        _ = (D.beta0 * D.e0 ^ 2) * ((η y ^ 2)⁻¹ * η y ^ 2) := by
          simp only [div_eq_mul_inv,mul_pow]
          ring
        _ = 1 := by rw [hDmark,inv_mul_cancel₀ (pow_ne_zero _ hN),one_mul]
    have hCoeff : β' y * (r y * ρ y) ^ 2 = 1 := by
      calc
        _ = (r y ^ 2 * β' y) * ρ y ^ 2 := by ring
        _ = 1 := by rw [hR.2]; exact hNorm
    refine ⟨hCoeff,?_⟩
    intro a b q i _
    rw [hCoeff,one_smul]

private theorem actual_selected_section
    (hRoot : T_h_5_counit_shared_ray_selected_root_v1) (hNat : T_h_5_vertical_physical_naturality_v1)
    (hTrans : T_holo_atlas_same_trans) (hChart : T_4_2_ray_atlas_chart)
    {ι κ : Type} (Λ : ℂ) (P : GenerationPresentation)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) (C : CalibratedAffineTuple ι)
    (D : CalibratedAffineTuple κ) (ref : ι → K5Chart) (gC gD : MetricField)
    (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι)
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    (hRecC : CalibratedAffineRecovers C gC) (hRecD : CalibratedAffineRecovers D gD)
    (hCmp : IsCalibratedAffineComparison C D h) (hCmpInv : IsCalibratedAffineComparison D C hInv)
    (hInvBase : (hInv.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id)
    (hClock : HasH5MatchedRayClock C D h) (heC : C.e0 = 1)
    (hσ : AnalyticAt ℂ (fun x : MPt => Y (.density false) x) 0) (hσ0 : Y (.density false) 0 = 1)
    (hTransport : HasH5ActualPhysicalVerticalBridge P Y S C D ref gD h) :
    HasH5ActualSelectedSectionBridge P Y S C D ref gD h hInv := by
  have hInjective := injective_actual_derivative h hInv hCmp.1 hCmp.2.1 hCmpInv.1 hInvBase
  have hN := hNat.1 Λ C D gC gD h hC hD hRecC hRecD hCmp
  rcases S with ⟨U₀,O,φ,α,c,Q,G₀,H₀,I₀,Y₀,T₀⟩
  obtain ⟨V,hV,h0,hOpt⟩ := hTransport
  refine ⟨V,hV,h0,?_⟩
  intro I J z hz
  obtain ⟨a,b,X,w,e,f,U,G,F,unit,si,sj,hHit,hG,hF,hStart,hEnd,hUnit,hLabel,hMatrix,
    hState,hSL,hSR,hVertical⟩ := hOpt I J z hz
  refine ⟨a,b,X,w,e,f,U,G,F,unit,si,sj,hHit,hG,hF,hStart,hEnd,hUnit,hLabel,hMatrix,
    hState,hSL,hSR,hVertical,?_⟩
  intro s₀ hs hX0 hCIn hzV A B Q₀ j hj hQ₀
  have hU := hG.2.2.1
  have hX : AnalyticAt ℂ X s₀ := hG.2.2.2.1.analyticAt (hU.mem_nhds hs)
  have hw : AnalyticAt ℂ w s₀ := hG.2.2.2.2.1.analyticAt (hU.mem_nhds hs)
  have hXT : Tendsto X (𝓝 s₀) (𝓝 (0 : MPt)) := by
    simpa only [hX0] using hX.continuousAt.tendsto
  have hPair : Tendsto (fun s => (X s,w s)) (𝓝 s₀) (𝓝 ((0 : MPt),w s₀)) :=
    hXT.prodMk_nhds hw.continuousAt.tendsto
  obtain ⟨W,hW,hHol⟩ := hC.1.2.2.1
  obtain ⟨l,hl⟩ := hHol a b (0,w s₀) ⟨mem_of_mem_nhds hW,mem_univ _⟩
  have hNearChart := (hChart (MPt × (ℂ × ℂ)) ι 5 C.U C.O C.phi _ (0,w s₀) I l
    hC.1.1 hl hCIn).1.1
  have hActual : ∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (X s) a b (w s)) (I,z) ∧
      h5VerticalDensityEval C gC (X s) a b (w s) I = (Y (.density false) (X s)) ^ 2 • deriv X s := by
    filter_upwards [hU.mem_nhds hs, hXT.eventually (hV.mem_nhds h0), hPair.eventually hNearChart,
      hXT.eventually hInjective,hXT.eventually hN] with s hs hx hi hInj hNs
    have hVAt := hVertical s hs hx hi
    have hZ : AtlasSame C.O C.phi (C.Q (X s) a b (w s)) (I,z) := ⟨hi,hVAt.1⟩
    obtain ⟨A',B',q',hQ'⟩ := (hVAt.2 hzV).1
    have hQj := hTrans hD.1.1 hQ' (show AtlasSame D.O D.phi (h.f (I,z))
      (j,atlasCoord D.phi (h.f (I,z)) j) from ⟨hj,rfl⟩)
    have hNAt := hNs a b (w s) I hi
    dsimp only at hNAt
    rw [hVAt.1] at hNAt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPush,_⟩ := hNAt hzV A' B' q' j hQj hj
    have hPhys := ((hVAt.2 hzV).2 A' B' q' j hQj hj).2.2
    exact ⟨hZ,hInj (hPush.trans hPhys.symm)⟩
  obtain ⟨Qt,hQt,hQan,hQAt,hUval,hrS,hrD,hβ,hAffine,hDens,hDens0,hSquares,hUS,hUD⟩ :=
    hRoot Λ C D gC h hC hD hRecC hClock heC I j z s₀ a b A B X w
      (Y (.density false)) Q₀ hzV hj hX hw hX0 (by rwa [hX0]) (by rwa [hX0]) hQ₀ hActual
  refine ⟨Qt,hQt,hQan,hQAt,hUval,hrS,hrD,hβ,hAffine,hDens,hDens0,hSquares,hUS,hUD,?_⟩
  filter_upwards [hXT.eventually hInvBase] with s hs
  change hInv.base (h.base (X s)) = X s at hs
  rw [hs]
  rfl

private theorem stored_density_at_mark {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (p : GenerationParam k) (hp : p ∈ B.nearby) (ε : ℂ)
    (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc) :
    AnalyticAt ℂ (fun x : MPt => B.Y p ε (.density false) x) 0 := by
  obtain ⟨_,hBuf,_,_,_,hAna,_⟩ := hB
  obtain ⟨hr,_,_,_,_,_,_,hBall,_,_,hPar⟩ := hBuf
  have hCore : (0 : MPt) ∈ B.D.core (.density false) := (hBall 0 (Metric.mem_ball_self hr)).2.1 false
  have hParent : (0 : MPt) ∈ B.D.parent (.density false) := (hPar _).2.2.1 hCore
  have hJoint : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt =>
      B.Y v.1 v.2.1 (.density false) v.2.2) (p,ε,0) := hAna (.density false) _ ⟨hp,hε,hParent⟩
  have hIns : AnalyticAt ℂ (fun x : MPt => (p,ε,x)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact hJoint.comp_of_eq hIns rfl

private theorem comparison_radii (Tc : ℝ) (hTc : 1 < Tc) :
    ∃ Rs Re : ℝ, 1 < Rs ∧ 1 < Re ∧ Rs * Re < Tc := by
  have hSquare := Real.sq_sqrt (show 0 ≤ Tc from (zero_lt_one.trans hTc).le)
  have hSqrt : 1 < Real.sqrt Tc := by
    by_contra! h
    have hProd := mul_le_mul h h (Real.sqrt_nonneg Tc) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  let r := (1 + Real.sqrt Tc) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrS : r < Real.sqrt Tc := by dsimp [r]; linarith
  refine ⟨r,r,hr,hr,?_⟩
  calc
    r * r < Real.sqrt Tc * r := mul_lt_mul_of_pos_right hrS (zero_lt_one.trans hr)
    _ < Real.sqrt Tc * Real.sqrt Tc := mul_lt_mul_of_pos_left hrS (zero_lt_one.trans hSqrt)
    _ = Tc := by rw [← pow_two,hSquare]

private def k5Direction (i j : K5Chart) : Bool :=
  if i.1 = j.1 then !i.2 && j.2 else !i.1 && j.1

private theorem k5Direction_opposite (i j : K5Chart) :
    i ≠ j → k5Direction i j = !k5Direction j i := by
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> decide

private theorem k5Direction_diagonal (i : K5Chart) : k5Direction i i = false := by
  rcases i with ⟨i₁,i₂⟩
  cases i₁ <;> cases i₂ <;> decide

private theorem affine_comparison_roundtrips (hRecog : T_5_7_affine_recognition_v1)
    {ι κ : Type} {Λ : ℂ} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {g g' : MetricField} {h : CalibratedAffineHom ι κ} {hInv : CalibratedAffineHom κ ι}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    (hg : CalibratedAffineRecovers C g) (hg' : CalibratedAffineRecovers D g')
    (hForth : IsCalibratedAffineComparison C D h) (hBack : IsCalibratedAffineComparison D C hInv)
    (hLeft : (hInv.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id)
    (hRight : (h.base ∘ hInv.base) =ᶠ[𝓝 (0 : MPt)] id) :
    ∃ (hCC : CalibratedAffineHom ι ι) (hDD : CalibratedAffineHom κ κ),
      hCC.base = hInv.base ∘ h.base ∧ hDD.base = h.base ∘ hInv.base ∧
      IsCalibratedAffineComparison C C hCC ∧ IsCalibratedAffineComparison D D hDD ∧
      CalibratedAffineComparisonGermEq C C hCC (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq D D hDD (idCalibratedAffineHom D) := by
  obtain ⟨hCC,hCmpCC,hBaseC,_⟩ :=
    hRecog.2.1.2.1 Λ ι κ ι C D C hC hD hC h hInv hForth hBack
  obtain ⟨hDD,hCmpDD,hBaseD,_⟩ :=
    hRecog.2.1.2.1 Λ κ ι κ D C D hD hC hD hInv h hBack hForth
  refine ⟨hCC,hDD,hBaseC,hBaseD,hCmpCC,hCmpDD,?_,?_⟩
  · apply (hRecog.2.2.1 Λ ι ι C C hC hC g g hg hg).2.2
      hCC (idCalibratedAffineHom C) hCmpCC (hRecog.2.1.1 Λ ι C hC)
    rw [hBaseC]
    exact hLeft
  · apply (hRecog.2.2.1 Λ κ κ D D hD hD g' g' hg' hg').2.2
      hDD (idCalibratedAffineHom D) hCmpDD (hRecog.2.1.1 Λ κ D hD)
    rw [hBaseD]
    exact hRight

theorem S_9_10_arbitrary_rooted_source_counit_v1_projective_v1_v1
    (hProj : T_5_7_d78_projective_jet_and_root_v1) (hMetric : T_2_4_metric_level)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hRecog : T_5_7_affine_recognition_v1)
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hMark : T_h_1_optical_mark_transport_v1)
    (hLift : T_h_4c2c_fixed_mark_rooted_module_lifts_v1)
    (hAngular : T_4_3_incidence_angular_lift) (hLocalLift : T_5_7_d78_metric_ricci_bridge_v1)
    (hVertical : T_h_5_stored_vertical_transport_through_refinements_v1)
    (hTrial : T_h_5_corrected_root_from_trial_v1)
    (hRoot : T_h_5_counit_shared_ray_selected_root_v1)
    (hNat : T_h_5_vertical_physical_naturality_v1)
    (hChart : T_4_2_ray_atlas_chart)
    (hEval : T_h_5_vertical_density_evaluation_v1)
    (hFrame : T_d_1_marked_density_frame_comparison)
    (hWhole : T_h_5_counit_whole_auxiliary_section_v1)
    (hUnit : T_9_10_original_unit_for_same_generated_source_v1_projective_v1)
    (hCover : T_h_1_original_local_root_finite_cover_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    (h61 : T_6_1_cartan_family_uniform_geometry_v1) :
    T_9_10_arbitrary_rooted_source_counit_v1_projective_v1 := by
  intro P src hP Λ ι α Q x R_old hO hx hOldActual hOldCov hOldFrame
  have hOldMod : OpIsLocallyStandardModuleAtV2 Q 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨Y,hY,_,hy,_⟩,_⟩ := hO
    exact hy 0 (mem_of_mem_nhds hY)
  have hOldStd (a : α) (ha : 0 ∈ R_old.X a) (V : Set H3ModQ) (hV : IsOpen V)
      (hSub : V ⊆ R_old.V a) :
      (∀ v, opModIsAnalytic 0 (h1SymbolCone V) v →
        opModIsAnalytic 0 (h1SymbolCone V) (R_old.standard a 0 v)) ∧
      (∀ c v, opModIsAnalytic 0 (h1SymbolCone V) v →
        opModEqOn (h1SymbolCone V) (R_old.standard a 0 (opModSmul c v))
          (opModSmul c (R_old.standard a 0 v))) := by
    obtain ⟨q₀,V₀,rZ,rTheta,phase,straight,inv,hV₀,hChosen⟩ := hOldActual a ha
    obtain ⟨_,_,_,_,_,hDom,_,_,_,_,_,_,hLocal⟩ := hChosen
    have hV₁ := hSub.trans hV₀
    have hCone : {p ∈ Q.modDom 0 (R_old.index a) |
        (![p.1.1,p.1.2] : H3ModQ) ∈ V} = h1SymbolCone V := by
      ext p
      constructor
      · intro hp
        exact ⟨hp.2,((hOldMod.2.1 (R_old.index a) p.1 p.2).1 hp.1).1⟩
      · intro hp
        have hIn := hDom _ (hV₁ hp.1) p.2 hp.2
        have hp' : (((![p.1.1,p.1.2] : H3ModQ) 0, (![p.1.1,p.1.2] : H3ModQ) 1),p.2) = p := by
          rcases p with ⟨⟨u,v⟩,t⟩
          simp
        exact ⟨hp' ▸ hIn,hp.1⟩
    have hTest := hLocal V hV hV₁
    dsimp only at hTest
    rw [hCone] at hTest
    exact ⟨fun v hv => (hTest.2.2.2.1 0 v hv).1,
      fun c v hv => (hTest.2.2.1 0 c v hv).1⟩
  obtain ⟨Froot,hRootCov⟩ := hCover Q x R_old hOldCov
  let A_old := h1LocalSlitFiniteRestrictionV1 R_old Froot
  let C_old := opToCalibratedAffine Q
  have hCold := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g,hg,hgEin⟩ := (hProj.2.2.1.2.2 Λ ι C_old hCold).1
  have hgScalar : normalProlongationLambda g (fun _ => 1) 0 = Λ :=
    hCold.2.2.2.2.2.2.2.2.2.2 g hg
  obtain ⟨δ,ρ,hInput⟩ := ((hMetric Λ).2.1 g hgEin).2.2
  let a := germInput Λ g δ ρ
  let a₀ := singleGenerationInput Λ a
  have hA : IsGenerationInput a₀ := sameRootedSingleInput Λ a hInput
  have hRet : (0 : GenerationParam 0) ∈ a₀.retained := Set.mem_singleton 0
  obtain ⟨hPlus,hMinus⟩ := hBridge.2 Λ g hgEin δ ρ hInput
  let run := tracedRootedSourceRun src a₀ hA
  let E := run.1
  let F := run.2
  obtain ⟨_,hFixed,hNC,hSix,hFull,hH5,_⟩ := tracedRootedSourceRunSpec src a₀ hA
  have hSteps := hH5 0 (hFull.1.2.1 hRet)
  refine ⟨Froot,hRootCov,g,δ,ρ,hg,hgEin,hgScalar,hInput,hPlus,hMinus,hUnit src a₀ hA,hFixed,hNC,hFull,hSix,hSteps,?_⟩
  intro Tc Tb Tin hTc hTcTb hTbTin Analytic
  have hAnalytic (req : SameSourceAnalyticRequest P a₀) : Analytic req := by
    let W := req.W
    let B := tracedRootedSourceNormalization src a₀ hA req
    obtain ⟨J,ℓ,ℓMax,K_an,Cc,hCartan,hJ,hTcB,hNorm,hShrink,hSame,_⟩ :=
      tracedRootedSourceNormalizationSpec src a₀ hA req
    have hpF := hFull.1.2.1 hRet
    have hpB := hNorm.1.1.2.1 hRet
    have hGenRay := hBridge.1 P 0 a₀ W B hA hCartan hNorm.1 0 hpB
    have hExecuted : ∀ p ∈ F.nearby, ∀ N, HasH5ExecutedClockPreservationAt P a₀ E N p :=
      fun p hp N => (hH5 p hp N).1
    have hFinite := hTrial P a₀ E F W B hP hA hFixed hCartan hFull hSix hNorm.1 hSame hExecuted 0 ⟨hpF,hpB⟩
    have hOne : (1 : ℂ) ∈ Metric.closedBall 0 B.Tc := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_one,hTcB]
      exact req.one_lt.le
    have hσ := stored_density_at_mark P a₀ W B hNorm.1 0 hpB 1 hOne
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hDensityMark,_⟩ := hFinite 0
    have hσ0 := hDensityMark 1 hOne
    refine ⟨ℓ,ℓMax,K_an,Cc,hTcB,hNorm,hShrink,hSame,hGenRay,hFinite,?_⟩
    intro Comparison
    have hComparison (windows : SameSourceOverlapRequest req.Tc) : Comparison windows := by
      let overlaps := tracedRootedSourceOverlaps src a₀ hA req windows
      obtain ⟨hΩ,hRetΩ,hΩB,_,h3,h4,hFam,hDesc,hActualEdge,hAffineEdge,
        hOpId,hOpLoc,hOpEq,hAt⟩ := tracedRootedSourceOverlapSpec src a₀ hA req windows
      have hpΩ := hRetΩ hRet
      dsimp only [Comparison]
      refine ⟨hpΩ,?_⟩
      have hPicked : (tracedRootedSourceSelection src).operator a₀ hA req windows 0 hpΩ =
          (hAt 0 hpΩ).choose := rfl
      rw [hPicked]
      have hAtSelected := (hAt 0 hpΩ).choose_spec
      generalize (hAt 0 hpΩ).choose = out at hAtSelected ⊢
      let n' := out.n
      let O_new := out.tuple
      let A_new := out.root
      let O_par := overlaps.O_par
      have hμ : ((1 : ℂ), (0 : GenerationParam 0)) ∈ Metric.ball (0 : ℂ) windows.Re ×ˢ overlaps.Ω :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact windows.e_lt, hpΩ⟩
      obtain ⟨C,g_new,hC,_,hRecParent,hRecRay,hEin,hPlusN,hMinusN,_,hCOverlap,hPhase,
        hExact,hRootValue,hSquare,hTclock,hSkyRestriction,hFine⟩ := hAtSelected
      obtain ⟨n,C',ref,modPatch,skyFrame,W_sky,h_to,h_from,hC',hDarb,hRef,
        hToId,hFromId,hTo,hFrom,hRound,hRound',hWN,hWO,hCov,hFrameAt,hFrameTr,
        hO',hO3',hO4',hQuant,hLocal,hTriple,hInverse,
        ref_move,move_to,move_from,hCNew,hDarbN,hRefN,hToMId,hFromMId,
        hToM,hFromM,hRoundM,hRoundM',hOpN,hCN,hPatchN,hFrameN,hRootN,hOvN,
        hTorN,hAdmitted,hSymbolN,hRootAtlas,hClockN,hThereId,hBackId,hThere,hBack,
        hThereBack,hBackThere,hRecNew⟩ := hFine
      obtain ⟨hAIndex,hAstd,hAline,hAflat⟩ := hRootAtlas
      let C_new := opToCalibratedAffine O_new
      let r (i : Fin n') : K5Chart := ref (ref_move i)
      have hClose (i j : Fin n') (q : F1PhasePt) (hq : q ∈ O_new.OOp i j) :
          q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ C_new.O i j := by
        have hDomain : O_new.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ C_new.O i j} :=
          hOvN i j
        rw [hDomain] at hq
        exact hq
      have hPar (i j : K5Chart) : overlaps.O i j ⊆ O_par i j := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ := hFam.2.2.2.2.2.2.1 i j
        exact hSub
      refine ⟨r,g_new,hAdmitted,hAIndex,hAstd,hAline,hAflat,hRecNew,hRecRay,hEin,
        hPlusN.trans hPlus,hMinusN.trans hMinus,?_,?_,?_,?_,?_,?_,?_⟩
      · exact hRefN.2.2.2.2.2.1.trans (hRef.2.2.2.2.2.1.trans hRootValue)
      · exact hRefN.2.2.2.2.2.2.trans (hRef.2.2.2.2.2.2.trans hSquare)
      · intro i j x ab1 ab2 q
        have hRootEq : O_new.rootTrans i j x ab1 ab2 q =
            h4P1RootTrans (modPatch (ref_move i)) (modPatch (ref_move j))
              (p1p1Coord (ab1, ab2) (modPatch (ref_move i)) q) :=
          hRootN i j x ab1 ab2 q
        have hPatchI : O_new.modPatch i = modPatch (ref_move i) := hPatchN i
        have hPatchJ : O_new.modPatch j = modPatch (ref_move j) := hPatchN j
        change O_new.rootTrans i j x ab1 ab2 q =
          h4P1RootTrans (O_new.modPatch i) (O_new.modPatch j)
            (p1p1Coord (ab1, ab2) (O_new.modPatch i) q)
        rw [hPatchI, hPatchJ]
        exact hRootEq
      · intro i j l
        exact hCN i j l
      · intro i j q hq
        let z := f1PhaseToContact q
        have hz := (hClose i j q hq).2
        have hz' := hRefN.2.1 i j hz
        have hz'' := hRef.2.1 (ref_move i) (ref_move j) hz'
        obtain ⟨hpN, hcN, haN⟩ := hRefN.2.2.1 i j z hz
        obtain ⟨hpM, hcM, haM⟩ := hRef.2.2.1 (ref_move i) (ref_move j) z hz'
        obtain ⟨hp0, hc0⟩ := hPhase (r i) (r j) z hz''
        change O_new.phiY i j z = _ at hpN
        change O_new.cY i j z = _ at hcN
        change O_new.u1Shift i j z = _ at haN
        refine ⟨?_, hClockN i j q hq, ?_⟩
        · change f1ContactToPhase (O_new.phiY i j z) ((O_new.cY i j z)⁻¹ * q.2 0) =
            f1ContactToPhase (storedPoint (B.Y 0 1) (r i) (r j) z)
              ((B.Y 0 1 (.multiplier (r i) (r j) false) z)⁻¹ * q.2 0)
          rw [hpN, hcN, hpM, hcM, hp0, hc0]
        · intro t ht
          change storedAffine (B.Y 0 1) (r i) (r j) (z,t) =
            (O_new.phiY i j z, (O_new.cY i j z)⁻¹ * t + O_new.u1Shift i j z)
          rw [hpN, hcN, haN, hpM, hcM, haM]
          exact hExact (r i) (r j) z hz'' t ht
      · intro i j V hVo hVc hV D hDo hDc hD hMap m Q hQ
        have hOp : O_new.phiOp i j = overlaps.op (r i) (r j) (1, 0) := hOpN i j
        change f1ZEqOn D (O_new.phiOp i j Q) _
        rw [hOp]
        have hD_par : D ⊆ O_par (r i) (r j) := fun q hq => by
          obtain ⟨hSector, hz⟩ := hClose i j q (hD hq)
          exact hPar (r i) (r j) (hO' (ref_move i) (ref_move j) ⟨hSector, hRefN.2.1 i j hz⟩)
        exact hOpEq (r i) (r j) (1,0) hμ V D hVo hVc hV hDo hDc hD_par hMap m Q hQ
      · refine ⟨C,n,C',ref,ref_move,hC,hRecParent,hSkyRestriction,hC',hRef,hRefN,rfl,?_⟩
        have hGeneratedRecords := hGenRay
        obtain ⟨_, _, _, gGen, _, hUniqueGen, _, _, _, _, _, _, _, _, _hWitnessInput, hRecordIso, _⟩ :=
          hGeneratedRecords
        obtain ⟨Fmark, hF_an, hF_zero, hF_der, hF_met⟩ := (hRecordIso g hgEin hPlus.symm hMinus.symm).1
        have hIsom : IsFixedMarkIsometryVia Fmark g_new g :=
          ⟨hF_an, hF_zero, hF_der, hF_met.trans (hUniqueGen g_new hRecRay).symm⟩
        obtain ⟨h, hCmp, _⟩ :=
          (hRecog.2.2.1 Λ (Fin n') ι C_new C_old hCNew hCold g_new g hRecNew hg).2.1 Fmark hIsom
        obtain ⟨hInv, hCmpInv, hBaseNN, hBaseOO, _, hSrc, hTgt, hPoint, hPointInv, hUnit⟩ :=
          hRecog.2.1.2.2 Λ (Fin n') ι C_new C_old hCNew hCold h hCmp
        obtain ⟨hNN,hOO,hBaseN,hBaseO,hCmpNN,hCmpOO,hNNeq,hOOeq⟩ :=
          affine_comparison_roundtrips hRecog hCNew hCold hRecNew hg hCmp hCmpInv hBaseNN hBaseOO
        have hMkIsom := (hRecog.2.2.1 Λ (Fin n') ι C_new C_old
          hCNew hCold g_new g hRecNew hg).1 h hCmp
        have hMkIsomInv := (hRecog.2.2.1 Λ ι (Fin n') C_old C_new
          hCold hCNew g g_new hg hRecNew).1 hInv hCmpInv
        have hE0 : C_new.e0 = 1 := hRefN.2.2.2.2.2.1.trans (hRef.2.2.2.2.2.1.trans hRootValue)
        have hClock := h5_clock_from_affine hSymm hTrans hAngular hLocalLift hCNew hCold hCmp
        have hClockInv := h5_clock_from_affine hSymm hTrans hAngular hLocalLift hCold hCNew hCmpInv
        have hRFrames := h5_rooted_lifts hSymm hTrans hLift hAngular hLocalLift hAdmitted hO
          hCmp hCmpInv hBaseNN hBaseOO
        have hMarkCmp := hMark.2.2.2.2.2 hCNew.2.2.2.2.2.1 hCold.2.2.2.2.2.1
          hCNew.2.2.2.2.2.2.2.1 hCold.2.2.2.2.2.2.2.1
        have hFrameRoot := selected_root_germ C_new C_old h hInv hCold hCmp hCmpInv
          hBaseNN hBaseOO (B.Y 0 1 (.density false)) hσ hσ0
        have hRootSquare := transported_square_in_target_incidence C_new C_old g_new g h hInv
          (B.Y 0 1 (.density false)) hσ hσ0
          (hNat.1 Λ C_new C_old g_new g h hCNew hCold hRecNew hg hCmp) hFrameRoot
        have hGivenFrame := reconcile_given_root_frame hEval hFrame C_old g hInv
          (B.Y 0 1 (.density false)) hCold hg hCmpInv.1 hCmpInv.2.1 hσ hσ0
        have hVerticalAt := hVertical P a₀ W B hCartan hNorm.1
          0 (hΩB hpΩ) 1 hOne C C' C_new C_old ref ref_move g_new g h
          (by simpa [a₀,singleGenerationInput] using hC)
          (by simpa [a₀,singleGenerationInput] using hC')
          (by simpa [a₀,singleGenerationInput] using hCNew)
          (by simpa [a₀,singleGenerationInput] using hCold)
          hRecParent hRecRay hRecNew hg hCOverlap hSkyRestriction hRef hRefN hCmp
        have hSelected := actual_selected_section hRoot hNat hTrans hChart Λ P (B.Y 0 1) (B.ray 0 1)
          C_new C_old r g_new g h hInv hCNew hCold hRecNew hg hCmp hCmpInv hBaseNN hClock
          hE0 hσ hσ0 hVerticalAt
        have hWholeSection := hWhole hP hA hCartan hNorm.1 0 hpB hGenRay C_old g_new g h hInv
          hRecRay hgEin hMkIsom hGivenFrame
        have hNewStd : ∀ i, 0 ∈ A_new.X i → ∀ W, IsOpen W → W ⊆ A_new.V i →
            (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
              opModIsAnalytic 0 (h1SymbolCone W) (A_new.standard i 0 v)) ∧
            (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
              opModEqOn (h1SymbolCone W) (A_new.standard i 0 (opModSmul c v))
                (opModSmul c (A_new.standard i 0 v))) := by
          intro i _ W _ _
          have hStd : A_new.standard i 0 = id := hAstd i 0
          rw [hStd]
          exact ⟨fun _ hv => hv,fun _ _ _ _ _ _ => rfl⟩
        have hMod : OpIsLocallyStandardModuleAtV2 O_new 0 := by
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨Y,hY,_,hy,_⟩,_⟩ := hAdmitted
          exact hy 0 (mem_of_mem_nhds hY)
        have hNewCov (a b : Bool) (q : ℂ × ℂ) :
            ∃ i, 0 ∈ A_new.X i ∧
              let τ := O_new.modPatch (A_new.index i)
              (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
              let w := p1p1Coord (a,b) τ q
              (![w.1,w.2] : H3ModQ) ∈ A_new.V i := by
          obtain ⟨i,h1,h2,hq⟩ := hMod.2.2.2.1 a b q
          have hi : A_new.index i = i ∧ A_new.X i = univ ∧
              A_new.V i = {q | sameSourceKeep O_new 0 i q} := hAIndex i
          refine ⟨i,by rw [hi.2.1]; trivial,?_⟩
          rw [hi.1]
          refine ⟨h1,h2,?_⟩
          rw [hi.2.2]
          change (((p1p1Coord (a,b) (O_new.modPatch i) q).1,
            (p1p1Coord (a,b) (O_new.modPatch i) q).2),(1 : ℂ)) ∈ O_new.modDom 0 i
          exact (hMod.2.1 i _ 1).2 ⟨one_ne_zero,hq⟩
        have hDiagram := hCounit Λ (Fin n') ι (Fin n') (↥Froot) O_new Q 1 (fun _ => 1) id id h hInv
          hAdmitted hO one_pos rfl rfl rfl (hasFDerivAt_id 0) hCmp hCmpInv
          hBaseNN hBaseOO (fun _ => 0) x A_new A_old rfl hx hNewStd
          (fun a => hOldStd a) hNewCov hRootCov (hAflat 0) hOldFrame
        exact ⟨h,hInv,hNN,hOO,hCmp,hCmpInv,hPoint,hPointInv,hSrc,hTgt,hMkIsom,hMkIsomInv,hDiagram,
          hBaseN,hBaseO,hCmpNN,hCmpOO,hNNeq,hOOeq,hCNew.2.2.2.2.2.2.2.2.2.2 _ hRecNew,
          hMarkCmp,hClock,hClockInv,hRFrames,hFrameRoot,hRootSquare,hGivenFrame,hSelected,hUnit,hWholeSection⟩
    obtain ⟨Rs,Re,hRs,hRe,hProd⟩ := comparison_radii req.Tc req.one_lt
    let window : SameSourceOverlapRequest req.Tc :=
      ⟨Rs,Re,hRs,hRe,hProd,k5Direction,k5Direction_opposite,k5Direction_diagonal⟩
    exact ⟨hComparison,window,hComparison window⟩
  obtain ⟨W,hW⟩ := cartan_at_presentation h61 P a₀ Tb Tin (hTc.trans hTcTb) hTbTin hA
  exact ⟨hAnalytic,W,hW,hAnalytic ⟨Tc,Tb,Tin,hTc,hTcTb,hTbTin,W,hW⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
