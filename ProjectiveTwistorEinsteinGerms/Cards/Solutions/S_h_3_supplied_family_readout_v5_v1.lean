module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_supplied_h2_module_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_supplied_family_readout_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_standard_moving_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat


set_option maxHeartbeats 1250000

private lemma h2_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r => ⟨?_, (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKU => ?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => (μ, x))
      ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ rfl⟩

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma h4b2_g1Act_eq_h3Act (m : ℤ) (P : F1ZSym) (f : H3ModForm) :
    g1Act m P f = h3Act m P f := by
  funext r q t
  unfold g1Act h3Act
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  rfl

private lemma moving_presented_joint_of_eqOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (han : ∀ μ ∈ Ω, opModIsAnalytic d (h1SymbolCone V) (v μ))
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (v μ) (w μ))
    (hw : h4JointModuleFamilyV1 Ω V d w) :
    h4JointModuleFamilyV1 Ω V d v := by
  have hDom : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hCoeff (μ : E) (hμ : μ ∈ Ω) (p : H3ModPt) (hp : p ∈ h3ConeDom V) (r : ℕ) :
      opModToH3Form d (v μ) r p.1 p.2 = opModToH3Form d (w μ) r p.1 p.2 := by
    have hp' : ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V := by
      change (![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0
      have heq : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by
        funext i
        fin_cases i <;> rfl
      rwa [heq]
    exact he μ hμ (d - (r : ℤ)) _ hp'
  refine ⟨han, ?_, ?_⟩
  · intro r p hp
    exact (hw.2.1 r p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V, (hΩ.prod hDom).mem_nhds hp, fun y hy => (hCoeff y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K W hK hKs hW hWs
    obtain ⟨M,A,hM,hA,hb⟩ := hw.2.2 K W hK hKs hW hWs
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,fun r p hp => ?_⟩⟩
    change ‖opModToH3Form d (v μ) r p.1 p.2‖ ≤ _
    rw [hCoeff μ (hKs hμ) p (hWs hp) r]
    exact (hb μ hμ).2.2 r p hp

private theorem standard_action_family
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hU : T_g_1_family_act_uniform_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ}
    {d : ℤ} {P : E → F1ZSym} {u : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hZ : 0 < rZ) (hTh : 0 < rTh)
    (hP : h2FamilyIsAnalytic 0 Ω (h3Tube V rZ rTh) P)
    (hu : h4JointModuleFamilyV1 Ω V d u) :
    h4JointModuleFamilyV1 Ω V d (fun μ => h4GermStdModAct (P μ) (u μ)) := by
  let W := h1SymbolCone V
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hWc : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ W :=
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩
  have hLift : ∀ pt ∈ W, ((![0,pt.1.1,pt.1.2],![pt.2,0,0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
    fun _ hp => ⟨hp.2,hp.1,by simpa using hZ,by simpa using hTh,by simpa using hTh⟩
  have hAct := hA.2.2.1 _ W (h4c2_isOpen_h3Tube hV _ _) (h4c2_isConic_h3Tube _ _ _) hWo hWc hLift
  have hDomain : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have he (μ : E) (hμ : μ ∈ Ω) (p : H3ModPt) (hp : p ∈ h3ConeDom V) (r : ℕ) :
      opModToH3Form d (h4GermStdModAct (P μ) (u μ)) r p.1 p.2 =
        g1Act 0 (P μ) (opModToH3Form d (u μ)) r p.1 p.2 := by
    let p' : (ℂ × ℂ) × ℂ := ((p.1 0,p.1 1),p.2)
    have hp' : p' ∈ W := by
      change (![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0
      rw [h4c2_vec2_eta]
      exact hp
    have h := hA.1.2.2 V rZ rTh W 0 d (P μ) (u μ) hV hZ hTh hWo
      (fun _ hp₀ => ⟨hp₀.2,hp₀.1⟩) (h2_family_pointwise hP hμ) (hu.1 μ hμ)
      (d - (r : ℤ)) p' hp'
    change h4GermStdModAct (P μ) (u μ) (d - (r : ℤ)) p'.1 p'.2 = _
    exact h.trans (by
      simp [opStdModAct,opModOfH3Form,p',h4c2_vec2_eta,h4b2_g1Act_eq_h3Act])
  refine ⟨fun μ hμ => by
    simpa using hAct.2.1 0 d (P μ) (u μ) (h2_family_pointwise hP hμ) (hu.1 μ hμ), ?_, ?_⟩
  · intro r x hx
    have ha := hB1.2.1 E Ω V rZ rTh 0 P (fun μ => opModToH3Form d (u μ))
      hΩ hV hZ hTh (fun l => (hP.1.2.2.2.2 l).1) hu.2.1 r
    exact (ha x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V,(hΩ.prod hDomain).mem_nhds hx,fun y hy =>
        (he y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K K' hK hKs hK' hK's
    have hSet : opModToH3Set W = h3ConeDom V := by
      ext q
      change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
      rw [h4c2_vec2_eta]
    obtain ⟨M,B,hM,hB,hBd⟩ := hU E K V rZ rTh 0 d P (fun μ => opModToH3Form d (u μ)) hV hZ hTh
      (fun μ hμ => h2_family_pointwise hP (hKs hμ))
      (fun μ hμ => by
        have h := (hu.1 μ (hKs hμ)).2
        rw [hSet] at h
        exact h)
      (fun J hJ hJs => hP.2 K J hK hKs hJ hJs)
      (fun J hJ hJs => hu.2.2 K J hK hKs hJ hJs) K' hK' hK's
    refine ⟨M,B,hM,hB,fun μ hμ => ⟨hM,hB,fun r p hp => ?_⟩⟩
    change ‖opModToH3Form d (h4GermStdModAct (P μ) (u μ)) r p.1 p.2‖ ≤ _
    rw [he μ (hKs hμ) p (hK's hp) r]
    simpa using (hBd μ hμ).2.2 r p hp


private lemma parent_jets (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (v μ) (w μ)) :
    ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom V, h5JetEq n y
      (fun x : E × H3ModPt => opModToH3Form d (v x.1) r x.2.1 x.2.2)
      (fun x => opModToH3Form d (w x.1) r x.2.1 x.2.2) := by
  have ho : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  intro r n y hy
  apply (jets (E × H3ModPt) ℂ ℂ).2.1 n y _ _ (hv.2.1 r y hy)
  filter_upwards [(hΩ.prod ho).mem_nhds hy] with z hz
  have hp : ((z.2.1 0,z.2.1 1),z.2.2) ∈ h1SymbolCone V := by
    change (![z.2.1 0,z.2.1 1] : H3ModQ) ∈ V ∧ z.2.2 ≠ 0
    rw [h4c2_vec2_eta]
    exact hz.2
  exact he _ hz.1 (d - (r : ℤ)) _ hp

private lemma smaller_operator_parent {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : Set F1PhasePt} {Ω : Set E} {m : ℤ} {Q : E → F1ZSym}
    (hV : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U)
    (hq : h2FamilyIsAnalytic m Ω U Q) : h2FamilyIsAnalytic m Ω V Q := by
  refine ⟨⟨hq.1.1,hV,hc,fun μ hμ n hn p hp => hq.1.2.2.2.1 μ hμ n hn p (hs hp),?_⟩,?_⟩
  · intro r
    exact ⟨fun p hp => (hq.1.2.2.2.2 r).1 p ⟨hp.1,hs hp.2⟩,
      fun μ hμ p hp => (hq.1.2.2.2.2 r).2 μ hμ p (hs hp)⟩
  · exact fun K W hk hs' hw h => hq.2 K W hk hs' hw (h.trans hs)

theorem S_h_3_supplied_family_readout_v5_v1
    (supplied : T_h_4c2b_supplied_h2_module_family_v1)
    (moving : T_h_4c2b_hom_standard_moving_uniform_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hU : T_g_1_family_act_uniform_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_3_supplied_family_readout_v5 := by
  intro E _ _ _ ι κ Os h i j Ω Vs Vt rZ rTh RZ RTh Ubig Urev
    φsi φt φti φs phInv Lsi Lt Lti Ls K KI Kold KoldI A AI B BI root J
    Us Ut Ws Wt Φ ΦInv k kInv old φInv hΩ hVs hVsPre hVsNe hVt hZ hTh hRZ hRTh
    hUrUs hUrSec hUtBig hK hKI hKISh hφSh hGeo hKKI hφY hOldInv hMod hAGen hAInvFam
  obtain ⟨P,hP,hPI,_,_,hw⟩ := supplied E Os h i j Ω Vs Vt rZ rTh RZ RTh Ubig Urev
    φsi φt φti φs phInv Lsi Lt Lti Ls K KI Kold KoldI A AI B BI root J
    hΩ hVs hVsPre hVsNe hVt hZ hTh hRZ hRTh hUrUs hUrSec hUtBig hK hKI hKISh
    hφSh hGeo hKKI hφY hOldInv hMod hAGen (hAInvFam 0)
  refine ⟨P,hP,hPI,fun μ hμ => ⟨(hw μ hμ).1, (hw μ hμ).2.1, (hw μ hμ).2.2.1⟩,?_,?_⟩
  · intro d v hv u w
    have ha : h4JointModuleFamilyV1 Ω Vt d (fun μ => A μ (v μ)) := by
      have h₀ := moving E Ω Vs Vt rZ rTh RZ RTh k A d v hΩ hVs hVt hZ hTh hRZ hRTh
        (fun μ hμ => (hMod μ hμ).1)
        (fun m Q hQ => hK.2.2.2.2.2 m Q (smaller_operator_parent hK.1 hK.2.1 hUrUs hQ))
        hv.1 hv.2.1 hv.2.2 hAGen.2.1 hAGen.2.2
      exact ⟨fun μ hμ => (hMod μ hμ).1.2.2.2.1 d _ (hv.1 μ hμ),h₀.2.2⟩
    have hw' : h4JointModuleFamilyV1 Ω Vt d w :=
      standard_action_family hA hB1 hU hΩ hVt hRZ hRTh hP ha
    have he : ∀ μ ∈ Ω, opModEqOn Wt (u μ) (w μ) :=
      fun μ hμ => (hw μ hμ).2.2.2.1 d _ (hv.1 μ hμ)
    have hu := moving_presented_joint_of_eqOn hΩ hVt
      (fun μ hμ => (hMod μ hμ).2.1.2.2.2.1 d _ (hv.1 μ hμ)) he hw'
    refine ⟨hu,hw',he,parent_jets jets hΩ hVt hu he,?_⟩
    intro D hD
    have huq : ∀ μ ∈ Ω, ∀ d' z, opModIsAnalytic d' Ws z → opModEqOn Wt (D μ z) (B μ z) := by
      intro μ hμ
      obtain ⟨_,hb,_,h1,h2,h3,h4,hroot,hj,_,heq⟩ := hMod μ hμ
      exact hA.2.1 Vs Vt rZ rTh (old μ) (B μ) (D μ) (BI μ)
        hVs hVsPre hVsNe hVt hZ hTh hb (hD μ hμ).1 h1 h2 h3 h4
        ⟨root μ,hroot,heq.symm ▸ hj,(hD μ hμ).2.trans heq.symm⟩
    have he' : ∀ μ ∈ Ω, opModEqOn Wt (D μ (v μ)) (u μ) :=
      fun μ hμ => huq μ hμ d _ (hv.1 μ hμ)
    have hd := moving_presented_joint_of_eqOn hΩ hVt
      (fun μ hμ => (hD μ hμ).1.2.2.2.1 d _ (hv.1 μ hμ)) he' hu
    exact ⟨hd,huq,parent_jets jets hΩ hVt hd he'⟩
  · intro d w hw' u z
    have hz : h4JointModuleFamilyV1 Ω Vs d z := hAInvFam d _
      (standard_action_family hA hB1 hU hΩ hVt hRZ hRTh hPI hw')
    have he : ∀ μ ∈ Ω, opModEqOn Ws (u μ) (z μ) :=
      fun μ hμ => (hw μ hμ).2.2.2.2.1 d _ (hw'.1 μ hμ)
    have hu := moving_presented_joint_of_eqOn hΩ hVs
      (fun μ hμ => ((hMod μ hμ).2.2.2.2.1 d _ (hw'.1 μ hμ)).1) he hz
    exact ⟨hu,hz,he,parent_jets jets hΩ hVs hu he⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
