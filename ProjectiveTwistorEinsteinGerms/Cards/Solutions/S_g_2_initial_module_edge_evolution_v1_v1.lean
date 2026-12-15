module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_initial_module_edge_evolution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_evolution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_semilinearity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1

import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Matrix

private lemma angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,angular_eta]

private lemma from_form_eq {d : ℤ} {V : Set G1Q} {m n : G1ModForm}
    (h : g1ModEqOn (g1ConeDom V) m n) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d m) (opModOfH3Form d n) := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,ite_eq_left hk]
    exact h (d-k).toNat (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
  · simp [opModOfH3Form,hk]

private lemma h4b2b_opModToH3Set_eq (V : Set H3ModQ) :
    opModToH3Set {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} = h3ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h3ConeDom,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModToH3Form_ofH3Form (d : ℤ) (f : H3ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext r q t
  simp [opModToH3Form, opModOfH3Form, show d - (r : ℤ) ≤ d by omega,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModOfH3Form_analytic (d : ℤ) (V : Set H3ModQ) (f : H3ModForm)
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      (opModOfH3Form d f) := by
  refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ d by omega], ?_⟩
  rw [h4b2b_opModToH3Set_eq, h4b2b_opModToH3Form_ofH3Form]; exact hf

private lemma h4b2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (hv : opModIsAnalytic d W v) (hEq : opModEqOn W v w) :
    opModIsAnalytic d W w := by
  have hEqH : ∀ r, Set.EqOn (h3ModPiece (opModToH3Form d v) r) (h3ModPiece (opModToH3Form d w) r)
      (opModToH3Set W) := fun r qt hqt => hEq (d - r) _ hqt
  refine ⟨fun k hk pt hpt => by rw [← hEq k pt hpt]; exact hv.1 k hk pt hpt,
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨(hv.2.2.2.2.1 r).1.congr hv.2.1 (fun qt hqt => hEqH r hqt),
      fun qt hqt c hc => by
        rw [← hEqH r (hv.2.2.1 qt hqt c hc), ← hEqH r hqt]
        exact (hv.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hK hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      change ‖h3ModPiece (opModToH3Form d w) r qt‖ ≤ _
      rw [← hEqH r (hKW hqt)]
      exact hbd r qt hqt⟩

private lemma to_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have h' := h.2
  change h3ModIsAnalytic d
    (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h'
  rw [h4b2b_opModToH3Set_eq] at h'
  exact h'

private theorem form_monotone {d : ℤ} {V L : Set G1Q} {m : G1ModForm}
    (hm : g1ModIsAnalytic d (g1ConeDom V) m) (hL : IsOpen L) (hLV : L ⊆ V) :
    g1ModIsAnalytic d (g1ConeDom L) m := by
  have hsub : g1ConeDom L ⊆ g1ConeDom V := fun _ hp => ⟨hLV hp.1,hp.2⟩
  exact ⟨hL.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(hm.2.2.2.1 r).1.mono hsub,fun _ hp c hc => (hm.2.2.2.1 r).2 _ (hsub hp) c hc⟩,
    fun C hC hCL => hm.2.2.2.2 C hC (hCL.trans hsub)⟩

private theorem module_monotone {d : ℤ} {V L : Set G1Q} {m : OpModSec}
    (hm : opModIsAnalytic d (h1SymbolCone V) m) (hL : IsOpen L) (hLV : L ⊆ V) :
    opModIsAnalytic d (h1SymbolCone L) m := by
  refine ⟨fun k hk pt hpt => hm.1 k hk pt ⟨hLV hpt.1,hpt.2⟩,?_⟩
  have h := hm.2
  change h3ModIsAnalytic d (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h
  change h3ModIsAnalytic d (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ L ∧ pt.2 ≠ 0}) _
  rw [h4b2b_opModToH3Set_eq] at h ⊢
  exact form_monotone h hL hLV


private theorem restrict_symbol {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq),hV,hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU,fun q hq => (hP.2.2.2.1 r).2 q (hVU hq)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem action_loc (hG1 : T_g_1_local_model_v1) (hH4 : T_h_4b2_intertwiner_and_witnesses_v1)
    (V : Set G1Q) (r s : ℝ) (hV : IsOpen V) (hr : 0 < r) (hs : 0 < s)
    (m d : ℤ) (P Q : F1ZSym) (v : OpModSec) (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (hP : f1ZIsAnalytic m (g1Tube V r s) P) (hQ : f1ZIsAnalytic m (g1Tube V r s) Q)
    (he : f1ZEqOn (g1Tube V r s) P Q) :
    opModIsAnalytic (m+d) (h1SymbolCone V) (h4GermStdModAct P v) ∧
    opModEqOn (h1SymbolCone V) (h4GermStdModAct P v) (h4GermStdModAct Q v) := by
  have hCone : IsOpen (h1SymbolCone V) :=
    (hV.preimage (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.fst
      · exact continuous_fst.snd)).inter (isOpen_ne.preimage continuous_snd)
  have hAct := hG1.2.2.2.1 V r s hV hr hs
  have hCompare := hH4.1.2.2 V r s (h1SymbolCone V) m d
  have hP' := hCompare P v hV hr hs hCone (fun _ hx => ⟨hx.2,hx.1⟩) hP hv
  have hQ' := hCompare Q v hV hr hs hCone (fun _ hx => ⟨hx.2,hx.1⟩) hQ hv
  have hAn : opModIsAnalytic (m+d) (h1SymbolCone V) (opStdModAct m d P v) :=
    h4b2b_opModOfH3Form_analytic _ _ _ (hAct.1 m d _ _ hP (to_analytic hv))
  have hEq : opModEqOn (h1SymbolCone V) (opStdModAct m d P v) (opStdModAct m d Q v) :=
    from_form_eq (hAct.2.1 m P Q _ _ he (fun _ _ _ => rfl))
  exact ⟨h4b2_opModIsAnalytic_congr hAn (fun k p hp => (hP' k p hp).symm),
    fun k p hp => (hP' k p hp).trans ((hEq k p hp).trans (hQ' k p hp).symm)⟩

theorem S_g_2_initial_module_edge_evolution_v1_v1
    (hInverse : T_g_2_integer_module_inverse_v1)
    (hEvol : T_g_2_integer_module_evolution_v1)
    (hSemi : T_g_2_integer_module_semilinearity_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4 : T_h_4b2_intertwiner_and_witnesses_v1) :
    T_g_2_initial_module_edge_evolution_v1 := by
  intro E _ _ _ Ω D V₀ V₁ V₂ W₀ W₁ W₂ VB rz rt B χ η lam J hΩ hD hrz hrt
    U_B hSkew hHol hGe hFlow hχ hη hLam hJ hBig h₂W hCollar
    C₀ C₁ C₂ U₁ U₂ S SInv N φ ψ M R hN hM hLocal hPath
  obtain ⟨F,H,hRead₂,hRead₁,hCong,hRound⟩ :=
    hInverse E Ω D V₀ V₁ V₂ W₀ W₁ W₂ VB rz rt B χ η lam J hΩ hD hrz hrt
      hSkew hHol hGe hFlow hχ hη hLam hJ hBig h₂W hCollar
  have hM₂ := hLocal V₂ (by simp)
  have hM₁ := hLocal V₁ (by simp)
  have hM₀ := hLocal V₀ (by simp)
  have hMain := hSemi E Ω D V₀ V₁ V₂ VB rz rt B χ η lam J hΩ hD hrz hrt
    hSkew hHol hGe hFlow hχ hη hLam hJ F
    (fun μ hμ a ha d v hv => ⟨(hRead₂ μ hμ a ha d v hv).1,(hRead₂ μ hμ a ha d v hv).2.2.1⟩)
  have read_cone (μ : E) (hμ : μ ∈ Ω) := hFlow μ hμ
  have e_on (μ : E) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) (q : G1Q) (hq : q ∈ V₁) :
      χ μ a q ∈ V₂ := ((read_cone μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).1
  have hFL (μ : E) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) (d : ℤ) (v w : OpModSec)
      (hv : opModIsAnalytic d C₂ v) (hw : opModIsAnalytic d C₂ w) (he : opModEqOn C₂ v w) :
      opModEqOn C₁ (F μ a v) (F μ a w) := by
    have h := read_cone μ hμ
    have hV₂ := h.2.2.2.2.2.1
    obtain ⟨F',hRead,hLoc,_,_⟩ := (hEvol (B μ) (χ μ) (η μ) (lam μ) (J μ)).2
      D V₀ V₁ V₂ VB h V₂ hV₂ Subset.rfl
    intro k p hp
    have hp' : p ∈ h1SymbolCone (V₁ ∩ χ μ a ⁻¹' V₂) :=
      ⟨⟨hp.1,e_on μ hμ a ha _ hp.1⟩,hp.2⟩
    refine ((hRead₂ μ hμ a ha d v hv).2.2.1 k p hp).trans ?_
    exact ((hRead a ha d v hv k p hp').symm).trans
      ((hLoc a ha V₂ hV₂ Subset.rfl d v w hv hw he k p hp').trans
        ((hRead a ha d w hw k p hp').trans ((hRead₂ μ hμ a ha d w hw).2.2.1 k p hp).symm))
  refine ⟨F,H,?_,?_,?_,?_⟩
  · intro μ hμ a ha d v hv
    have h := read_cone μ hμ
    have hV₀ := h.2.2.2.1
    have h₀₂ := h.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.2.1
    have hMv := (hM₂.1 d v hv).1
    have hFv := hRead₂ μ hμ a ha d _ hMv
    have hHv := hRead₂ μ hμ a ha d v hv
    have hInvOf := h4b2_opModIsAnalytic_congr hHv.2.1 hHv.2.2.2
    refine ⟨hFv.1,(hM₁.1 d _ hHv.2.1).2.1,hFv.2.2.1,
      (hM₁.2 d _ _ hHv.2.1 hInvOf hHv.2.2.2).2,?_,?_⟩
    · have hHFMv := (hRead₁ μ hμ a ha d _ hFv.1).1
      have hMv₀ := module_monotone hMv hV₀ h₀₂
      have hv₀ := module_monotone hv hV₀ h₀₂
      have hL := (hM₀.2 d _ _ hHFMv hMv₀ (hRound μ hμ a ha d _ hMv).1).2
      exact fun k p hp => (hL k p hp).trans ((hM₀.1 d v hv₀).2.2.1 k p hp)
    · have hRHv := (hM₁.1 d _ hHv.2.1).2.1
      have hMRHv := (hM₁.1 d _ hRHv).1
      have hR := (hCong μ hμ a ha d _ _ hMRHv hHv.2.1 (hM₁.1 d _ hHv.2.1).2.2.2).1
      exact fun k p hp => (hR k p hp).trans ((hRound μ hμ a ha d v hv).2 k p hp)
  · intro μ hμ d v hv
    have h := read_cone μ hμ
    have ha := h.2.1
    obtain ⟨F',hRead,_,hZero,_⟩ := (hEvol (B μ) (χ μ) (η μ) (lam μ) (J μ)).2
      D V₀ V₁ V₂ VB h V₂ h.2.2.2.2.2.1 Subset.rfl
    have hMv := (hM₂.1 d v hv).1
    intro k p hp
    have hp' : p ∈ h1SymbolCone (V₁ ∩ χ μ 0 ⁻¹' V₂) :=
      ⟨⟨hp.1,e_on μ hμ 0 ha _ hp.1⟩,hp.2⟩
    exact ((hRead₂ μ hμ 0 ha d _ hMv).2.2.1 k p hp).trans
      ((hRead 0 ha d _ hMv k p hp').symm.trans (hZero d _ hMv k p hp'))
  · intro μ hμ a ha d v hv p hp
    have h := read_cone μ hμ
    obtain ⟨F',hRead,_,_,hLead⟩ := (hEvol (B μ) (χ μ) (η μ) (lam μ) (J μ)).2
      D V₀ V₁ V₂ VB h V₂ h.2.2.2.2.2.1 Subset.rfl
    have hMv := (hM₂.1 d v hv).1
    have hp' : p ∈ g1ConeDom (V₁ ∩ χ μ a ⁻¹' V₂) := ⟨⟨hp.1,e_on μ hμ a ha _ hp.1⟩,hp.2⟩
    exact ((hRead₂ μ hμ a ha d _ hMv).2.2.1 d _ ((model_cone V₁ p).2 hp)).trans
      ((hRead a ha d _ hMv d _ ((model_cone _ p).2 hp')).symm.trans (hLead a ha d _ hMv p hp'))
  · intro μ hμ a ha m d P v hP hv
    have hV₂ := (read_cone μ hμ).2.2.2.2.2.1
    obtain ⟨hφ,hψ₀,hEq,hψ,hJoint,hDeriv⟩ := hPath μ hμ m P hP
    have hP₂ := restrict_symbol hP hφ.2.1 hφ.2.2.1 hN
    have hPv := (action_loc hG1 hH4 V₂ rz rt hV₂ hrz hrt m d P P v hv hP₂ hP₂ (fun _ _ _ => rfl)).1
    have hMv := (hM₂.1 d v hv).1
    have hMAct := hM.2.2.2.2 m d P v hP hv
    have hEqAct := (action_loc hG1 hH4 V₂ rz rt hV₂ hrz hrt m d _ _ (M v) hMv hφ hψ₀
      (fun k p hp => (hEq k p hp).symm)).2
    have hMψ := hMain μ hμ m (fun a => ψ a μ P) hψ₀ hψ hJoint hDeriv a ha d (M v) hMv
    have hML := hFL μ hμ a ha (m+d) _ _ ((hM₂.1 (m+d) _ hPv).1) hMψ.1
      (fun k p hp => (hMAct k p hp).trans (hEqAct k p hp))
    exact ⟨hPv,hMψ.2.1,fun k p hp => (hML k p hp).trans (hMψ.2.2 k p hp)⟩

end ProjectiveTwistorEinsteinGerms.Cards
