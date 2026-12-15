module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_semilinearity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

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

private lemma form_eq {d : ℤ} {V : Set G1Q} {v w : OpModSec}
    (h : opModEqOn (h1SymbolCone V) v w) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d w) :=
  fun _ p hp => h _ _ ((model_cone V p).2 hp)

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

/-- Match the H.4 germ action to the exact drop-indexed G.2 identity. -/
theorem S_g_2_integer_module_semilinearity_v1_v1
    (hG1 : T_g_1_local_model_v1) (hG2 : T_g_2c_evol_properties_v1)
    (hH4 : T_h_4b2_intertwiner_and_witnesses_v1) :
    T_g_2_integer_module_semilinearity_v1 := by
  intro E _ _ _ Ω D V₀ V₁ V₂ VB rz rt B χ η lam J hΩ hD hrz hrt
    U_B hSkew hHol hGe hFlow hχ hη hLam hJ Sfull C₁ C₂ U₁ U₂ F hF μ hμ m P hP0 hP hPath hDiff a ha d v hv
  have hV₁ := (hFlow μ hμ).2.2.2.2.1
  have hV₂ := (hFlow μ hμ).2.2.2.2.2.1
  have hAct1 := hG1.2.2.2.1 V₁ rz rt hV₁ hrz hrt
  have hAct2 := hG1.2.2.2.1 V₂ rz rt hV₂ hrz hrt
  have eq_action (V : Set G1Q) (hV : IsOpen V) (Q : F1ZSym) (w : OpModSec)
      (hQ : f1ZIsAnalytic m (g1Tube V rz rt) Q)
      (hw : opModIsAnalytic d (h1SymbolCone V) w) :
      opModEqOn (h1SymbolCone V) (h4GermStdModAct Q w) (opStdModAct m d Q w) := by
    have hConeOpen : IsOpen (h1SymbolCone V) :=
      (hV.preimage (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.fst
        · exact continuous_fst.snd)).inter (isOpen_ne.preimage continuous_snd)
    exact hH4.1.2.2 V rz rt (h1SymbolCone V) m d Q w hV hrz hrt hConeOpen
      (fun _ hx => ⟨hx.2,hx.1⟩) hQ hw
  let S := fun a f => g2TangentEvol (B μ) (χ μ) (η μ) (lam μ) (J μ) f a
  have hG := hG2 E Ω D V₀ V₁ V₂ VB rz rt B χ η lam J hΩ hD hrz hrt
    hSkew hHol hGe hFlow hχ hη hLam hJ
  have hGv := hG.2.2.2.2.2.1 μ hμ m d (P 0) (fun b _ => P b) (opModToH3Form d v)
    hP0 (to_analytic hv) hP hPath (fun _ _ _ => rfl) hDiff a ha
  have hActInitial := eq_action V₂ hV₂ (P 0) v hP0 hv
  have hInitStd : opModIsAnalytic (m+d) (h1SymbolCone V₂) (opStdModAct m d (P 0) v) :=
    h4b2b_opModOfH3Form_analytic _ _ _ (hAct2.1 m d _ _ hP0 (to_analytic hv))
  have hInit := h4b2_opModIsAnalytic_congr hInitStd (fun k pt hp => (hActInitial k pt hp).symm)
  have hFv := hF μ hμ a ha d v hv
  have hActFinal := eq_action V₁ hV₁ (P a) (F μ a v) (hP a ha) hFv.1
  have hFinalStd : opModIsAnalytic (m+d) (h1SymbolCone V₁) (opStdModAct m d (P a) (F μ a v)) :=
    h4b2b_opModOfH3Form_analytic _ _ _ (hAct1.1 m d _ _ (hP a ha) (to_analytic hFv.1))
  refine ⟨hInit,h4b2_opModIsAnalytic_congr hFinalStd (fun k pt hp => (hActFinal k pt hp).symm),?_⟩
  have hInitForm : g1ModEqOn (g1ConeDom V₂)
      (opModToH3Form (m+d) (h4GermStdModAct (P 0) v)) (g1Act m (P 0) (opModToH3Form d v)) := by
    have h := form_eq (d := m+d) hActInitial
    change g1ModEqOn _ _ (opModToH3Form (m+d) (opModOfH3Form (m+d) _)) at h
    rwa [h4b2b_opModToH3Form_ofH3Form] at h
  have hOutForm : g1ModEqOn (g1ConeDom V₁) (opModToH3Form d (F μ a v))
      (S a (opModToH3Form d v)) := by
    have h := form_eq (d := d) hFv.2
    change g1ModEqOn _ _ (opModToH3Form d (opModOfH3Form d _)) at h
    rwa [h4b2b_opModToH3Form_ofH3Form] at h
  have hInputCong : g1ModEqOn (g1ConeDom V₁)
      (S a (opModToH3Form (m+d) (h4GermStdModAct (P 0) v)))
      (S a (g1Act m (P 0) (opModToH3Form d v))) := by
    intro k p hp
    exact hG.2.2.2.2.2.2 μ hμ a ha V₂ _ _ hV₂ Subset.rfl hInitForm p hp
      ((hFlow μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha p.1 hp.1).1 k
  have hOutCong := hAct1.2.1 m (P a) (P a) _ _ (fun _ _ _ => rfl)
    (fun k p hp => (hOutForm k p hp).symm)
  have hL := (hF μ hμ a ha (m+d) (h4GermStdModAct (P 0) v) hInit).2
  intro k pt hpt
  calc
    _ = _ := hL k pt hpt
    _ = _ := from_form_eq (d := m+d) hInputCong k pt hpt
    _ = _ := from_form_eq (d := m+d) hGv k pt hpt
    _ = _ := from_form_eq (d := m+d) hOutCong k pt hpt
    _ = _ := (hActFinal k pt hpt).symm

end ProjectiveTwistorEinsteinGerms.Cards
