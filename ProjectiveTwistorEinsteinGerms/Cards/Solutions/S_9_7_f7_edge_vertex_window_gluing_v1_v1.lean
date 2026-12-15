module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_edge_vertex_window_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_unit_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_comparison_unit_local_gluing_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Amplitude
open scoped Topology BigOperators

set_option maxHeartbeats 900000 in
theorem S_9_7_f7_edge_vertex_window_gluing_v1_v1 (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hVtx : T_9_7_selected_finite_vertex_unit_gluing_v1)
    (hGlue : T_9_7_f7_comparison_unit_local_gluing_v1) : T_9_7_f7_edge_vertex_window_gluing_v1 := by
  intro N O₁ O₂ O₃ O₄ U V Φi Φj Ψ₁ Ψ₂ Ψ₃ Ψ₄ t₁ t₂ t₃ t₄ Admits Vtx
    hi₁ hi₂ hj₁ hj₂ hoU hcU hoV hcV hU hV r s R₁ R₂ B X₁ X₂ A₁ A₂ hr hs hX₁a hX₁i hX₂a hX₂i old he₁ he₂
  have vertex (O O' : Set F1PhasePt) (Φ Ψ Ψ' : ℂ → F1PhasePt → F1PhasePt) (t t' : ℝ)
      (h₁ : Admits Φ Ψ O t) (h₂ : Admits Φ Ψ' O' t') :
      f1JetEqOn N (O ∩ O') (Vtx Φ Ψ) (Vtx Φ Ψ') := by
    obtain ⟨ho₁,hc₁,ht₁,hInv₁,hReg₁⟩ := h₁
    obtain ⟨ho₂,hc₂,ht₂,hInv₂,hReg₂⟩ := h₂
    exact (hVtx N Φ Ψ Ψ' O O' t t' ho₁ ho₂ hc₁ hc₂ ht₁ ht₂
      (fun a ha w hw => (hInv₁ a ha w hw).1) (fun a ha w hw => (hInv₂ a ha w hw).2) hReg₂).2
  have hvI := vertex O₁ O₂ Φi Ψ₁ Ψ₂ t₁ t₂ hi₁ hi₂
  have hvJ := vertex O₃ O₄ Φj Ψ₃ Ψ₄ t₃ t₄ hj₁ hj₂
  have hAdj : f1JetEqOn N V (f1JetAdjoint N N (Vtx Φj Ψ₃)) (f1JetAdjoint N N (Vtx Φj Ψ₄)) := by
    intro d q hq
    unfold f1JetAdjoint f1JetOfCoeffs
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hj : f1ZEqOn V (f1JetCoeff N n (Vtx Φj Ψ₃)) (f1JetCoeff N n (Vtx Φj Ψ₄)) := by
      intro e w hw
      unfold f1JetCoeff
      rw [hvJ e w (hV hw)]
    exact congrArg (fun x : ℂ => x • parameter N ^ n)
      (hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 V hoV hcV N _ _ hj d q hq)
  let B₃ := f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetAdjoint N N (Vtx Φj Ψ₃))
  let B₄ := f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetAdjoint N N (Vtx Φj Ψ₄))
  have hTarget : f1JetEqOn N V B₃ B₄ := hBCH.1.1 N V hoV N N _ _ _ _ (fun _ _ _ => rfl) hAdj
  have hExtend : f1JetEqOn N U (f1JetExtend N r B₃) (f1JetExtend N r B₄) := by
    intro d q hq
    unfold f1JetExtend f1JetOfCoeffs
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hj : f1ZEqOn V (f1JetCoeff N n B₃) (f1JetCoeff N n B₄) := fun e w hw =>
      congrArg (fun x : JetAlgebra N => (coefficientPolynomial N x).coeff n) (hTarget e w hw)
    exact congrArg (fun x : ℂ => x • parameter N ^ n) (hr.1 _ _ hj d q hq)
  have hSame : f1JetEqOn N U (old Ψ₁ Ψ₃) (old Ψ₂ Ψ₄) :=
    hBCH.1.1 N U hoU N N _ _ _ _ (fun d w hw => hvI d w (hU hw)) hExtend
  obtain ⟨hForward,hReverse⟩ := hGlue N U X₁ X₂ A₁ hoU hcU hX₁a hX₁i hX₂a hX₂i
    (fun d w hw => (he₁ d w hw).trans ((hSame d w hw).trans (he₂ d w hw).symm))
  exact ⟨hForward,hReverse V s R₂ A₂ hoV hs⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
