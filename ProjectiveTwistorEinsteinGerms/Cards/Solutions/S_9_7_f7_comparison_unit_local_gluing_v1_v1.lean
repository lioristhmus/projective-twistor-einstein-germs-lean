module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_comparison_unit_local_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

private theorem vertexExp_congr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U)
    {A B : F1JetSym N} (hAB : f1JetEqOn N U A B) :
    f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) := by
  have hPow : ∀ j : ℕ, f1JetEqOn N U (f1JetPow N 1 A j) (f1JetPow N 1 B j) := by
    intro j; induction j with
    | zero => intro _ _ _; rfl
    | succ j ih => exact hBCH.1.1 N U hU 1 (j * 1) A B _ _ hAB ih
  intro d q hq
  unfold f1JetExp
  refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow j d q hq]


set_option maxHeartbeats 850000 in
theorem S_9_7_f7_comparison_unit_local_gluing_v1_v1 (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_f7_comparison_unit_local_gluing_v1 := by
  intro N U X₁ X₂ A ho hc hA₁ hI₁ hA₂ hI₂ hExp
  have hX := hBCH.2.2.1.2.2 N U ho hc X₁ X₂ hA₁ hI₁ hA₂ hI₂ hExp
  have hChange {Z : Set F1PhasePt} {B C D : F1JetSym N}
      (hZ : IsOpen Z) (hBC : f1JetEqOn N Z B C) :
      f1JetEqOn N Z (f4FiniteEquivUnit N D B) (f4FiniteEquivUnit N D C) :=
    hBCH.1.1 N Z hZ N N _ _ _ _ (fun _ _ _ => rfl)
      (vertexExp_congr hBCH hZ (fun d q hq => congrArg Neg.neg (hBC d q hq)))
  refine ⟨hChange ho hX,?_⟩
  intro V r R A' hoV hLoc
  apply hChange hoV
  intro d q hq
  unfold f1JetNeg f1JetExtend f1JetOfCoeffs
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hCoeff : f1ZEqOn U (f1JetCoeff N n X₁) (f1JetCoeff N n X₂) := by
    intro e v hv
    unfold f1JetCoeff
    rw [hX e v hv]
  exact congrArg (fun x : ℂ => x • parameter N ^ n) (hLoc.1 _ _ hCoeff d q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
