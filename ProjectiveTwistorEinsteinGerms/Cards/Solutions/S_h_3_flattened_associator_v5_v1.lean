module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_flattened_associator_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private theorem h3FlatMapProd {A U : Set F1PhasePt} {L : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hF : T_f_1_local_model_v1) (hU : IsOpen U) (hL : f1IsLocalOpMap A U L E)
    {m n : ℤ} {P Q P' Q' : F1ZSym}
    (hP : f1ZIsAnalytic m A P) (hQ : f1ZIsAnalytic n A Q)
    (hP' : f1ZEqOn U (L P) P') (hQ' : f1ZEqOn U (L Q) Q') :
    f1ZEqOn U (L (f1ZProd m n P Q)) (f1ZProd m n P' Q') := by
  have hCong := hF.2.2.2.2.2.2.2.2.2.2.2.1 U hU m n _ _ _ _ hP' hQ'
  exact fun d q hq => (hL.2.2.2.2.2.1 m n P Q hP hQ d q hq).trans (hCong d q hq)

/-- Restrict the original unitary to A, then carry its two inverse equations
through La. Cancel the middle pair on the analytic image of Rc P in B
before using the old sheaf-local associator on A. -/
theorem S_h_3_flattened_associator_v5_v1 (hF : T_f_1_local_model_v1) :
    T_h_3_flattened_associator_v5 := by
  intro ι O a b c A B D U V W La Rb Lb Rc pa rb pb rc hOp hSheaf hTwist
    hAo hAc hA hBo hBc hB hDo hDc hD hab hbc hac hpa hLa _hRb _hLb hRc hInv
  let C := O.COp a b c
  have hOld := hOp.2.2.2.2.2.2.2.1 a b c
  have hC : f1ZIsAnalytic 0 A C :=
    ⟨fun d hd q hq => hOld.1.1 d hd q (hA hq), hAo, hAc,
      fun r => ⟨(hOld.1.2.2.2.1 r).1.mono hA,
        fun q hq t ht => (hOld.1.2.2.2.1 r).2 q (hA hq) t ht⟩,
      fun K hK hKA => hOld.1.2.2.2.2 K hK (hKA.trans hA)⟩
  have hAlg := hF.2.2.2.2.2.2.2.2.2.2.1
  have hStar := hAlg.2.2.2.2.2.2.2.2.1 A 0 C hC
  have hLStar := hLa.2.2.2.2.2.2 0 C hC
  have hLC := hLa.2.2.2.2.1 0 C hC
  have hU : IsOpen U := hLC.1.2.1
  have hRefl : f1ZEqOn U (La C) (La C) := fun _ _ _ => rfl
  constructor
  · refine ⟨hLC.1, ⟨hLC.1.1, fun q hq => (hLC.2 q hq).trans
      (hOld.2.1.2 (pa q) (hA (hpa hq)))⟩, ?_, ?_⟩
    · have hMap := h3FlatMapProd hF hU hLa hStar hC hLStar hRefl
      have hOne := hLa.1 (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne
        (fun d q hq => hOld.2.2.1 d q (hA hq))
      exact fun d q hq => (hMap d q hq).symm.trans ((hOne d q hq).trans (hLa.2.1 d q hq))
    · have hMap := h3FlatMapProd hF hU hLa hC hStar hRefl hLStar
      have hOne := hLa.1 (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne
        (fun d q hq => hOld.2.2.2 d q (hA hq))
      exact fun d q hq => (hMap d q hq).symm.trans ((hOne d q hq).trans (hLa.2.1 d q hq))
  · intro m P hP
    have hTriple := hOp.2.2.1 a b c
    have hAB := hSheaf a b B A hBo hBc (hB.trans (hOp.2.1 b c).2.2)
      hAo hAc (hA.trans hTriple.2.2.1) hab
    have hBC := hSheaf b c D B hDo hDc hD hBo hBc hB hbc
    have hAC := hSheaf a c D A hDo hDc hD hAo hAc (hA.trans hTriple.2.2.2) hac
    have hR := (hRc.2.2.2.2.1 m P hP).1
    have hMid := (hBC.2.2.2.2.1 m (Rc P) hR).1
    have hCancel := hAB.1 _ _ (hInv m _ hMid)
    have hOldEq := hTwist a b c D A hDo hDc hD hAo hAc hA hac m (Rc P) hR
    let Q := O.phiOp a c (Rc P)
    have hQ : f1ZIsAnalytic m A Q := (hAC.2.2.2.2.1 m (Rc P) hR).1
    have hCQ : f1ZIsAnalytic m A (f1ZProd 0 m C Q) := by
      simpa only [zero_add] using hAlg.2.2.2.2.2.2.2.1 A 0 m C Q hC hQ
    have hMap := h3FlatMapProd hF hU hLa hCQ hStar (hLa.2.2.2.2.2.1 0 m C Q hC hQ) hLStar
    exact fun d q hq => (hLa.1 _ _ hCancel d q hq).trans
      ((hLa.1 _ _ hOldEq d q hq).trans (hMap d q hq))

end ProjectiveTwistorEinsteinGerms.Cards
end
