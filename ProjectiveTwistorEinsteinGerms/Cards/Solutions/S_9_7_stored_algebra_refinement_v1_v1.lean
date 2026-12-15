module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_algebra_refinement_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private lemma h4s_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

theorem S_9_7_stored_algebra_refinement_v1_v1 : T_9_7_stored_algebra_refinement_v1 := by
  intro ι κ ref U O_par O O3 O4 op C A U' O' O3' O4' A' hAlg hPar hLoc h3 hInv hU' hO' hO3' hO4' op' C'
  have hS : ∀ a b, f1IsSheafLocalOpMap (U' b) (O' a b) (op' a b) (A' a b) := by
    intro a b X Y hXo hXc hX hYo hYc hY hM
    have hEq : EqOn (A' a b) (A (ref a) (ref b)) (O' a b) := (hO' a b).2.2.2.2.1
    have hM' : MapsTo (A (ref a) (ref b)) Y X := fun q hq => hEq (hY hq) ▸ hM hq
    obtain ⟨he, ho, ha, hs, hp, hm, hj⟩ := hLoc (ref a) (ref b) X Y hXo hXc
      (hX.trans (hU' b).2.2) hYo hYc (hY.trans ((hO' a b).2.2.2.1.trans (hPar (ref a) (ref b)))) hM'
    refine ⟨he, ho, ha, hs, ?_, hm, hj⟩
    intro m P hP
    exact ⟨(hp m P hP).1, fun q hq => ((hp m P hP).2 q hq).trans
      (congrArg (f1Principal m P) (hEq (hY hq)).symm)⟩
  have hThird : ∀ a b c X Y, IsOpen X → f1IsConic X → X ⊆ U' c →
      IsOpen Y → f1IsConic Y → Y ⊆ O3' a b c → MapsTo (A' a c) Y X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b c P))
        (f1ZProd m 0 (f1ZProd 0 m (C' a b c) (op' a c P)) (f1ZAdjoint 0 (C' a b c))) := by
    intro a b c X Y hXo hXc hX hYo hYc hY hM m P hP
    have hEq := (hO' a c).2.2.2.2.1
    exact h3 (ref a) (ref b) (ref c) X Y hXo hXc (hX.trans (hU' c).2.2) hYo hYc
      (hY.trans (hO3' a b c).2.2.2.2.1)
      (fun q hq => hEq ((hO3' a b c).2.2.2.1 (hY hq)) ▸ hM hq) m P hP
  have hPair (a b : κ) : MapsTo (A' a b) (O' a b) (U' b) :=
    (hO' a b).2.2.2.2.2.mono_right (hO' b a).2.2.1
  refine ⟨?_, hS, hThird, ?_⟩
  · refine ⟨fun a => ⟨(hU' a).1, (hU' a).2.1⟩,
      fun a b => ⟨(hO' a b).1, (hO' a b).2.1, (hO' a b).2.2.1⟩,
      fun a b c => ⟨(hO3' a b c).1, (hO3' a b c).2.1, (hO3' a b c).2.2.1, (hO3' a b c).2.2.2.1⟩,
      fun a b c d => ⟨(hO4' a b c d).1, (hO4' a b c d).2.1, (hO4' a b c d).2.2.1,
        (hO4' a b c d).2.2.2.1, (hO4' a b c d).2.2.2.2.1⟩,
      fun a b => hS a b (U' b) (O' a b) (hU' b).1 (hU' b).2.1 Subset.rfl (hO' a b).1
        (hO' a b).2.1 Subset.rfl (hPair a b),
      fun a b c => hS a b (O' b c) (O3' a b c) (hO' b c).1 (hO' b c).2.1 (hO' b c).2.2.1
        (hO3' a b c).1 (hO3' a b c).2.1 (hO3' a b c).2.2.1 (hO3' a b c).2.2.2.2.2,
      fun a b c d => hS a b (O3' b c d) (O4' a b c d) (hO3' b c d).1 (hO3' b c d).2.1
        ((hO3' b c d).2.2.1.trans (hO' b c).2.2.1) (hO4' a b c d).1 (hO4' a b c d).2.1
        ((hO4' a b c d).2.2.1.trans (hO3' a b c).2.2.1) (hO4' a b c d).2.2.2.2.2.2,
      ?_, ?_, ?_⟩
    · intro a b c
      obtain ⟨hAna, hUnit, hLeft, hRight⟩ := hAlg.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c)
      have hInc := (hO3' a b c).2.2.2.2.1
      exact ⟨h4s_f1ZIsAnalytic_mono (hO3' a b c).1 (hO3' a b c).2.1 hInc hAna,
        ⟨fun d hd q hq => hUnit.1 d hd q (hInc hq), fun q hq => hUnit.2 q (hInc hq)⟩,
        fun d q hq => hLeft d q (hInc hq), fun d q hq => hRight d q (hInc hq)⟩
    · intro a b c m P hP
      exact hThird a b c (U' c) (O3' a b c) (hU' c).1 (hU' c).2.1 Subset.rfl
        (hO3' a b c).1 (hO3' a b c).2.1 Subset.rfl
        (fun q hq => hPair a c ((hO3' a b c).2.2.2.1 hq)) m P hP
    · intro a b c d e q hq
      exact hAlg.2.2.2.2.2.2.2.2.2 (ref a) (ref b) (ref c) (ref d) e q ((hO4' a b c d).2.2.2.2.2.1 hq)
  · intro a b X Y hXo hXc hX hYo hYc hY hYX m P hP
    exact hInv (ref a) (ref b) X Y hXo hXc (hX.trans (hU' a).2.2) hYo hYc
      (hY.trans (hO' a b).2.2.2.1) hYX m P hP

end ProjectiveTwistorEinsteinGerms.Cards

end
