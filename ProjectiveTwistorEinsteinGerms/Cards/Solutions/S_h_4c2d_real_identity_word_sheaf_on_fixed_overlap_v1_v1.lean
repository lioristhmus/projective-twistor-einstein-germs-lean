module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private lemma realIdentityWord_trans {U : Set F1PhasePt} {A B C : F1ZSym}
    (hAB : f1ZEqOn U A B) (hBC : f1ZEqOn U B C) : f1ZEqOn U A C :=
  fun d q hq => (hAB d q hq).trans (hBC d q hq)

private lemma realIdentityWord_local {Us Um Ut : Set F1PhasePt}
    {A B : F1ZSym → F1ZSym} {a b c : F1PhasePt → F1PhasePt}
    (hA : f1IsLocalOpMap Us Um A (fun f q => f (a q)))
    (hB : f1IsLocalOpMap Um Ut B (fun f q => f (b q)))
    (hMap : Set.MapsTo b Ut Um) (hEq : Set.EqOn (fun q => a (b q)) c Ut) :
    f1IsLocalOpMap Us Ut (fun P => B (A P)) (fun f q => f (c q)) := by
  obtain ⟨hALoc,hAOne,hAAdd,hASmul,hASym,hAProd,hAAdj⟩ := hA
  obtain ⟨hBLoc,hBOne,hBAdd,hBSmul,hBSym,hBProd,hBAdj⟩ := hB
  refine ⟨fun P Q h => hBLoc _ _ (hALoc P Q h),
    realIdentityWord_trans (hBLoc _ _ hAOne) hBOne,
    fun P Q => realIdentityWord_trans (hBLoc _ _ (hAAdd P Q)) (hBAdd (A P) (A Q)),
    fun s P => realIdentityWord_trans (hBLoc _ _ (hASmul s P)) (hBSmul s (A P)),
    ?_, ?_, ?_⟩
  · intro m P hP
    obtain ⟨hAP,hPS⟩ := hASym m P hP
    obtain ⟨hBP,hBS⟩ := hBSym m (A P) hAP
    refine ⟨hBP, fun q hq => ?_⟩
    exact (hBS q hq).trans ((hPS (b q) (hMap hq)).trans
      (congrArg (f1Principal m P) (hEq hq)))
  · intro m n P Q hP hQ
    exact realIdentityWord_trans (hBLoc _ _ (hAProd m n P Q hP hQ))
      (hBProd m n (A P) (A Q) (hASym m P hP).1 (hASym n Q hQ).1)
  · intro m P hP
    exact realIdentityWord_trans (hBLoc _ _ (hAAdj m P hP))
      (hBAdj m (A P) (hASym m P hP).1)
theorem S_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1_v1 : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1 := by
  intro Us Um Ut A P a b c hUmo hUmc ha hh hb hEq hA hP Vs Vt hVso hVsc hVss hVto hVtc hVts hmaps
  let Vm := Um ∩ a ⁻¹' Vs
  have hVmo : IsOpen Vm := ha.isOpen_inter_preimage hUmo hVso
  have hVmc : f1IsConic Vm := fun q ⟨hqUm,hqV⟩ t ht =>
    ⟨hUmc q hqUm t ht, by
      change a (q.1, t • q.2) ∈ Vs
      rw [hh q hqUm t ht]
      exact hVsc _ hqV t ht⟩
  have hVms : Vm ⊆ Um := Set.inter_subset_left
  have haMaps : Set.MapsTo a Vm Vs := fun _ h => h.2
  have hbMaps : Set.MapsTo b Vt Vm := fun q hq => ⟨hb (hVts hq), by
    change a (b q) ∈ Vs
    have he : a (b q) = c q := hEq (hVts hq)
    exact he.symm ▸ hmaps hq⟩
  exact realIdentityWord_local
    (hA Vs Vm hVso hVsc hVss hVmo hVmc hVms haMaps)
    (hP Vm Vt hVmo hVmc hVms hVto hVtc hVts hbMaps)
    hbMaps (fun _ hq => hEq (hVts hq))

end ProjectiveTwistorEinsteinGerms.Cards

end
