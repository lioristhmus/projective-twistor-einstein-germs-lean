module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_selected_operator_to_family_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open ActualNonlinearMetricPullback (pullback)
open scoped BigOperators Matrix Topology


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
theorem S_9_12_selected_operator_to_family_fibre_v1_v1
    (hRecog : T_5_7_affine_recognition_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1) :
    T_9_12_selected_operator_to_family_fibre_v1 := by
  intro Λ out ι α Q x R_old n' O_new A_new C_new C_old hAdmitted hAIndex hAstd hAflat
    hO hx hOldActual _hOldCov hOldFrame g_new g hRecNew hg he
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
  intro Froot A_old hRootCov
  have hCold := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCNew := hAdmitted.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSelf : IsFixedMarkIsometryVia id g g :=
    (hRecog.2.2.1 Λ ι ι C_old C_old hCold hCold g g hg hg).1 _
      (hRecog.2.1.1 Λ ι C_old hCold)
  have hIsom : IsFixedMarkIsometryVia id g_new g :=
    ⟨hSelf.1,hSelf.2.1,hSelf.2.2.1,hSelf.2.2.2.trans he⟩
  obtain ⟨h, hCmp, hb⟩ :=
    (hRecog.2.2.1 Λ (Fin n') ι C_new C_old hCNew hCold g_new g hRecNew hg).2.1 id hIsom
  obtain ⟨hInv, hCmpInv, hBaseNN, hBaseOO, _, hSrc, hTgt, hPoint, hPointInv, _⟩ :=
    hRecog.2.1.2.2 Λ (Fin n') ι C_new C_old hCNew hCold h hCmp
  obtain ⟨hNN,hOO,hBaseN,hBaseO,hCmpNN,hCmpOO,hNNeq,hOOeq⟩ :=
    affine_comparison_roundtrips hRecog hCNew hCold hRecNew hg hCmp hCmpInv hBaseNN hBaseOO
  have hMkIsom := (hRecog.2.2.1 Λ (Fin n') ι C_new C_old
    hCNew hCold g_new g hRecNew hg).1 h hCmp
  have hMkIsomInv := (hRecog.2.2.1 Λ ι (Fin n') C_old C_new
    hCold hCNew g g_new hg hRecNew).1 hInv hCmpInv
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
  refine ⟨h,hInv,hNN,hOO,hCmp,hCmpInv,hPoint,hPointInv,hSrc,hTgt,hMkIsom,hMkIsomInv,hDiagram,
    hBaseN,hBaseO,hCmpNN,hCmpOO,hNNeq,hOOeq,hb,?_⟩
  filter_upwards [hb,hBaseNN] with y hy hz
  change hInv.base (h.base y) = id y at hz
  rw [hy] at hz
  exact hz

end ProjectiveTwistorEinsteinGerms.Cards
end
