module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_direct_fixed_rooted_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_original_local_root_finite_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

theorem S_h_4_direct_fixed_rooted_counit_v1_v1
    (hQuant : T_h_4c1_direct_rooted_quantizer_v1)
    (hCover : T_h_1_original_local_root_finite_cover_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1) :
    T_h_4_direct_fixed_rooted_counit_v1 := by
  intro Λ ι C hC
  obtain ⟨n,Q_C,h_to,h_from,hAdmitted,hLaw,hDarb,hE0,hB0,hU,hO₂,hO₃,hO₄,hTo,hFrom,hCmp,hCmpInv,
    hInv₁,hInv₂,A_Q,hA,hAstd,hAline,hAflat⟩ := hQuant Λ ι C hC
  refine ⟨n,Q_C,h_to,h_from,A_Q,hAdmitted,hLaw,hDarb,hE0,hB0,hA,hAstd,hAline,hAflat,
    hU,hO₂,hO₃,hO₄,hTo,hFrom,hCmp,hCmpInv,hInv₁,hInv₂,?_⟩
  have hNewStd : ∀ i, 0 ∈ A_Q.X i → ∀ W, IsOpen W → W ⊆ A_Q.V i →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (A_Q.standard i 0 v)) ∧
      (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (A_Q.standard i 0 (opModSmul c v))
          (opModSmul c (A_Q.standard i 0 v))) := by
    intro i _ W _ _
    rw [hAstd i 0]
    exact ⟨fun _ hv => hv,fun _ _ _ _ _ _ => rfl⟩
  have hMod : OpIsLocallyStandardModuleAtV2 Q_C 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨Y,hY,_,hy,_⟩,_⟩ := hAdmitted
    exact hy 0 (mem_of_mem_nhds hY)
  have hNewCov (a b : Bool) (q : ℂ × ℂ) :
      ∃ i, 0 ∈ A_Q.X i ∧
        let τ := Q_C.modPatch (A_Q.index i)
        (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
        let w := p1p1Coord (a,b) τ q
        (![w.1,w.2] : H3ModQ) ∈ A_Q.V i := by
    obtain ⟨i,h1,h2,hq⟩ := hMod.2.2.2.1 a b q
    have hi := hA i
    refine ⟨i,by rw [hi.2.1]; trivial,?_⟩
    rw [hi.1]
    refine ⟨h1,h2,?_⟩
    rw [hi.2.2]
    change (((p1p1Coord (a,b) (Q_C.modPatch i) q).1,
      (p1p1Coord (a,b) (Q_C.modPatch i) q).2),(1 : ℂ)) ∈ Q_C.modDom 0 i
    exact (hMod.2.1 i _ 1).2 ⟨one_ne_zero,hq⟩
  have hLeft : (h_from.base ∘ h_to.base) =ᶠ[𝓝 (0 : MPt)] id := by
    rw [hFrom,hTo,Function.comp_id]
  have hRight : (h_to.base ∘ h_from.base) =ᶠ[𝓝 (0 : MPt)] id := by
    rw [hFrom,hTo,Function.comp_id]
  intro O α x R_old hCeq hO hx hOldActual hOldCov hOldFrame
  have hOldMod : OpIsLocallyStandardModuleAtV2 O 0 := by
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
    have hCone : {p ∈ O.modDom 0 (R_old.index a) |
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
  obtain ⟨Froot,hRootCov⟩ := hCover O x R_old hOldCov
  let A_old := h1LocalSlitFiniteRestrictionV1 R_old Froot
  have hCmp' : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_C) h_to := by
    simpa only [hCeq] using hCmp
  have hCmpInv' : IsCalibratedAffineComparison (opToCalibratedAffine Q_C) (opToCalibratedAffine O) h_from := by
    simpa only [hCeq] using hCmpInv
  refine ⟨Froot,hCounit Λ ι (Fin n) (↥Froot) (Fin n) O Q_C 1 (fun _ => 1) id id h_to h_from
    hO hAdmitted one_pos rfl rfl rfl (hasFDerivAt_id 0) hCmp' hCmpInv' hLeft hRight
    x (fun _ => 0) A_old A_Q hx rfl (fun a => hOldStd a) hNewStd hRootCov hNewCov hOldFrame (hAflat 0)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
