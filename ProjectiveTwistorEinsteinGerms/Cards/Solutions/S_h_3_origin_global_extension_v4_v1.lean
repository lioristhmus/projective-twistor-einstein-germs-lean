module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_global_extension_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_covered_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem atOriginV4 {ι : Type} {L : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 L O) : H3OriginAlgebraV4 L O := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,_⟩ := h
  obtain ⟨W,hW,_,hw,_⟩ := n
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,hw 0 (mem_of_mem_nhds hW),
    Filter.mem_of_superset hW fun x hx => (hw x hx).2.1⟩

private theorem originOfSingleV4 {ι : Type} {O : IndependentOperatorTuple ι}
    (ha : IsH3PointAlgebroidV4 0 O) (hm : OpIsLocallyStandardModuleAtV2 O 0)
    (Lam : ℂ) (lift : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ)
    (hc : IsCalibratedAffineObject Lam (opToCalibratedAffine { O with tau := lift })) :
    H3OriginAlgebraV4 Lam { O with tau := lift } := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,_,W,hW,_,hw,_⟩ := ha
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,hc,hm,
    Filter.mem_of_superset hW fun x hx => hw x hx⟩

theorem S_h_3_origin_global_extension_v4_v1
    (build : T_h_4c1_direct_rooted_quantizer_v1)
    (cover : T_h_3_origin_covered_comparison_v4) :
    T_h_3_origin_global_extension_v4 := by
  intro ι O₀ ha hm Lam lift O1 C hc
  have hO1 : H3OriginAlgebraV4 Lam O1 := originOfSingleV4 ha hm Lam lift hc
  obtain ⟨N,O2,h,g,hO2,hs,hd,he,hb,_,_,_,_,hh,hg,hF,hG,hFG,hGF,hRoot⟩ :=
    build Lam ι C hc
  let rt := fun (_ : MPt) i (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
  obtain ⟨Ct,_,hstd,_,hflat⟩ := hRoot
  have hT : h4RootSliceStandardAtV1 Ct := by
    intro i _ W _ _
    rw [hstd i 0]
    exact ⟨fun _ hv => hv,fun _ _ _ _ _ _ => rfl⟩
  refine ⟨N,O2,h,g,hO2,hs,hd,he,hb,hh,hg,hF,hG,hFG,hGF,Ct,hT,hflat 0,?_⟩
  intro α _ rs Cs hCs hr hMark
  have hInv : (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id := by rw [hh,hg]; exact Filter.EventuallyEq.rfl
  have gInv : (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id := by rw [hh,hg]; exact Filter.EventuallyEq.rfl
  have hRet : ∀ j (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O2.modDom 0 j → rt 0 j ![q.1,q.2] :=
    fun _ _ hq => hq
  exact cover Lam ι (Fin N) α (Fin N) O1 O2 1 (fun _ => 1) id id h g hO1
    (atOriginV4 hO2) zero_lt_one rfl rfl rfl (hasFDerivAt_id (𝕜 := ℂ) (0 : Point))
    hF hG hInv gInv Cs Ct hCs hT hr hRet hMark (hflat 0)

end ProjectiveTwistorEinsteinGerms.Cards
end
