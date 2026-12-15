module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_chosen_original_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem refinement_near_zero {ι κ : Type} [Fintype κ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {ref : κ → ι}
    (h : IsOpFiniteRefinementV2 O1 O2 ref) : h4IsOpRefinementNear O1 O2 ref 0 := by
  obtain ⟨_,_,_,_,hSky,hPhase,_,_,_,_,_,hMod,_⟩ := h
  filter_upwards [hSky,hPhase,hMod] with x hS hP hM
  exact ⟨hS,hP,hM⟩

private theorem fine_slice_standard {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {x_s : MPt → MPt} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) rt)
    (old : β → α) (hx : ∀ a, 0 ∈ Cs.X (old a))
    (hV : ∀ a, N.V a ⊆ Cs.V (old a))
    (hStdE : ∀ a x, N.standard a x = Cs.standard (old a) 0)
    (hS : (∀ a, 0 ∈ Cs.X a → ∀ W, IsOpen W → W ⊆ Cs.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Cs.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Cs.standard a 0 (opModSmul b v))
          (opModSmul b (Cs.standard a 0 v))))) :
    h4RootSliceStandardAtV1 N := by
  intro a _ W hW hWV
  rw [hStdE a 0]
  exact hS (old a) (hx a) W hW (hWV.trans (hV a))

private theorem root_const_slice_transport {ι γ : Type} [Fintype γ]
    {O : IndependentOperatorTuple ι} {retain : MPt → ι → H3ModQ → Prop}
    {y : MPt} (hy : y = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => y) retain)
    (P : ∀ x, H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => x) retain → Prop)
    (hP : P y N) :
    ∃ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt)) retain,
      A.index = N.index ∧ A.V = N.V ∧ A.standard = N.standard ∧ A.flat = N.flat ∧
      (∀ a, (A.line a).frame.line = (N.line a).frame.line) ∧ P 0 A := by
  subst y
  exact ⟨N,rfl,rfl,rfl,rfl,fun _ => rfl,hP⟩

theorem S_h_4c2c_fixed_mark_chosen_original_root_slice_v1_v1
    (hSlice : T_h_1_refined_slit_root_slice_v1) :
    T_h_4c2c_fixed_mark_chosen_original_root_slice_v1 := by
  classical
  intro ι κ α _ _ O R ref x rs C hx hAt hR hLocal hLocal' hU hStd hRet hMark
  have hNear := refinement_near_zero hR
  let keep a (q : H3ModQ) := ((q 0,q 1),(1 : ℂ)) ∈ R.modDom 0 a
  have hCover : ∀ a q, keep a q →
      ((q 0,q 1),(1 : ℂ)) ∈ R.modDom 0 a ∧ rs 0 (ref a) q := by
    intro a q hq
    have hr := hNear.self_of_nhds.2.2.1 a hq
    have he : (![q 0,q 1] : H3ModQ) = q := by
      funext b
      fin_cases b <;> rfl
    exact ⟨hq,he ▸ hRet (ref a) (q 0,q 1) hr⟩
  have hz : h4IsOpRefinementNear O R ref (x 0) := hx.symm ▸ hNear
  have hL : OpIsLocallyStandardModuleAtV2 O (x 0) := hx.symm ▸ hLocal
  have hL' : OpIsLocallyStandardModuleAtV2 R (x 0) := hx.symm ▸ hLocal'
  obtain ⟨β,f,A,old,hi,hxC,hVA,_,hStdA,hFlatA,hLineA,hSquareA,hBaseA,_,hF,hGerm⟩ :=
    hSlice (E := MPt) (fun _ => O) x C 0 R ref keep hAt hR hz hL hL' hU
      (fun a q hq => hx.symm ▸ hCover a q hq)
  let _ : Fintype β := f
  have hVAC (a : β) : A.V a ⊆ C.V (old a) := by
    rw [hVA a]
    exact Set.inter_subset_left
  have hRootA : h4SameOriginalRootSliceV1 C A old := by
    refine ⟨fun a => ⟨hxC a,hVAC a⟩,hStdA,hSquareA,hBaseA,?_⟩
    intro a s hs p hp
    obtain ⟨e,hE,hL,hInv⟩ := hGerm a s hs p hp
    exact ⟨hxC a,⟨hVAC a hp.1,hp.2⟩,e,hE,hL,hInv⟩
  obtain ⟨N,hidx,_,_,hNf,hNLine,hRoot⟩ :=
    root_const_slice_transport hx A (fun _ N => h4SameOriginalRootSliceV1 C N old) hRootA
  have hIndex (a : β) : C.index (old a) = ref (N.index a) := by
    rw [hidx]
    exact hi a
  have hFlat (s : MPt) : N.flat s = C.flat 0 := by
    rw [hNf]
    exact hFlatA s
  have hLine (a : β) (s : MPt) (q : H3ModQ) :
      (N.line a).frame.line (s,q) = (C.line (old a)).frame.line (0,q) := by
    rw [hNLine a]
    exact hLineA a s q
  have hStdN := fine_slice_standard C N old (fun a => (hRoot.1 a).1)
    (fun a => (hRoot.1 a).2) hRoot.2.1 hStd
  have hFrame : R.coneFrame 0 = O.coneFrame 0 := by simpa only [hx] using hF
  have hMarkN : N.flat 0 ((false,false),false) f1CalibratedConePt = R.coneFrame 0 := by
    rw [hFlat,hMark,hFrame]
  exact ⟨β,f,N,old,hIndex,hLine,hFlat,hRoot,hStdN,hMarkN⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
