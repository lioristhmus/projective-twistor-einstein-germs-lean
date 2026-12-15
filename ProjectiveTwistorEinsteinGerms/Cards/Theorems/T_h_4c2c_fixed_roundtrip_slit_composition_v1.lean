module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The two actual glued module maps preserve the original source slit
read under their roundtrip in the matched, oppositely labelled root windows.
The input to the return map is the forward map's actual output. -/
def T_h_4c2c_fixed_roundtrip_slit_composition_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym}
    {T : ι → ι → κ → κ → F1ZSym} {T' : κ → κ → ι → ι → F1ZSym}
    {keep1 : MPt → ι → H3ModQ → Prop} {keep2 : MPt → κ → H3ModQ → Prop}
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) keep1)
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) keep2),
    let N2t : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) keep2 := h0.symm ▸ N2
    let N1t : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => g.base 0) keep1 := g0.symm ▸ N1
    ∀ (hTo : h4HasSliceGluedModuleMapsV1 O1 O2 h k T N1 N2t)
      (hFrom : h4HasSliceGluedModuleMapsV1 O2 O1 g l T' N2 N1t),
    OpIsLocallyStandardModuleAtV2 O1 0 → OpIsLocallyStandardModuleAtV2 O2 0 →
    ∀ (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) N1 N2t)
      (Q : H4RootedPhysicalSliceWindowV1 (h := g) (k := l) N2 N1t),
    Q.P.i = P.P.j → Q.P.j = P.P.i → Q.s = P.t → Q.t = P.s →
    ∀ (Vs Vt : Set H3ModQ), IsOpen Vs → IsOpen Vt →
      Vs ⊆ P.P.source ∩ Q.window → Vt ⊆ P.window ∩ Q.P.source →
      Set.MapsTo P.P.angle Vt Vs → Set.MapsTo P.P.angleInv Vs Vt →
      Set.MapsTo Q.P.angle Vs Vt → Set.MapsTo Q.P.angleInv Vt Vs →
      ∀ (Us Ut : Set F1PhasePt)
        (Ls : OpModDomLiftsInto O1 0 P.P.i Us (h1SymbolCone Vs)),
      OpModDomLiftsInto O2 0 P.P.j Ut (h1SymbolCone Vt) →
      ∀ y ∈ Vt,
        let u := P.P.angle y
        let xs := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch P.P.i).1 (O1.modPatch P.P.i).2 (u 0,u 1)) P.P.i
        let xt := atlasCoord O2.phiY (O2.Q 0 (O2.modPatch P.P.j).1 (O2.modPatch P.P.j).2 (y 0,y 1)) P.P.j
        Q.P.angle u = y →
        h.unit P.P.i P.P.j xs ≠ 0 → g.unit Q.P.i Q.P.j xt * h.unit P.P.i P.P.j xs = 1 →
        let FTo := Classical.choose (Classical.choose_spec hTo)
        let FFrom := Classical.choose (Classical.choose_spec hFrom)
        let Is : F1ConeCoverIdx := (O1.modPatch P.P.i,false)
        let zs := f1SkyConeChartInv Is.1 (u 0,u 1,1)
        ∀ (hp : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs)
          (ha : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (N1.V P.s))
          (v : H1SymbolSection (h1SymbolCone Vs)),
        let w := FFrom Q.P.i Q.P.j (FTo P.P.i P.P.j v.val)
        ∃ hw : opModIsAnalytic 0 (h1SymbolCone Vs) w,
          let Read := h1GermSlitReadV1 (h4SingleRootSliceLineV1 N1 P.source_base P.source_index)
            0 (Set.mem_singleton _) (N1.flat 0) Is zs ha
          Read (Quot.mk _ ⟨Us,_,Ls,hp,⟨w,hw⟩⟩) = Read (Quot.mk _ ⟨Us,_,Ls,hp,v⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
