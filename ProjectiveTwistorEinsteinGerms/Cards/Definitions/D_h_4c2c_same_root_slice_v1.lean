module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The selected fine slit calibration retains the original chart's standard,
square, base frame and readings. The same germ equivalence acts by reusing
representatives and its inverse by their actual restrictions. -/
def h4SameOriginalRootSliceV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
    {x : MPt → MPt} {y : MPt}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => y) rt)
    (old : β → α) : Prop :=
  (∀ a, 0 ∈ C.X (old a) ∧ N.V a ⊆ C.V (old a)) ∧
  (∀ a s, N.standard a s = C.standard (old a) 0) ∧
  (∀ a s q, (N.line a).frame.relativeSquare (s,q) = (C.line (old a)).frame.relativeSquare (0,q)) ∧
  (∀ a s, (N.line a).frame.baseFrame s = (C.line (old a)).frame.baseFrame 0) ∧
  ∀ a s (hs : s ∈ N.X a) p (hp : p ∈ h1SymbolCone (N.V a)),
    ∃ (hs₀ : 0 ∈ C.X (old a)) (hp₀ : p ∈ h1SymbolCone (C.V (old a)))
      (e : H1RootGermV1 R y (N.index a) p ≃ H1RootGermV1 O (x 0) (C.index (old a)) p),
      (∀ v, h1GermAngularReadV1 (N.line a) s hs p hp v =
        h1GermAngularReadV1 (C.line (old a)) 0 hs₀ p hp₀ (e v)) ∧
      (∀ v : H1RootGermRepV1 R y (N.index a) p,
        ∃ L : OpModDomLiftsInto O (x 0) (C.index (old a)) v.U v.W,
          e (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,L,v.at_point,v.rep⟩) ∧
      ∀ v : H1RootGermRepV1 O (x 0) (C.index (old a)) p,
        let U := v.U ∩ R.UOp (N.index a)
        let W := v.W ∩ R.modDom y (N.index a)
        ∃ (L : OpModDomLiftsInto R y (N.index a) U W) (hW : p ∈ W)
          (hv : opModIsAnalytic 0 W v.rep.val),
          e.symm (Quot.mk _ v) = Quot.mk _ ⟨U,W,L,hW,⟨v.rep.val,hv⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
