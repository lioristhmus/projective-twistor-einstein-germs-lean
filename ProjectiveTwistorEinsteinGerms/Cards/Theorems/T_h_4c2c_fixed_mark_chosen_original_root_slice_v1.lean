module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- A given finite refinement at the marked point carries the original
calibrated root slice, including its two germ representative maps. -/
def T_h_4c2c_fixed_mark_chosen_original_root_slice_v1 : Prop :=
  ∀ {ι κ α : Type} [Fintype κ] [Fintype α]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} (ref : κ → ι)
    {x : MPt → MPt} {rs : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs),
    x 0 = 0 →
    IsHoloAtlas 5 O.UY O.OY O.phiY →
    IsOpFiniteRefinementV2 O R ref →
    OpIsLocallyStandardModuleAtV2 O 0 → OpIsLocallyStandardModuleAtV2 R 0 →
    (∀ a, IsOpen (R.UOp a) ∧ f1IsConic (R.UOp a)) →
    (∀ a, 0 ∈ C.X a → ∀ W, IsOpen W → W ⊆ C.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (C.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (C.standard a 0 (opModSmul b v))
          (opModSmul b (C.standard a 0 v)))) →
    (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O.modDom 0 i → rs 0 i ![q.1,q.2]) →
    C.flat 0 ((false,false),false) f1CalibratedConePt = O.coneFrame 0 →
    ∃ (β : Type) (f : Fintype β),
      letI := f
      let keep := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R.modDom 0 a
      ∃ (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => (0 : MPt)) keep)
        (old : β → α),
        (∀ a, C.index (old a) = ref (N.index a)) ∧
        (∀ a s q, (N.line a).frame.line (s,q) = (C.line (old a)).frame.line (0,q)) ∧
        (∀ s, N.flat s = C.flat 0) ∧
        h4SameOriginalRootSliceV1 C N old ∧
        h4RootSliceStandardAtV1 N ∧
        N.flat 0 ((false,false),false) f1CalibratedConePt = R.coneFrame 0

end ProjectiveTwistorEinsteinGerms.Cards

end
