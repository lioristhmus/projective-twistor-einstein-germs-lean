module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_root_read_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-! The quotient transport copies representatives and sends each generating relation
to the same generating relation. It leaves every local module section unchanged. -/

private def h4eReindex_fiber_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ} :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p ≃ H1SymbolFiber O (f 0) i U W p where
  toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  invFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
private def h4eReindex_germ_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p where
  toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)) hF⟩
  invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)).symm hF⟩
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

private abbrev h4eReindex_root {ι α : Type} [Fintype α] {O2 : IndependentOperatorTuple ι} {f : MPt → MPt}
    {keep : MPt → ι → H3ModQ → Prop}
    (C2x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O2) (fun _ => f 0)
      keep) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => h4ReindexPointV1 O2 f) (fun _ => (0 : MPt))
      keep :=
  { index := C2x.index, X := C2x.X, V := C2x.V, open_base := C2x.open_base, open_angle := C2x.open_angle,
    standard := C2x.standard,
    line := fun a =>
      { frame := (C2x.line a).frame
        model := fun s hs p hp => (h4eReindex_germ_equiv (O := O2) (f := f)).trans ((C2x.line a).model s hs p hp)
        model_reads := fun s hs p hp v hv => (C2x.line a).model_reads s hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv },
    lift := C2x.lift, cover := C2x.cover, flat := C2x.flat, flat_iso := C2x.flat_iso,
    square := fun a b => C2x.square a b,
    angular := fun a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv =>
      C2x.angular a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv }

theorem S_j_6e_h4e_source_reindex_root_read_v1_v1 :
    T_j_6e_h4e_source_reindex_root_read_v1 := by
  intro ι α _ O F hF0 keep C
  let Cp := h4eReindex_root C
  refine ⟨Cp, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a => ⟨rfl, rfl, iff_of_eq (congrArg (fun x => x ∈ C.X a) hF0.symm)⟩,
      fun a => congrArg (C.standard a) hF0.symm, congrArg C.flat hF0.symm,
      fun a q => ⟨congrArg (fun x => (C.line a).frame.line (x, q)) hF0.symm,
        congrArg (fun x => (C.line a).frame.relativeSquare (x, q)) hF0.symm⟩,
      fun a => congrArg (C.line a).frame.baseFrame hF0.symm⟩
  · intro hStd a ha W hWO hW
    have ha0 : (0 : MPt) ∈ C.X a := ha
    have ha' : F 0 ∈ C.X a := by
      simpa only [hF0] using ha0
    have h := hStd a ha' W hWO hW
    change (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (C.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (C.standard a 0 (opModSmul b v))
          (opModSmul b (C.standard a 0 v)))
    simpa only [hF0] using h
  · intro hFlat
    change C.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame (F 0)
    exact (congrArg (fun x => C.flat x ((false, false), false) f1CalibratedConePt) hF0.symm).trans hFlat
  · intro a i hx hy hip hi U W L I z hW hp hq v
    subst i
    have hAt : ∀ (x : MPt), x = F 0 → ∀ (hx' : x ∈ C.X a),
        h1GermSlitReadV1 (C.line a) x hx' (C.flat x) I z hq
            (Quot.mk _ ⟨U,W,L,hW,v⟩) =
          h1GermSlitReadV1 (C.line a) (F 0) hy (C.flat (F 0)) I z hq
            (Quot.mk _ ⟨U,W,L,hW,v⟩) := by
      rintro _ rfl _
      rfl
    exact hAt 0 hF0.symm hx

end ProjectiveTwistorEinsteinGerms.Cards

end
