module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Exact source-root slice after reindexing by a zero-fixing map. The same angular and
flat calibration reads the same representative section at every slit, not just the
reference slit. No differentiability or condition on a target chart is used here. -/
def T_j_6e_h4e_source_reindex_root_read_v1 : Prop :=
  ∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (F : MPt → MPt) (_hF0 : F 0 = 0)
    {keep : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun _ : MPt => O) (fun _ => F 0) keep),
    let Op := h4ReindexPointV1 O F
    ∃ Cp : H1SlitProjectiveCalibrationAtlasV1 (α := α)
        (fun _ : MPt => Op) (fun _ => (0 : MPt)) keep,
      j6eTransportedRootAt C Cp ∧
      (h4RootSliceStandardAtV1 C → h4RootSliceStandardAtV1 Cp) ∧
      (C.flat (F 0) ((false, false), false) f1CalibratedConePt = O.coneFrame (F 0) →
        Cp.flat 0 ((false, false), false) f1CalibratedConePt = Op.coneFrame 0) ∧
      ∀ (a : α) {i : ι}
        (hx : (0 : MPt) ∈ Cp.X a) (hy : F 0 ∈ C.X a)
        (hip : Cp.index a = i) (hi : C.index a = i)
        (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
        (L : OpModDomLiftsInto O (F 0) i U W)
        (I : F1ConeCoverIdx) (z : F1QuadricPt)
        (hW : h1RootOpMarkV1 I z ∈ W)
        (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone (Cp.V a))
        (hq : h1RootOpMarkV1 I z ∈ h1SymbolCone (C.V a))
        (v : H1SymbolSection W),
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cp hx hip)
          0 (mem_singleton _) (Cp.flat 0) I z hp (Quot.mk _ ⟨U,W,L,hW,v⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 C hy hi)
          (F 0) (mem_singleton _) (C.flat (F 0)) I z hq (Quot.mk _ ⟨U,W,L,hW,v⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
