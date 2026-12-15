module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The fixed-chart, full-spin operator core of the source reindexing. The only
remaining rooted condition is the actual finite slit cover: no existence, normalization,
or module maps are assumed except this specified final rooted leaf. -/
def T_j_6e_h4e_source_reindex_operator_core_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (F : MPt → MPt) (c : OpPhysicalComparison ι κ),
    AnalyticAt ℂ F 0 → F 0 = 0 →
    HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0 →
    ∀ {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
        (fun _ => (0 : MPt)) rs)
      (D : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
        (fun _ => c.affHom.base 0) rt),
    IsRootedOpPhysicalComparisonV1 O P rho E phi psi c C D →
    let Op := h4ReindexPointV1 O F
    let cp : OpPhysicalComparison ι κ :=
      { c with affHom := { c.affHom with base := fun x => c.affHom.base (F x) } }
    ∀ {rsp : MPt → ι → H3ModQ → Prop} {rtp : MPt → κ → H3ModQ → Prop}
      (Cp : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => Op)
        (fun _ => (0 : MPt)) rsp)
      (Dp : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
        (fun _ => cp.affHom.base 0) rtp),
    (∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := cp.affHom) (k := cp.kOp) Cp Dp),
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (P.modPatch R.P.j).1 (P.modPatch R.P.j).2 w ∧
        (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R cp.FMod) →
    IsRootedOpPhysicalComparisonV1 Op P rho E phi psi cp Cp Dp

end ProjectiveTwistorEinsteinGerms.Cards

end
