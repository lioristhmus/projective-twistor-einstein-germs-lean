module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Precompose the attained source coordinate by a zero-fixing identity-jet map.
The same operator, overlap, module, spin and target root data are kept literally.
The source root is transported and the original finite slit cover certifies the
same module map at this reindexed source. -/
def T_j_6e_h4e_rooted_source_reindex_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (F : MPt → MPt) (hF0 : F 0 = 0) (c : OpPhysicalComparison ι κ),
    AnalyticAt ℂ F 0 → HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0 →
    ∀ {rs : MPt → MPt → ι → H3ModQ → Prop} {rt : MPt → MPt → κ → H3ModQ → Prop}
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
        (fun _ => (0 : MPt)) (rs 0))
      (D : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
        (fun _ => c.affHom.base 0) (rt (c.affHom.base 0))),
    IsRootedOpPhysicalComparisonV1 O P rho E phi psi c C D →
    h4RootSliceStandardAtV1 C →
    C.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
    let Op := h4ReindexPointV1 O F
    let cp : OpPhysicalComparison ι κ :=
      { c with affHom := { c.affHom with base := fun x => c.affHom.base (F x) } }
    let he : cp.affHom.base 0 = c.affHom.base 0 := congrArg c.affHom.base hF0
    let Cx : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
      (fun _ => F 0) (rs (F 0)) := hF0.symm ▸ C
    let Dp : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
      (fun _ => cp.affHom.base 0) (rt (cp.affHom.base 0)) := he.symm ▸ D
    ∃ Cp : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => Op)
        (fun _ => (0 : MPt)) (rs (F 0)),
      j6eTransportedRootAt Cx Cp ∧
      h4RootSliceStandardAtV1 Cp ∧
      Cp.flat 0 ((false, false), false) f1CalibratedConePt = Op.coneFrame 0 ∧
      IsRootedOpPhysicalComparisonV1 Op P rho E phi psi cp Cp Dp

end ProjectiveTwistorEinsteinGerms.Cards

end
