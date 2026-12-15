module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Transport the finite slit cover of the actual arrow with its literal FMod, once
its original parents have been retyped without changing their angular geometry.
The retyping premise concerns parent straightening and never assumes slit comparison. -/
def T_j_6e_h4e_source_reindex_slit_cover_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    (F : MPt → MPt) (hF0 : F 0 = 0) (c : OpPhysicalComparison ι κ)
    {rs : MPt → MPt → ι → H3ModQ → Prop} {rt : MPt → MPt → κ → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
      (fun _ => (0 : MPt)) (rs 0))
    (D : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
      (fun _ => c.affHom.base 0) (rt (c.affHom.base 0))),
    h4RootSliceStandardAtV1 C →
    C.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
    let Op := h4ReindexPointV1 O F
    let hp : CalibratedAffineHom ι κ := { c.affHom with base := fun x => c.affHom.base (F x) }
    let he : hp.base 0 = c.affHom.base 0 := congrArg c.affHom.base hF0
    let Cx : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
      (fun _ => F 0) (rs (F 0)) := hF0.symm ▸ C
    let Dp : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
      (fun _ => hp.base 0) (rt (hp.base 0)) := he.symm ▸ D
    (∀ A : H4FinitePhysicalParentV1 O P c.affHom c.kOp,
      ∃ B : H4FinitePhysicalParentV1 Op P hp c.kOp,
        B.i = A.i ∧ B.j = A.j ∧ B.center = A.center ∧ B.radius = A.radius ∧
        B.source = A.source ∧ B.angle = A.angle ∧ B.angleInv = A.angleInv) →
    (∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) C D),
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (P.modPatch R.P.j).1 (P.modPatch R.P.j).2 w ∧
        (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod) →
    ∃ Cp : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => Op)
        (fun _ => (0 : MPt)) (rs (F 0)),
      j6eTransportedRootAt Cx Cp ∧
      h4RootSliceStandardAtV1 Cp ∧
      Cp.flat 0 ((false, false), false) f1CalibratedConePt = Op.coneFrame 0 ∧
      ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := hp) (k := c.kOp) Cp Dp),
        (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
          P1P1Same a b z (P.modPatch R.P.j).1 (P.modPatch R.P.j).2 w ∧
          (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
        ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod

end ProjectiveTwistorEinsteinGerms.Cards

end
