module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2c1b2: Zero-Fixing Recentering of `c₂` (`O₂ → O₂_pb`)
(`T_j_6e_h2c1b2_recenter_c2_at_zero_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) transferring `IsRootedOpPhysicalComparisonV1` from `c₂ : O₂ → O₃`
to its base-reindexed pullback `c₂_pb : h4ReindexPointV1 O₂ f → O₃` (preserving literal
`kOp`, `TOp`, and `FMod`) whenever `f 0 = 0`, `AnalyticAt ℂ f 0`, and `Df(0) = id`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2c1b2: transfers `IsRootedOpPhysicalComparisonV1` from `c₂ : O₂ → O₃` to its
zero-fixing base-reindexed comparison `c₂_pb : h4ReindexPointV1 O₂ f → O₃` (retaining literal
`kOp`, `TOp`, and `FMod`), together with the matching recentered projective root atlas `C₂_pb`. -/
def T_j_6e_h2c1b2_recenter_c2_at_zero_v1 : Prop :=
  ∀ {Lam : ℂ} {m2 m3 kM kT : ℕ}
    {O2 : IndependentOperatorTuple (Fin m2)} {O3 : IndependentOperatorTuple (Fin m3)}
    (f : MPt → MPt),
    AnalyticAt ℂ f 0 → ∀ (hf0 : f 0 = 0),
    HasFDerivAt f (ContinuousLinearMap.id ℂ MPt) 0 →
    ∀ (c2 : OpPhysicalComparison (Fin m2) (Fin m3)) (hc20 : c2.affHom.base 0 = 0),
    c2.spin = 1 →
    ∀ (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => O2) (fun _ => (0 : MPt))
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b))
      (C2x : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => O2) (fun _ => f 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (f 0) b))
      (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ : MPt => O3) (fun _ => (0 : MPt))
        (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 c)),
    HEq C2x C2 →
    IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O3 →
    IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 f) →
    h4RootSliceStandardAtV1 C2 →
    h4RootSliceStandardAtV1 C3 →
    C2.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
    C3.flat 0 ((false, false), false) f1CalibratedConePt = O3.coneFrame 0 →
    IsRootedOpPhysicalComparisonV1 O2 O3 1 (fun _ => 1) id id c2 C2 (hc20.symm ▸ C3) →
    let O2_pb := h4ReindexPointV1 O2 f
    let c2_pb : OpPhysicalComparison (Fin m2) (Fin m3) :=
      { c2 with affHom := { c2.affHom with base := fun u => c2.affHom.base (f u) } }
    have h2pb0 : c2_pb.affHom.base 0 = 0 := by change c2.affHom.base (f 0) = 0; rw [hf0, hc20]
    ∃ (C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => O2_pb) (fun _ => (0 : MPt))
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_pb.modDom 0 b)),
      h4RootSliceStandardAtV1 C2_pb ∧
      C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 ∧
      (∀ a, C2_pb.index a = C2x.index a ∧ C2_pb.V a = C2x.V a ∧ ((0 : MPt) ∈ C2_pb.X a ↔ f 0 ∈ C2x.X a)) ∧
      (∀ a, C2_pb.standard a 0 = C2x.standard a (f 0)) ∧
      C2_pb.flat 0 = C2x.flat (f 0) ∧
      (∀ a q, (C2_pb.line a).frame.line (0, q) = (C2x.line a).frame.line (f 0, q) ∧
        (C2_pb.line a).frame.relativeSquare (0, q) = (C2x.line a).frame.relativeSquare (f 0, q)) ∧
      (∀ a, (C2_pb.line a).frame.baseFrame 0 = (C2x.line a).frame.baseFrame (f 0)) ∧
      IsRootedOpPhysicalComparisonV1 O2_pb O3 1 (fun _ => 1) id id c2_pb C2_pb (h2pb0.symm ▸ C3)

end ProjectiveTwistorEinsteinGerms.Cards

end
