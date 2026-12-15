module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Assemble the actual generated order-zero germ coordinates into the fixed-mark
slit calibration. Each angular parent is exactly the unit-scale slice of the
chosen object's own module chart; the flat calibration is its original cone frame.
The angular law uses the same overlap map on every compatible open pair. -/
def T_h_1_generated_fixed_slit_root_atlas_v1 : Prop :=
  ∀ {ι : Type} [Fintype ι] (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O → h4HasOrder0SymbolLawAt O 0 →
    (∀ i j q, O.rootTrans i j 0 (O.modPatch i).1 (O.modPatch i).2 q =
      h4P1RootTrans (O.modPatch i) (O.modPatch j) q) →
    (∀ i : ι,
      (∀ U W, OpModDomLiftsInto O 0 i U W → ∀ v : H1SymbolSection W,
        ∃ U' ⊆ U, OpModDomLiftsInto O 0 i U' W ∧ ∃ P, f1ZIsAnalytic 0 U' P ∧
          ∀ p ∈ W, f1Principal 0 P (h1SymbolSkyLift O 0 i p) =
            opModPrincipal 0 v.val p.1 p.2) ∧
      ∀ p ∈ O.modDom 0 i, ∃ E : H1RootGermV1 O 0 i p ≃ ℂ,
        ∀ v : H1RootGermRepV1 O 0 i p,
          E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2) →
    let keep : MPt → ι → H3ModQ → Prop := fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O.modDom 0 i
    ∃ A : H1SlitProjectiveCalibrationAtlasV1 (α := ι) (fun _ : MPt => O)
        (fun _ => (0 : MPt)) keep,
      (∀ i, A.index i = i ∧ A.X i = univ ∧ A.V i = {q | keep 0 i q}) ∧
      (∀ i s, A.standard i s = id) ∧
      (∀ i s q, (A.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
      ∀ s, A.flat s ((false,false),false) f1CalibratedConePt = O.coneFrame 0

end ProjectiveTwistorEinsteinGerms.Cards

end
