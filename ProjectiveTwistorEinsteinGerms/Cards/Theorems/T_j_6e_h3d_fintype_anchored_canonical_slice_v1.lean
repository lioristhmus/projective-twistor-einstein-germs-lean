module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Generic finite-label version of H3m2(1). It allows the identity refinement of
the original ambient `O₃` of H3d even when its chart type is an arbitrary Fintype
rather than definitionally `Fin n`. Only the produced root atlas labels are
renumbered by `Fin`; the operator tuple and its labels are unchanged. -/
def T_j_6e_h3d_fintype_anchored_canonical_slice_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α₀ : Type} [Fintype κ] [Fintype α₀]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple κ)
    (r : κ → ι) (x : MPt)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x),
    IsIndependentOperatorObjectV2 Lam O →
    IsIndependentOperatorObjectV2 Lam O' →
    IsOpFiniteRefinementV2 O O' r →
    h4HasLocalSkyModuleDataV1 O x → h4HasLocalSkyModuleDataV1 O' x →
    h4IsOpRefinementNear O O' r x →
    ∃ (k : ℕ)
      (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => x)
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a)),
      j6eRefRootSliceAnchoredTo r old N ∧ h4RootSliceStandardAtV1 N ∧
      N.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x

end ProjectiveTwistorEinsteinGerms.Cards

end
