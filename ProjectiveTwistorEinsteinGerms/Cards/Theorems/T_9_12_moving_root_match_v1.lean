module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- After marking the source and the image point, an actual physical arrow
in the original root charts also admits fully anchored incidence charts.
The arrow, including both spin factors, the quantizers, the overlap units
and the module maps, is the supplied one throughout. -/
def T_9_12_moving_root_match_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ α γ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype γ]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (f : OpPhysicalComparison ι κ)
    (oldS : H4OriginalRootAtEndpointV1 (α := α) O₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := γ) O₂ (f.affHom.base 0)),
    f.affHom.base 0 = 0 →
    IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
    h4HasLocalSkyModuleDataV1 O₂ (f.affHom.base 0) →
    IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ f oldS.atlas oldT.atlas →
    ∃ (σ τ : Type) (fs : Fintype σ) (ft : Fintype τ),
      letI := fs
      letI := ft
      ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := σ) (fun _ : MPt => O₁)
           (fun _ => (0 : MPt)) (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O₁.modDom 0 i))
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := τ) (fun _ : MPt => O₂)
           (fun _ => f.affHom.base 0)
           (fun _ j q => ((q 0,q 1),(1 : ℂ)) ∈ O₂.modDom (f.affHom.base 0) j)),
        j6eRootSliceAnchoredTo oldS Cs ∧ j6eRootSliceAnchoredTo oldT Ct ∧
        IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ f Cs Ct

end ProjectiveTwistorEinsteinGerms.Cards
end
