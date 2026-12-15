module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# S4 Helper H3c5: Nested Anchored Target-Root Swap at a Moving Basepoint
(`T_j_6e_h3c5_nested_tgt_root_swap_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`). Target-side, moving-basepoint counterpart of Clause (7) of
`T_j_6e_h3b3_moving_comp_props_and_root_swap_v1`: let `x2 := c.affHom.base 0`, let `O_mid` be a
finite refinement of `O₂` along `b_mid` carrying an original root `old_mid` at `x2` whose atlas
`N_mid` is anchored to `oldT` (on `O₂` at `x2`) via `b_mid`, and let `O₂'` refine `O_mid` along
`r2`. If `Ct1` is anchored to `old_mid` via `r2` and `Ct2` is anchored directly to `oldT` via
`b_mid ∘ r2` (standard, with the cone-frame flat normalization), then the rooted comparison
`c : O₁' → O₂'` stays rooted when its target root atlas `Ct1` is replaced by `Ct2`, keeping the
source atlas `Cs` fixed. Used by `h3c3` to re-anchor the lift of `h_CanRf₁` into a refinement of
`tauLeg₂.srcObj` to the root of `Can₁(ℛ(O₂)).Q_can`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- S4 Helper H3c5: nested anchored target-root swap at the moving basepoint `c.affHom.base 0`. -/
def T_j_6e_h3c5_nested_tgt_root_swap_v1 : Prop :=
  ∀ {Λ : ℂ} {κ μ β₀ γm α₁ β₁ : Type} [Fintype μ] [Fintype β₀] [Fintype γm] [Fintype α₁] [Fintype β₁]
    {m n k2 : ℕ}
    {O₂ : IndependentOperatorTuple κ} {O_mid : IndependentOperatorTuple μ}
    {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
    {b_mid : μ → κ} {r2 : Fin n → μ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    {rm : MPt → μ → H3ModQ → Prop}
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ (c.affHom.base 0))
    (N_mid : H1SlitProjectiveCalibrationAtlasV1 (α := γm) (fun _ => O_mid)
      (fun _ => c.affHom.base 0) rm)
    (old_mid : H4OriginalRootAtEndpointV1 (α := γm) O_mid (c.affHom.base 0))
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b)),
    IsIndependentOperatorObjectV2 Λ O₂ → IsIndependentOperatorObjectV2 Λ O_mid →
    IsIndependentOperatorObjectV2 Λ O₁' → IsIndependentOperatorObjectV2 Λ O₂' →
    IsOpFiniteRefinementV2 O₂ O_mid b_mid → IsOpFiniteRefinementV2 O_mid O₂' r2 →
    h4HasLocalSkyModuleDataV1 O₂ (c.affHom.base 0) →
    h4HasLocalSkyModuleDataV1 O_mid (c.affHom.base 0) →
    h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0) →
    h4IsOpRefinementNear O₂ O_mid b_mid (c.affHom.base 0) →
    old_mid.keep = rm → HEq old_mid.atlas N_mid →
    j6eRefRootSliceAnchoredTo b_mid oldT N_mid →
    j6eRefRootSliceAnchoredTo r2 old_mid Ct1 →
    j6eRefRootSliceAnchoredTo (b_mid ∘ r2) oldT Ct2 →
    h4RootSliceStandardAtV1 Cs → h4RootSliceStandardAtV1 Ct2 →
    Cs.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0 →
    Ct2.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt =
      O₂'.coneFrame (c.affHom.base 0) →
    IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs Ct1 →
    IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs Ct2

end ProjectiveTwistorEinsteinGerms.Cards

end
