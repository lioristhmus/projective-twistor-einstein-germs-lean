module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2c1b1: Target-Bridged First Comparison `c₁_M`
(`T_j_6e_h2c1b1_target_bridge_c1m_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) packaging the mid-bridge refinements `(O₁_M, O₂_M)` together with BOTH:
- the target-bridged first rooted physical comparison `c₁_M : O₁_M → O₂_M` (literal `O₂.phiOp ∘ L₁.cTo.kOp`,
  bridged `TOp`, literal `O₂.tauMod 0 ∘ L₁.cTo.FMod`, full `IsRootedOpPhysicalComparisonV1` on `(Cs_M, Cm_M)`,
  and `opCompDtgt` inclusion into `L₁.cTo`); and
- the guarded restricted second rooted physical comparison `c₂_M : O₂_M → L₂.tgtObj` on `(Cm_M, Ct_M)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2c1b1: mid-bridge refinements `(O₁_M, O₂_M)` with both the target-bridged rooted
first comparison `c₁_M : O₁_M → O₂_M` and the guarded restricted second comparison `c₂_M : O₂_M → L₂.tgtObj`. -/
def T_j_6e_h2c1b1_target_bridge_c1m_v1 : Prop :=
  ∀ (Λ : ℂ) {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (O₁ : IndependentOperatorTuple ι₁)
    (O₂ : IndependentOperatorTuple ι₂)
    (O₃ : IndependentOperatorTuple ι₃)
    (h₁ : CalibratedAffineHom ι₁ ι₂) (g₁ : CalibratedAffineHom ι₂ ι₁)
    (h₂ : CalibratedAffineHom ι₂ ι₃) (g₂ : CalibratedAffineHom ι₃ ι₂)
    (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (old₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
    (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
    (L₁ : J6eFixedMarkLegData Λ O₁ O₂)
    (L₂ : J6eFixedMarkLegData Λ O₂ O₃),
    IsIndependentOperatorObjectV2 Λ O₁ →
    IsIndependentOperatorObjectV2 Λ O₂ →
    IsIndependentOperatorObjectV2 Λ O₃ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) h₁ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₁) g₁ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₃) h₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₂) g₂ →
    IsValidJ6eFixedMarkLegData Λ O₁ O₂ h₁ g₁ old₁ old₂ L₁ →
    IsValidJ6eFixedMarkLegData Λ O₂ O₃ h₂ g₂ old₂ old₃ L₂ →
    ∃ (mM : ℕ)
      (O₁_M : IndependentOperatorTuple (Fin L₁.m))
      (O₂_M : IndependentOperatorTuple (Fin mM))
      (q1 : Fin mM → Fin L₁.n) (q2 : Fin mM → Fin L₂.m)
      (c₁_M : OpPhysicalComparison (Fin L₁.m) (Fin mM))
      (c₂_M : OpPhysicalComparison (Fin mM) (Fin L₂.n))
      (kSM kMM kTM : ℕ)
      (Cs_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSM) (fun _ : MPt => O₁_M)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_M.modDom 0 a))
      (Cm_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kMM) (fun _ : MPt => O₂_M)
        (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂_M.modDom 0 b))
      (Ct_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTM) (fun _ : MPt => L₂.tgtObj)
        (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom 0 c))
      (h1M0 : c₁_M.affHom.base 0 = 0) (h2M0 : c₂_M.affHom.base 0 = 0),
      let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1
      let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
      IsIndependentOperatorObjectV2 Λ O₁_M ∧ IsIndependentOperatorObjectV2 Λ O₂_M ∧
      IsOpFiniteRefinementV2 L₁.srcObj O₁_M id ∧ IsOpFiniteRefinementV2 O₁ O₁_M L₁.srcRef ∧
      IsOpFiniteRefinementV2 L₂.srcObj O₂_M q2 ∧ IsOpFiniteRefinementV2 O₂ O₂_M m2 ∧
      (∀ a b, O₁.OY (L₁.srcRef a) (L₁.srcRef b) ∩ O₁_M.UY a ∩
        (O₁.phiY (L₁.srcRef a) (L₁.srcRef b)) ⁻¹' O₁_M.UY b ⊆ O₁_M.OY a b) ∧
      (∀ b, O₂_M.UOp b ⊆ O₂.OOp (m2 b) (m1 b)) ∧
      j6eRefRootSliceAnchoredTo L₁.srcRef old₁ Cs_M ∧
      j6eRefRootSliceAnchoredTo m2 old₂ Cm_M ∧
      j6eRefRootSliceAnchoredTo L₂.tgtRef old₃ Ct_M ∧
      c₁_M.spin = 1 ∧ c₁_M.affHom.base = L₁.cTo.affHom.base ∧
      (∀ a b, c₁_M.kOp a b = O₂.phiOp (m2 b) (m1 b) ∘ L₁.cTo.kOp a (q1 b)) ∧
      (∀ a1 a2 b1 b2, c₁_M.TOp a1 a2 b1 b2 =
        f1ZProd 0 0 (O₂.phiOp (m2 b1) (m1 b1) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)))
          (f1ZProd 0 0 (O₂.COp (m2 b1) (m1 b1) (m1 b2)) (f1ZAdjoint 0 (O₂.COp (m2 b1) (m2 b2) (m1 b2))))) ∧
      (∀ a b, c₁_M.FMod a b = O₂.tauMod 0 (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b)) ∧
      (∀ a b, Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)))
        (opCompDtgt O₁_M O₂_M c₁_M.affHom a b) (opCompDtgt L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b))) ∧
      IsRootedOpPhysicalComparisonV1 O₁_M O₂_M 1 (fun _ => 1) id id c₁_M Cs_M (h1M0.symm ▸ Cm_M) ∧
      c₂_M.spin = 1 ∧ c₂_M.affHom.base = L₂.cTo.affHom.base ∧
      (∀ b c, c₂_M.kOp b c = L₂.cTo.kOp (q2 b) c) ∧
      (∀ b1 b2 c1 c2, c₂_M.TOp b1 b2 c1 c2 = L₂.cTo.TOp (q2 b1) (q2 b2) c1 c2) ∧
      (∀ b c, c₂_M.FMod b c = L₂.cTo.FMod (q2 b) c) ∧
      (∀ b c q, q ∈ opCompDtgt O₂_M L₂.tgtObj c₂_M.affHom b c →
        q ∈ opCompDtgt L₂.srcObj L₂.tgtObj L₂.cTo.affHom (q2 b) c ∧
        opCompPhaseMap O₂_M c₂_M.affHom b c q = opCompPhaseMap L₂.srcObj L₂.cTo.affHom (q2 b) c q) ∧
      IsRootedOpPhysicalComparisonV1 O₂_M L₂.tgtObj 1 (fun _ => 1) id id c₂_M Cm_M (h2M0.symm ▸ Ct_M)

end ProjectiveTwistorEinsteinGerms.Cards

end