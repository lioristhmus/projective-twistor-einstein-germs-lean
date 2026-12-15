module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2c1a: Mid-Bridge Common Refinement Cover and Second-Leg Restriction
(`T_j_6e_h2c1a_mid_cover_and_restr_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) implementing Step 1 of bridged fixed-mark leg composition:

Given two composable valid fixed-mark rooted comparison legs `L₁ : O₁ ↔ O₂` (lifting `h₁, g₁`,
anchored to `old₁, old₂`) and `L₂ : O₂ ↔ O₃` (lifting `h₂, g₂`, anchored to `old₂, old₃`),
constructs:
1. the slight identity refinement `O₁_M` of `L₁.srcObj` (inside `L₁.cTo.affHom.Vsrc` and
   `L₁.srcObj.OOp a a`), together with its `Fin`-indexed anchored root atlas `Cs_M`;
2. the phase-shrunk common refinement `O₂_M` of `L₂.srcObj` (via `q2 : Fin mM → Fin L₂.m`)
   overlapping `L₁.tgtObj` (via `q1 : Fin mM → Fin L₁.n`) with full chart/phase/triple/quadruple
   overlap inclusions, `modPatch` coordinate nonvanishing, and `Fin`-indexed anchored root atlas
   `Cm_M`;
3. the guarded restricted second comparison `c₂_M : O₂_M → L₂.tgtObj` with literal
   `(kOp, TOp, FMod)` from `L₂.cTo`, full `IsRootedOpPhysicalComparisonV1` on `(Cm_M, Ct_M)`,
   and exact `opCompDtgt`/`opCompPhaseMap` restriction inclusions into `L₂.cTo`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2c1a: mid-bridge common refinement `(O₁_M, O₂_M)` with full phase/overlap/nonvanishing
guards and guarded restricted second comparison `c₂_M : O₂_M → L₂.tgtObj` sharing `Cm_M`. -/
def T_j_6e_h2c1a_mid_cover_and_restr_v1 : Prop :=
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
      (h_from1M : CalibratedAffineHom (Fin L₁.m) ι₁)
      (h_to2M : CalibratedAffineHom ι₂ (Fin mM))
      (h_from2M : CalibratedAffineHom (Fin mM) ι₂)
      (h_to_L1tgt : CalibratedAffineHom ι₂ (Fin L₁.n))
      (c₂_M : OpPhysicalComparison (Fin mM) (Fin L₂.n))
      (kSM kMM kTM : ℕ)
      (Cs_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSM) (fun _ : MPt => O₁_M)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_M.modDom 0 a))
      (Cm_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kMM) (fun _ : MPt => O₂_M)
        (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂_M.modDom 0 b))
      (Ct_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTM) (fun _ : MPt => L₂.tgtObj)
        (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom 0 c))
      (h2M0 : c₂_M.affHom.base 0 = 0),
      let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1
      let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
      (IsIndependentOperatorObjectV2 Λ O₁_M ∧ IsIndependentOperatorObjectV2 Λ O₂_M ∧
       IsOpFiniteRefinementV2 L₁.srcObj O₁_M id ∧
       IsOpFiniteRefinementV2 O₁ O₁_M L₁.srcRef ∧
       IsOpFiniteRefinementV2 L₂.srcObj O₂_M q2 ∧
       IsOpFiniteRefinementV2 O₂ O₂_M m2 ∧
       (∀ a b, O₁.OY (L₁.srcRef a) (L₁.srcRef b) ∩ O₁_M.UY a ∩
         (O₁.phiY (L₁.srcRef a) (L₁.srcRef b)) ⁻¹' O₁_M.UY b ⊆ O₁_M.OY a b) ∧
       (∀ a, O₁_M.UY a ⊆ O₁.OY (L₁.srcRef a) (L₁.srcRef a) ∧
         Set.MapsTo (O₁.phiY (L₁.srcRef a) (L₁.srcRef a)) (O₁_M.UY a) (L₁.srcObj.UY a ∩ L₁.cTo.affHom.Vsrc a)) ∧
       (∀ a, O₁_M.UOp a ⊆ O₁.OOp (L₁.srcRef a) (L₁.srcRef a) ∧
         Set.MapsTo (f1ContactSymplect (O₁.phiY (L₁.srcRef a) (L₁.srcRef a)) (O₁.cY (L₁.srcRef a) (L₁.srcRef a)))
           (O₁_M.UOp a) (L₁.srcObj.UOp a)) ∧
       (∀ b, O₂_M.UY b ⊆ O₂.OY (m2 b) (m1 b) ∧
         Set.MapsTo (O₂.phiY (m2 b) (m1 b)) (O₂_M.UY b) (L₁.tgtObj.UY (q1 b))) ∧
       (∀ b, O₂_M.UOp b ⊆ O₂.OOp (m2 b) (m1 b) ∧
         Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)))
           (O₂_M.UOp b) (L₁.tgtObj.UOp (q1 b))) ∧
       (∀ b1 b2,
         Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)))
           (O₂_M.OOp b1 b2) (L₁.tgtObj.OOp (q1 b1) (q1 b2)) ∧
         O₂_M.OOp b1 b2 ⊆ O₂.O3Op (m2 b1) (m1 b1) (m1 b2) ∩ O₂.O3Op (m2 b1) (m2 b2) (m1 b2)) ∧
       (∀ b1 b2 b3,
         Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)))
           (O₂_M.O3Op b1 b2 b3) (L₁.tgtObj.O3Op (q1 b1) (q1 b2) (q1 b3)) ∧
         O₂_M.O3Op b1 b2 b3 ⊆
           O₂.O4Op (m2 b1) (m1 b1) (m1 b2) (m1 b3) ∩
           O₂.O4Op (m2 b1) (m2 b2) (m1 b2) (m1 b3) ∩
           O₂.O4Op (m2 b1) (m2 b2) (m2 b3) (m1 b3)) ∧
       (∀ b, ∀ pt ∈ O₂_M.modDom 0 b,
         ((O₂_M.modPatch b).1 ≠ (L₁.tgtObj.modPatch (q1 b)).1 → pt.1.1 ≠ 0) ∧
         ((O₂_M.modPatch b).2 ≠ (L₁.tgtObj.modPatch (q1 b)).2 → pt.1.2 ≠ 0)) ∧
       (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z v, AtlasInChart O₂_M.OY (O₂_M.Q x a b z) v →
         AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q x a b z) (q1 v))) ∧
      (h_from1M.base = id ∧ h_from1M.Vsrc = O₁_M.UY ∧ h_from1M.f = (fun p => (L₁.srcRef p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine O₁_M) (opToCalibratedAffine O₁) h_from1M ∧
       h_to2M.base = id ∧ h_to2M.Vtgt = O₂_M.UY ∧ h_to2M.fInv = (fun p => (m2 p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂_M) h_to2M ∧
       (∀ a b z j, AtlasInChart O₂.OY (O₂.Q 0 a b z) j → atlasCoord O₂.phiY (O₂.Q 0 a b z) j ∈ h_to2M.Vsrc j) ∧
       h_from2M.base = id ∧ h_from2M.Vsrc = O₂_M.UY ∧ h_from2M.f = (fun p => (m2 p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine O₂_M) (opToCalibratedAffine O₂) h_from2M ∧
       h_to_L1tgt.base = id ∧ h_to_L1tgt.Vtgt = L₁.tgtObj.UY ∧ h_to_L1tgt.fInv = (fun p => (L₁.tgtRef p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine L₁.tgtObj) h_to_L1tgt ∧
       (∀ a b z j, AtlasInChart O₂.OY (O₂.Q 0 a b z) j → atlasCoord O₂.phiY (O₂.Q 0 a b z) j ∈ h_to_L1tgt.Vsrc j)) ∧
      (j6eRefRootSliceAnchoredTo L₁.srcRef old₁ Cs_M ∧
       j6eRefRootSliceAnchoredTo m2 old₂ Cm_M ∧
       j6eRefRootSliceAnchoredTo L₂.tgtRef old₃ Ct_M ∧
       c₂_M.spin = 1 ∧
       c₂_M.affHom.base = L₂.cTo.affHom.base ∧
       (∀ b c, c₂_M.kOp b c = L₂.cTo.kOp (q2 b) c) ∧
       (∀ b1 b2 c1 c2, c₂_M.TOp b1 b2 c1 c2 = L₂.cTo.TOp (q2 b1) (q2 b2) c1 c2) ∧
       (∀ b c, c₂_M.FMod b c = L₂.cTo.FMod (q2 b) c) ∧
       (∀ b c q, q ∈ opCompDtgt O₂_M L₂.tgtObj c₂_M.affHom b c →
         q ∈ opCompDtgt L₂.srcObj L₂.tgtObj L₂.cTo.affHom (q2 b) c ∧
         opCompPhaseMap O₂_M c₂_M.affHom b c q = opCompPhaseMap L₂.srcObj L₂.cTo.affHom (q2 b) c q) ∧
       CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₂_M) (opToCalibratedAffine L₂.tgtObj)
         (c₂_M.affHom, 1)
         (h4CompAffHom (opToCalibratedAffine O₃) (h4CompAffHom (opToCalibratedAffine O₂) h_from2M h₂) L₂.h_to_tgt, 1) ∧
       IsRootedOpPhysicalComparisonV1 O₂_M L₂.tgtObj 1 (fun _ => 1) id id c₂_M Cm_M (h2M0.symm ▸ Ct_M))

end ProjectiveTwistorEinsteinGerms.Cards

end
