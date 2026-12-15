module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2c1b1a: Target-Bridged `c₁_M` Operator Layer
(`T_j_6e_h2c1b1a_c1m_op_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) constructing the target-bridged comparison `c₁_M : O₁_M → O₂_M`
at the calibrated-affine and operator levels (Clauses 0–3, phase/chart compatibility,
and `hConjAff` formulas), alongside the mid-bridge refinements and `c₂_M` from `h2c1a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2c1b1a: operator-level construction (Clauses 0–3 + `hConjAff` equations) of the
target-bridged first comparison `c₁_M : O₁_M → O₂_M`, bundled with the mid-bridge refinements
and `c₂_M` from `h2c1a`. -/
def T_j_6e_h2c1b1a_c1m_op_v1 : Prop :=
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
      (_ : c₁_M.affHom.base 0 = 0) (h2M0 : c₂_M.affHom.base 0 = 0),
      let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1
      let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
      -- Group 1: Refinements and domain/chart inclusions
      (IsIndependentOperatorObjectV2 Λ O₁_M ∧ IsIndependentOperatorObjectV2 Λ O₂_M ∧
       IsOpFiniteRefinementV2 L₁.srcObj O₁_M id ∧ IsOpFiniteRefinementV2 O₁ O₁_M L₁.srcRef ∧
       IsOpFiniteRefinementV2 L₂.srcObj O₂_M q2 ∧ IsOpFiniteRefinementV2 O₂ O₂_M m2 ∧
       (∀ a b, O₁.OY (L₁.srcRef a) (L₁.srcRef b) ∩ O₁_M.UY a ∩
         (O₁.phiY (L₁.srcRef a) (L₁.srcRef b)) ⁻¹' O₁_M.UY b ⊆ O₁_M.OY a b) ∧
       (∀ a, O₁_M.UY a ⊆ O₁.OY (L₁.srcRef a) (L₁.srcRef a) ∧
         Set.MapsTo (O₁.phiY (L₁.srcRef a) (L₁.srcRef a)) (O₁_M.UY a)
           (L₁.srcObj.UY a ∩ L₁.cTo.affHom.Vsrc a)) ∧
       (∀ b, O₂_M.UY b ⊆ O₂.OY (m2 b) (m1 b) ∧
         Set.MapsTo (O₂.phiY (m2 b) (m1 b)) (O₂_M.UY b) (L₁.tgtObj.UY (q1 b))) ∧
       (∀ b, O₂_M.UOp b ⊆ O₂.OOp (m2 b) (m1 b) ∧
         Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)))
           (O₂_M.UOp b) (L₁.tgtObj.UOp (q1 b))) ∧
       (∀ b1 b2, Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)))
           (O₂_M.OOp b1 b2) (L₁.tgtObj.OOp (q1 b1) (q1 b2)) ∧
         O₂_M.OOp b1 b2 ⊆ O₂.O3Op (m2 b1) (m1 b1) (m1 b2) ∩ O₂.O3Op (m2 b1) (m2 b2) (m1 b2)) ∧
       (∀ b, ∀ pt ∈ O₂_M.modDom 0 b,
         ((O₂_M.modPatch b).1 ≠ (L₁.tgtObj.modPatch (q1 b)).1 → pt.1.1 ≠ 0) ∧
         ((O₂_M.modPatch b).2 ≠ (L₁.tgtObj.modPatch (q1 b)).2 → pt.1.2 ≠ 0)) ∧
       (∀ a b z u, AtlasInChart O₁_M.OY (O₁_M.Q 0 a b z) u →
         AtlasInChart L₁.srcObj.OY (L₁.srcObj.Q 0 a b z) u) ∧
       (∀ a b z v, AtlasInChart O₂_M.OY (O₂_M.Q 0 a b z) v →
         AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q 0 a b z) (q1 v))) ∧
      -- Group 2: Anchors and c₂_M
      (j6eRefRootSliceAnchoredTo L₁.srcRef old₁ Cs_M ∧
       j6eRefRootSliceAnchoredTo m2 old₂ Cm_M ∧
       j6eRefRootSliceAnchoredTo L₂.tgtRef old₃ Ct_M ∧
       c₂_M.spin = 1 ∧ c₂_M.affHom.base = L₂.cTo.affHom.base ∧
       (∀ b c, c₂_M.kOp b c = L₂.cTo.kOp (q2 b) c) ∧
       (∀ b1 b2 c1 c2, c₂_M.TOp b1 b2 c1 c2 = L₂.cTo.TOp (q2 b1) (q2 b2) c1 c2) ∧
       (∀ b c, c₂_M.FMod b c = L₂.cTo.FMod (q2 b) c) ∧
       (∀ b c q, q ∈ opCompDtgt O₂_M L₂.tgtObj c₂_M.affHom b c →
         q ∈ opCompDtgt L₂.srcObj L₂.tgtObj L₂.cTo.affHom (q2 b) c ∧
         opCompPhaseMap O₂_M c₂_M.affHom b c q = opCompPhaseMap L₂.srcObj L₂.cTo.affHom (q2 b) c q) ∧
       IsRootedOpPhysicalComparisonV1 O₂_M L₂.tgtObj 1 (fun _ => 1) id id c₂_M Cm_M (h2M0.symm ▸ Ct_M)) ∧
      -- Group 3: c₁_M affine, phase, and operator Clauses (0)–(3)
      (c₁_M.spin = 1 ∧ c₁_M.affHom.base = L₁.cTo.affHom.base ∧
       (∀ a b, c₁_M.kOp a b = O₂.phiOp (m2 b) (m1 b) ∘ L₁.cTo.kOp a (q1 b)) ∧
       (∀ a1 a2 b1 b2, c₁_M.TOp a1 a2 b1 b2 =
         f1ZProd 0 0 (O₂.phiOp (m2 b1) (m1 b1) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)))
           (f1ZProd 0 0 (O₂.COp (m2 b1) (m1 b1) (m1 b2)) (f1ZAdjoint 0 (O₂.COp (m2 b1) (m2 b2) (m1 b2))))) ∧
       (∀ a b, c₁_M.FMod a b = O₂.tauMod 0 (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b)) ∧
       IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁_M) (opToCalibratedAffine O₂_M)
         1 (fun _ => 1) id id c₁_M.affHom c₁_M.spin ∧
       (∀ a b z i, AtlasInChart O₁_M.OY (O₁_M.Q 0 a b z) i →
         atlasCoord O₁_M.phiY (O₁_M.Q 0 a b z) i ∈ c₁_M.affHom.Vsrc i) ∧
       (∀ a b z j, AtlasInChart O₂_M.OY (O₂_M.Q (c₁_M.affHom.base 0) a b z) j →
         atlasCoord O₂_M.phiY (O₂_M.Q (c₁_M.affHom.base 0) a b z) j ∈ c₁_M.affHom.Vtgt j ∧
         ∀ t : ℂ, t ≠ 0 →
           f1ContactToPhase (atlasCoord O₂_M.phiY (O₂_M.Q (c₁_M.affHom.base 0) a b z) j) t ∈ O₂_M.UOp j) ∧
       (∀ u v y, y ∈ c₁_M.affHom.Vsrc u → AtlasInChart O₂_M.OY (c₁_M.affHom.f (u, y)) v →
         let y1B := O₁.phiY (L₁.srcRef u) (L₁.srcRef u) y
         AtlasInChart L₁.tgtObj.OY (L₁.cTo.affHom.f (u, y1B)) (q1 v) ∧
         let y2B := atlasCoord L₁.tgtObj.phiY (L₁.cTo.affHom.f (u, y1B)) (q1 v)
         atlasCoord O₂_M.phiY (c₁_M.affHom.f (u, y)) v = O₂.phiY (m1 v) (m2 v) y2B ∧
         c₁_M.affHom.unit u v y =
           O₂.cY (m1 v) (m2 v) y2B * L₁.cTo.affHom.unit u (q1 v) y1B * O₁.cY (L₁.srcRef u) (L₁.srcRef u) y) ∧
       (∀ u v, Set.MapsTo (f1ContactSymplect (O₂.phiY (m2 v) (m1 v)) (O₂.cY (m2 v) (m1 v)))
           (opCompDtgt O₁_M O₂_M c₁_M.affHom u v) (opCompDtgt L₁.srcObj L₁.tgtObj L₁.cTo.affHom u (q1 v)) ∧
         ∀ q ∈ opCompDtgt O₁_M O₂_M c₁_M.affHom u v,
           opCompPhaseMap L₁.srcObj L₁.cTo.affHom u (q1 v)
             (f1ContactSymplect (O₂.phiY (m2 v) (m1 v)) (O₂.cY (m2 v) (m1 v)) q) =
           f1ContactSymplect (O₁.phiY (L₁.srcRef u) (L₁.srcRef u)) (O₁.cY (L₁.srcRef u) (L₁.srcRef u))
             (opCompPhaseMap O₁_M c₁_M.affHom u v q)) ∧
       (∀ a b, f1IsSheafLocalOpMap (O₁_M.UOp a) (opCompDtgt O₁_M O₂_M c₁_M.affHom a b)
         (c₁_M.kOp a b) (opCompPhaseMap O₁_M c₁_M.affHom a b)) ∧
       (∀ a1 a2 b1 b2, g5IsNormalizedUnitary (opCompDov O₁_M O₂_M c₁_M.affHom a1 a2 b1 b2) (c₁_M.TOp a1 a2 b1 b2) ∧
         ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O₁_M.UOp a2 →
           IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDov O₁_M O₂_M c₁_M.affHom a1 a2 b1 b2 →
           Set.MapsTo (fun q => opCompPhaseMap O₁_M c₁_M.affHom a2 b2
             (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q)) Vt Vs →
           ∀ m P, f1ZIsAnalytic m Vs P →
             f1ZEqOn Vt (c₁_M.kOp a1 b1 (O₁_M.phiOp a1 a2 P))
               (g5Ad (c₁_M.TOp a1 a2 b1 b2) m (O₂_M.phiOp b1 b2 (c₁_M.kOp a2 b2 P)))) ∧
       (∀ a1 a2 a3 b1 b2 b3, g5SatisfiesBothAssocDescent (opCompD3 O₁_M O₂_M c₁_M.affHom a1 a2 a3 b1 b2 b3)
         (c₁_M.kOp a1 b1) (O₂_M.phiOp b1 b2) (c₁_M.TOp a1 a2 b1 b2) (c₁_M.TOp a2 a3 b2 b3)
         (c₁_M.TOp a1 a3 b1 b3) (O₂_M.COp b1 b2 b3) (O₁_M.COp a1 a2 a3)))

end ProjectiveTwistorEinsteinGerms.Cards

end
