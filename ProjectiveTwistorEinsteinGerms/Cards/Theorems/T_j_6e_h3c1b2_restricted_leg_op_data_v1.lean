module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# S4 Helper H3c1b2: Operator Data of a Calibrated-Affine Leg Restricted to a Finite Refinement
(`T_j_6e_h3c1b2_restricted_leg_op_data_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`; single public proposition;
`set_option autoImplicit false`). Given a calibrated-affine leg `h_leg : O_s → O_t` with sheaf-local
operator maps `kOp`, transition symbols `TOp` and the cocycle identity, and its restriction `h2_pb`
along a finite refinement `r2 : Q' → O_s` (read on the moving reindexing `h4ReindexPointV1 Q' F`),
the restricted data `k2 u b := kOp (r2 u) b` and `T2 := TOp ∘ r2` satisfy the same domain inclusion,
sheaf-locality, transition and cocycle clauses. Split out of `S_j_6e_h3c1b_recenter_leg_gluing_v1_v1`
to keep each compiled proof within the export limits.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3c1b2: restricted leg operator data on a finite refinement. -/
def T_j_6e_h3c1b2_restricted_leg_op_data_v1 : Prop :=
  ∀ {Λ : ℂ} {m n k : ℕ}
    {O_s : IndependentOperatorTuple (Fin m)} {O_t : IndependentOperatorTuple (Fin n)}
    {Q' : IndependentOperatorTuple (Fin k)} {r2 : Fin k → Fin m}
    {h_leg : CalibratedAffineHom (Fin m) (Fin n)} {h2_pb : CalibratedAffineHom (Fin k) (Fin n)}
    {F : MPt → MPt} {kOp : Fin m → Fin n → F1ZSym → F1ZSym}
    {TOp : Fin m → Fin m → Fin n → Fin n → F1ZSym},
    (IsIndependentOperatorObjectV2 Λ O_s) →
    (IsIndependentOperatorObjectV2 Λ O_t) →
    (IsIndependentOperatorObjectV2 Λ Q') →
    (IsOpFiniteRefinementV2 O_s Q' r2) →
    (IsCalibratedAffineComparison (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg) →
    (∀ b, IsOpen (h2_pb.Vtgt b)) →
    (IsAtlasMapOn O_t.OY O_t.phiY Q'.OY Q'.phiY h2_pb.Vtgt h2_pb.fInv) →
    (∀ p q, AtlasMapsTo O_t.OY O_t.phiY Q'.OY Q'.phiY h2_pb.Vtgt h2_pb.fInv p q →
          AtlasMapsTo Q'.OY Q'.phiY O_t.OY O_t.phiY h2_pb.Vsrc h2_pb.f q p) →
    (h2_pb.Vsrc = Q'.UY) →
    (∀ u y, h2_pb.f (u, y) = h_leg.f (r2 u, y)) →
    (∀ u, Q'.UY u ⊆ h_leg.Vsrc (r2 u)) →
    (∀ b, h2_pb.Vtgt b ⊆ h_leg.Vtgt b) →
    (∀ u b, h2_pb.unit u b = h_leg.unit (r2 u) b) →
    (∀ b w, w ∈ h2_pb.Vtgt b →
          AtlasSame O_s.OY O_s.phiY (h_leg.fInv (b, w)) (r2 (h2_pb.fInv (b, w)).1, (h2_pb.fInv (b, w)).2)) →
    (∀ i j, f1IsSheafLocalOpMap (O_s.UOp i) (opCompDtgt O_s O_t h_leg i j) (kOp i j) (opCompPhaseMap O_s h_leg i j)) →
    (∀ i1 i2 j1 j2,
          let Dov := opCompDov O_s O_t h_leg i1 i2 j1 j2
          f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
          f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
          f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
          ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O_s.UOp i2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
            Set.MapsTo (fun q => opCompPhaseMap O_s h_leg i2 j2 (f1ContactSymplect (O_t.phiY j1 j2) (O_t.cY j1 j2) q)) Vt Vs →
            ∀ m P, f1ZIsAnalytic m Vs P →
              f1ZEqOn Vt (kOp i1 j1 (O_s.phiOp i1 i2 P))
                (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O_t.phiOp j1 j2 (kOp i2 j2 P))) (f1ZAdjoint 0 (TOp i1 i2 j1 j2)))) →
    (∀ i1 i2 i3 j1 j2 j3,
          f1ZEqOn (opCompD3 O_s O_t h_leg i1 i2 i3 j1 j2 j3)
            (f1ZProd 0 0 (f1ZProd 0 0 (TOp i1 i2 j1 j2) (O_t.phiOp j1 j2 (TOp i2 i3 j2 j3))) (O_t.COp j1 j2 j3))
            (f1ZProd 0 0 (kOp i1 j1 (O_s.COp i1 i2 i3)) (TOp i1 i3 j1 j3))) →
    let Q_pb := h4ReindexPointV1 Q' F
      let k2 : Fin k → Fin n → F1ZSym → F1ZSym := fun u b => kOp (r2 u) b
      let T2 : Fin k → Fin k → Fin n → Fin n → F1ZSym := fun u1 u2 b1 b2 => TOp (r2 u1) (r2 u2) b1 b2
      (∀ u b q, q ∈ opCompDtgt Q_pb O_t h2_pb u b →
        q ∈ opCompDtgt O_s O_t h_leg (r2 u) b ∧ opCompPhaseMap Q_pb h2_pb u b q = opCompPhaseMap O_s h_leg (r2 u) b q) ∧
      (∀ u b, f1IsSheafLocalOpMap (Q_pb.UOp u) (opCompDtgt Q_pb O_t h2_pb u b) (k2 u b) (opCompPhaseMap Q_pb h2_pb u b)) ∧
      (∀ u1 u2 b1 b2,
        let Dov := opCompDov Q_pb O_t h2_pb u1 u2 b1 b2
        f1ZIsAnalytic 0 Dov (T2 u1 u2 b1 b2) ∧ f1FirstUnitClass Dov (T2 u1 u2 b1 b2) ∧
        f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T2 u1 u2 b1 b2)) (T2 u1 u2 b1 b2)) f1ZOne ∧
        f1ZEqOn Dov (f1ZProd 0 0 (T2 u1 u2 b1 b2) (f1ZAdjoint 0 (T2 u1 u2 b1 b2))) f1ZOne ∧
        ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ Q_pb.UOp u2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
          Set.MapsTo (fun q => opCompPhaseMap Q_pb h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q)) Vt Vs →
          ∀ m P, f1ZIsAnalytic m Vs P →
            f1ZEqOn Vt (k2 u1 b1 (Q_pb.phiOp u1 u2 P))
              (f1ZProd m 0 (f1ZProd 0 m (T2 u1 u2 b1 b2) (O_t.phiOp b1 b2 (k2 u2 b2 P))) (f1ZAdjoint 0 (T2 u1 u2 b1 b2)))) ∧
      (∀ u1 u2 u3 b1 b2 b3,
        f1ZEqOn (opCompD3 Q_pb O_t h2_pb u1 u2 u3 b1 b2 b3)
          (f1ZProd 0 0 (f1ZProd 0 0 (T2 u1 u2 b1 b2) (O_t.phiOp b1 b2 (T2 u2 u3 b2 b3))) (O_t.COp b1 b2 b3))
          (f1ZProd 0 0 (k2 u1 b1 (Q_pb.COp u1 u2 u3)) (T2 u1 u3 b1 b3)))

end ProjectiveTwistorEinsteinGerms.Cards

end
