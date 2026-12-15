module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2b1: Target Germ-Agreement Neighborhood,
Identity-Unit 2-Isomorphism, `(id, id)` Restriction of Rooted Comparisons & 2-Isomorphisms,
and Shadow Upgrade (`T_j_6e_h2b1_id_restr_and_shadow_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) factoring out the five reusable fixed-mark comparison/restriction
building blocks used by `T_j_6e_h2b_guarded_common_ref_v1` (and downstream S4 helpers):

1. Target germ-agreement neighborhood `W_tgt` for any germ-equivalent fixed-mark
   calibrated-affine comparisons `h1, h2 : O1 → O2` covering `O2.Q 0`.
2. Identity-unit normalized 2-isomorphism `OpNormalizedCompIsoV2 O1 O2 cA cB (fun _ _ => f1ZOne)`
   whenever `cA, cB` share `(kOp, TOp, FMod)` and have germ-equivalent affine comparisons.
3. `(id, id)` restriction of `IsRootedOpPhysicalComparisonV1` along a shrunk refinement
   `(O1_E, O2_E)` of `(O1_C, O2_C)`, transferring slit-mark comparison via `OpPhysicalHomEquivV2`.
4. `(id, id)` restriction of `OpPhysicalHomEquivV2` from `(O1_C, O2_C)` to `(O1_E, O2_E)`.
5. Shadow upgrade: `IsRootedOpPhysicalComparisonV1` for `cA, cB` plus `OpPhysicalHomEquivV2`
   implies `j6eUniqueCompIsoWithShadow O1 O2 cA cB`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2b1: target germ-agreement neighborhood, identity-unit 2-iso, `(id, id)`
restriction of `IsRootedOpPhysicalComparisonV1` and `OpPhysicalHomEquivV2`, and
`j6eUniqueCompIsoWithShadow` upgrade. -/
def T_j_6e_h2b1_id_restr_and_shadow_v1 : Prop :=
  -- (1) Target germ-agreement neighborhood W_tgt.
  (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      ∀ {h1 h2 : CalibratedAffineHom ι κ},
        IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 →
        IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2 →
        (∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ h1.Vtgt j) →
        (∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ h2.Vtgt j) →
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 →
        ∃ W_tgt : κ → Set P9Pt,
          (∀ b, IsOpen (W_tgt b) ∧ W_tgt b ⊆ h1.Vtgt b ∩ h2.Vtgt b) ∧
          (∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ W_tgt j) ∧
          (∀ i j w, w ∈ W_tgt j → AtlasInChart O1.OY (h2.fInv (j, w)) i →
            let y := atlasCoord O1.phiY (h2.fInv (j, w)) i
            y ∈ h1.Vsrc i → y ∈ h2.Vsrc i →
            AtlasInChart O1.OY (h1.fInv (j, w)) i ∧
            atlasCoord O1.phiY (h1.fInv (j, w)) i = y ∧
            h1.unit i j y = h2.unit i j y)) ∧
  -- (2) Identity-unit OpNormalizedCompIsoV2 for comparisons sharing (kOp, TOp, FMod).
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {cA cB : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      cA.affHom.base 0 = 0 → cB.affHom.base 0 = 0 →
      cA.spin = 1 → cB.spin = 1 →
      cB.kOp = cA.kOp → cB.TOp = cA.TOp → cB.FMod = cA.FMod →
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id cA Cs Ct →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) 1 (fun _ => 1) id id cB.affHom 1 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ cB.affHom.Vtgt j) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) cA.affHom cB.affHom →
      OpNormalizedCompIsoV2 O1 O2 cA cB (fun _ _ => f1ZOne)) ∧
  -- (3) (id, id) restriction of IsRootedOpPhysicalComparisonV1 + slit-mark transfer.
  (∀ {Lam : ℂ} {m n kS kT kSE kTE : ℕ}
      {O1_C O1_E : IndependentOperatorTuple (Fin m)}
      {O2_C O2_E : IndependentOperatorTuple (Fin n)}
      {rS : MPt → Fin m → H3ModQ → Prop} {rT : MPt → Fin n → H3ModQ → Prop}
      {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_C) (fun _ => (0 : MPt)) rS}
      {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => (0 : MPt)) rT}
      (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSE) (fun _ => O1_E) (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a))
      (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTE) (fun _ => O2_E) (fun _ => (0 : MPt))
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom 0 b))
      {cC : OpPhysicalComparison (Fin m) (Fin n)}
      {hE : CalibratedAffineHom (Fin m) (Fin n)}
      {cRef : OpPhysicalComparison (Fin m) (Fin n)},
      IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
      IsIndependentOperatorObjectV2 Lam O1_E → IsIndependentOperatorObjectV2 Lam O2_E →
      IsOpFiniteRefinementV2 O1_C O1_E id → IsOpFiniteRefinementV2 O2_C O2_E id →
      ∀ (hC0 : cC.affHom.base 0 = 0) (hE0 : hE.base 0 = 0) (hRef0 : cRef.affHom.base 0 = 0),
      cC.spin = 1 →
      IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id cC Cs_C (hC0.symm ▸ Ct_C) →
      h4RootSliceStandardAtV1 Cs_E → h4RootSliceStandardAtV1 Ct_E →
      Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O1_E.coneFrame 0 →
      Ct_E.flat 0 ((false, false), false) f1CalibratedConePt = O2_E.coneFrame 0 →
      (∀ a, O1_E.UY a ⊆ cC.affHom.Vsrc a) →
      hE.base = cC.affHom.base →
      (∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a) →
      (∀ b, hE.Vtgt b ⊆ O2_E.UY b ∩ cC.affHom.Vtgt b) →
      (∀ b w, w ∈ hE.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w))) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q) →
      (∀ a b, hE.unit a b = cC.affHom.unit a b) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) 1 (fun _ => 1) id id hE 1 →
      (∀ a b z i, AtlasInChart O1_E.OY (O1_E.Q 0 a b z) i → atlasCoord O1_E.phiY (O1_E.Q 0 a b z) i ∈ hE.Vsrc i) →
      (∀ a b z j, AtlasInChart O2_E.OY (O2_E.Q 0 a b z) j → atlasCoord O2_E.phiY (O2_E.Q 0 a b z) j ∈ hE.Vtgt j) →
      IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id cRef Cs_E (hRef0.symm ▸ Ct_E) →
      OpPhysicalHomEquivV2 O1_E O2_E cRef ⟨hE, 1, cC.kOp, cC.TOp, cC.FMod⟩ →
      IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id
        ⟨hE, 1, cC.kOp, cC.TOp, cC.FMod⟩ Cs_E (hE0.symm ▸ Ct_E)) ∧
  -- (4) (id, id) restriction of OpPhysicalHomEquivV2.
  (∀ {Lam : ℂ} {m n kS kT : ℕ}
      {O1_C O1_E : IndependentOperatorTuple (Fin m)}
      {O2_C O2_E : IndependentOperatorTuple (Fin n)}
      {rS : MPt → Fin m → H3ModQ → Prop} {rT : MPt → Fin n → H3ModQ → Prop}
      {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_C) (fun _ => (0 : MPt)) rS}
      {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => (0 : MPt)) rT}
      {c1C c2C c1E c2E : OpPhysicalComparison (Fin m) (Fin n)},
      IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
      IsIndependentOperatorObjectV2 Lam O1_E → IsIndependentOperatorObjectV2 Lam O2_E →
      IsOpFiniteRefinementV2 O1_C O1_E id → IsOpFiniteRefinementV2 O2_C O2_E id →
      ∀ (h1C0 : c1C.affHom.base 0 = 0),
      c1E.affHom.base 0 = 0 → c2E.affHom.base 0 = 0 →
      IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1C Cs_C (h1C0.symm ▸ Ct_C) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) 1 (fun _ => 1) id id c1E.affHom 1 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) 1 (fun _ => 1) id id c2E.affHom 1 →
      c1E.spin = 1 → c2E.spin = 1 →
      c1E.kOp = c1C.kOp → c1E.TOp = c1C.TOp → c1E.FMod = c1C.FMod →
      c2E.kOp = c2C.kOp → c2E.TOp = c2C.TOp → c2E.FMod = c2C.FMod →
      (∀ a b q, q ∈ opCompDtgt O1_E O2_E c1E.affHom a b →
        q ∈ opCompDtgt O1_C O2_C c1C.affHom a b ∧ opCompPhaseMap O1_E c1E.affHom a b q = opCompPhaseMap O1_C c1C.affHom a b q) →
      (∀ a b q, q ∈ opCompDtgt O1_E O2_E c2E.affHom a b →
        q ∈ opCompDtgt O1_C O2_C c2C.affHom a b ∧ opCompPhaseMap O1_E c2E.affHom a b q = opCompPhaseMap O1_C c2C.affHom a b q) →
      (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_E c1E.affHom a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C c1C.affHom a1 a2 b1 b2) →
      (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_E c2E.affHom a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C c2C.affHom a1 a2 b1 b2) →
      (∀ a b Ws Wt, OpCompModPair O1_E O2_E c1E.affHom a b Ws Wt → OpCompModPair O1_C O2_C c1C.affHom a b Ws Wt) →
      (∀ a b Ws Wt, OpCompModPair O1_E O2_E c2E.affHom a b Ws Wt → OpCompModPair O1_C O2_C c2C.affHom a b Ws Wt) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY c1E.affHom.Vsrc c1E.affHom.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1C.affHom.Vsrc c1C.affHom.f p q) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY c2E.affHom.Vsrc c2E.affHom.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2C.affHom.Vsrc c2C.affHom.f p q) →
      (∀ a, c1E.affHom.Vsrc a ⊆ c1C.affHom.Vsrc a) → (∀ b, c1E.affHom.Vtgt b ⊆ c1C.affHom.Vtgt b) →
      (∀ a, c2E.affHom.Vsrc a ⊆ c2C.affHom.Vsrc a) → (∀ b, c2E.affHom.Vtgt b ⊆ c2C.affHom.Vtgt b) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) c1E.affHom c2E.affHom →
      OpPhysicalHomEquivV2 O1_C O2_C c1C c2C →
      OpPhysicalHomEquivV2 O1_E O2_E c1E c2E) ∧
  -- (5) Shadow upgrade to j6eUniqueCompIsoWithShadow.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {cA cB : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rtA rtB : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rtA)
      (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cB.affHom.base 0) rtB),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      cA.affHom.base 0 = 0 → cB.affHom.base 0 = 0 →
      cA.spin = 1 → cB.spin = 1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id cA Cs CtA →
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id cB Cs CtB →
      OpPhysicalHomEquivV2 O1 O2 cA cB →
      j6eUniqueCompIsoWithShadow O1 O2 cA cB)

end ProjectiveTwistorEinsteinGerms.Cards

end
