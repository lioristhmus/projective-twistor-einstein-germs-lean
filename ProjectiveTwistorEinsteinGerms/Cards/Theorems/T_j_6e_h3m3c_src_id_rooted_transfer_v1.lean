module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3m3c: Source-`id` Rooted Comparison Transfer
(`T_j_6e_h3m3c_src_id_rooted_transfer_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`, zero division by `Λ`) transferring a full
`IsRootedOpPhysicalComparisonV1` along a source-only `id` refinement `(O1_C, O2_C) → (O1_E, O2_C)`
(keeping `kOp`, `TOp`, `FMod`, `spin` literally equal and replacing `affHom` by a Clause-7
restricted arrow `hE` with `O1_E.UY a ⊆ cC.affHom.Vsrc a`), given a reference rooted comparison
`cRef` on `(Cs_fin, Ct_fin)` with `OpPhysicalHomEquivV2 O1_E O2_C cRef { cC with affHom := hE }`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3m3c: source-only `id` refinement transfer of `IsRootedOpPhysicalComparisonV1`
preserving `kOp`, `TOp`, `FMod`, `spin` literally onto shared `Fin`-indexed roots `(Cs_fin, Ct_fin)`. -/
def T_j_6e_h3m3c_src_id_rooted_transfer_v1 : Prop :=
  ∀ {Lam : ℂ} {m n kS kT : ℕ} {γC δC : Type} [Fintype γC] [Fintype δC]
      {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {x2 : MPt}
      {cC cRef : OpPhysicalComparison (Fin m) (Fin n)}
      {hE : CalibratedAffineHom (Fin m) (Fin n)}
      {rSC : MPt → Fin m → H3ModQ → Prop} {rTC : MPt → Fin n → H3ModQ → Prop}
      (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) rSC)
      (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2) rTC)
      (Cs_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_E) (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a))
      (Ct_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => x2)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
      (hC0 : cC.affHom.base 0 = x2) (hE0 : hE.base 0 = x2) (hRef0 : cRef.affHom.base 0 = x2),
      IsIndependentOperatorObjectV2 Lam O1_C →
      IsIndependentOperatorObjectV2 Lam O1_E →
      IsIndependentOperatorObjectV2 Lam O2_C →
      IsOpFiniteRefinementV2 O1_C O1_E id →
      h4HasLocalSkyModuleDataV1 O2_C x2 →
      h4RootSliceStandardAtV1 Cs_fin →
      h4RootSliceStandardAtV1 Ct_fin →
      Cs_fin.flat 0 ((false, false), false) f1CalibratedConePt = O1_E.coneFrame 0 →
      Ct_fin.flat x2 ((false, false), false) f1CalibratedConePt = O2_C.coneFrame x2 →
      IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi cC Cs_C (hC0.symm ▸ Ct_C) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
        rho E phi psi hE cC.spin →
      hE.base = cC.affHom.base →
      (∀ a, O1_E.UY a ⊆ cC.affHom.Vsrc a) →
      (∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a) →
      (∀ b, hE.Vtgt b ⊆ O2_C.UY b ∩ cC.affHom.Vtgt b) →
      (∀ b w, w ∈ hE.Vtgt b →
        AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w))) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q) →
      (∀ a b, hE.unit a b = cC.affHom.unit a b) →
      (∀ a b z i, AtlasInChart O1_E.OY (O1_E.Q 0 a b z) i →
        atlasCoord O1_E.phiY (O1_E.Q 0 a b z) i ∈ hE.Vsrc i) →
      (∀ a b z j, AtlasInChart O2_C.OY (O2_C.Q (hE.base 0) a b z) j →
        atlasCoord O2_C.phiY (O2_C.Q (hE.base 0) a b z) j ∈ hE.Vtgt j) →
      IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi cRef Cs_fin (hRef0.symm ▸ Ct_fin) →
      OpPhysicalHomEquivV2 O1_E O2_C cRef { cC with affHom := hE } →
      IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi
        { cC with affHom := hE } Cs_fin (hE0.symm ▸ Ct_fin)

end ProjectiveTwistorEinsteinGerms.Cards

end
