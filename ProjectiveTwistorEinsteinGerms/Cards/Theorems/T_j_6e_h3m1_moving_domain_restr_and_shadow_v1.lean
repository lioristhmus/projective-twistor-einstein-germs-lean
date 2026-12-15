module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3m1: Moving `(Vsrc, Vtgt)` Domain Restriction,
Moving Target Germ-Agreement Neighborhood, and Moving Shadow Upgrade
(`T_j_6e_h3m1_moving_domain_restr_and_shadow_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing three reusable moving-basepoint building blocks for S4 H3:

1. **Moving pure `(Vsrc, Vtgt)` restriction**: restricts any moving `IsRootedOpPhysicalComparisonV1`
   on unchanged `(O1, O2)` into open sky-covering `(V1, V2)`, preserving `base, f, fInv, unit,
   shift, spin, kOp, TOp, FMod, Cs, Ct`, `IsRootedOpPhysicalComparisonV1`,
   `CalibratedAffinePhysicalArrowGermEq`, and `OpPhysicalHomEquivV2`.
2. **Moving target germ-agreement neighborhood `W_tgt`**: extracts an open sky-covering
   neighborhood of `O2.Q x2` on which two germ-equivalent moving physical arrows agree on
   `(fInv, unit)`.
3. **Moving shadow upgrade (`j6eUniqueCompIsoWithShadow`)**: upgrades any moving
   `OpPhysicalHomEquivV2` between `IsRootedOpPhysicalComparisonV1` comparisons (arbitrary
   `rho, E, phi, psi, x2, spin`) to `j6eUniqueCompIsoWithShadow`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3m1: moving pure `(Vsrc, Vtgt)` restriction, moving target germ-agreement
neighborhood, and moving `j6eUniqueCompIsoWithShadow` upgrade across all `Lam : ℂ`. -/
def T_j_6e_h3m1_moving_domain_restr_and_shadow_v1 : Prop :=
  -- (1) Moving pure (Vsrc, Vtgt) restriction on unchanged (O1, O2) + OpPhysicalHomEquivV2 preservation.
  ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c.affHom.base 0) rt)
      (V1 : ι → Set P9Pt) (V2 : κ → Set P9Pt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      (∀ i, IsOpen (V1 i) ∧ V1 i ⊆ c.affHom.Vsrc i) →
      (∀ j, IsOpen (V2 j) ∧ V2 j ⊆ c.affHom.Vtgt j) →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
        atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ V1 i) →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (c.affHom.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (c.affHom.base 0) a b z) j ∈ V2 j) →
      ∃ (h' : CalibratedAffineHom ι κ) (hb : h'.base = c.affHom.base),
        h'.f = c.affHom.f ∧ h'.fInv = c.affHom.fInv ∧
        h'.unit = c.affHom.unit ∧ h'.shift = c.affHom.shift ∧
        (∀ i, h'.Vsrc i ⊆ V1 i) ∧ (∀ j, h'.Vtgt j ⊆ V2 j) ∧
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
          (h', c.spin) (c.affHom, c.spin) ∧
        IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi
          { c with affHom := h' } Cs
          ((congrFun hb.symm 0) ▸ Ct)) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 : OpPhysicalComparison ι κ}
      {h1' h2' : CalibratedAffineHom ι κ},
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi c1.affHom c1.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi c2.affHom c2.spin →
      h1'.base = c1.affHom.base → h1'.f = c1.affHom.f → h1'.fInv = c1.affHom.fInv →
      h1'.unit = c1.affHom.unit → h1'.shift = c1.affHom.shift →
      (∀ i, IsOpen (h1'.Vsrc i) ∧ h1'.Vsrc i ⊆ c1.affHom.Vsrc i) →
      (∀ j, IsOpen (h1'.Vtgt j) ∧ h1'.Vtgt j ⊆ c1.affHom.Vtgt j) →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
        atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h1'.Vsrc i) →
      h2'.base = c2.affHom.base → h2'.f = c2.affHom.f → h2'.fInv = c2.affHom.fInv →
      h2'.unit = c2.affHom.unit → h2'.shift = c2.affHom.shift →
      (∀ i, IsOpen (h2'.Vsrc i) ∧ h2'.Vsrc i ⊆ c2.affHom.Vsrc i) →
      (∀ j, IsOpen (h2'.Vtgt j) ∧ h2'.Vtgt j ⊆ c2.affHom.Vtgt j) →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
        atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h2'.Vsrc i) →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 { c1 with affHom := h1' } { c2 with affHom := h2' })) ∧
  -- (2) Moving target germ-agreement neighborhood W_tgt at arbitrary x2.
  (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h1 h2 : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} {x2 : MPt},
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 x2 →
      h1.base 0 = x2 → h2.base 0 = x2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h1.Vsrc i) →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h2.Vsrc i) →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h1.Vtgt j) →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h2.Vtgt j) →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h2.Vtgt h2.fInv
        (O2.Q x2 a b z) (O1.Q 0 a' b' z')) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 →
      ∃ W_tgt : κ → Set P9Pt,
        (∀ j, IsOpen (W_tgt j) ∧ W_tgt j ⊆ h1.Vtgt j ∩ h2.Vtgt j) ∧
        (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ W_tgt j) ∧
        (∀ i j w, w ∈ W_tgt j → AtlasInChart O1.OY (h2.fInv (j, w)) i →
          let y := atlasCoord O1.phiY (h2.fInv (j, w)) i
          y ∈ h1.Vsrc i → y ∈ h2.Vsrc i →
          AtlasInChart O1.OY (h1.fInv (j, w)) i ∧
          atlasCoord O1.phiY (h1.fInv (j, w)) i = y ∧
          h1.unit i j y = h2.unit i j y)) ∧
  -- (3) Moving shadow upgrade: OpPhysicalHomEquivV2 -> j6eUniqueCompIsoWithShadow.
  (∀ {Lam : ℂ} {ι κ αA βA αB βB : Type} [Fintype αA] [Fintype βA] [Fintype αB] [Fintype βB]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {cA cB : OpPhysicalComparison ι κ}
      {rsA rsB : MPt → ι → H3ModQ → Prop} {rtA rtB : MPt → κ → H3ModQ → Prop}
      (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := αA) (fun _ => O1) (fun _ => (0 : MPt)) rsA)
      (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := βA) (fun _ => O2) (fun _ => cA.affHom.base 0) rtA)
      (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := αB) (fun _ => O1) (fun _ => (0 : MPt)) rsB)
      (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := βB) (fun _ => O2) (fun _ => cB.affHom.base 0) rtB),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cA CsA CtA →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cB CsB CtB →
      OpPhysicalHomEquivV2 O1 O2 cA cB →
      j6eUniqueCompIsoWithShadow O1 O2 cA cB)

end ProjectiveTwistorEinsteinGerms.Cards

end
