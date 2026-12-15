module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators

/-- Intrinsic normalization on the original projective root frames applies to
each designated physical comparison chart pair, using its actual quantizer.
The glued maps are represented by the normalized local comparisons and their
analytic inverses on every compatible open conic subwindow. The overlap law
uses the same operator units on a common choice of lifted windows. -/
def T_h_4c2c_fixed_slice_designated_root_gluing_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j)
      (k i j) (opCompPhaseMap O1 h i j)) →
    ContinuousAt h.base 0 →
    (∀ᶠ x in 𝓝 0,
      h4c2c_affineSkyMapAt (opToCalibratedAffine O1) (opToCalibratedAffine O2) h x) →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    h4c2c_chartsCoverSky O1 0 id h.Vsrc →
    h4c2c_chartsCoverSky O2 (h.base 0) id h.Vtgt →
    ∀ (TOp : ι → ι → κ → κ → F1ZSym),
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (k i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2)))) →
    ∀ {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt),
    h4RootSliceStandardAtV1 Cs → h4RootSliceStandardAtV1 Ct →
    (∀ i j q, (q,(1 : ℂ)) ∈ h4ModSrcAtV1 O1 O2 h 0 i j → rs 0 i ![q.1,q.2]) →
    (∀ i j q, (q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j → rt (h.base 0) j ![q.1,q.2]) →
    Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
    Ct.flat (h.base 0) ((false,false),false) f1CalibratedConePt = O2.coneFrame (h.base 0) →
    h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct

end ProjectiveTwistorEinsteinGerms.Cards

end
