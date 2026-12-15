module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c: Unconditional Rooted Comparison Assembly and Saturated Identity
Comparison (`T_h_4c2c_rooted_comparison_assembly_and_id_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing two
unconditional building blocks for Theorem H.4 (ZERO `h4HasOrder0SymbolLaw` hypothesis):

1. **Unconditional rooted assembly**: any quantized arrow `(h, A, k)`, operator overlap units `TOp`,
   whole-parameter cone local-system isomorphism `hF`, and glued slice module atlas
   `h4HasSliceGluedModuleMapsV1` assemble directly into `IsRootedOpPhysicalComparisonV1`.
2. **Unconditional saturated identity comparison with central-spin distinction**: any finite
   independent operator object `O` admits a saturated finite refinement
   `R : IndependentOperatorTuple (Fin n)` whose identity comparisons `h4IdOpComparison R 1` and
   `h4IdOpComparison R FullSpinGroup.central` both satisfy `IsOpPhysicalComparisonV2` and obey
   `h4GluedSliceWindowSlitMarkComparisonV1` on every rooted identity window of any root atlas `CR`
   on `R`, while
   `¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: unconditional assembly of `IsRootedOpPhysicalComparisonV1` from
`h4HasSliceGluedModuleMapsV1`, and unconditional saturated finite-refinement identity comparison
with central-spin distinction and rooted slit-mark compatibility. -/
def T_h_4c2c_rooted_comparison_assembly_and_id_v1 : Prop :=
  -- (1) Unconditional assembly of IsRootedOpPhysicalComparisonV1 from h4HasSliceGluedModuleMapsV1.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
      {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt},
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
      h4c2cHasOperatorOverlapUnits O1 O2 h k TOp →
      h4HasLocalSkyModuleDataV1 O1 0 →
      h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
      (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        ∀ᶠ x in 𝓝 (0 : MPt),
          O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
          f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
          hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x =
            O2.coneFrame (h.base x)) →
      ∀ M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct,
        let FMod := Classical.choose (Classical.choose_spec M)
        IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi ⟨h, A, k, TOp, FMod⟩ Cs Ct) ∧
  -- (2) Unconditional saturated finite refinement identity comparison with central-spin distinction.
  (∀ (Lam : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
      IsIndependentOperatorObjectV2 Lam O →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
        rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι),
        IsIndependentOperatorObjectV2 Lam R ∧
        IsOpFiniteRefinementV2 O R ref ∧
        IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
        IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
        ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central) ∧
        ∀ {α : Type} [Fintype α] {rt : MPt → Fin n → H3ModQ → Prop}
          (CR : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => R) (fun _ => (0 : MPt)) rt)
          (spin : FullSpinGroup.Spin)
          (W : H4RootedPhysicalSliceWindowV1
            (h := (h4IdOpComparison R spin).affHom)
            (k := (h4IdOpComparison R spin).kOp) CR CR),
          h4GluedSliceWindowSlitMarkComparisonV1 W (h4IdOpComparison R spin).FMod)

end ProjectiveTwistorEinsteinGerms.Cards

end
