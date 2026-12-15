module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c: Unconditional Rooted Slit-Mark Overlap Propagation and Strict Scaling
Rejection (`T_h_4c2c_rooted_slit_propagation_and_scaling_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) proving two
unconditional consequences of `IsRootedOpPhysicalComparisonV1` (with ZERO `h4HasOrder0SymbolLaw`
hypothesis):

1. **Universal rooted slit-mark overlap propagation**: any `IsRootedOpPhysicalComparisonV1`
   automatically obeys `h4GluedSliceWindowSlitMarkComparisonV1 R comp.FMod` on EVERY rooted slice
   window `R : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct` (not
   merely the windows in its witness cover), via module overlap descent, intrinsic
   `f1FirstUnitClass` invariance of `H1RootGermV1` (`H1SymbolFiberRel.balance`), and the angular
   root transitions `Cs.angular` / `Ct.angular` canceling the `O1.skyFrame`, `O2.skyFrame`, and
   `h.unit` cocycles.
2. **Strict scaling rejection**: whenever `h4RootSliceStandardAtV1 Ct`, scaling `comp.FMod` by
   any scalar `s ≠ 1` violates `IsRootedOpPhysicalComparisonV1` (regardless of the choice of
   covering rooted windows).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: unconditional overlap propagation of `h4GluedSliceWindowSlitMarkComparisonV1`
to every rooted slice window and strict rejection of nonzero scaling `s ≠ 1` on `comp.FMod`. -/
def T_h_4c2c_rooted_slit_propagation_and_scaling_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt},
    IsIndependentOperatorObjectV2 Lam O1 →
    IsIndependentOperatorObjectV2 Lam O2 →
    h4HasLocalSkyModuleDataV1 O2 (comp.affHom.base 0) →
    IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs Ct →
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct,
      h4GluedSliceWindowSlitMarkComparisonV1 R comp.FMod) ∧
    (h4RootSliceStandardAtV1 Ct →
      ∀ s : ℂ, s ≠ 1 →
        ¬ IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi
            ⟨comp.affHom, comp.spin, comp.kOp, comp.TOp,
              fun i j v => opModSmul s (comp.FMod i j v)⟩ Cs Ct)

end ProjectiveTwistorEinsteinGerms.Cards

end
