module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The forward and inverse module maps of the given glued slit witness
satisfy the sheaf-local module clause of physical comparison on every
compatible pair of conic domains, and their overlap descent uses the same operator units. -/
def T_h_4c2c_actual_slice_sheaf_module_maps_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {Lam : ℂ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt},
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    ∀ M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct,
      let FMod := Classical.choose (Classical.choose_spec M)
      let GMod := Classical.choose (Classical.choose_spec (Classical.choose_spec M))
      (∀ i j,
          (∀ W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_src m1 m2 →
              opModEqOn W_tgt (FMod i j m1) (FMod i j m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_tgt (FMod i j (opModAdd m1 m2))
                (opModAdd (FMod i j m1) (FMod i j m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
              opModEqOn W_tgt (FMod i j (opModSmul c v)) (opModSmul c (FMod i j v))) ∧
            (∀ d v, opModIsAnalytic d W_src v →
              opModIsAnalytic d W_tgt (FMod i j v))) ∧
          (∀ W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
              (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
                opModEqOn W_tgt m1 m2 → opModEqOn W_src (GMod i j m1) (GMod i j m2)) ∧
              (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
                opModEqOn W_src (GMod i j (opModAdd m1 m2)) (opModAdd (GMod i j m1) (GMod i j m2))) ∧
              (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
                opModEqOn W_src (GMod i j (opModSmul c v)) (opModSmul c (GMod i j v))) ∧
              (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (GMod i j v)) ∧
              (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (GMod i j (FMod i j v)) v) ∧
              (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (FMod i j (GMod i j v)) v)) ∧
          (∀ U_src U_tgt W_src W_tgt,
            OpCompModPair O1 O2 h i j W_src W_tgt →
            OpModDomLiftsInto O1 0 i U_src W_src →
            OpModDomLiftsInto O2 (h.base 0) j U_tgt W_tgt →
            U_tgt ⊆ opCompDtgt O1 O2 h i j →
            Set.MapsTo (opCompPhaseMap O1 h i j) U_tgt U_src →
            ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
              opModEqOn W_tgt
                (FMod i j (O1.modAct 0 i P v))
                (O2.modAct (h.base 0) j (k i j P) (FMod i j v)))) ∧
      (∀ i1 i2 j1 j2 W_src W_ov,
          IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
          W_src ⊆ opCompModDsrcV2 O1 O2 h i2 j2 ∩ opModDomOv O1 0 i2 i1 →
          IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
          W_ov ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 →
          (∀ pt' ∈ W_ov,
            ∀ q1 : ℂ × ℂ,
              AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
                (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
                (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
              (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
          ∀ d v, opModIsAnalytic d W_src v →
            opModEqOn W_ov
              (FMod i1 j1 (O1.tauMod 0 i1 i2 v))
              (O2.modAct (h.base 0) j1 (TOp i1 i2 j1 j2) (O2.tauMod (h.base 0) j1 j2 (FMod i2 j2 v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
