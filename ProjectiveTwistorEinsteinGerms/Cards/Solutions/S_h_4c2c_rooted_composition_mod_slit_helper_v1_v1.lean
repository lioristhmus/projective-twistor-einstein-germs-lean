module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_mod_slit_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private lemma h4rc_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h4rc_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧ Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) := hO.2.2.2.2.2.1 i j

private lemma h4rc_ph {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j → f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) k → f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) k → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) l → f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.O4Op i j k l) :=
  hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.1.choose_spec.1)

private lemma h4rc_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h4rc_cal hO).1.1

private lemma h4rc_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY := (h4rc_cal hO).1.2.1.1

private lemma h4rc_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hM, _⟩ := h4rc_mod hO; hM 0 (mem_of_mem_nhds hWn)

private lemma h4rc_modAct_congr {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P1 P2 m1 m2, OpModDomLiftsInto O x i U W → f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 → opModEqOn W (O.modAct x i P1 m1) (O.modAct x i P2 m2) :=
  hM.2.2.2.2.1

private lemma h4rc_modAct_an {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P v, OpModDomLiftsInto O x i U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModIsAnalytic (m + d) W (O.modAct x i P v) :=
  hM.2.2.2.2.2.1

private lemma h4rc_modAct_prod {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m1 m2 d P Q v, OpModDomLiftsInto O x i U W → f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v → opModEqOn W (O.modAct x i (f1ZProd m1 m2 P Q) v) (O.modAct x i P (O.modAct x i Q v)) :=
  hM.2.2.2.2.2.2.2.1

private lemma h4rc_tauMod_an {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i j W_src W_tgt, OpModOvPair O x i j W_src W_tgt → (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (O.tauMod x i j m1) (O.tauMod x i j m2)) ∧ (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (O.tauMod x i j (opModAdd m1 m2)) (opModAdd (O.tauMod x i j m1) (O.tauMod x i j m2))) ∧ (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (O.tauMod x i j (opModSmul c v)) (opModSmul c (O.tauMod x i j v))) ∧ (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (O.tauMod x i j v)) :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_skyFrame_ne {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i, ∀ pt ∈ O.modDom x i, AnalyticAt ℂ (O.skyFrame x i) pt.1 ∧ O.skyFrame x i pt.1 ≠ 0 :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_tgtAt0 {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) :
    h4ModTgtAtV1 O1 O2 h 0 i j = opCompModDtgtV2 O1 O2 h i j := rfl

private lemma h4rc_isOpen_iff {α : Type*} [TopologicalSpace α] {S T : Set α} (hT : IsOpen T) (h : ∀ x, x ∈ S ↔ x ∈ T) : IsOpen S := (Set.ext h).symm ▸ hT

private lemma h4rc_arr_vsrc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := ha.2.2.2.2.1

private lemma h4rc_arr_vtgt {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q (h.base 0) ab1 ab2 z} := ha.2.2.2.2.2.1

private lemma h4rc_arr_f {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f := ha.2.2.2.2.2.2.1

private lemma h4rc_arr_fInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv := ha.2.2.2.2.2.2.2.1

private lemma h4rc_arr_invOfFwd {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q → AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p := ha.2.2.2.2.2.2.2.2.1

private lemma h4rc_arr_fwdOfInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : ∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p → AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q := ha.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_arr_diff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : ∀ i j, DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧ DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} := ha.2.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_arr_unitNe {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 := fun i y j hy hj => (ha.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1

private lemma h4rc_arr_coc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 → AtlasSame C1.O C1.phi (i, y) (i2, y2) → AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 (atlasCoord C2.phi (h.f (i, y)) j) * h.unit i j y ∧ (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 = (C2.c j j2 (atlasCoord C2.phi (h.f (i, y)) j))⁻¹ * h.shift i j y + C2.a j j2 (atlasCoord C2.phi (h.f (i, y)) j) := ha.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4rc_sp_srcOpen {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : IsOpen R.P.source := R.P.spec.2.1

private lemma h4rc_sp_srcSub {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ R.P.source) (h2 : pt.2 ≠ 0) : pt ∈ h4ModSrcAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.1 ⟨h1, h2⟩

private lemma h4rc_sp_tgtSub {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) (h2 : pt.2 ≠ 0) : pt ∈ h4ModTgtAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.2.1 ⟨h1, h2⟩

private lemma h4rc_sp_angCont {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : ContinuousOn R.P.angle (Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) := R.P.spec.2.2.2.2.2.1.continuousOn

private lemma h4rc_sp_angInvCont {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : ContinuousOn R.P.angleInv R.P.source := R.P.spec.2.2.2.2.2.2.1.continuousOn

private lemma h4rc_sp_ang {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ} (hq : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) :
    R.P.angle q ∈ R.P.source ∧ R.P.angleInv (R.P.angle q) = q ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)) := R.P.spec.2.2.2.2.2.2.2.1 q hq

private lemma h4rc_sp_angInv {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ} (hq : q ∈ R.P.source) :
    R.P.angleInv q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius ∧ R.P.angle (R.P.angleInv q) = q := R.P.spec.2.2.2.2.2.2.2.2.1 q hq

private lemma h4rc_ref_cone {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) :
    R.coneLocSys = O.coneLocSys ∧ R.coneFrame = O.coneFrame ∧ (∀ a, R.modDom 0 a ⊆ O.modDom 0 (ref a)) ∧
    (∀ a q, R.skyFrame 0 a q = O.skyFrame 0 (ref a) q) :=
  ⟨hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2⟩

private lemma h4rc_ref_sky {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) :
    ∀ ab1 ab2 z, (∃ a, AtlasInChart R.OY (R.Q 0 ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a) (O.Q 0 ab1 ab2 z)) ∧
      ∀ a, AtlasInChart R.OY (R.Q 0 ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a) (O.Q 0 ab1 ab2 z) ∧ R.tau 0 ab1 ab2 z a = O.tau 0 ab1 ab2 z (ref a) :=
  hRef.2.2.2.2.1.self_of_nhds

private lemma h4rc_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι}
    (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) := ⟨h, rfl⟩

private lemma h4rc_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) :
    p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h4rc_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4rc_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4rc_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4rc_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p p' : ι × P9Pt} {q q' : κ × P9Pt}
    (hp : AtlasSame O1 phi1 p p') (hq : AtlasSame O2 phi2 q q') (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; ⟨p0, h4rc_same_trans hAt1 (h4rc_same_symm hAt1 hp) hpp0, hp0V, h4rc_same_trans hAt2 hfp0q hq⟩

private lemma h4rc_mapsTo_eval {ι κ : Type} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 → AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1) (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; h4rc_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h4rc_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {c : ι → ι → P9Pt → ℂ} (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c) {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy); rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4rc_open_atlasIn {ι κ : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt} {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i)) (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧ ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧ ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j := (h4rc_same_trans hAt' (h4rc_same_symm hAt' (h4rc_in_same_coord hEvIn.self_of_nhds)) (h4rc_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2, (h4rc_same_trans hAt' (h4rc_in_same_coord (hW0sub (hWsub hz).1.1)) (h4rc_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k := (h4rc_same_trans hAt' (h4rc_same_symm hAt' (h4rc_in_same_coord hEv'.self_of_nhds)) (h4rc_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') := (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z := ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k') (g := phi' k' k) hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv', hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)] with w hw' hwO
      exact (h4rc_same_trans hAt' (h4rc_in_same_coord hw') (h4rc_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz => (h4rc_same_trans hAt' (h4rc_in_same_coord (hW0sub (hWsub hz).1.1)) (h4rc_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy; (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩

private lemma h4rc_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_cancel_left₀ (y 2) ht | 3 => mul_div_cancel_left₀ (y 3) ht | 4 => rfl

private lemma h4rc_c2p_smul (y : P9Pt) (t c : ℂ) : f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun | 0 => rfl | 1 => mul_assoc c t (y 2) | 2 => mul_assoc c t (y 3))

private lemma h4rc_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_mul_left (q.2 1) (q.2 0) hc | 3 => mul_div_mul_left (q.2 2) (q.2 0) hc | 4 => rfl

private lemma h4rc_sym_smul (Φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect Φ cF (q.1, c • q.2) = ((f1ContactSymplect Φ cF q).1, c • (f1ContactSymplect Φ cF q).2) := by
  simp only [f1ContactSymplect, h4rc_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (cF (f1PhaseToContact q))⁻¹ c (q.2 0), h4rc_c2p_smul]

private lemma h4rc_opPhase_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) : opCompPhaseMap O1 h i j (q.1, c • q.2) = ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  simp only [opCompPhaseMap, h4rc_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)) c (q.2 0), h4rc_c2p_smul]

private lemma h4rc_p2c_cont : ContinuousOn f1PhaseToContact f1ConicSector :=
  have hf : ∀ k : Fin 3, ContinuousOn (fun q : F1PhasePt => q.1 k) f1ConicSector := fun k => ((continuous_apply k).comp continuous_fst).continuousOn
  have hp : ∀ k : Fin 3, ContinuousOn (fun q : F1PhasePt => q.2 k) f1ConicSector := fun k => ((continuous_apply k).comp continuous_snd).continuousOn
  continuousOn_pi.mpr fun | 0 => hf 0 | 1 => hf 1 | 2 => (hp 1).div (hp 0) fun _ h => h | 3 => (hp 2).div (hp 0) fun _ h => h | 4 => hf 2

private lemma h4rc_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous fun p : P9Pt × ℂ => p.1 0; exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun p : P9Pt × ℂ => p.1 1; exact (continuous_apply 1).comp continuous_fst
    · change Continuous fun p : P9Pt × ℂ => p.1 4; exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous fun p : P9Pt × ℂ => p.2; exact continuous_snd
    · change Continuous fun p : P9Pt × ℂ => p.2 * p.1 2; exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun p : P9Pt × ℂ => p.2 * p.1 3; exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4rc_sym_cont {U : Set P9Pt} {Φ : P9Pt → P9Pt} {cF : P9Pt → ℂ} (hΦ : ContinuousOn Φ U) (hcF : ContinuousOn cF U) (hNe : ∀ y ∈ U, cF y ≠ 0) :
    ContinuousOn (f1ContactSymplect Φ cF) {q ∈ f1ConicSector | f1PhaseToContact q ∈ U} :=
  h4rc_c2p_cont.comp_continuousOn <| ContinuousOn.prodMk (hΦ.comp (h4rc_p2c_cont.mono fun _ h => h.1) fun _ h => h.2)
    (((hcF.comp (h4rc_p2c_cont.mono fun _ h => h.1) fun _ h => h.2).inv₀ fun _ hq => hNe _ hq.2).mul ((continuous_apply 0).comp continuous_snd).continuousOn)

private lemma h4rc_sym_comp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {i j k : ι} {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hij : f1PhaseToContact q ∈ O.OY i j) (hjk : O.phiY i j (f1PhaseToContact q) ∈ O.OY j k) :
    f1ContactSymplect (O.phiY j k) (O.cY j k) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = f1ContactSymplect (O.phiY i k) (O.cY i k) q := by
  have hAt := h4rc_at hO; have hLB := h4rc_lb hO; dsimp only [f1ContactSymplect]
  rw [h4rc_recovers _ (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt hLB hij)) hq), (hAt.2.2.2.2.2.2.1 i j k _ hij hjk).2]
  congr 1; rw [← hLB.2.2 i j k _ hij hjk, mul_inv, mul_assoc]; rfl

private lemma h4rc_sym_id {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {i : ι} {q : F1PhasePt} (hq : q ∈ O.UOp i) : f1ContactSymplect (O.phiY i i) (O.cY i i) q = q := by
  dsimp only [f1ContactSymplect]; rw [((h4rc_at hO).2.2.1 i).2 _ ((h4rc_uop hO i).2 hq), (h4rc_lb hO).2.1 i _ ((h4rc_uop hO i).2 hq), inv_one, one_mul]
  exact Prod.ext (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ ((h4rc_uop hO i).1 hq)])

private lemma h4rc_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by ext a; fin_cases a <;> rfl

private lemma h4rc_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h4rc_cone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) ∧ ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  ⟨(hVo.preimage h4rc_pairC).inter (isOpen_ne.preimage continuous_snd), fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩⟩

private lemma h4rc_p1p1Coord_refl (σ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord σ σ q = q := by
  simp only [p1p1Coord, p1FactorCoord, ite_true]

private lemma h4rc_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩ else Or.inr ⟨he, h1 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩ else Or.inr ⟨he, h2 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩⟩

private lemma h4rc_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1, fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw]) fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw]) fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])⟩

private lemma h4rc_modDomOv_mem {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (h1 : pt ∈ O.modDom 0 i) (h2 : (O.modPatch i).1 ≠ (O.modPatch j).1 → pt.1.1 ≠ 0)
    (h3 : (O.modPatch i).2 ≠ (O.modPatch j).2 → pt.1.2 ≠ 0) (h4 : (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ O.modDom 0 j) :
    pt ∈ opModDomOv O 0 i j := by
  have hMod := h4rc_mod0 hO; have hI := (hMod.2.1 i pt.1 pt.2).mp h1; have hJ := (hMod.2.1 j _ pt.2).mp h4
  have hInJ := (h4rc_same_trans (h4rc_at hO) ((h4rc_cal hO).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4rc_p1p1Same_coord h2 h3)) (h4rc_in_same_coord hJ.2)).1
  exact ⟨h1, h2, h3, hI.2, hInJ, (h4rc_ph hO _ _ pt.1 pt.2 hI.1).2.1 i j hI.2 hInJ, h4⟩

private lemma h4rc_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym} (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc, fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩, fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h4rc_unit_mono {U V : Set F1PhasePt} {T : F1ZSym} (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hT : g5IsNormalizedUnitary U T) :
    g5IsNormalizedUnitary V T :=
  ⟨h4rc_zAn_mono hVo hVc hSub hT.1, ⟨fun d hd q hq => hT.2.1.1 d hd q (hSub hq), fun q hq => hT.2.1.2 q (hSub hq)⟩, fun d q hq => hT.2.2.1 d q (hSub hq), fun d q hq => hT.2.2.2 d q (hSub hq)⟩

private lemma h4rc_sheaf_mono {A A' B B' : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : f1IsSheafLocalOpMap A B φ Φ) : f1IsSheafLocalOpMap A' B' φ Φ :=
  fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => h V1 V2 h1 h2 (h3.trans hA) h4 h5 (h6.trans hB) h7

private lemma h4rc_empty_unit : g5IsNormalizedUnitary ∅ f1ZZero :=
  ⟨⟨fun _ _ _ h => h.elim, isOpen_empty, fun _ h => h.elim, fun _ => ⟨analyticOnNhd_const, fun _ h => h.elim⟩, fun _ _ hK => ⟨0, 1, le_rfl, one_pos, fun _ _ h => (hK h).elim⟩⟩,
   ⟨fun _ _ _ h => h.elim, fun _ h => h.elim⟩, fun _ _ h => h.elim, fun _ _ h => h.elim⟩

private lemma h4rc_localSkyData_at_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4rc_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩; rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h4rc_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩; rcases h4rc_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o) (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o, fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩, fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma h4rc_mod_an_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec} (hSub : W1 ⊆ W2) (hWo : IsOpen W1)
    (hWc : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1) (hm : opModIsAnalytic d W2 m) : opModIsAnalytic d W1 m :=
  ⟨fun d0 hd x hx => hm.1 d0 hd x (hSub hx), hWo.preimage ((((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd),
   fun _ hqt c hc => (hWc _ hqt).2 c hc, fun _ hqt => (hWc _ hqt).1,
   fun r => ⟨(hm.2.2.2.2.1 r).1.mono fun _ hx => hSub hx, fun qt hqt c hc => (hm.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩, fun K hK hKW => hm.2.2.2.2.2 K hK (hKW.trans fun _ hx => hSub hx)⟩

private lemma h4rc_mod_add_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec} (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun d0 hd x hx => by simp only [opModAdd, h1.1 d0 hd x hx, h2.1 d0 hd x hx, add_zero], h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨(h1.2.2.2.2.1 r).1.add (h2.2.2.2.2.1 r).1, fun qt hqt c hc => by
      have ha := (h1.2.2.2.2.1 r).2 qt hqt c hc; have hb := (h2.2.2.2.2.1 r).2 qt hqt c hc
      dsimp only [h3ModPiece, opModToH3Form, opModAdd] at ha hb ⊢; rw [ha, hb, mul_add]⟩, fun K hK hKW => ?_⟩
  rcases h1.2.2.2.2.2 K hK hKW with ⟨M1, A1, hM1, hA1, hB1⟩; rcases h2.2.2.2.2.2 K hK hKW with ⟨M2, A2, hM2, hA2, hB2⟩
  exact ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r qt hqt =>
    ((norm_add_le _ _).trans (add_le_add (hB1 r qt hqt) (hB2 r qt hqt))).trans <| by
      rw [add_mul, add_mul]; exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))⟩

private lemma h4rc_mod_smul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec} (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun d0 hd x hx => by simp only [opModSmul, hv.1 d0 hd x hx, mul_zero], hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1, fun qt hqt c' hc' => by
      have ha := (hv.2.2.2.2.1 r).2 qt hqt c' hc'; dsimp only [h3ModPiece, opModToH3Form, opModSmul] at ha ⊢; rw [ha, mul_left_comm]⟩, fun K hK hKW => ?_⟩
  rcases hv.2.2.2.2.2 K hK hKW with ⟨M, A, hM, hA, hB⟩
  exact ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => by
    have hb := hB r qt hqt; dsimp only [opModToH3Form, opModSmul] at hb ⊢; rw [norm_mul, mul_assoc ‖c‖ M, mul_assoc ‖c‖ (M * A ^ r)]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)⟩

private lemma h4rc_alg_phase_comm {u1 u2 c1 c2 q : ℂ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (h : u2 * c1 = c2 * u1) :
    u2 * (c2⁻¹ * q) = c1⁻¹ * (u1 * q) := by
  apply mul_left_cancel₀ hc1; apply mul_left_cancel₀ hc2
  calc c2 * (c1 * (u2 * (c2⁻¹ * q))) = (c2 * c2⁻¹) * (u2 * c1) * q := by ring
    _ = c2 * u1 * q := by rw [mul_inv_cancel₀ hc2, one_mul, h]
    _ = c2 * (c1 * (c1⁻¹ * (u1 * q))) := by rw [← mul_assoc c1, mul_inv_cancel₀ hc1, one_mul]; ring

private lemma h4rc_comp_phase_comm {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt} (hq : q ∈ O2.OOp j1 j2)
    (hy1 : f1PhaseToContact q ∈ h.Vtgt j1) (hy2 : O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2)
    (hi1 : AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1) (hi2 : AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hV1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1) (hV2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2) :
    opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) := by
  have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hLB1 := h4rc_lb hO1; have hLB2 := h4rc_lb hO2
  let y1' := f1PhaseToContact q; let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1; let y2 := atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 y1')) i2
  have hO12 := (h4rc_oop hO2 j1 j2).1 hq; have hq0 : q.2 0 ≠ 0 := (h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq)
  have hS12 := h4rc_same_trans hAt1 (h4rc_same_symm hAt1 (h4rc_in_same_coord hi1)) (h4rc_same_trans hAt1 ((h4rc_arr_fInv hArr).1 (j1, y1') (j2, O2.phiY j1 j2 y1') hy1 hy2 ⟨hO12, rfl⟩) (h4rc_in_same_coord hi2))
  have hF1 := h4rc_mapsTo_eval hAt2 (h4rc_arr_f hArr).1 hV1 ((h4rc_arr_fwdOfInv hArr) _ _ ⟨(j1, y1'), h4rc_same_refl hAt2 ((hAt2.2.1 j1 j2).2 hO12), hy1, h4rc_in_same_coord hi1⟩)
  have hF2 := h4rc_mapsTo_eval hAt2 (h4rc_arr_f hArr).1 hV2 ((h4rc_arr_fwdOfInv hArr) _ _ ⟨(j2, O2.phiY j1 j2 y1'), h4rc_same_refl hAt2 ((hAt2.2.1 j2 j1).2 (hAt2.2.2.2.2.1 j1 j2 hO12)), hy2, h4rc_in_same_coord hi2⟩)
  have hCoc := ((h4rc_arr_coc hArr) i1 i2 j1 j2 y1 y2 hV1 hV2 hS12 hF1.1 hF2.1).1
  dsimp only [opToCalibratedAffine] at hCoc hF1; rw [show atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' from hF1.2] at hCoc
  have hRec1 := h4rc_recovers (O2.phiY j1 j2 y1') (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 hLB2 hO12)) hq0)
  have hRec2 := h4rc_recovers y1 (mul_ne_zero (h4rc_arr_unitNe hArr i1 y1 j1 hV1 hF1.1) hq0)
  dsimp only [opCompPhaseMap, f1ContactSymplect]; rw [hRec1, hRec2]
  change f1ContactToPhase y2 (h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0)) = f1ContactToPhase (O1.phiY i1 i2 y1) ((O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0))
  rw [hS12.2]; congr 1
  exact h4rc_alg_phase_comm (h4rc_c_ne hAt1 hLB1 hS12.1) (h4rc_c_ne hAt2 hLB2 hO12) hCoc

private lemma h4rc_comp_open_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s) :
    let U := fun i j => {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
    let Dov := fun i1 i2 j1 j2 => {q ∈ opCompDov O1 O2 h i1 i2 j1 j2 | atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1 ∧ atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2}
    let D3 := fun i1 i2 i3 j1 j2 j3 => {q ∈ opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3 | atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1 ∧ atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2 ∧ atlasCoord O1.phiY (h.fInv (j3, O2.phiY j1 j3 (f1PhaseToContact q))) i3 ∈ h.Vsrc i3}
    (∀ i j, IsOpen (U i j) ∧ f1IsConic (U i j) ∧ ContinuousOn (opCompPhaseMap O1 h i j) (U i j)) ∧
    (∀ i1 i2 j1 j2, IsOpen (Dov i1 i2 j1 j2) ∧ f1IsConic (Dov i1 i2 j1 j2) ∧ Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2)) ∧
    (∀ i1 i2 i3 j1 j2 j3, IsOpen (D3 i1 i2 i3 j1 j2 j3) ∧ f1IsConic (D3 i1 i2 i3 j1 j2 j3) ∧
      D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i2 j1 j2 ∧ D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i3 j1 j3 ∧ Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (D3 i1 i2 i3 j1 j2 j3) (Dov i2 i3 j2 j3)) := by
  intro U Dov D3; have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hLB2 := h4rc_lb hO2
  have hU : ∀ i j, IsOpen (U i j) ∧ f1IsConic (U i j) ∧ ContinuousOn (opCompPhaseMap O1 h i j) (U i j) := fun i j => by
    have hA := h4rc_open_atlasIn hAt1 (fun j' => ((h4rc_arr_vtgt hArr).1 j').1) (h4rc_arr_fInv hArr) j i
    let B := {q ∈ O2.UOp j | f1PhaseToContact q ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, f1PhaseToContact q)) i ∧ atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
    have hBo : IsOpen B := h4rc_isOpen_iff ((h4rc_p2c_cont.mono (h4rc_uop hO2 j).1).isOpen_inter_preimage (hO2.1.1 j).1 (hA.2.isOpen_inter_preimage hA.1 ((h4rc_arr_vsrc hArr).1 i).1)) fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨a, ⟨b, c⟩, d⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
    have hCc : ContinuousOn (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) B :=
      (hA.2.mono fun (_ : P9Pt) (hy : _ ∈ {y | y ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y)) i ∧ atlasCoord O1.phiY (h.fInv (j, y)) i ∈ h.Vsrc i}) => ⟨hy.1, hy.2.1⟩).comp (h4rc_p2c_cont.mono fun _ hq => (h4rc_uop hO2 j).1 hq.1) fun _ hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩
    have hCp : ContinuousOn (opCompPhaseMap O1 h i j) B := h4rc_c2p_cont.comp_continuousOn <| ContinuousOn.prodMk hCc
      ((((h4rc_arr_diff hArr) i j).1.continuousOn.comp hCc fun _ hq => ⟨hq.2.2.2, (h4rc_mapsTo_eval hAt2 (h4rc_arr_f hArr).1 hq.2.2.2
        ((h4rc_arr_fwdOfInv hArr) _ _ ⟨(j, f1PhaseToContact _), h4rc_same_refl hAt2 (((h4rc_arr_vtgt hArr).1 j).2 hq.2.1), hq.2.1, h4rc_in_same_coord hq.2.2.1⟩)).1⟩).mul ((continuous_apply 0).comp continuous_snd).continuousOn)
    exact ⟨h4rc_isOpen_iff (hCp.isOpen_inter_preimage hBo (hO1.1.1 i).1) fun _ => ⟨fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨⟨a, b, c, e⟩, d⟩, fun ⟨⟨a, b, c, e⟩, d⟩ => ⟨⟨a, b, c, d⟩, e⟩⟩,
      fun q hq c hc => ⟨⟨(hO2.1.1 j).2 q hq.1.1 c hc, by rw [h4rc_p2c_smul hc]; exact hq.1.2.1, by rw [h4rc_p2c_smul hc]; exact hq.1.2.2.1, by rw [h4rc_opPhase_smul _ _ _ _ hc]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 c hc⟩, by rw [h4rc_p2c_smul hc]; exact hq.2⟩,
      hCp.mono fun _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.2⟩⟩
  have hSymC : ∀ j1 j2, ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := fun j1 j2 =>
    (h4rc_sym_cont (hAt2.2.2.2.1 j1 j2).continuousOn (hLB2.1 j1 j2).continuousOn fun _ hy => h4rc_c_ne hAt2 hLB2 hy).mono fun _ hq => ⟨(h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq), (h4rc_oop hO2 j1 j2).1 hq⟩
  have hDov : ∀ i1 i2 j1 j2, IsOpen (Dov i1 i2 j1 j2) ∧ f1IsConic (Dov i1 i2 j1 j2) ∧ Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2) := fun i1 i2 j1 j2 => by
    have hMap : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2) := fun q hq => by
      have hRec : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) := h4rc_recovers _ (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 hLB2 ((h4rc_oop hO2 j1 j2).1 hq.1.1))) ((h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)))
      exact ⟨⟨(hO2.1.2.1 j2 j1).2.2 ((h4rc_oop hO2 j1 j2).2 hq.1.1), by rw [hRec]; exact hq.1.2.2.1, by rw [hRec]; exact hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.2⟩, by rw [hRec]; exact hq.2.2⟩
    have hEq : Dov i1 i2 j1 j2 = {q ∈ O2.OOp j1 j2 ∩ U i1 j1 | opCompPhaseMap O1 h i1 j1 q ∈ O1.OOp i1 i2} ∩ {q ∈ O2.OOp j1 j2 | f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ U i2 j2} := Set.ext fun q =>
      ⟨fun hq => ⟨⟨⟨hq.1.1, ⟨⟨(hO2.1.2.1 j1 j2).2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 hq.1.2.2.2.2.2.1⟩, hq.2.1⟩⟩, hq.1.2.2.2.2.2.1⟩, hq.1.1, hMap hq⟩,
       fun ⟨⟨⟨hO, hU1⟩, hOp1⟩, _, hU2⟩ => by
         have hY2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) := h4rc_recovers _ (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 hLB2 ((h4rc_oop hO2 j1 j2).1 hO))) ((h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO)))
         exact ⟨⟨hO, hU1.1.2.1, by rw [← hY2]; exact hU2.1.2.1, hU1.1.2.2.1, by rw [← hY2]; exact hU2.1.2.2.1, hOp1, hU2.1.2.2.2⟩, hU1.2, by rw [← hY2]; exact hU2.2⟩⟩
    exact ⟨hEq ▸ (((hU i1 j1).2.2.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2.1.2.1 j1 j2).1.inter (hU i1 j1).1) (hO1.1.2.1 i1 i2).1).inter ((hSymC j1 j2).isOpen_inter_preimage (hO2.1.2.1 j1 j2).1 (hU i2 j2).1),
      fun q hq c hc => by rw [hEq] at hq ⊢; exact ⟨⟨⟨(hO2.1.2.1 j1 j2).2.1 q hq.1.1.1 c hc, (hU i1 j1).2.1 q hq.1.1.2 c hc⟩, by rw [h4rc_opPhase_smul _ _ _ _ hc]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.1.2 c hc⟩, (hO2.1.2.1 j1 j2).2.1 q hq.2.1 c hc, by rw [h4rc_sym_smul _ _ hc]; exact (hU i2 j2).2.1 _ hq.2.2 c hc⟩, hMap⟩
  refine ⟨hU, hDov, fun i1 i2 i3 j1 j2 j3 => ?_⟩
  have hSub12 : D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i2 j1 j2 := fun q hq =>
    ⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.1, (hO1.1.2.2.1 i1 i2 i3).2.2.1 hq.1.2.2.2.2.2.2.2,
      by rw [h4rc_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1.1) hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.1 hq.2.1 hq.2.2.1]; exact (hO1.1.2.1 i2 i3).2.2 (hO1.2.2.2.2.2.2.1 i1 i2 i3 hq.1.2.2.2.2.2.2.2)⟩, hq.2.1, hq.2.2.1⟩
  have hSub13 : D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i3 j1 j3 := fun q hq =>
    ⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.2.1, (hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.1.2.2.2.2.2.2.2,
      by rw [h4rc_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1.1) hq.1.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.2.1 hq.2.1 hq.2.2.2]; exact (hO1.1.2.1 i3 i1).2.2 ((h4rc_oop hO1 i1 i3).2 ((hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.1.2.2.2.2.2.2.2))⟩, hq.2.1, hq.2.2.2⟩
  have hMap23 : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (D3 i1 i2 i3 j1 j2 j3) (Dov i2 i3 j2 j3) := fun q hq => by
    have hO12 := (hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1.1; have hO23 := hO2.2.2.2.2.2.2.1 j1 j2 j3 hq.1.1; have hY12 := (h4rc_oop hO2 j1 j2).1 hO12
    have hY2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) := h4rc_recovers _ (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 hLB2 hY12)) ((h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO12)))
    have hY23m : O2.phiY j1 j2 (f1PhaseToContact q) ∈ O2.OY j2 j3 := hY2 ▸ (h4rc_oop hO2 j2 j3).1 hO23
    have hY23 := (hAt2.2.2.2.2.2.2.1 j1 j2 j3 _ hY12 hY23m).2
    exact ⟨⟨hO23, by rw [hY2]; exact hq.1.2.2.1, by rw [hY2, hY23]; exact hq.1.2.2.2.1, by rw [hY2]; exact hq.1.2.2.2.2.2.1, by rw [hY2, hY23]; exact hq.1.2.2.2.2.2.2.1,
      by rw [h4rc_comp_phase_comm hO1 hO2 hArr hO12 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.1 hq.2.1 hq.2.2.1]; exact hO1.2.2.2.2.2.2.1 i1 i2 i3 hq.1.2.2.2.2.2.2.2,
      by rw [h4rc_sym_comp hO2 ((h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO12)) hY12 hY23m, h4rc_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1.1) hq.1.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.2.1 hq.2.1 hq.2.2.2]; exact (hO1.1.2.1 i3 i1).2.2 ((h4rc_oop hO1 i1 i3).2 ((hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.1.2.2.2.2.2.2.2))⟩,
      by rw [hY2]; exact hq.2.2.1, by rw [hY2, hY23]; exact hq.2.2.2⟩
  have hEq3 : D3 i1 i2 i3 j1 j2 j3 = {q ∈ O2.O3Op j1 j2 j3 ∩ Dov i1 i2 j1 j2 ∩ Dov i1 i3 j1 j3 | opCompPhaseMap O1 h i1 j1 q ∈ O1.O3Op i1 i2 i3} :=
    Set.ext fun q => ⟨fun hq => ⟨⟨⟨hq.1.1, hSub12 hq⟩, hSub13 hq⟩, hq.1.2.2.2.2.2.2.2⟩, fun ⟨⟨⟨h3, h12⟩, h13⟩, hOp3⟩ => ⟨⟨h3, h12.1.2.1, h12.1.2.2.1, h13.1.2.2.1, h12.1.2.2.2.1, h12.1.2.2.2.2.1, h13.1.2.2.2.2.1, hOp3⟩, h12.2.1, h12.2.2, h13.2.2⟩⟩
  exact ⟨hEq3 ▸ ((hU i1 j1).2.2.mono fun _ h => ⟨⟨(hO2.1.2.1 j1 j2).2.2 h.1.2.1.1, h.1.2.1.2.1, h.1.2.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 h.1.2.1.2.2.2.2.2.1⟩, h.1.2.2.1⟩).isOpen_inter_preimage (((hO2.1.2.2.1 j1 j2 j3).1.inter (hDov i1 i2 j1 j2).1).inter (hDov i1 i3 j1 j3).1) (hO1.1.2.2.1 i1 i2 i3).1,
    fun q hq c hc => by rw [hEq3] at hq ⊢; exact ⟨⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.1 q hq.1.1.1 c hc, (hDov i1 i2 j1 j2).2.1 q hq.1.1.2 c hc⟩, (hDov i1 i3 j1 j3).2.1 q hq.1.2 c hc⟩, by rw [h4rc_opPhase_smul _ _ _ _ hc]; exact (hO1.1.2.2.1 i1 i2 i3).2.1 _ hq.2 c hc⟩, hSub12, hSub13, hMap23⟩

private lemma h4rc_modDom_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (h0 : h.base 0 = 0) (i : ι) (j : κ) {q : ℂ × ℂ} {t c : ℂ} (hc : c ≠ 0) :
    ((q, t) ∈ opCompModDtgtV2 O1 O2 h i j → (q, c * t) ∈ opCompModDtgtV2 O1 O2 h i j) ∧ ((q, t) ∈ opCompModDsrcV2 O1 O2 h i j → (q, c * t) ∈ opCompModDsrcV2 O1 O2 h i j) := by
  have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2
  have hDc := ((h4rc_comp_open_conic hO1 hO2 hArr).1 i j).2.1
  have hStep : ∀ q1 q2, (q1, t) ∈ opCompModDsrc O1 O2 h i j → (q2, t) ∈ opCompModDtgt O1 O2 h i j →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) →
      (q1, c * t) ∈ opCompModDsrc O1 O2 h i j ∧ (q2, c * t) ∈ opCompModDtgt O1 O2 h i j := fun q1 q2 hS hT hM => by
    have htne := ((hMod1.1 i).2 (q1, t) hS.1).1; have hU := h4rc_arr_unitNe hArr i _ j hS.2.2.1 hS.2.2.2.1
    have hV1 : atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) i)) j ∈ h.Vtgt j := by have h' := hS.2.2.2.2.2.1; rwa [h4rc_recovers _ (mul_ne_zero (inv_ne_zero hU) htne)] at h'
    have hV2 : atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j ∈ h.Vtgt j := by have h' := hT.2.2.2.1; rwa [h4rc_recovers _ htne] at h'
    refine ⟨⟨((hMod1.1 i).2 (q1, t) hS.1).2 c hc, hS.2.1, hS.2.2.1, hS.2.2.2.1, ?_⟩, ⟨by rw [h0]; exact ((hMod2.1 j).2 (q2, t) (by rw [← h0]; exact hT.1)).2 c hc, hT.2.1, ?_⟩⟩
    · rw [mul_left_comm (h.unit i j _)⁻¹ c t, h4rc_c2p_smul]
      have hEv := h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv hArr).1 hV1 ((h4rc_arr_invOfFwd hArr) _ _ ⟨(i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) i), h4rc_same_refl hAt1 (((h4rc_arr_vsrc hArr).1 i).2 hS.2.2.1), hS.2.2.1, h4rc_in_same_coord hS.2.2.2.1⟩)
      dsimp only [opToCalibratedAffine] at hEv
      exact (hDc _ ⟨hS.2.2.2.2, by rw [h4rc_recovers _ (mul_ne_zero (inv_ne_zero hU) htne)]; rw [show atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) i)) j)) i = atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) i from hEv.2]; exact hS.2.2.1⟩ c hc).1
    · rw [h4rc_c2p_smul]
      have hEv := h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv hArr).1 hV2 ((h4rc_arr_invOfFwd hArr) _ _ (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_in_same_coord hS.2.1) (h4rc_in_same_coord hT.2.1) hM))
      dsimp only [opToCalibratedAffine] at hEv
      exact (hDc _ ⟨hT.2.2, by rw [h4rc_recovers _ htne]; rw [show atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j)) i = atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) i from hEv.2]; exact hS.2.2.1⟩ c hc).1
  exact ⟨fun ⟨hT, q1, hS, hM⟩ => let ⟨hS', hT'⟩ := hStep q1 q hS hT hM; ⟨hT', q1, hS', hM⟩, fun ⟨hS, q2, hT, hM⟩ => let ⟨hS', hT'⟩ := hStep q q2 hS hT hM; ⟨hS', q2, hT', hM⟩⟩

private lemma h4rc_sheaf_comp {U1 U2 U3 : Set F1PhasePt} {Φ1 Φ2 : F1PhasePt → F1PhasePt} {ka kb : F1ZSym → F1ZSym}
    (h2o : IsOpen U2) (h2c : f1IsConic U2) (hM2 : Set.MapsTo Φ2 U3 U2) (hC1 : ContinuousOn Φ1 U2)
    (hH1 : ∀ q ∈ U2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hka : f1IsSheafLocalOpMap U1 U2 ka Φ1) (hkb : f1IsSheafLocalOpMap U2 U3 kb Φ2) : f1IsSheafLocalOpMap U1 U3 (kb ∘ ka) (Φ1 ∘ Φ2) :=
  fun V1 V3 h1o h1c h1s h3o h3c h3s hM =>
    let V2 := U2 ∩ Φ1 ⁻¹' V1
    have h2'o : IsOpen V2 := hC1.isOpen_inter_preimage h2o h1o
    have h2'c : f1IsConic V2 := fun q hq c hc => ⟨h2c q hq.1 c hc, by change Φ1 (q.1, c • q.2) ∈ V1; rw [hH1 q hq.1 c hc]; exact h1c _ hq.2 c hc⟩
    have ha := hka V1 V2 h1o h1c h1s h2'o h2'c Set.inter_subset_left fun _ h => h.2
    have hb := hkb V2 V3 h2'o h2'c Set.inter_subset_left h3o h3c h3s fun q hq => ⟨hM2 (h3s hq), hM hq⟩
    ⟨fun P Q h => hb.1 _ _ (ha.1 P Q h),
     fun d q hq => (hb.1 _ _ ha.2.1 d q hq).trans (hb.2.1 d q hq),
     fun P Q d q hq => (hb.1 _ _ (ha.2.2.1 P Q) d q hq).trans (hb.2.2.1 _ _ d q hq),
     fun c P d q hq => (hb.1 _ _ (ha.2.2.2.1 c P) d q hq).trans (hb.2.2.2.1 c _ d q hq),
     fun m P hP => let h1 := ha.2.2.2.2.1 m P hP; let h2 := hb.2.2.2.2.1 m _ h1.1; ⟨h2.1, fun q hq => (h2.2 q hq).trans (h1.2 (Φ2 q) ⟨hM2 (h3s hq), hM hq⟩)⟩,
     fun m n P Q hP hQ d q hq => (hb.1 _ _ (ha.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans (hb.2.2.2.2.2.1 m n _ _ (ha.2.2.2.2.1 m P hP).1 (ha.2.2.2.2.1 n Q hQ).1 d q hq),
     fun m P hP d q hq => (hb.1 _ _ (ha.2.2.2.2.2.2 m P hP) d q hq).trans (hb.2.2.2.2.2.2 m _ (ha.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma h4rc_skyUniq {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {s t : Bool} {q1 q2 : ℂ × ℂ} (h : AtlasSame O.OY O.phiY (O.Q 0 s t q1) (O.Q 0 s t q2)) : q1 = q2 := by
  have hr := h4rc_p1p1Same_eq_coord ((h4rc_cal hO).1.2.2.2.self_of_nhds.2.1.1 s t q1 s t q2 h); rw [hr.2.2, h4rc_p1p1Coord_refl]

private lemma h4rc_singleSlice_read_rep {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (C.V a))
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (L : OpModDomLiftsInto O x i U W) (hW : p ∈ W) (v : H1SymbolSection W) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp (Quot.mk _ ⟨U, W, L, hW, v⟩) =
    h1GermAngularReadV1 (C.line a) x hx p hp (Quot.mk _ ⟨U, W, hi ▸ L, hW, v⟩) := by subst hi; rfl

private lemma h4rc_singleSlice_read_rep_symm {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (C.V a))
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (L : OpModDomLiftsInto O x (C.index a) U W) (hW : p ∈ W) (v : H1SymbolSection W) :
    h1GermAngularReadV1 (C.line a) x hx p hp (Quot.mk _ ⟨U, W, L, hW, v⟩) =
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp (Quot.mk _ ⟨U, W, hi ▸ L, hW, v⟩) := by subst hi; rfl

private lemma h4rc_transp_atlas {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    {x0 y0 : MPt} (hxy : x0 = y0) (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => y0) r) :
    let C' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r := hxy.symm ▸ C
    C'.index = C.index ∧ C'.X = C.X ∧ C'.V = C.V ∧ C'.flat x0 = C.flat y0 ∧
    (h4RootSliceStandardAtV1 C → h4RootSliceStandardAtV1 C') ∧
    (∀ a (hx : x0 ∈ C'.X a) (hy : y0 ∈ C.X a) {i} (hi' : C'.index a = i) (hi : C.index a = i) p (hp' : p ∈ h1SymbolCone (C'.V a)) (hp : p ∈ h1SymbolCone (C.V a))
      U W (L' : OpModDomLiftsInto O x0 i U W) (L : OpModDomLiftsInto O y0 i U W) (hW : p ∈ W) (v : H1SymbolSection W),
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 C' hx hi') x0 (Set.mem_singleton _) p hp' (Quot.mk _ ⟨U, W, L', hW, v⟩) =
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hy hi) y0 (Set.mem_singleton _) p hp (Quot.mk _ ⟨U, W, L, hW, v⟩)) := by
  subst hxy; exact ⟨rfl, rfl, rfl, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

private lemma h4rc_same_index_read {Lam : ℂ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    (hO : IsIndependentOperatorObjectV2 Lam O) (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r)
    {a1 a2 : α} (ha1 : (0 : MPt) ∈ C.X a1) (ha2 : (0 : MPt) ∈ C.X a2) {i : ι} (hi1 : C.index a1 = i) (hi2 : C.index a2 = i)
    {V : Set H3ModQ} (hV1 : V ⊆ C.V a1) (hV2 : V ⊆ C.V a2) {U : Set F1PhasePt} (L : OpModDomLiftsInto O 0 i U (h1SymbolCone V))
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone V) (v : H1SymbolSection (h1SymbolCone V)) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C ha1 hi1) 0 (Set.mem_singleton _) p ⟨hV1 hp.1, hp.2⟩ (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, v⟩) =
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C ha2 hi2) 0 (Set.mem_singleton _) p ⟨hV2 hp.1, hp.2⟩ (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, v⟩) := by
  subst hi1
  have hL1 := h4rc_singleSlice_read_rep C ha1 rfl p ⟨hV1 hp.1, hp.2⟩ U (h1SymbolCone V) L hp v
  have hL2 := h4rc_singleSlice_read_rep C ha2 hi2 p ⟨hV2 hp.1, hp.2⟩ U (h1SymbolCone V) L hp v
  rw [hL1, hL2]
  have hMod := h4rc_mod0 hO; rcases h4rc_mod hO with ⟨Wm, hWmn, _, _, _, _, hRT, _⟩
  have hOv : OpModOvPair O 0 (C.index a1) (C.index a1) (h1SymbolCone V) (h1SymbolCone V) := ⟨L.2.2.2.1, L.2.2.2.2.1,
    fun pt hpt => h4rc_modDomOv_mem hO (L.2.2.2.2.2.1 hpt) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (by rw [h4rc_p1p1Coord_refl]; exact L.2.2.2.2.2.1 hpt),
    L.2.2.2.1, L.2.2.2.2.1, fun pt hpt => h4rc_modDomOv_mem hO (L.2.2.2.2.2.1 hpt) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (by rw [h4rc_p1p1Coord_refl]; exact L.2.2.2.2.2.1 hpt),
    fun pt hpt => by rw [h4rc_p1p1Coord_refl]; exact hpt⟩
  have hTauAn := (h4rc_tauMod_an hMod (C.index a1) (C.index a1) _ _ hOv).2.2.2 0 v.val v.property
  have hTauEq := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.index a1) _ 0 v.val hOv v.property
  have hGeq : (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, v⟩ : H1RootGermV1 O 0 (C.index a1) p) = Quot.mk _ ⟨U, h1SymbolCone V, L, hp, ⟨O.tauMod 0 (C.index a1) (C.index a1) v.val, hTauAn⟩⟩ :=
    Quot.sound ⟨U, h1SymbolCone V, L, hp, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, v, ⟨O.tauMod 0 _ _ v.val, hTauAn⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree fun _ _ h => (hTauEq _ _ h).symm)⟩
  have hTauAn2 : opModIsAnalytic 0 (h1SymbolCone V) (O.tauMod 0 (C.index a1) (C.index a2) v.val) := by rw [hi2]; exact hTauAn
  have hAng := C.angular a1 a2 0 ha1 ha2 U U (h1SymbolCone V) (h1SymbolCone V) (by rw [hi2]; exact hOv) L (hi2 ▸ L)
    (fun _ h => ⟨hV1 h.1, h.2⟩) (fun _ h => ⟨hV2 h.1, h.2⟩) p p (by rw [hi2, h4rc_p1p1Coord_refl]) hp hp ⟨hV1 hp.1, hp.2⟩ ⟨hV2 hp.1, hp.2⟩ v hTauAn2
  have hRt1 : O.rootTrans (C.index a1) (C.index a2) 0 (O.modPatch (C.index a1)).1 (O.modPatch (C.index a1)).2 p.1 = 1 := by
    rw [hi2]; exact (hRT (C.index a1) (O.modPatch (C.index a1)).1 (O.modPatch (C.index a1)).2 0 (mem_of_mem_nhds hWmn) p.1 ((hMod.2.1 _ p.1 p.2).mp (L.2.2.2.2.2.1 hp)).2).1
  have hGeq2 : (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, ⟨O.tauMod 0 (C.index a1) (C.index a1) v.val, hTauAn⟩⟩ : H1RootGermV1 O 0 (C.index a1) p) = Quot.mk _ ⟨U, h1SymbolCone V, L, hp, ⟨O.tauMod 0 (C.index a1) (C.index a2) v.val, hTauAn2⟩⟩ :=
    Quot.sound ⟨U, h1SymbolCone V, L, hp, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, ⟨O.tauMod 0 _ _ v.val, hTauAn⟩, ⟨O.tauMod 0 _ _ v.val, hTauAn2⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree fun _ _ _ => by dsimp only; rw [hi2])⟩
  rw [hGeq, hGeq2, hAng, hRt1, one_mul]

private lemma h4rc_germ_restrict {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L1 : OpModDomLiftsInto O x i U1 W1) (L2 : OpModDomLiftsInto O x i U2 W2) (hp1 : p ∈ W1) (hp2 : p ∈ W2) (hW : W2 ⊆ W1)
    (v1 : H1SymbolSection W1) (v2 : H1SymbolSection W2) (hEq : opModEqOn W2 v1.val v2.val) :
    (Quot.mk _ ⟨U1, W1, L1, hp1, v1⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U2, W2, L2, hp2, v2⟩ :=
  have hLi : OpModDomLiftsInto O x i (U1 ∩ U2) W2 := ⟨L1.1.inter L2.1, fun q hq c hc => ⟨L1.2.1 q hq.1 c hc, L2.2.1 q hq.2 c hc⟩, Set.inter_subset_left.trans L1.2.2.1,
    L2.2.2.2.1, L2.2.2.2.2.1, L2.2.2.2.2.2.1, fun pt hpt => ⟨(L2.2.2.2.2.2.2 pt hpt).1, (L1.2.2.2.2.2.2 pt (hW hpt)).2, (L2.2.2.2.2.2.2 pt hpt).2⟩⟩
  Quot.sound ⟨U1 ∩ U2, W2, hLi, hp2, Set.inter_subset_left, Set.inter_subset_right, hW, Set.Subset.rfl, v2, v2, hEq, fun _ _ _ => rfl, rfl⟩

private lemma h4rc_win_bi {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (h0 : h.base 0 = 0)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ} (hq : q ∈ R.window) :
    ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
      IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧ Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
      Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
      OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs) ∧ OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt) := by
  have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2
  let Vt := R.window; let Vs := {z ∈ R.P.source ∩ Cs.V R.s | R.P.angleInv z ∈ Vt}
  have hVto : IsOpen Vt := Metric.isOpen_ball
  have hVso : IsOpen Vs := h4rc_isOpen_iff (((h4rc_sp_angInvCont R).isOpen_inter_preimage (h4rc_sp_srcOpen R) hVto).inter (Cs.open_angle R.s)) fun _ => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  refine ⟨Vs, Vt, O1.UOp R.P.i, O2.UOp R.P.j, hVso, hVto, ⟨⟨(h4rc_sp_ang R (R.in_parent hq)).1, R.in_source hq⟩, by rw [(h4rc_sp_ang R (R.in_parent hq)).2.1]; exact hq⟩,
    hq, fun _ h => h.1, Set.Subset.rfl, fun u hu => ⟨⟨(h4rc_sp_ang R (R.in_parent hu)).1, R.in_source hu⟩, by rw [(h4rc_sp_ang R (R.in_parent hu)).2.1]; exact hu⟩, fun _ hz => hz.2,
    ⟨(hO1.1.1 R.P.i).1, (hO1.1.1 R.P.i).2, Set.Subset.rfl, (h4rc_cone_open hVso).1, (h4rc_cone_open hVso).2, fun pt hpt => (h4rc_sp_srcSub R hpt.1.1.1 hpt.2).1.1,
      fun pt hpt => ⟨((hMod1.2.1 R.P.i pt.1 pt.2).mp (h4rc_sp_srcSub R hpt.1.1.1 hpt.2).1.1).2, hMod1.2.2.1 R.P.i pt (h4rc_sp_srcSub R hpt.1.1.1 hpt.2).1.1⟩⟩,
    ⟨(hO2.1.1 R.P.j).1, (hO2.1.1 R.P.j).2, Set.Subset.rfl, (h4rc_cone_open hVto).1, (h4rc_cone_open hVto).2, fun pt hpt => (h4rc_sp_tgtSub R (R.in_parent hpt.1) hpt.2).1.1,
      fun pt hpt => by rw [h0]; have hm := (h4rc_sp_tgtSub R (R.in_parent hpt.1) hpt.2).1.1; rw [h0] at hm; exact ⟨((hMod2.2.1 R.P.j pt.1 pt.2).mp hm).2, hMod2.2.2.1 R.P.j pt hm⟩⟩⟩

private lemma h4rc_mapUniq_src {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {q1 q1' q2 : ℂ × ℂ}
    (hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2))
    (hB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1') (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    q1 = q1' := by
  have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2
  rcases (h4rc_arr_invOfFwd hArr) _ _ hA with ⟨p2, hS2, hp2V, hI1⟩; rcases (h4rc_arr_invOfFwd hArr) _ _ hB with ⟨p2', hS2', hp2V', hI2⟩
  exact h4rc_skyUniq hO1 (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 hI1) (h4rc_same_trans hAt1 ((h4rc_arr_fInv hArr).1 p2 p2' hp2V hp2V' (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hS2) hS2')) hI2))

private lemma h4rc_mapUniq_tgt {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {q1 q2 q2' : ℂ × ℂ}
    (hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2))
    (hB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2')) :
    q2 = q2' := by
  have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2
  rcases hA with ⟨p1, hS1, hp1V, hF1⟩; rcases hB with ⟨p1', hS1', hp1V', hF2⟩
  exact h4rc_skyUniq hO2 (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hF1) (h4rc_same_trans hAt2 ((h4rc_arr_f hArr).1 p1 p1' hp1V hp1V' (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 hS1) hS1')) hF2))

private lemma h4rc_lift_ref {Lam : ℂ} {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hRef : IsOpFiniteRefinementV2 O R ref) {a : κ} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto R 0 a U W) : OpModDomLiftsInto O 0 (ref a) U W :=
  ⟨hL.1, hL.2.1, hL.2.2.1.trans (hRef.1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1.trans ((h4rc_ref_cone hRef).2.2.1 a),
   fun pt hpt => by
     have hS := h4rc_same_symm (h4rc_at hO) (((h4rc_ref_sky hRef) _ _ _).2 a (hL.2.2.2.2.2.2 pt hpt).1).1
     rw [(hRef.1 a).1] at hS
     exact ⟨hS.1, by rw [show atlasCoord O.phiY (O.Q 0 (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) (ref a) = atlasCoord R.phiY (R.Q 0 (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a from hS.2, ← (hRef.1 a).1]; exact (hL.2.2.2.2.2.2 pt hpt).2⟩⟩

private lemma h4rc_tgt1_of_tgt {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (h0 : h.base 0 = 0) {i : ι} {j : κ} {q : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hD : (q, t) ∈ opCompModDtgtV2 O1 O2 h i j) : (q, 1) ∈ h4ModTgtAtV1 O1 O2 h 0 i j := by
  rw [h4rc_tgtAt0, ← inv_mul_cancel₀ ht]; exact (h4rc_modDom_conic hO1 hO2 hArr h0 i j (inv_ne_zero ht)).1 hD

private lemma h4rc_tgt1_of_src {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (h0 : h.base 0 = 0) {i : ι} {j : κ} {q1 q2 : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hD : (q1, t) ∈ opCompModDsrcV2 O1 O2 h i j)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    (q2, 1) ∈ h4ModTgtAtV1 O1 O2 h 0 i j := by
  rw [h4rc_tgtAt0]
  have h1 : (q1, 1) ∈ opCompModDsrcV2 O1 O2 h i j := by rw [← inv_mul_cancel₀ ht]; exact (h4rc_modDom_conic hO1 hO2 hArr h0 i j (inv_ne_zero ht)).2 hD
  rcases h1.2 with ⟨q', hq', hM'⟩
  have hM0 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) := by rw [h0]; exact hM
  rw [h0] at hM'; have hqeq := h4rc_mapUniq_tgt hO1 hO2 hArr hM hM'; subst hqeq
  exact ⟨hq', q1, h1.1, hM0⟩

private lemma h4rc_win_angle_eq {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (h0 : h.base 0 = 0) (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {i : ι} {j : κ} (hi : R.P.i = i) (hj : R.P.j = j) {q1 q2 : ℂ × ℂ} (hq : (![q2.1, q2.2] : H3ModQ) ∈ R.window)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    (R.P.angle ![q2.1, q2.2] 0, R.P.angle ![q2.1, q2.2] 1) = q1 ∧ R.P.angle ![q2.1, q2.2] = ![q1.1, q1.2] := by
  subst hi; subst hj
  have hM1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 (R.P.angle ![q2.1, q2.2] 0, R.P.angle ![q2.1, q2.2] 1)) (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 q2) :=
    (h4rc_sp_ang R (R.in_parent hq)).2.2
  rw [h0] at hM1; have heq := h4rc_mapUniq_src hO1 hO2 hArr hM1 hM
  exact ⟨heq, funext fun | 0 => congrArg Prod.fst heq | 1 => congrArg Prod.snd heq⟩

private lemma h4rc_win_pair {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {i : ι} {j : κ} (hi : R.P.i = i) (hj : R.P.j = j)
    {Bs Bt : Set H3ModQ} (hBso : IsOpen Bs) (hBto : IsOpen Bt)
    (hBsSub : Bs ⊆ R.P.source) (hBtSub : Bt ⊆ R.window) (hAng : Set.MapsTo R.P.angle Bt Bs) :
    OpCompModPair O1 O2 h i j (h1SymbolCone Bs) (h1SymbolCone Bt) := by
  subst hi; subst hj
  exact ⟨(h4rc_cone_open hBso).1, (h4rc_cone_open hBso).2, fun pt hpt => h4rc_sp_srcSub R (hBsSub hpt.1) hpt.2,
    (h4rc_cone_open hBto).1, (h4rc_cone_open hBto).2, fun pt hpt => h4rc_sp_tgtSub R (R.in_parent (hBtSub hpt.1)) hpt.2,
    fun pt hpt => ⟨(R.P.angle ![pt.1.1, pt.1.2] 0, R.P.angle ![pt.1.1, pt.1.2] 1), ⟨by rw [h4rc_fin2_eta]; exact hAng hpt.1, hpt.2⟩,
      (h4rc_sp_ang R (R.in_parent (hBtSub hpt.1))).2.2⟩⟩

private lemma h4rc_ov_transp {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i1 i2 i1' i2' : ι} {W2 W1 : Set ((ℂ × ℂ) × ℂ)}
    (hx : x = 0) (h1 : i1 = i1') (h2 : i2 = i2') (hOv : OpModOvPair O x i1 i2 W2 W1) : OpModOvPair O 0 i1' i2' W2 W1 := by
  subst hx; subst h1; subst h2; exact hOv

private lemma h4rc_lift_transp {ι : Type} {O : IndependentOperatorTuple ι} {x x' : MPt} {i i' : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hx : x = x') (hi : i = i') (L : OpModDomLiftsInto O x i U W) : OpModDomLiftsInto O x' i' U W := by
  subst hx; subst hi; exact L

private lemma h4rc_lift_uop_transp {ι : Type} {O : IndependentOperatorTuple ι} {x x' : MPt} {i i' : ι} {W : Set ((ℂ × ℂ) × ℂ)}
    (hx : x = x') (hi : i = i') (L : OpModDomLiftsInto O x i (O.UOp i) W) : OpModDomLiftsInto O x' i' (O.UOp i') W := by
  subst hx; subst hi; exact L

private lemma h4rc_dov_of_ov {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} (h0 : h.base 0 = 0) {i1 i2 : ι} {j1 j2 : κ} {Ws1 Ws2 Wt1 Wt2 : Set ((ℂ × ℂ) × ℂ)}
    (hPr1 : OpCompModPair O1 O2 h i1 j1 Ws1 Wt1) (hPr2 : OpCompModPair O1 O2 h i2 j2 Ws2 Wt2)
    (hOv : OpModOvPair O2 0 j1 j2 Wt2 Wt1)
    (hLift : ∀ pt ∈ Wt1, f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1) pt.2 ∈ opCompDov O1 O2 h i1 i2 j1 j2) :
    Wt1 ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 := fun pt hpt =>
  let hOv1 := hOv.2.2.2.2.2.1 hpt; let hP2 := hPr2.2.2.2.2.2.1 (hOv.2.2.2.2.2.2 pt hpt)
  ⟨⟨(hPr1.2.2.2.2.2.1 hpt).1, hOv1.2.1, hOv1.2.2.1, by rw [h0]; exact hOv1.2.2.2.2.1, hP2.1, by rw [h0]; exact hLift pt hpt⟩, hPr1.2.2.2.2.2.1 hpt, hP2⟩

private lemma h4rc_m5_step {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h0 : c.affHom.base 0 = 0) (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct)
    {i1 i2 : ι} {j1 j2 : κ} (hi1 : R1.P.i = i1) (hj1 : R1.P.j = j1)
    {Bs1 Bs2 Bt1 : Set H3ModQ} {Wt2 : Set ((ℂ × ℂ) × ℂ)}
    (hBs2o : IsOpen Bs2) (hBt1o : IsOpen Bt1) (hBt1sub : Bt1 ⊆ R1.window) (hA1m : Set.MapsTo R1.P.angle Bt1 Bs1)
    (hOvS : OpModOvPair O1 0 i1 i2 (h1SymbolCone Bs2) (h1SymbolCone Bs1))
    (hPr12 : OpCompModPair O1 O2 c.affHom i2 j2 (h1SymbolCone Bs2) Wt2)
    (hDov : h1SymbolCone Bt1 ⊆ opCompModDovV2 O1 O2 c.affHom i1 i2 j1 j2)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Bs2) v) :
    opModEqOn (h1SymbolCone Bt1) (c.FMod i1 j1 (O1.tauMod 0 i1 i2 v)) (O2.modAct 0 j1 (c.TOp i1 i2 j1 j2) (O2.tauMod 0 j1 j2 (c.FMod i2 j2 v))) := by
  subst hi1; subst hj1
  have hRes := hc.2.2.2.2.2.2.2.2.1 R1.P.i i2 R1.P.j j2 (h1SymbolCone Bs2) (h1SymbolCone Bt1)
    (h4rc_cone_open hBs2o) (fun _ h => ⟨hPr12.2.2.1 h, hOvS.2.2.1 h⟩) (h4rc_cone_open hBt1o) hDov
    (fun pt' hpt' q1 hM1' => by
      rw [h0] at hM1'
      have hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle ![pt'.1.1, pt'.1.2] 0, R1.P.angle ![pt'.1.1, pt'.1.2] 1)) (O2.Q (c.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 pt'.1) :=
        (h4rc_sp_ang R1 (R1.in_parent (hBt1sub hpt'.1))).2.2
      rw [h0] at hA; have hq1eq := h4rc_mapUniq_src hO1 hO2 hc.1 hM1' hA; subst hq1eq
      exact hOvS.2.2.2.2.2.2 ((R1.P.angle ![pt'.1.1, pt'.1.2] 0, R1.P.angle ![pt'.1.1, pt'.1.2] 1), pt'.2) ⟨by rw [h4rc_fin2_eta]; exact hA1m hpt'.1, hpt'.2⟩)
    d v hv
  rw [h0] at hRes; exact hRes

private lemma h4rc_comp_mod4
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h1Act : ∀ a, O1'.modAct 0 a = O1.modAct 0 (p1 a)) (h3Act : ∀ b, O3'.modAct 0 b = O3.modAct 0 (p3 b))
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (hg0 : g.base 0 = 0)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (hc2 : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (hP1 : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 c1.affHom 0 i j → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) C1 (h10.symm ▸ C2), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hP2 : ∀ j k q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O2 O3 c2.affHom 0 j k → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) C2 (h20.symm ▸ C3), P.P.i = j ∧ P.P.j = k ∧ P.center = ![q.1, q.2])
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)))
    (hModStep : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2))
    (hModSrcStep : ∀ a b pt1, pt1 ∈ opCompModDsrcV2 O1' O3' g a b → ∃ q2 q3 : ℂ × ℂ, (q3, pt1.2) ∈ opCompModDtgtV2 O1' O3' g a b ∧
      AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt1.1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) ∧
      (q2, pt1.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 pt1.1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3)) :
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    ∀ a b, (∀ W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (F3 a b m1) (F3 a b m2)) ∧ (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (F3 a b (opModAdd m1 m2)) (opModAdd (F3 a b m1) (F3 a b m2))) ∧ (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (F3 a b (opModSmul c v)) (opModSmul c (F3 a b v))) ∧ (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F3 a b v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ W_src W_tgt, OpCompModBiPair O1' O3' g a b W_src W_tgt → (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 → opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧ (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 → opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧ (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v → opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧ (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧ (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (F3 a b v)) v) ∧ (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (F3 a b (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → OpModDomLiftsInto O1' 0 a U_src W_src → OpModDomLiftsInto O3' (g.base 0) b U_tgt W_tgt → U_tgt ⊆ opCompDtgt O1' O3' g a b → Set.MapsTo (opCompPhaseMap O1' g a b) U_tgt U_src → ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v → opModEqOn W_tgt (F3 a b (O1'.modAct 0 a P v)) (O3'.modAct (g.base 0) b (k3 a b P) (F3 a b v))) := by
  intro F3 k3 a b
  have h1Arr := hc1.1; have h2Arr := hc2.1; have hc1k := hc1.2.2.2.2.1; have hc1M4 := hc1.2.2.2.2.2.2.2.1; have hc2M4 := hc2.2.2.2.2.2.2.2.1
  have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2
  have hMkWm : ∀ W_src W_tgt : Set ((ℂ × ℂ) × ℂ), OpCompModPair O1' O3' g a b W_src W_tgt →
      ∃ W_m : Set ((ℂ × ℂ) × ℂ), OpCompModPair O1 O2 c1.affHom (p1 a) (mid b) W_src W_m ∧ OpCompModPair O2 O3 c2.affHom (mid b) (p3 b) W_m W_tgt ∧
      (OpCompModBiPair O1' O3' g a b W_src W_tgt → OpCompModBiPair O1 O2 c1.affHom (p1 a) (mid b) W_src W_m ∧ OpCompModBiPair O2 O3 c2.affHom (mid b) (p3 b) W_m W_tgt) := fun W_src W_tgt hPr => by
    let i := p1 a; let j := mid b; let k := p3 b
    let W_m : Set ((ℂ × ℂ) × ℂ) := {pt2 ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDsrcV2 O2 O3 c2.affHom j k |
      (∃ q1, (q1, pt2.2) ∈ W_src ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 pt2.1)) ∧
      (∃ q3, (q3, pt2.2) ∈ W_tgt ∧ AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 pt2.1) (O3.Q 0 (O3.modPatch k).1 (O3.modPatch k).2 q3))}
    have hWmo : IsOpen W_m := isOpen_iff_mem_nhds.mpr fun ⟨q2, t⟩ ⟨⟨hD1, hD2⟩, ⟨q1, hq1, hM1'⟩, ⟨q3, hq3, hM2'⟩⟩ => by
      have htne : t ≠ 0 := (hPr.2.2.2.2.1 (q3, t) hq3).1
      rcases hP1 i j q2 (h4rc_tgt1_of_tgt hO1 hO2 h1Arr h10 htne hD1) with ⟨R1, hR1i, hR1j, hR1c⟩
      rcases hP2 j k q3 (h4rc_tgt1_of_src hO2 hO3 h2Arr h20 htne hD2 hM2') with ⟨R2, hR2i, hR2j, hR2c⟩
      have hq2W : (![q2.1, q2.2] : H3ModQ) ∈ R1.window := by rw [← hR1c]; exact Metric.mem_ball_self R1.positive_radius
      have hq3W : (![q3.1, q3.2] : H3ModQ) ∈ R2.window := by rw [← hR2c]; exact Metric.mem_ball_self R2.positive_radius
      have hq2B := R1.in_parent hq2W; have hq3B := R2.in_parent hq3W
      have hAng1 := (h4rc_win_angle_eq hO1 hO2 h1Arr h10 R1 hR1i hR1j hq2W hM1').1
      have hAng2 := (h4rc_win_angle_eq hO2 hO3 h2Arr h20 R2 hR2i hR2j hq3W hM2').2
      have hq2S : (![q2.1, q2.2] : H3ModQ) ∈ R2.P.source := by rw [← hAng2]; exact (h4rc_sp_ang R2 hq3B).1
      have hInv2 : (R2.P.angleInv ![q2.1, q2.2] 0, R2.P.angleInv ![q2.1, q2.2] 1) = q3 := by rw [← hAng2, (h4rc_sp_ang R2 hq3B).2.1]; rfl
      have hO1n : IsOpen {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ Metric.ball ![R1.P.center.1, R1.P.center.2] R1.P.radius ∧ p.2 ≠ 0 ∧ ((R1.P.angle ![p.1.1, p.1.2] 0, R1.P.angle ![p.1.1, p.1.2] 1), p.2) ∈ W_src} :=
        have hC1 : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => ((R1.P.angle ![p.1.1, p.1.2] 0, R1.P.angle ![p.1.1, p.1.2] 1), p.2)) {p | (![p.1.1, p.1.2] : H3ModQ) ∈ Metric.ball ![R1.P.center.1, R1.P.center.2] R1.P.radius ∧ p.2 ≠ 0} :=
          (((continuous_apply 0).continuousOn.comp ((h4rc_sp_angCont R1).comp h4rc_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _).prodMk ((continuous_apply 1).continuousOn.comp ((h4rc_sp_angCont R1).comp h4rc_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _)).prodMk continuous_snd.continuousOn
        h4rc_isOpen_iff (hC1.isOpen_inter_preimage ((Metric.isOpen_ball.preimage h4rc_pairC).inter (isOpen_ne.preimage continuous_snd)) hPr.1) fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
      have hO2n : IsOpen {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ R2.P.source ∧ p.2 ≠ 0 ∧ ((R2.P.angleInv ![p.1.1, p.1.2] 0, R2.P.angleInv ![p.1.1, p.1.2] 1), p.2) ∈ W_tgt} :=
        have hC2 : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => ((R2.P.angleInv ![p.1.1, p.1.2] 0, R2.P.angleInv ![p.1.1, p.1.2] 1), p.2)) {p | (![p.1.1, p.1.2] : H3ModQ) ∈ R2.P.source ∧ p.2 ≠ 0} :=
          (((continuous_apply 0).continuousOn.comp ((h4rc_sp_angInvCont R2).comp h4rc_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _).prodMk ((continuous_apply 1).continuousOn.comp ((h4rc_sp_angInvCont R2).comp h4rc_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _)).prodMk continuous_snd.continuousOn
        h4rc_isOpen_iff (hC2.isOpen_inter_preimage (((h4rc_sp_srcOpen R2).preimage h4rc_pairC).inter (isOpen_ne.preimage continuous_snd)) hPr.2.2.2.1) fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
      refine Filter.mem_of_superset ((hO1n.inter hO2n).mem_nhds ⟨⟨hq2B, htne, by rwa [hAng1]⟩, ⟨hq2S, htne, by rwa [hInv2]⟩⟩) fun p ⟨⟨hp1, hpne, hpSrc⟩, ⟨hp2, _, hpTgt⟩⟩ =>
        ⟨⟨by rw [← hR1i, ← hR1j]; exact h4rc_sp_tgtSub R1 hp1 hpne, by rw [← hR2i, ← hR2j]; exact h4rc_sp_srcSub R2 hp2 hpne⟩,
         ⟨_, hpSrc, by rw [← hR1i, ← hR1j, congrArg (fun x => O2.Q x (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 p.1) h10.symm]; exact (h4rc_sp_ang R1 hp1).2.2⟩,
         ⟨_, hpTgt, by have h2 := h4rc_sp_angInv R2 hp2; rw [← hR2i, ← hR2j, congrArg (fun x => O3.Q x (O3.modPatch R2.P.j).1 (O3.modPatch R2.P.j).2 _) h20.symm, congrArg (fun q => O2.Q 0 (O2.modPatch R2.P.i).1 (O2.modPatch R2.P.i).2 q) (show p.1 = (R2.P.angle (R2.P.angleInv ![p.1.1, p.1.2]) 0, R2.P.angle (R2.P.angleInv ![p.1.1, p.1.2]) 1) by rw [h2.2]; rfl)]; exact (h4rc_sp_ang R2 h2.1).2.2⟩⟩
    have hWmc : ∀ pt ∈ W_m, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_m := fun pt ⟨⟨h1, h2⟩, ⟨q1, hq1, hM1'⟩, ⟨q3, hq3, hM2'⟩⟩ =>
      ⟨(hPr.2.1 _ hq1).1, fun c hc => ⟨⟨(h4rc_modDom_conic hO1 hO2 h1Arr h10 i j hc).1 h1, (h4rc_modDom_conic hO2 hO3 h2Arr h20 j k hc).2 h2⟩, ⟨q1, (hPr.2.1 _ hq1).2 c hc, hM1'⟩, ⟨q3, (hPr.2.2.2.2.1 _ hq3).2 c hc, hM2'⟩⟩⟩
    have hPr1 : OpCompModPair O1 O2 c1.affHom i j W_src W_m := ⟨hPr.1, hPr.2.1, fun pt hpt => by rcases hModSrcStep a b pt (hPr.2.2.1 hpt) with ⟨q2, _, _, _, hD, hM1', _⟩; rcases hD.1.2 with ⟨q1', hq1', hM1''⟩; rw [h10] at hM1''; have := h4rc_mapUniq_src hO1 hO2 h1Arr hM1' hM1''; subst this; exact ⟨hq1', q2, hD.1.1, by rw [h10]; exact hM1'⟩,
      hWmo, hWmc, fun _ h => h.1.1, fun pt2 hpt2 => let ⟨q1, hq1, hM1'⟩ := hpt2.2.1; ⟨q1, hq1, by rw [h10]; exact hM1'⟩⟩
    have hPr2 : OpCompModPair O2 O3 c2.affHom j k W_m W_tgt := ⟨hWmo, hWmc, fun _ h => h.1.2, hPr.2.2.2.1, hPr.2.2.2.2.1,
      fun pt3 hpt3 => by rcases hModStep a b pt3 (hPr.2.2.2.2.2.1 hpt3) with ⟨q2, hD, hM2', _⟩; rcases hD.2.2 with ⟨q3', hq3', hM2''⟩; rw [h20] at hM2''; have := h4rc_mapUniq_tgt hO2 hO3 h2Arr hM2' hM2''; subst this; exact ⟨hq3', q2, hD.2.1, by rw [h20]; exact hM2'⟩,
      fun pt3 hpt3 => by rcases hModStep a b pt3 (hPr.2.2.2.2.2.1 hpt3) with ⟨q2, hD, hM2', hF1⟩; rcases hPr.2.2.2.2.2.2 pt3 hpt3 with ⟨q1, hq1, hMg⟩; rw [hg0] at hMg; exact ⟨q2, ⟨hD, ⟨q1, hq1, hF1 q1 hMg⟩, ⟨pt3.1, hpt3, hM2'⟩⟩, by rw [h20]; exact hM2'⟩⟩
    exact ⟨W_m, hPr1, hPr2, fun hBi => ⟨⟨hPr1, fun pt1 hpt1 => by rcases hBi.2 pt1 hpt1 with ⟨q3, hq3, hMg⟩; rw [hg0] at hMg; rcases hModStep a b (q3, pt1.2) (hPr.2.2.2.2.2.1 hq3) with ⟨q2, hD, hM2', hF1⟩; exact ⟨q2, ⟨hD, ⟨pt1.1, hpt1, hF1 pt1.1 hMg⟩, ⟨q3, hq3, hM2'⟩⟩, by rw [h10]; exact hF1 pt1.1 hMg⟩⟩,
      ⟨hPr2, fun pt2 hpt2 => let ⟨q3, hq3, hM2'⟩ := hpt2.2.2; ⟨q3, hq3, by rw [h20]; exact hM2'⟩⟩⟩⟩
  rcases (hc1M4 (p1 a) (mid b)).2.1 with ⟨inv1, hI1⟩; rcases (hc2M4 (mid b) (p3 b)).2.1 with ⟨inv2, hI2⟩
  refine ⟨fun W_src W_tgt hPr => by
    rcases hMkWm W_src W_tgt hPr with ⟨W_m, h1, h2, _⟩; have hA1 := (hc1M4 (p1 a) (mid b)).1 W_src W_m h1; have hA2 := (hc2M4 (mid b) (p3 b)).1 W_m W_tgt h2
    exact ⟨fun d m1 m2 h1m h2m heq => hA2.1 d _ _ (hA1.2.2.2 d m1 h1m) (hA1.2.2.2 d m2 h2m) (hA1.1 d m1 m2 h1m h2m heq),
      fun d m1 m2 h1m h2m d' pt hpt => (hA2.1 d _ _ (hA1.2.2.2 d _ (h4rc_mod_add_an h1m h2m)) (h4rc_mod_add_an (hA1.2.2.2 d m1 h1m) (hA1.2.2.2 d m2 h2m)) (hA1.2.1 d m1 m2 h1m h2m) d' pt hpt).trans (hA2.2.1 d _ _ (hA1.2.2.2 d m1 h1m) (hA1.2.2.2 d m2 h2m) d' pt hpt),
      fun d c v hv d' pt hpt => (hA2.1 d _ _ (hA1.2.2.2 d _ (h4rc_mod_smul_an hv)) (h4rc_mod_smul_an (hA1.2.2.2 d v hv)) (hA1.2.2.1 d c v hv) d' pt hpt).trans (hA2.2.2.1 d c _ (hA1.2.2.2 d v hv) d' pt hpt),
      fun d v hv => hA2.2.2.2 d _ (hA1.2.2.2 d v hv)⟩,
    ⟨inv1 ∘ inv2, fun W_src W_tgt hBi => by
      rcases hMkWm W_src W_tgt hBi.1 with ⟨W_m, _, _, hB⟩; rcases hB hBi with ⟨hB1, hB2⟩
      have h1 := hI1 W_src W_m hB1; have h2 := hI2 W_m W_tgt hB2; have hA1 := (hc1M4 (p1 a) (mid b)).1 W_src W_m hB1.1; have hA2 := (hc2M4 (mid b) (p3 b)).1 W_m W_tgt hB2.1
      exact ⟨fun d m1 m2 h1m h2m heq => h1.1 d _ _ (h2.2.2.2.1 d m1 h1m) (h2.2.2.2.1 d m2 h2m) (h2.1 d m1 m2 h1m h2m heq),
        fun d m1 m2 h1m h2m d' pt hpt => (h1.1 d _ _ (h2.2.2.2.1 d _ (h4rc_mod_add_an h1m h2m)) (h4rc_mod_add_an (h2.2.2.2.1 d m1 h1m) (h2.2.2.2.1 d m2 h2m)) (h2.2.1 d m1 m2 h1m h2m) d' pt hpt).trans (h1.2.1 d _ _ (h2.2.2.2.1 d m1 h1m) (h2.2.2.2.1 d m2 h2m) d' pt hpt),
        fun d c v hv d' pt hpt => (h1.1 d _ _ (h2.2.2.2.1 d _ (h4rc_mod_smul_an hv)) (h4rc_mod_smul_an (h2.2.2.2.1 d v hv)) (h2.2.2.1 d c v hv) d' pt hpt).trans (h1.2.2.1 d c _ (h2.2.2.2.1 d v hv) d' pt hpt),
        fun d v hv => h1.2.2.2.1 d _ (h2.2.2.2.1 d v hv),
        fun d v hv d' pt hpt => (h1.1 d _ _ (h2.2.2.2.1 d _ (hA2.2.2.2 d _ (hA1.2.2.2 d v hv))) (hA1.2.2.2 d v hv) (h2.2.2.2.2.1 d _ (hA1.2.2.2 d v hv)) d' pt hpt).trans (h1.2.2.2.2.1 d v hv d' pt hpt),
        fun d v hv d' pt hpt => (hA2.1 d _ _ (hA1.2.2.2 d _ (h1.2.2.2.1 d _ (h2.2.2.2.1 d v hv))) (h2.2.2.2.1 d v hv) (h1.2.2.2.2.2 d _ (h2.2.2.2.1 d v hv)) d' pt hpt).trans (h2.2.2.2.2.2 d v hv d' pt hpt)⟩⟩,
    fun U_src U_tgt W_src W_tgt hPr hLs hLt hUsub hUmap m d P v hP hv => by
      rcases hMkWm W_src W_tgt hPr with ⟨W_m, h1, h2, _⟩
      let U_m : Set F1PhasePt := {q ∈ opCompDtgt O1 O2 c1.affHom (p1 a) (mid b) | opCompPhaseMap O1 c1.affHom (p1 a) (mid b) q ∈ U_src ∧ atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact q)) (p1 a) ∈ c1.affHom.Vsrc (p1 a)}
      have hOc1 := (h4rc_comp_open_conic hO1 hO2 h1Arr).1 (p1 a) (mid b)
      have hUmo : IsOpen U_m := h4rc_isOpen_iff (hOc1.2.2.isOpen_inter_preimage hOc1.1 hLs.1) fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
      have hUmc : f1IsConic U_m := fun q hq c hc => ⟨(hOc1.2.1 q ⟨hq.1, hq.2.2⟩ c hc).1, by rw [h4rc_opPhase_smul _ _ _ _ hc]; exact hLs.2.1 _ hq.2.1 c hc, (hOc1.2.1 q ⟨hq.1, hq.2.2⟩ c hc).2⟩
      have hLs1 := h4rc_lift_ref hO1 hRef1 hLs; have hLt3 := h4rc_lift_ref hO3 hRef3 (h4rc_lift_transp hg0 rfl hLt)
      have hLm : OpModDomLiftsInto O2 0 (mid b) U_m W_m := ⟨hUmo, hUmc, fun _ h => h.1.1, h1.2.2.2.1, h1.2.2.2.2.1, fun _ h => by have h' := (h1.2.2.2.2.2.1 h).1.1; rwa [h10] at h', fun pt2 hpt2 => by
        have hDt := (h1.2.2.2.2.2.1 hpt2).1; rcases h1.2.2.2.2.2.2 pt2 hpt2 with ⟨q1, hq1, hM1'⟩; have hq1D := (h1.2.2.1 hq1).1
        dsimp only [opCompModDtgt] at hDt; rw [h10] at hDt hM1'
        have hY1 : atlasCoord O1.phiY (c1.affHom.fInv (mid b, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 pt2.1) (mid b))) (p1 a) = atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) :=
          (h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv h1Arr).1 (by have h' := hDt.2.2.2.1; rwa [h4rc_recovers _ (h1.2.2.2.2.1 pt2 hpt2).1] at h') ((h4rc_arr_invOfFwd h1Arr) _ _ (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_in_same_coord hq1D.2.1) (h4rc_in_same_coord hDt.2.1) hM1'))).2
        have hU1 := h4rc_arr_unitNe h1Arr _ _ _ hq1D.2.2.1 hq1D.2.2.2.1
        exact ⟨hDt.2.1, hDt.2.2, by dsimp only [opCompPhaseMap]; rw [h4rc_recovers _ (h1.2.2.2.2.1 pt2 hpt2).1, hY1]; exact (hLs1.2.2.2.2.2.2 (q1, c1.affHom.unit (p1 a) (mid b) _ * pt2.2) ((hLs1.2.2.2.2.1 _ hq1).2 _ hU1)).2, by rw [h4rc_recovers _ (h1.2.2.2.2.1 pt2 hpt2).1, hY1]; exact hq1D.2.2.1⟩⟩
      have hT2m : Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) U_tgt U_m := fun q hq => ⟨(hDtgt a b).2.1 (hUsub hq), by rw [← (hDtgt a b).2.2.1 q (hUsub hq)]; exact hUmap hq, (hDtgt a b).2.2.2 q (hUsub hq)⟩
      have hP1a : f1ZIsAnalytic m U_m (c1.kOp (p1 a) (mid b) P) := ((hc1k (p1 a) (mid b) U_src U_m hLs.1 hLs.2.1 hLs1.2.2.1 hUmo hUmc (fun _ h => h.1) (fun _ h => h.2.1)).2.2.2.2.1 m P hP).1
      have hS1 := (hc1M4 (p1 a) (mid b)).2.2 U_src U_m W_src W_m h1 hLs1 (h4rc_lift_transp h10.symm rfl hLm) (fun _ h => h.1) (fun _ h => h.2.1) m d P v hP hv
      have hS2 := (hc2M4 (mid b) (p3 b)).2.2 U_m U_tgt W_m W_tgt h2 hLm (h4rc_lift_transp h20.symm rfl hLt3) (hUsub.trans (hDtgt a b).1) hT2m m d _ _ hP1a (((hc1M4 (p1 a) (mid b)).1 W_src W_m h1).2.2.2 d v hv)
      rw [h10] at hS1; rw [h20] at hS2
      have hA1 := (hc1M4 (p1 a) (mid b)).1 W_src W_m h1; have hA2 := (hc2M4 (mid b) (p3 b)).1 W_m W_tgt h2
      have hM1an' := h4rc_modAct_an hMod1 (p1 a) U_src W_src m d P v hLs1 hP hv
      have hM2an := h4rc_modAct_an hMod2 (mid b) U_m W_m m d _ _ hLm hP1a (hA1.2.2.2 d v hv)
      intro d' pt hpt; rw [h1Act, hg0, h3Act]
      exact (hA2.1 (m + d) _ _ (hA1.2.2.2 _ _ hM1an') hM2an hS1 d' pt hpt).trans (hS2 d' pt hpt)⟩

private lemma h4rc_comp_mod5
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h1Tau : ∀ a1 a2, O1'.tauMod 0 a1 a2 = O1.tauMod 0 (p1 a1) (p1 a2))
    (h3Act : ∀ b, O3'.modAct 0 b = O3.modAct 0 (p3 b)) (h3Tau : ∀ b1 b2, O3'.tauMod 0 b1 b2 = O3.tauMod 0 (p3 b1) (p3 b2))
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (hg0 : g.base 0 = 0)
    (hgArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g (c2.spin * c1.spin))
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (hc2 : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (hM1 : h4HasSliceGluedModuleMapsV1 O1 O2 c1.affHom c1.kOp c1.TOp C1 (h10.symm ▸ C2))
    (hM2 : h4HasSliceGluedModuleMapsV1 O2 O3 c2.affHom c2.kOp c2.TOp C2 (h20.symm ▸ C3))
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)))
    (hDov : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2)))
    (hModStep : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2)) :
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 => f1ZProd 0 0 (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))
    ∀ a1 a2 b1 b2 W_src W_ov, IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) → W_src ⊆ opCompModDsrcV2 O1' O3' g a2 b2 ∩ opModDomOv O1' 0 a2 a1 → IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) → W_ov ⊆ opCompModDovV2 O1' O3' g a1 a2 b1 b2 → (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1) (O3'.Q (g.base 0) (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt'.1) → (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) q1, pt'.2) ∈ W_src) → ∀ d v, opModIsAnalytic d W_src v → opModEqOn W_ov (F3 a1 b1 (O1'.tauMod 0 a1 a2 v)) (O3'.modAct (g.base 0) b1 (T3 a1 a2 b1 b2) (O3'.tauMod (g.base 0) b1 b2 (F3 a2 b2 v))) := by
  intro F3 T3 a1 a2 b1 b2 W_src W_ov hWso hWss hWovo hWovs hMap d v hv d' pt0 hpt0
  rcases hM1 with ⟨_, _, _, _, hP1, _, _, _, _, _, _, _, _, _, hOv1⟩
  rcases hM2 with ⟨_, _, _, _, hP2, _, _, _, _, _, _, _, _, _, hOv2⟩
  have h1Arr := hc1.1; have h2Arr := hc2.1; have hc2k := hc2.2.2.2.2.1
  have hc1M4 := hc1.2.2.2.2.2.2.2.1; have hc2M4 := hc2.2.2.2.2.2.2.2.1
  have hT1an0 := (hc1.2.2.2.2.2.1 (p1 a1) (p1 a2) (mid b1) (mid b2)).1
  have hT2an0 := (hc2.2.2.2.2.2.1 (mid b1) (mid b2) (p3 b1) (p3 b2)).1
  have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3; have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2; have hMod3 := h4rc_mod0 hO3
  set i1 := p1 a1; set i2 := p1 a2; set j1 := mid b1; set j2 := mid b2; set k1 := p3 b1; set k2 := p3 b2
  have hDov0 := hWovs hpt0; have ht0 := (hWovo.2 pt0 hpt0).1; set q3_1 := pt0.1; set q3_2 := p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) q3_1
  rcases hModStep a1 b1 pt0 hDov0.2.1 with ⟨q2_1, hD21, hM21, _⟩; rcases hModStep a2 b2 (q3_2, pt0.2) hDov0.2.2 with ⟨q2_2, hD22, hM22, hF12⟩
  dsimp only at hM22
  rcases hP1 i1 j1 q2_1 (h4rc_tgt1_of_tgt hO1 hO2 h1Arr h10 ht0 hD21.1) with ⟨R11, h11i, h11j, h11c⟩
  rcases hP1 i2 j2 q2_2 (h4rc_tgt1_of_tgt hO1 hO2 h1Arr h10 ht0 hD22.1) with ⟨R12, h12i, h12j, h12c⟩
  rcases hP2 j1 k1 q3_1 (h4rc_tgt1_of_src hO2 hO3 h2Arr h20 ht0 hD21.2 hM21) with ⟨R21, h21i, h21j, h21c⟩
  rcases hP2 j2 k2 q3_2 (h4rc_tgt1_of_src hO2 hO3 h2Arr h20 ht0 hD22.2 hM22) with ⟨R22, h22i, h22j, h22c⟩
  have h31B : (![q3_1.1, q3_1.2] : H3ModQ) ∈ R21.window := by rw [← h21c]; exact Metric.mem_ball_self R21.positive_radius
  have h32B : (![q3_2.1, q3_2.2] : H3ModQ) ∈ R22.window := by rw [← h22c]; exact Metric.mem_ball_self R22.positive_radius
  have h22B : (![q2_2.1, q2_2.2] : H3ModQ) ∈ R12.window := by rw [← h12c]; exact Metric.mem_ball_self R12.positive_radius
  have hA21 := (h4rc_win_angle_eq hO2 hO3 h2Arr h20 R21 h21i h21j h31B hM21).2
  have hA22 := (h4rc_win_angle_eq hO2 hO3 h2Arr h20 R22 h22i h22j h32B hM22).2
  have hP3same0 : P1P1Same (O3.modPatch k1).1 (O3.modPatch k1).2 q3_1 (O3.modPatch k2).1 (O3.modPatch k2).2 q3_2 := by
    dsimp only [q3_2]; rw [← (hRef3.1 b1).1, ← (hRef3.1 b2).1]
    exact h4rc_p1p1Same_coord (σ := O3'.modPatch b1) (τ := O3'.modPatch b2) (q := q3_1) hDov0.1.2.1 hDov0.1.2.2.1
  have hP3same : P1P1Same (O3.modPatch R21.P.j).1 (O3.modPatch R21.P.j).2 (R21.center 0, R21.center 1) (O3.modPatch R22.P.j).1 (O3.modPatch R22.P.j).2 (R22.center 0, R22.center 1) := by
    rw [h21j, h22j, h21c, h22c]; exact hP3same0
  have hP2same : P1P1Same (O2.modPatch R11.P.j).1 (O2.modPatch R11.P.j).2 (R11.center 0, R11.center 1) (O2.modPatch R12.P.j).1 (O2.modPatch R12.P.j).2 (R12.center 0, R12.center 1) := by
    rw [h11j, h12j, h11c, h12c]
    have hS3 := (h4rc_cal hO3).1.2.2.2.self_of_nhds.1 _ _ q3_1 _ _ q3_2 hP3same0
    have hM22' := h4rc_mapsTo_congr hAt2 hAt3 (h4rc_same_refl hAt2 (h4rc_in_mem hAt2 ((hMod2.2.1 j2 _ _).mp (by have h := hD22.1.1.1; rwa [h10] at h)).2).1) (h4rc_same_symm hAt3 hS3) hM22
    rcases (h4rc_arr_invOfFwd h2Arr) _ _ hM21 with ⟨p3, hS31, hp3V, hI1⟩; rcases (h4rc_arr_invOfFwd h2Arr) _ _ hM22' with ⟨p3', hS32, hp3V', hI2⟩
    exact (h4rc_cal hO2).1.2.2.2.self_of_nhds.2.1.1 _ _ q2_1 _ _ q2_2 (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hI1) (h4rc_same_trans hAt2 ((h4rc_arr_fInv h2Arr).1 p3 p3' hp3V hp3V' (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 hS31) hS32)) hI2))
  have hQ3ov : IsOpen {z : H3ModQ | ((z 0, z 1), pt0.2) ∈ W_ov} := hWovo.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hQ1src : IsOpen {z : H3ModQ | ((z 0, z 1), pt0.2) ∈ W_src} := hWso.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hNt1o : IsOpen {w ∈ R21.P.source | R21.P.angleInv w ∈ R21.window ∧ ((R21.P.angleInv w 0, R21.P.angleInv w 1), pt0.2) ∈ W_ov} := (h4rc_sp_angInvCont R21).isOpen_inter_preimage (h4rc_sp_srcOpen R21) (Metric.isOpen_ball.inter hQ3ov)
  have hR12in : R12.P.angle R12.center ∈ {z : H3ModQ | ((z 0, z 1), pt0.2) ∈ W_src} := by
    rcases hDov0.2.1.2 with ⟨q1_1, _, hMg1⟩
    have hq12 := hMap pt0 hpt0 q1_1 hMg1; have hS1 := hWss hq12; rw [hg0] at hMg1
    have h1ne1 : (O1'.modPatch a1).1 ≠ (O1'.modPatch a2).1 → q1_1.1 ≠ 0 := fun h h0 => hS1.2.2.1 h.symm (by simp only [p1p1Coord, p1FactorCoord, eq_false h, ite_false, h0, inv_zero])
    have h1ne2 : (O1'.modPatch a1).2 ≠ (O1'.modPatch a2).2 → q1_1.2 ≠ 0 := fun h h0 => hS1.2.2.2.1 h.symm (by simp only [p1p1Coord, p1FactorCoord, eq_false h, ite_false, h0, inv_zero])
    have hMg2 := h4rc_mapsTo_congr (h4rc_at hO1') (h4rc_at hO3') ((h4rc_cal hO1').1.2.2.2.self_of_nhds.1 _ _ q1_1 _ _ _ (h4rc_p1p1Same_coord (σ := O1'.modPatch a1) (τ := O1'.modPatch a2) h1ne1 h1ne2)) ((h4rc_cal hO3').1.2.2.2.self_of_nhds.1 _ _ q3_1 _ _ q3_2 (h4rc_p1p1Same_coord (σ := O3'.modPatch b1) (τ := O3'.modPatch b2) hDov0.1.2.1 hDov0.1.2.2.1)) hMg1
    have hEq := (h4rc_win_angle_eq hO1 hO2 h1Arr h10 R12 h12i h12j h22B (hF12 _ hMg2)).1
    change ((R12.P.angle R12.center 0, R12.P.angle R12.center 1), pt0.2) ∈ W_src; rw [h12c, hEq]; exact hq12
  have hR11in : R11.center ∈ {w ∈ R21.P.source | R21.P.angleInv w ∈ R21.window ∧ ((R21.P.angleInv w 0, R21.P.angleInv w 1), pt0.2) ∈ W_ov} := by
    rw [h11c, ← hA21]; exact ⟨(h4rc_sp_ang R21 (R21.in_parent h31B)).1, by rw [(h4rc_sp_ang R21 (R21.in_parent h31B)).2.1]; exact h31B, by rw [(h4rc_sp_ang R21 (R21.in_parent h31B)).2.1]; exact hpt0⟩
  rcases hOv1 R11 R12 R11.center (Metric.mem_ball_self R11.positive_radius) R12.center (Metric.mem_ball_self R12.positive_radius) hP2same _ _ hQ1src hNt1o hR12in hR11in with
    ⟨Bs1, Bs2, Bm1, Bm2, _, _, Um1, _, hBs1o, hBs2o, hBm1o, hBm2o, _, _, hLm1, _, _, _, hM1in, hM2in, hBs1sub, hBs2sub, hBm1sub, hBm2sub, hBs2Ns, _, hOvS, hOvM, hA11m, _, hA12m, _, _, _⟩
  have hNt2o : IsOpen {z ∈ R21.window | R21.P.angle z ∈ Bm1 ∧ ((z 0, z 1), pt0.2) ∈ W_ov} :=
    h4rc_isOpen_iff ((((h4rc_sp_angCont R21).mono R21.in_parent).isOpen_inter_preimage Metric.isOpen_ball hBm1o).inter hQ3ov) fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  rcases hOv2 R21 R22 R21.center (Metric.mem_ball_self R21.positive_radius) R22.center (Metric.mem_ball_self R22.positive_radius) hP3same Bm2 _ hBm2o hNt2o (by rw [h22c, hA22, ← h12c, ← h4rc_fin2_eta R12.center]; exact hM2in.1) ⟨Metric.mem_ball_self R21.positive_radius, by rw [h21c, hA21, ← h11c, ← h4rc_fin2_eta R11.center]; exact hM1in.1, by rw [h21c]; exact hpt0⟩ with
    ⟨Bm1', Bm2', Bt1, Bt2, _, _, Ut1, _, hBm1'o, hBm2'o, hBt1o, hBt2o, _, _, hLt1, _, _, _, hT1in, _, hBm1'sub, hBm2'sub, hBt1sub, hBt2sub, hBm2'sub2, hBt1Nt, hOvM', hOvT, hA21m, _, hA22m, _, _, _⟩
  let Bm1s := {w ∈ Bm1 ∩ Bm1' | R21.P.angleInv w ∈ Bt1}
  have hBm1so : IsOpen Bm1s :=
    h4rc_isOpen_iff (((h4rc_sp_angInvCont R21).isOpen_inter_preimage (h4rc_sp_srcOpen R21) hBt1o).inter (hBm1o.inter hBm1'o)) fun _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hBm1'sub h2, h3⟩, h1, h2⟩, fun ⟨⟨_, h3⟩, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  let Ws1 := h1SymbolCone Bs1; let Ws2 := h1SymbolCone Bs2; let Wm1 := h1SymbolCone Bm1s; let Wm2 := h1SymbolCone Bm2; let Wm2' := h1SymbolCone Bm2'; let Wt1 := h1SymbolCone Bt1
  have hWs2Sub : Ws2 ⊆ W_src := fun pt hpt => by have h := (hWso.2 _ (hBs2Ns hpt.1)).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
  have hWt1Sub : Wt1 ⊆ W_ov := fun pt hpt => by have h := (hWovo.2 _ (hBt1Nt hpt.1).2.2).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
  have hpt0Wt1 : pt0 ∈ Wt1 := ⟨by change ![pt0.1.1, pt0.1.2] ∈ Bt1; rw [← h21c, ← h4rc_fin2_eta R21.center]; exact hT1in.1, ht0⟩
  have hPr11 := h4rc_win_pair R11 h11i h11j hBs1o hBm1so hBs1sub (fun _ h => hBm1sub h.1.1) (fun _ h => hA11m h.1.1)
  have hPr21 := h4rc_win_pair R21 h21i h21j hBm1so hBt1o (fun _ h => hBm1'sub h.1.2) hBt1sub (fun u hu => ⟨⟨(hBt1Nt hu).2.1, hA21m hu⟩, by rw [(h4rc_sp_ang R21 (R21.in_parent (hBt1sub hu))).2.1]; exact hu⟩)
  have hPr12 := h4rc_win_pair R12 h12i h12j hBs2o hBm2o hBs2sub hBm2sub hA12m
  have hPr22 := h4rc_win_pair R22 h22i h22j hBm2'o hBt2o hBm2'sub hBt2sub hA22m
  have hOc1 := (h4rc_comp_open_conic hO1 hO2 h1Arr).2.1 i1 i2 j1 j2; have hOc2 := (h4rc_comp_open_conic hO2 hO3 h2Arr).2.1 j1 j2 k1 k2
  let Um := Um1 ∩ {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 | atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) i1 ∈ c1.affHom.Vsrc i1 ∧ atlasCoord O1.phiY (c1.affHom.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ c1.affHom.Vsrc i2}
  let Ut := Ut1 ∩ {q ∈ opCompDov O2 O3 c2.affHom j1 j2 k1 k2 | atlasCoord O2.phiY (c2.affHom.fInv (k1, f1PhaseToContact q)) j1 ∈ c2.affHom.Vsrc j1 ∧ atlasCoord O2.phiY (c2.affHom.fInv (k2, O3.phiY k1 k2 (f1PhaseToContact q))) j2 ∈ c2.affHom.Vsrc j2 ∧ opCompPhaseMap O2 c2.affHom j1 k1 q ∈ Um}
  have hUmo : IsOpen Um := hLm1.1.inter hOc1.1; have hUmc : f1IsConic Um := fun q hq c hc => ⟨hLm1.2.1 q hq.1 c hc, hOc1.2.1 q hq.2 c hc⟩
  have hUto : IsOpen Ut := hLt1.1.inter (h4rc_isOpen_iff (((h4rc_comp_open_conic hO2 hO3 h2Arr).1 j1 k1 |>.2.2.mono fun q h => ⟨⟨(hO3.1.2.1 k1 k2).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO2.1.2.1 j1 j2).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩).isOpen_inter_preimage hOc2.1 hUmo) fun _ => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩)
  have hUtc : f1IsConic Ut := fun q hq c hc => ⟨hLt1.2.1 q hq.1 c hc, (hOc2.2.1 q ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ c hc).1, (hOc2.2.1 q ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ c hc).2.1, (hOc2.2.1 q ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ c hc).2.2, by rw [h4rc_opPhase_smul _ _ _ _ hc]; exact hUmc _ hq.2.2.2.2 c hc⟩
  have hLm1' := h4rc_lift_transp h10 h11j hLm1; have hLt1' := h4rc_lift_transp h20 h21j hLt1
  have hWm1Lift : OpModDomLiftsInto O2 0 j1 Um Wm1 := ⟨hUmo, hUmc, fun _ h => (hO2.1.2.1 j1 j2).2.2 h.2.1.1, (h4rc_cone_open hBm1so).1, (h4rc_cone_open hBm1so).2, fun _ h => by have h' := (hPr11.2.2.2.2.2.1 h).1.1; rwa [h10] at h', fun pt hpt => by
    have hL := hLm1'.2.2.2.2.2.2 pt ⟨hpt.1.1.1, hpt.2⟩
    refine ⟨hL.1, hL.2, ?_⟩
    let q3v := R21.P.angleInv ![pt.1.1, pt.1.2]; let q3 : ℂ × ℂ := (q3v 0, q3v 1)
    have hq3 : (q3, pt.2) ∈ opCompModDovV2 O1' O3' g a1 a2 b1 b2 := hWovs (hWt1Sub ⟨by change ![q3v 0, q3v 1] ∈ Bt1; rw [h4rc_fin2_eta]; exact hpt.1.2, hpt.2⟩)
    have hD := hDov a1 a2 b1 b2; have hPh3 : f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2 ∈ opCompDov O1' O3' g a1 a2 b1 b2 := by have h := hq3.1.2.2.2.2.2; rwa [hg0] at h
    have hP2m := hD.2.1 hPh3; set qp := opCompPhaseMap O2 c2.affHom j1 k1 (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2)
    have hU2ne : qp.2 0 ≠ 0 := (h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hP2m.1)
    have hIn3 := ((h4rc_mod0 hO3').2.1 b1 _ _).mp (by have h := hq3.2.1.1.1; rwa [hg0] at h)
    have hS3 := h4rc_same_symm hAt3 (((h4rc_ref_sky hRef3) _ _ _).2 b1 hIn3.2).1
    have hRecQp : f1PhaseToContact qp = atlasCoord O2.phiY (c2.affHom.fInv (k1, f1PhaseToContact (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2))) j1 := h4rc_recovers _ hU2ne
    have hY2 : f1PhaseToContact qp = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1 := by
      have h2 := h4rc_sp_angInv R21 (hBm1'sub hpt.1.1.2)
      have h2m : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) (O3.Q 0 (O3.modPatch k1).1 (O3.modPatch k1).2 q3) := by
        rw [show pt.1 = (R21.P.angle (R21.P.angleInv ![pt.1.1, pt.1.2]) 0, R21.P.angle (R21.P.angleInv ![pt.1.1, pt.1.2]) 1) by rw [h2.2]; rfl, ← h21i, ← h21j, congrArg (fun x => O3.Q x (O3.modPatch R21.P.j).1 (O3.modPatch R21.P.j).2 q3) h20.symm]; exact (h4rc_sp_ang R21 h2.1).2.2
      have hM := h4rc_mapsTo_congr hAt2 hAt3 (h4rc_in_same_coord hL.1) (by rw [← (hRef3.1 b1).1]; exact hS3) h2m
      have hEv := h4rc_mapsTo_eval hAt2 (h4rc_arr_fInv h2Arr).1 (by have h := (hD.1 hPh3).2.1; rwa [h4rc_recovers _ hpt.2] at h) ((h4rc_arr_invOfFwd h2Arr) _ _ hM)
      rw [hRecQp, h4rc_recovers _ hpt.2]; exact hEv.2
    have hEqP : f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1) pt.2 = (qp.1, (pt.2 / qp.2 0) • qp.2) := by
      have hQpForm : qp = f1ContactToPhase (f1PhaseToContact qp) (qp.2 0) := by change f1ContactToPhase _ (qp.2 0) = _; rw [hRecQp]
      calc f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1) pt.2
          = f1ContactToPhase (f1PhaseToContact qp) ((pt.2 / qp.2 0) * qp.2 0) := by rw [← hY2, div_mul_cancel₀ _ hU2ne]
        _ = ((f1ContactToPhase (f1PhaseToContact qp) (qp.2 0)).1, (pt.2 / qp.2 0) • (f1ContactToPhase (f1PhaseToContact qp) (qp.2 0)).2) := h4rc_c2p_smul _ _ _
        _ = (qp.1, (pt.2 / qp.2 0) • qp.2) := by rw [← hQpForm]
    rw [hEqP]; refine hOc1.2.1 qp ⟨hP2m, (hDtgt a1 b1).2.2.2 _ (by have h := hq3.2.1.1.2.2; rwa [hg0] at h), ?_⟩ _ (div_ne_zero hpt.2 hU2ne)
    have hY22 : O2.phiY j1 j2 (f1PhaseToContact qp) = f1PhaseToContact (opCompPhaseMap O2 c2.affHom j2 k2 (f1ContactSymplect (O3.phiY k1 k2) (O3.cY k1 k2) (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2))) := by
      rw [h4rc_comp_phase_comm hO2 hO3 h2Arr (hD.1 hPh3).1 (hD.1 hPh3).2.1 (hD.1 hPh3).2.2.1 (hD.1 hPh3).2.2.2.1 (hD.1 hPh3).2.2.2.2.1 (hD.2.2 _ hPh3).1 (hD.2.2 _ hPh3).2]
      exact (h4rc_recovers (O2.phiY j1 j2 (f1PhaseToContact qp)) (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 (h4rc_lb hO2) ((h4rc_oop hO2 j1 j2).1 hP2m.1))) hU2ne)).symm
    rw [hY22]
    have hInvG : ∀ a' b' (q' : ℂ × ℂ), (q', pt.2) ∈ opCompModDtgtV2 O1' O3' g a' b' → atlasCoord O1'.phiY (g.fInv (b', atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b').1 (O3'.modPatch b').2 q') b')) a' ∈ g.Vsrc a' := fun a' b' q' h' => by
      rcases h'.2 with ⟨q1', hq1', hMg'⟩; have h1' := h'.1; dsimp only [opCompModDtgt] at h1'; rw [hg0] at h1' hMg'
      have hEv := h4rc_mapsTo_eval (h4rc_at hO1') (h4rc_arr_fInv hgArr).1 (by have hv' := h1'.2.2.2.1; rwa [h4rc_recovers _ hpt.2] at hv') ((h4rc_arr_invOfFwd hgArr) _ _ (h4rc_mapsTo_congr (h4rc_at hO1') (h4rc_at hO3') (h4rc_in_same_coord hq1'.2.1) (h4rc_in_same_coord h1'.2.1) hMg'))
      have hEvc : atlasCoord O1'.phiY (g.fInv (b', atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b').1 (O3'.modPatch b').2 q') b')) a' = atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a').1 (O1'.modPatch a').2 q1') a' := hEv.2
      rw [hEvc]; exact hq1'.2.2.1
    have hY32 : O3'.phiY b1 b2 (f1PhaseToContact (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2)) = atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b2).1 (O3'.modPatch b2).2 (p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) q3)) b2 := by
      have hIn32 : AtlasInChart O3'.OY (O3'.Q 0 (O3'.modPatch b2).1 (O3'.modPatch b2).2 (p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) q3)) b2 := by have h := hq3.2.2.1.2.1; rwa [hg0] at h
      rw [h4rc_recovers _ hpt.2]; exact (h4rc_same_trans (h4rc_at hO3') (h4rc_same_symm (h4rc_at hO3') (h4rc_in_same_coord hIn3.2)) (h4rc_same_trans (h4rc_at hO3') ((h4rc_cal hO3').1.2.2.2.self_of_nhds.1 _ _ q3 _ _ _ (h4rc_p1p1Same_coord (σ := O3'.modPatch b1) (τ := O3'.modPatch b2) hq3.1.2.1 hq3.1.2.2.1)) (h4rc_in_same_coord hIn32))).2
    have hG2 := ((h4rc_comp_open_conic hO1' hO3' hgArr).2.1 a1 a2 b1 b2).2.2 ⟨hPh3, by rw [h4rc_recovers _ hpt.2]; exact hInvG a1 b1 q3 hq3.2.1, by rw [hY32]; exact hInvG a2 b2 _ hq3.2.2⟩
    have hRec3 := (hRef3.2.2.2.2.2.2.1 b1 b2 _ ((h4rc_oop hO3' b1 b2).1 hPh3.1))
    have hSymEq : f1ContactSymplect (O3.phiY k1 k2) (O3.cY k1 k2) (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2) = f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2) := by
      dsimp only [f1ContactSymplect]; rw [hRec3.1, hRec3.2.1]
    rw [hSymEq]; exact (hDtgt a2 b2).2.2.2 _ hG2.1⟩
  have hWt1Lift : OpModDomLiftsInto O3 0 k1 Ut Wt1 := ⟨hUto, hUtc, fun _ h => (hO3.1.2.1 k1 k2).2.2 h.2.1.1, (h4rc_cone_open hBt1o).1, (h4rc_cone_open hBt1o).2, fun _ h => by have h' := (hPr21.2.2.2.2.2.1 h).1.1; rwa [h20] at h', fun pt hpt => by
    have hq3 := hWovs (hWt1Sub hpt); have hD := hDov a1 a2 b1 b2
    have hL := hLt1'.2.2.2.2.2.2 pt hpt
    have hIn := ((h4rc_mod0 hO3').2.1 b1 _ _).mp (by have h := hq3.2.1.1.1; rwa [hg0] at h)
    have hS3 := h4rc_same_symm hAt3 (((h4rc_ref_sky hRef3) _ _ _).2 b1 hIn.2).1
    have hEqY3 : atlasCoord O3.phiY (O3.Q 0 (O3.modPatch k1).1 (O3.modPatch k1).2 pt.1) k1 = atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1 := by rw [← (hRef3.1 b1).1]; exact hS3.2
    have hPh3 : f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2 ∈ opCompDov O1' O3' g a1 a2 b1 b2 := by have h := hq3.1.2.2.2.2.2; rwa [hg0] at h
    set qp := opCompPhaseMap O2 c2.affHom j1 k1 (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2)
    have hU2ne : qp.2 0 ≠ 0 := (h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 (hD.2.1 hPh3).1)
    let q2 : ℂ × ℂ := (R21.P.angle ![pt.1.1, pt.1.2] 0, R21.P.angle ![pt.1.1, pt.1.2] 1)
    have hA21in : (q2, pt.2) ∈ Wm1 := ⟨⟨⟨by change ![q2.1, q2.2] ∈ Bm1; dsimp only [q2]; rw [h4rc_fin2_eta]; exact (hBt1Nt hpt.1).2.1, by change ![q2.1, q2.2] ∈ Bm1'; dsimp only [q2]; rw [h4rc_fin2_eta]; exact hA21m hpt.1⟩, by change R21.P.angleInv ![q2.1, q2.2] ∈ Bt1; dsimp only [q2]; rw [h4rc_fin2_eta, (h4rc_sp_ang R21 (R21.in_parent (hBt1sub hpt.1))).2.1]; exact hpt.1⟩, hpt.2⟩
    have hRecQp : f1PhaseToContact qp = atlasCoord O2.phiY (c2.affHom.fInv (k1, f1PhaseToContact (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2))) j1 := h4rc_recovers _ hU2ne
    have hY2 : f1PhaseToContact qp = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1 := by
      have h2m : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 q2) (O3.Q 0 (O3.modPatch k1).1 (O3.modPatch k1).2 pt.1) := by
        rw [← h21i, ← h21j, congrArg (fun x => O3.Q x (O3.modPatch R21.P.j).1 (O3.modPatch R21.P.j).2 pt.1) h20.symm]; exact (h4rc_sp_ang R21 (R21.in_parent (hBt1sub hpt.1))).2.2
      have hM : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (j1, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1) (k1, atlasCoord O3'.phiY (O3'.Q 0 (O3.modPatch k1).1 (O3.modPatch k1).2 pt.1) b1) :=
        h4rc_mapsTo_congr hAt2 hAt3 (h4rc_in_same_coord (hWm1Lift.2.2.2.2.2.2 _ hA21in).1) (by rw [← (hRef3.1 b1).1]; exact hS3) h2m
      have hS := h4rc_mapsTo_eval hAt2 (h4rc_arr_fInv h2Arr).1 (by have h := (hD.1 hPh3).2.1; rw [h4rc_recovers _ hpt.2] at h; rw [← (hRef3.1 b1).1]; exact h) ((h4rc_arr_invOfFwd h2Arr) _ _ hM)
      rw [hRecQp, h4rc_recovers _ hpt.2, (hRef3.1 b1).1]; exact hS.2
    have hInUm : qp ∈ Um := by
      have hQpForm : qp = f1ContactToPhase (f1PhaseToContact qp) (qp.2 0) := by change f1ContactToPhase _ (qp.2 0) = _; rw [hRecQp]
      have hEqP : qp = ((f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1) pt.2).1, (qp.2 0 / pt.2) • (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1) pt.2).2) := by
        calc qp = f1ContactToPhase (f1PhaseToContact qp) (qp.2 0) := hQpForm
          _ = f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1) ((qp.2 0 / pt.2) * pt.2) := by rw [hY2, div_mul_cancel₀ _ hpt.2]
          _ = _ := h4rc_c2p_smul _ _ _
      rw [hEqP]; exact hUmc _ (hWm1Lift.2.2.2.2.2.2 _ hA21in).2 _ (div_ne_zero hU2ne hpt.2)
    exact ⟨hL.1, hL.2, by rw [hEqY3]; exact hD.1 hPh3, by rw [hEqY3]; exact (hD.2.2 _ hPh3).1, by rw [hEqY3]; exact (hD.2.2 _ hPh3).2, by rw [hEqY3]; exact hInUm⟩⟩
  have hOvS' := h4rc_ov_transp rfl h11i h12i hOvS; have hOvM0 := h4rc_ov_transp h10 h11j h12j hOvM
  have hOvM1 : OpModOvPair O2 0 j1 j2 Wm2 Wm1 := ⟨hOvM0.1, hOvM0.2.1, hOvM0.2.2.1, (h4rc_cone_open hBm1so).1, (h4rc_cone_open hBm1so).2, fun _ h => hOvM0.2.2.2.2.2.1 ⟨h.1.1.1, h.2⟩, fun pt hpt => hOvM0.2.2.2.2.2.2 pt ⟨hpt.1.1.1, hpt.2⟩⟩
  have hOvM2' := h4rc_ov_transp rfl h21i h22i hOvM'; have hOvT' := h4rc_ov_transp h20 h21j h22j hOvT
  have hv2 : opModIsAnalytic d Ws2 v := h4rc_mod_an_mono hWs2Sub (h4rc_cone_open hBs2o).1 (h4rc_cone_open hBs2o).2 hv
  have hTau1An := (h4rc_tauMod_an hMod1 i1 i2 Ws2 Ws1 hOvS').2.2.2 d v hv2
  have hF12An := ((hc1M4 i2 j2).1 Ws2 Wm2 hPr12).2.2.2 d v hv2
  have hF12An' : opModIsAnalytic d Wm2' (c1.FMod i2 j2 v) := h4rc_mod_an_mono (W2 := Wm2) (fun pt (h : pt ∈ Wm2') => (⟨hBm2'sub2 h.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Bm2 ∧ pt.2 ≠ 0)) (h4rc_cone_open hBm2'o).1 (h4rc_cone_open hBm2'o).2 hF12An
  have hTau2An := (h4rc_tauMod_an hMod2 j1 j2 Wm2 Wm1 hOvM1).2.2.2 d _ hF12An
  have hT1An : f1ZIsAnalytic 0 Um (c1.TOp i1 i2 j1 j2) := h4rc_zAn_mono hUmo hUmc (fun _ h => h.2.1) hT1an0
  have hT2An : f1ZIsAnalytic 0 Ut (c2.TOp j1 j2 k1 k2) := h4rc_zAn_mono hUto hUtc (fun _ h => h.2.1) hT2an0
  have hkT1An : f1ZIsAnalytic 0 Ut (c2.kOp j1 k1 (c1.TOp i1 i2 j1 j2)) := ((hc2k j1 k1 Um Ut hUmo hUmc hWm1Lift.2.2.1 hUto hUtc (fun _ h => ⟨(hO3.1.2.1 k1 k2).2.2 h.2.1.1, h.2.1.2.1, h.2.1.2.2.2.1, (hO2.1.2.1 j1 j2).2.2 h.2.1.2.2.2.2.2.1⟩) (fun _ h => h.2.2.2.2)).2.2.2.2.1 0 _ hT1An).1
  have hTau3An := (h4rc_tauMod_an hMod3 k1 k2 (h1SymbolCone Bt2) Wt1 hOvT').2.2.2 d _ (((hc2M4 j2 k2).1 Wm2' (h1SymbolCone Bt2) hPr22).2.2.2 d _ hF12An')
  have hWm1Dov := h4rc_dov_of_ov h10 hPr11 hPr12 hOvM1 fun pt hpt => (hWm1Lift.2.2.2.2.2.2 pt hpt).2.2.1
  have hWt1Dov2 := h4rc_dov_of_ov h20 hPr21 hPr22 hOvT' fun pt hpt => (hWt1Lift.2.2.2.2.2.2 pt hpt).2.2.1
  have hStep2 : opModEqOn Wt1 (F3 a1 b1 (O1.tauMod 0 i1 i2 v)) (c2.FMod j1 k1 (O2.modAct 0 j1 (c1.TOp i1 i2 j1 j2) (O2.tauMod 0 j1 j2 (c1.FMod i2 j2 v)))) :=
    ((hc2M4 j1 k1).1 Wm1 Wt1 hPr21).1 d _ _ (((hc1M4 i1 j1).1 Ws1 Wm1 hPr11).2.2.2 d _ hTau1An) (by rw [← zero_add d]; exact h4rc_modAct_an hMod2 j1 Um Wm1 0 d _ _ hWm1Lift hT1An hTau2An) (h4rc_m5_step hO1 hO2 h10 hc1 R11 h11i h11j hBs2o hBm1so (fun _ h => hBm1sub h.1.1) (fun _ h => hA11m h.1.1) hOvS' hPr12 hWm1Dov hv2)
  have hStep3 : opModEqOn Wt1 (c2.FMod j1 k1 (O2.modAct 0 j1 (c1.TOp i1 i2 j1 j2) (O2.tauMod 0 j1 j2 (c1.FMod i2 j2 v)))) (O3.modAct 0 k1 (c2.kOp j1 k1 (c1.TOp i1 i2 j1 j2)) (c2.FMod j1 k1 (O2.tauMod 0 j1 j2 (c1.FMod i2 j2 v)))) := by
    have h := (hc2M4 j1 k1).2.2 Um Ut Wm1 Wt1 hPr21 hWm1Lift (h4rc_lift_transp h20.symm rfl hWt1Lift) (fun _ h => ⟨(hO3.1.2.1 k1 k2).2.2 h.2.1.1, h.2.1.2.1, h.2.1.2.2.2.1, (hO2.1.2.1 j1 j2).2.2 h.2.1.2.2.2.2.2.1⟩) (fun _ h => h.2.2.2.2) 0 d _ _ hT1An hTau2An; rw [h20] at h; exact h
  have hStep4 : opModEqOn Wt1 (O3.modAct 0 k1 (c2.kOp j1 k1 (c1.TOp i1 i2 j1 j2)) (c2.FMod j1 k1 (O2.tauMod 0 j1 j2 (c1.FMod i2 j2 v)))) (O3.modAct 0 k1 (c2.kOp j1 k1 (c1.TOp i1 i2 j1 j2)) (O3.modAct 0 k1 (c2.TOp j1 j2 k1 k2) (O3.tauMod 0 k1 k2 (F3 a2 b2 v)))) :=
    h4rc_modAct_congr hMod3 k1 Ut Wt1 0 d _ _ _ _ hWt1Lift hkT1An hkT1An (((hc2M4 j1 k1).1 Wm1 Wt1 hPr21).2.2.2 d _ hTau2An) (by rw [← zero_add d]; exact h4rc_modAct_an hMod3 k1 Ut Wt1 0 d _ _ hWt1Lift hT2An hTau3An) (fun _ _ _ => rfl) (h4rc_m5_step hO2 hO3 h20 hc2 R21 h21i h21j hBm2'o hBt1o hBt1sub hA21m hOvM2' hPr22 hWt1Dov2 hF12An')
  have hStep5 := h4rc_modAct_prod hMod3 k1 Ut Wt1 0 0 d _ _ _ hWt1Lift hkT1An hT2An hTau3An
  rw [h1Tau, hg0, h3Act, h3Tau]
  exact ((hStep2 d' pt0 hpt0Wt1).trans ((hStep3 d' pt0 hpt0Wt1).trans (hStep4 d' pt0 hpt0Wt1))).trans (hStep5 d' pt0 hpt0Wt1).symm

private lemma h4rc_cf_mul_alg {u1i u2i k1 k2 k3 : ℂ} (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) :
    (u2i * k3 / k2) * (u1i * k2 / k1) = (u2i * u1i) * k3 / k1 := by
  field_simp [hk1, hk2]

private lemma h4rc_cf_mul_full {u1 u1' u2 u2' ug k1 k1a k1b k2 k2a k2b k3 k3a k3b : ℂ}
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (hu1 : u1' = u1) (hu2 : u2' = u2) (hug : ug = u2 * u1)
    (he1a : k1a = k1) (he1b : k1b = k1) (he2a : k2a = k2) (he2b : k2b = k2) (he3a : k3a = k3) (he3b : k3b = k3) :
    (u2'⁻¹ * k3a / k2a) * (u1'⁻¹ * k2b / k1a) = ug⁻¹ * k3b / k1b := by
  subst hu1; subst hu2; subst hug; subst he1a; subst he1b; subst he2a; subst he2b; subst he3a; subst he3b
  rw [mul_inv]; exact h4rc_cf_mul_alg hk1 hk2

private lemma h4rc_slit_chain_alg {gT gM gS νS νM νT cf1 cf2 cf3 r1c r2c : ℂ}
    (hNuM : νM ≠ 0) (hCf1 : cf1 ≠ 0) (hCf2 : cf2 ≠ 0)
    (hEq1 : gM * νS = ((cf2 / cf1) * r1c) * gS * νM)
    (hEq2 : gT * νM = ((cf3 / cf2) * r2c) * gM * νT) :
    gT * νS = ((cf3 / cf1) * (r2c * r1c)) * gS * νT := by
  apply mul_right_cancel₀ hNuM
  calc gT * νS * νM = (gT * νM) * νS := by ring
    _ = ((cf3 / cf2 * r2c) * (gM * νS)) * νT := by rw [hEq2]; ring
    _ = (cf3 / cf1 * (r2c * r1c)) * gS * νT * νM := by rw [hEq1]; field_simp [hCf1, hCf2]

private lemma h4rc_slit_chain_full {gT gT' gM gM' gS gS' νS νS' νM νM' νT νT' νT'' cf1 cf1' cf2 cf2' cf3 cf3' cf3'' r1c r2c r3c : ℂ}
    (hNuM : νM ≠ 0) (hCf1 : cf1 ≠ 0) (hCf2 : cf2 ≠ 0)
    (hT : gT = gT') (hM : gM' = gM) (hS : gS = gS') (hnS : νS = νS') (hnM : νM' = νM) (hnT : νT' = νT) (hnT'' : νT'' = νT)
    (hc1 : cf1' = cf1) (hc2 : cf2' = cf2) (hc3 : cf3' = cf3) (hc3'' : cf3'' = cf3) (hr : r2c * r1c = r3c)
    (hEq1 : gM' * νS' = ((cf2' / cf1) * r1c) * gS' * νM')
    (hEq2 : gT' * νM = ((cf3' / cf2) * r2c) * gM * νT') :
    gT * νS = ((cf3'' / cf1') * r3c) * gS * νT'' := by
  subst hT; subst hM; subst hS; subst hnS; subst hnM; subst hnT; subst hnT''
  subst hc1; subst hc2; subst hc3; subst hc3''; subst hr
  exact h4rc_slit_chain_alg hNuM hCf1 hCf2 hEq1 hEq2

private lemma h4rc_slit_mark_full {gT gS νS νT cf1 cf1' cf3 ks ks' kt ui : ℂ}
    (hNuS : νS ≠ 0) (hCf1 : cf1 ≠ 0) (hKs1 : ks ≠ 0) (hcf1 : cf1' = cf1) (hks : ks' = ks)
    (hMain : gT * νS = ((cf3 / cf1') * (ui * kt / ks')) * gS * νT)
    (hSrc : gS = (ks' * cf1') * νS) :
    gT = ui * (kt * cf3) * νT := by
  subst hcf1; subst hks; apply mul_right_cancel₀ hNuS; rw [hMain, hSrc]; field_simp [hCf1, hKs1, hNuS]

private lemma h4rc_comp_slit (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ γ₁ γ₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype γ₁] [Fintype γ₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {k1' : MPt → Fin m → H3ModQ → Prop} {k3' : MPt → Fin n → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    {C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) k1'}
    {C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => (0 : MPt)) k3'}
    {old1 : γ₁ → α₁} {old3 : γ₃ → α₃}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (hg0 : g.base 0 = 0)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (hc2 : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (hP1 : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 c1.affHom 0 i j → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) C1 (h10.symm ▸ C2), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hP2 : ∀ j k q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O2 O3 c2.affHom 0 j k → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) C2 (h20.symm ▸ C3), P.P.i = j ∧ P.P.j = k ∧ P.center = ![q.1, q.2])
    (hSame1 : h4SameOriginalRootSliceV1 C1 C1' old1) (hSame3 : h4SameOriginalRootSliceV1 C3 C3' old3)
    (hi1 : ∀ s, C1.index (old1 s) = p1 (C1'.index s)) (hi3 : ∀ t, C3.index (old3 t) = p3 (C3'.index t))
    (hFl1 : C1'.flat 0 = C1.flat 0) (hFl3 : C3'.flat 0 = C3.flat 0)
    (hF3an : ∀ a b W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod (mid b) (p3 b) (c1.FMod (p1 a) (mid b) v)))
    (hModStep : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2))
    (hUnitComp : ∀ a b (q1 q2 q3 : ℂ × ℂ), AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a →
      AtlasInChart O2.OY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b) →
      AtlasInChart O3'.OY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) →
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
      g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) =
        c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b)) * c1.affHom.unit (p1 a) (mid b) (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) :
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := g) (k := k3) C1' (hg0.symm ▸ C3'), h4GluedSliceWindowSlitMarkComparisonV1 R F3 := by
  intro F3 k3 R
  have h1Arr := hc1.1; have h2Arr := hc2.1; have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2; have hMod3 := h4rc_mod0 hO3
  refine ⟨fun q hq => h4rc_win_bi hO1' hO3' hg0 R hq, fun q hq Vs Vt hVso hVs hVto hVt hMa hMb Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  set a := R.P.i; set b := R.P.j; set i := p1 a; set j := mid b; set k := p3 b
  have hPrG := h4rc_win_pair R rfl rfl hVso hVto (fun _ h => (hVs h).1) hVt hMa
  have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (F3 a b v.val) := hF3an a b _ _ hPrG 0 v.val v.property
  refine ⟨hf, ?_⟩
  rcases hModStep a b ((q 0, q 1), 1) (h4rc_sp_tgtSub R (by rw [h4rc_fin2_eta]; exact R.in_parent hq) one_ne_zero) with ⟨q2, hD2, hM2', hF1'⟩
  rcases hP1 i j q2 hD2.1 with ⟨R1, h1i, h1j, h1c⟩
  rcases hP2 j k (q 0, q 1) (h4rc_tgt1_of_src hO2 hO3 h2Arr h20 one_ne_zero hD2.2 hM2') with ⟨R2, h2i, h2j, h2c⟩
  have hR2c : R2.center = q := h2c.trans (h4rc_fin2_eta q)
  have hR1m : R1.center ∈ R1.window := Metric.mem_ball_self R1.positive_radius
  have hR2m : q ∈ R2.window := by rw [← hR2c]; exact Metric.mem_ball_self R2.positive_radius
  have hA2q : R2.P.angle q = R1.center := by
    rw [h1c, ← h4rc_fin2_eta q]; exact (h4rc_win_angle_eq hO2 hO3 h2Arr h20 R2 h2i h2j (by rw [h4rc_fin2_eta]; exact hR2m) hM2').2
  have hA1q : R1.P.angle R1.center = R.P.angle q := by
    rw [h1c, ← h4rc_fin2_eta (R.P.angle q)]
    have hM : AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 (R.P.angle q 0, R.P.angle q 1)) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 (q 0, q 1)) := by
      rw [congrArg (fun x => O3'.Q x (O3'.modPatch b).1 (O3'.modPatch b).2 (q 0, q 1)) hg0.symm]; exact (h4rc_sp_ang R (R.in_parent hq)).2.2
    exact (h4rc_win_angle_eq hO1 hO2 h1Arr h10 R1 h1i h1j (by rw [← h1c]; exact hR1m) (hF1' _ hM)).2
  have hT3 := h4rc_transp_atlas hg0 C3'; have hT1 := h4rc_transp_atlas h10 C2; have hT2 := h4rc_transp_atlas h20 C3
  let A0 := Vs ∩ R1.P.source ∩ C1.V R1.s ∩ C1.V (old1 R.s)
  let B0 := {w ∈ R1.window ∩ R2.P.source ∩ C2.V R2.s ∩ C2.V R1.t | R1.P.angle w ∈ A0}
  let Vt0 := {u ∈ Vt ∩ R2.window ∩ C3.V R2.t ∩ C3.V (old3 R.t) | R2.P.angle u ∈ B0}
  let Vm0 := {w ∈ B0 | R2.P.angleInv w ∈ Vt0}; let Vs0 := {z ∈ A0 | R1.P.angleInv z ∈ Vm0}
  have hA0o : IsOpen A0 := ((hVso.inter (h4rc_sp_srcOpen R1)).inter (C1.open_angle R1.s)).inter (C1.open_angle (old1 R.s))
  have hB0o : IsOpen B0 :=
    h4rc_isOpen_iff ((((h4rc_sp_angCont R1).mono R1.in_parent).isOpen_inter_preimage Metric.isOpen_ball hA0o).inter (((h4rc_sp_srcOpen R2).inter (C2.open_angle R2.s)).inter (C2.open_angle R1.t))) fun _ => ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨h1, h5⟩, ⟨⟨h2, h3⟩, h4⟩⟩, fun ⟨⟨h1, h5⟩, ⟨⟨h2, h3⟩, h4⟩⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
  have hVt0o : IsOpen Vt0 :=
    h4rc_isOpen_iff ((((h4rc_sp_angCont R2).mono R2.in_parent).isOpen_inter_preimage Metric.isOpen_ball hB0o).inter ((hVto.inter (C3.open_angle R2.t)).inter (C3.open_angle (old3 R.t)))) fun _ => ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨h2, h5⟩, ⟨⟨h1, h3⟩, h4⟩⟩, fun ⟨⟨h2, h5⟩, ⟨⟨h1, h3⟩, h4⟩⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
  have hVm0o : IsOpen Vm0 :=
    h4rc_isOpen_iff (((h4rc_sp_angInvCont R2).isOpen_inter_preimage (h4rc_sp_srcOpen R2) hVt0o).inter hB0o) fun _ => ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.1.1.1.2, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hVs0o : IsOpen Vs0 :=
    h4rc_isOpen_iff (((h4rc_sp_angInvCont R1).isOpen_inter_preimage (h4rc_sp_srcOpen R1) hVm0o).inter hA0o) fun _ => ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.1.1.2, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hqVt : q ∈ Vt := by have h := ht.1; change ![((h1RootOpMarkV1 It zt).1).1, ((h1RootOpMarkV1 It zt).1).2] ∈ Vt at h; rw [hpt, h4rc_fin2_eta] at h; exact h
  have hqA0 : R.P.angle q ∈ A0 := ⟨⟨⟨hMa hqVt, by rw [← hA1q]; exact (h4rc_sp_ang R1 (R1.in_parent hR1m)).1⟩, by rw [← hA1q]; exact R1.in_source hR1m⟩, (hSame1.1 R.s).2 (R.in_source hq)⟩
  have hqB0 : R1.center ∈ B0 := ⟨⟨⟨⟨hR1m, by rw [← hA2q]; exact (h4rc_sp_ang R2 (R2.in_parent hR2m)).1⟩, by rw [← hA2q]; exact R2.in_source hR2m⟩, by rw [← hT1.2.2.1]; exact R1.in_target hR1m⟩, by rwa [hA1q]⟩
  have hqVt0 : q ∈ Vt0 := ⟨⟨⟨⟨hqVt, hR2m⟩, by rw [← hT2.2.2.1]; exact R2.in_target hR2m⟩, (hSame3.1 R.t).2 (by rw [← hT3.2.2.1]; exact R.in_target hq)⟩, by rwa [hA2q]⟩
  have hqVm0 : R1.center ∈ Vm0 := ⟨hqB0, by rw [← hA2q, (h4rc_sp_ang R2 (R2.in_parent hR2m)).2.1]; exact hqVt0⟩
  have hqVs0 : R.P.angle q ∈ Vs0 := ⟨hqA0, by rw [← hA1q, (h4rc_sp_ang R1 (R1.in_parent hR1m)).2.1]; exact hqVm0⟩
  have hL10 : OpModDomLiftsInto O1 0 R1.P.i (O1.UOp R1.P.i) (h1SymbolCone Vs0) := ⟨(hO1.1.1 _).1, (hO1.1.1 _).2, Set.Subset.rfl, (h4rc_cone_open hVs0o).1, (h4rc_cone_open hVs0o).2, fun pt hpt => (h4rc_sp_srcSub R1 hpt.1.1.1.1.2 hpt.2).1.1, fun pt hpt => ⟨((hMod1.2.1 _ _ _).mp (h4rc_sp_srcSub R1 hpt.1.1.1.1.2 hpt.2).1.1).2, hMod1.2.2.1 _ pt (h4rc_sp_srcSub R1 hpt.1.1.1.1.2 hpt.2).1.1⟩⟩
  have hL20m : ∀ pt ∈ h1SymbolCone Vm0, pt ∈ O2.modDom 0 j := fun pt hpt => by rw [← h1j, congrArg (fun x => pt ∈ O2.modDom x R1.P.j) h10.symm]; exact (h4rc_sp_tgtSub R1 (R1.in_parent hpt.1.1.1.1.1.1) hpt.2).1.1
  have hL20 : OpModDomLiftsInto O2 0 j (O2.UOp j) (h1SymbolCone Vm0) := ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, Set.Subset.rfl, (h4rc_cone_open hVm0o).1, (h4rc_cone_open hVm0o).2, hL20m, fun pt hpt => ⟨((hMod2.2.1 j _ _).mp (hL20m pt hpt)).2, hMod2.2.2.1 j pt (hL20m pt hpt)⟩⟩
  have hL20_1 := h4rc_lift_uop_transp h10.symm h1j.symm hL20; have hL20_0 := h4rc_lift_uop_transp rfl h1j.symm hL20; have hL20_2 := h4rc_lift_uop_transp rfl h2i.symm hL20
  have hL30m : ∀ pt ∈ h1SymbolCone Vt0, pt ∈ O3.modDom 0 k := fun pt hpt => by rw [← h2j, congrArg (fun x => pt ∈ O3.modDom x R2.P.j) h20.symm]; exact (h4rc_sp_tgtSub R2 (R2.in_parent hpt.1.1.1.1.2) hpt.2).1.1
  have hL30_k : OpModDomLiftsInto O3 0 k (O3.UOp k) (h1SymbolCone Vt0) := ⟨(hO3.1.1 k).1, (hO3.1.1 k).2, Set.Subset.rfl, (h4rc_cone_open hVt0o).1, (h4rc_cone_open hVt0o).2, hL30m, fun pt hpt => ⟨((hMod3.2.1 k _ _).mp (hL30m pt hpt)).2, hMod3.2.2.1 k pt (hL30m pt hpt)⟩⟩
  have hL30 := h4rc_lift_uop_transp h20.symm h2j.symm hL30_k
  let Im : F1ConeCoverIdx := ((false, false), false); let zm : F1QuadricPt := (1, q2.2, q2.1, q2.1 * q2.2)
  have hzm : zm ∈ f1SkyConeSlitDom Im := ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by ring⟩, fun h => not_le.mpr (zero_lt_one' ℝ) (by have h2 : (1 : ℂ).re ≤ 0 := h.2; rwa [Complex.one_re] at h2)⟩
  have hpm : h1RootOpMarkV1 Im zm = ((q2.1, q2.2), 1) := Prod.ext (Prod.ext (div_one q2.1) (div_one q2.2)) rfl
  let hv0 : H1SymbolSection (h1SymbolCone Vs0) := ⟨v.val, h4rc_mod_an_mono (W2 := h1SymbolCone Vs) (fun pt (h : pt ∈ h1SymbolCone Vs0) => (⟨h.1.1.1.1.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Vs ∧ pt.2 ≠ 0)) (h4rc_cone_open hVs0o).1 (h4rc_cone_open hVs0o).2 v.property⟩
  have hps0 : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs0 := ⟨by change ![((h1RootOpMarkV1 Is zs).1).1, ((h1RootOpMarkV1 Is zs).1).2] ∈ Vs0; rw [hps, h4rc_fin2_eta]; exact hqVs0, hs.2⟩
  have hpm0 : h1RootOpMarkV1 Im zm ∈ h1SymbolCone Vm0 := ⟨by change ![((h1RootOpMarkV1 Im zm).1).1, ((h1RootOpMarkV1 Im zm).1).2] ∈ Vm0; rw [hpm, ← h1c]; exact hqVm0, by rw [hpm]; exact one_ne_zero⟩
  have hpt0' : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt0 := ⟨by change ![((h1RootOpMarkV1 It zt).1).1, ((h1RootOpMarkV1 It zt).1).2] ∈ Vt0; rw [hpt, h4rc_fin2_eta]; exact hqVt0, ht.2⟩
  rcases (hSlitProp hO1 hO2 (h10.symm ▸ h4rc_localSkyData_at_zero hO2) hc1).1 R1 |>.2 R1.center hR1m Vs0 Vm0 hVs0o (fun _ h => ⟨h.1.1.1.2, h.1.1.2⟩) hVm0o (fun _ h => h.1.1.1.1.1) (fun w hw => ⟨hw.1.2, by rw [(h4rc_sp_ang R1 (R1.in_parent hw.1.1.1.1.1)).2.1]; exact hw⟩) (fun _ hz => hz.2) (O1.UOp R1.P.i) (O2.UOp R1.P.j) hL10 hL20_1 Is Im zs zm hzs hzm (by rw [hps, hA1q]) (by rw [hpm, h1c]; rfl) hps0 hpm0 hv0 with ⟨hf1, hEq1, _⟩
  rcases (hSlitProp hO2 hO3 (h20.symm ▸ h4rc_localSkyData_at_zero hO3) hc2).1 R2 |>.2 q hR2m Vm0 Vt0 hVm0o (fun _ h => ⟨h.1.1.1.1.2, h.1.1.1.2⟩) hVt0o (fun _ h => h.1.1.1.2) (fun u hu => ⟨hu.2, by rw [(h4rc_sp_ang R2 (R2.in_parent hu.1.1.1.2)).2.1]; exact hu⟩) (fun _ hw => hw.2) (O2.UOp R2.P.i) (O3.UOp R2.P.j) hL20_2 hL30 Im It zm zt hzm hzt (by rw [hpm, hA2q, h1c]; rfl) hpt hpm0 hpt0' ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩ with ⟨hf2, hEq2, _⟩
  clear hc1 hc2 hSlitProp
  rcases hSame1.2.2.2.2 R.s 0 R.source_base (h1RootOpMarkV1 Is zs) ⟨(hVs hs.1).2, hs.2⟩ with ⟨hs0, _, e1, hE1r, hE1f, _⟩
  rcases hE1f ⟨Us, h1SymbolCone Vs, R.source_index ▸ Ls, hs, v⟩ with ⟨L1a, hE1a⟩
  have hSrcEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C1' R.source_base R.source_index) 0 (Set.mem_singleton _) (C1'.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C1 R1.source_base R1.source_index) 0 (Set.mem_singleton _) (C1.flat 0) Is zs ⟨hps0.1.1.1.2, hs.2⟩ (Quot.mk _ ⟨O1.UOp R1.P.i, h1SymbolCone Vs0, hL10, hps0, hv0⟩) := by
    simp only [h1GermSlitReadV1, hFl1]; congr 1
    have hi1' : C1.index (old1 R.s) = R1.P.i := (hi1 R.s).trans (congrArg p1 R.source_index) |>.trans h1i.symm
    exact (h4rc_singleSlice_read_rep C1' R.source_base R.source_index (h1RootOpMarkV1 Is zs) ⟨(hVs hs.1).2, hs.2⟩ Us (h1SymbolCone Vs) Ls hs v).trans <|
      (hE1r _).trans <| (congrArg _ hE1a).trans <|
      (h4rc_singleSlice_read_rep_symm C1 hs0 hi1' _ _ _ _ _ _ _).trans <|
      (congrArg _ (h4rc_germ_restrict (hi1' ▸ L1a) hL10 hs hps0 (fun pt (h : pt ∈ h1SymbolCone Vs0) => (⟨h.1.1.1.1.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Vs ∧ pt.2 ≠ 0)) v hv0 (fun _ _ _ => rfl))).trans <|
      h4rc_same_index_read hO1 C1 hs0 R1.source_base hi1' R1.source_index (fun _ h => h.1.2) (fun _ h => h.1.1.2) hL10 hps0 hv0
  have hR1t0 : (0 : MPt) ∈ C2.X R1.t := (congrArg (fun x => x ∈ C2.X R1.t) h10).mp ((congrArg (fun S => c1.affHom.base 0 ∈ S) (congrFun hT1.2.1 R1.t)).mp R1.target_base)
  have hR1tIdx : C2.index R1.t = R1.P.j := (congrFun hT1.1 R1.t).symm.trans R1.target_index
  have hMidEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h10.symm ▸ C2) R1.target_base R1.target_index) (c1.affHom.base 0) (Set.mem_singleton _) ((h10.symm ▸ C2).flat (c1.affHom.base 0)) Im zm ⟨R1.in_target hpm0.1.1.1.1.1.1, hpm0.2⟩ (Quot.mk _ ⟨O2.UOp R1.P.j, h1SymbolCone Vm0, hL20_1, hpm0, ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C2 R2.source_base R2.source_index) 0 (Set.mem_singleton _) (C2.flat 0) Im zm ⟨hpm0.1.1.1.1.2, hpm0.2⟩ (Quot.mk _ ⟨O2.UOp R2.P.i, h1SymbolCone Vm0, hL20_2, hpm0, ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩⟩) := by
    simp only [h1GermSlitReadV1, hT1.2.2.2.1]; congr 1
    have hT1r := hT1.2.2.2.2.2 R1.t R1.target_base hR1t0 R1.target_index hR1tIdx (h1RootOpMarkV1 Im zm) ⟨R1.in_target hpm0.1.1.1.1.1.1, hpm0.2⟩ ⟨by rw [← hT1.2.2.1]; exact R1.in_target hpm0.1.1.1.1.1.1, hpm0.2⟩ (O2.UOp R1.P.j) (h1SymbolCone Vm0) hL20_1 hL20_0 hpm0 ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩
    have hS_eq : ∀ {i1 i2 : ι₂} (_ : i1 = i2) (hI1 : C2.index R1.t = i1) (hI2 : C2.index R2.s = i2)
        (L1 : OpModDomLiftsInto O2 0 i1 (O2.UOp i1) (h1SymbolCone Vm0)) (L2 : OpModDomLiftsInto O2 0 i2 (O2.UOp i2) (h1SymbolCone Vm0))
        (hp1 : h1RootOpMarkV1 Im zm ∈ h1SymbolCone (C2.V R1.t)) (hp2 : h1RootOpMarkV1 Im zm ∈ h1SymbolCone (C2.V R2.s)),
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 C2 hR1t0 hI1) 0 (Set.mem_singleton _) (h1RootOpMarkV1 Im zm) hp1 (Quot.mk _ ⟨O2.UOp i1, h1SymbolCone Vm0, L1, hpm0, ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩⟩) =
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 C2 R2.source_base hI2) 0 (Set.mem_singleton _) (h1RootOpMarkV1 Im zm) hp2 (Quot.mk _ ⟨O2.UOp i2, h1SymbolCone Vm0, L2, hpm0, ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩⟩) := by
      rintro i1 _ rfl hI1 hI2 L1 L2 hp1 hp2
      exact h4rc_same_index_read hO2 C2 hR1t0 R2.source_base hI1 hI2 (fun _ h => h.1.1.2) (fun _ h => h.1.1.1.2) L1 hpm0 ⟨c1.FMod R1.P.i R1.P.j v.val, hf1⟩
    exact hT1r.trans (hS_eq (h1j.trans h2i.symm) hR1tIdx R2.source_index hL20_0 hL20_2 _ _)
  have hRt0 : (0 : MPt) ∈ C3'.X R.t := (congrArg (fun x => x ∈ C3'.X R.t) hg0).mp ((congrArg (fun S => g.base 0 ∈ S) (congrFun hT3.2.1 R.t)).mp R.target_base)
  have hRtIdx : C3'.index R.t = b := (congrFun hT3.1 R.t).symm.trans R.target_index
  have hLt0 := h4rc_lift_transp hg0 rfl Lt
  have hR2t0 : (0 : MPt) ∈ C3.X R2.t := (congrArg (fun x => x ∈ C3.X R2.t) h20).mp ((congrArg (fun S => c2.affHom.base 0 ∈ S) (congrFun hT2.2.1 R2.t)).mp R2.target_base)
  have hR2tIdx : C3.index R2.t = R2.P.j := (congrFun hT2.1 R2.t).symm.trans R2.target_index
  have hL30_0 := h4rc_lift_uop_transp h20 rfl hL30
  rcases hSame3.2.2.2.2 R.t 0 hRt0 (h1RootOpMarkV1 It zt) ⟨by rw [← hT3.2.2.1]; exact R.in_target (hVt ht.1), ht.2⟩ with ⟨ht0, _, e3, hE3r, hE3f, _⟩
  rcases hE3f ⟨Ut, h1SymbolCone Vt, hRtIdx ▸ hLt0, ht, ⟨F3 a b v.val, hf⟩⟩ with ⟨L3a, hE3a⟩
  have hTgtEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hg0.symm ▸ C3') R.target_base R.target_index) (g.base 0) (Set.mem_singleton _) ((hg0.symm ▸ C3').flat (g.base 0)) It zt ⟨R.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨F3 a b v.val, hf⟩⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h20.symm ▸ C3) R2.target_base R2.target_index) (c2.affHom.base 0) (Set.mem_singleton _) ((h20.symm ▸ C3).flat (c2.affHom.base 0)) It zt ⟨R2.in_target hpt0'.1.1.1.1.2, ht.2⟩ (Quot.mk _ ⟨O3.UOp R2.P.j, h1SymbolCone Vt0, hL30, hpt0', ⟨c2.FMod R2.P.i R2.P.j (c1.FMod R1.P.i R1.P.j v.val), hf2⟩⟩) := by
    simp only [h1GermSlitReadV1, hT3.2.2.2.1, hT2.2.2.2.1, hFl3]; congr 1
    have hi3' : C3.index (old3 R.t) = R2.P.j := (hi3 R.t).trans (congrArg p3 hRtIdx) |>.trans h2j.symm
    have hT3r := hT3.2.2.2.2.2 R.t R.target_base hRt0 R.target_index hRtIdx (h1RootOpMarkV1 It zt) ⟨R.in_target (hVt ht.1), ht.2⟩ ⟨by rw [← hT3.2.2.1]; exact R.in_target (hVt ht.1), ht.2⟩ Ut (h1SymbolCone Vt) Lt hLt0 ht ⟨F3 a b v.val, hf⟩
    have hS3r := h4rc_singleSlice_read_rep C3' hRt0 hRtIdx (h1RootOpMarkV1 It zt) ⟨by rw [← hT3.2.2.1]; exact R.in_target (hVt ht.1), ht.2⟩ Ut (h1SymbolCone Vt) hLt0 ht ⟨F3 a b v.val, hf⟩
    have hT2r := hT2.2.2.2.2.2 R2.t R2.target_base hR2t0 R2.target_index hR2tIdx (h1RootOpMarkV1 It zt) ⟨R2.in_target hpt0'.1.1.1.1.2, ht.2⟩ ⟨by rw [← hT2.2.2.1]; exact R2.in_target hpt0'.1.1.1.1.2, ht.2⟩ (O3.UOp R2.P.j) (h1SymbolCone Vt0) hL30 hL30_0 hpt0' ⟨c2.FMod R2.P.i R2.P.j (c1.FMod R1.P.i R1.P.j v.val), hf2⟩
    exact hT3r.trans <| hS3r.trans <| (hE3r _).trans <| (congrArg _ hE3a).trans <|
      (h4rc_singleSlice_read_rep_symm C3 ht0 hi3' _ _ _ _ _ _ _).trans <|
      (congrArg _ (h4rc_germ_restrict (hi3' ▸ L3a) hL30_0 ht hpt0' (fun pt (h : pt ∈ h1SymbolCone Vt0) => (⟨h.1.1.1.1.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Vt ∧ pt.2 ≠ 0)) ⟨F3 a b v.val, hf⟩ ⟨c2.FMod R2.P.i R2.P.j (c1.FMod R1.P.i R1.P.j v.val), hf2⟩ (fun _ _ _ => by simp only [F3, Function.comp_apply, h1i, h1j, h2i, h2j]; rfl))).trans <|
      (h4rc_same_index_read hO3 C3 ht0 hR2t0 hi3' hR2tIdx (fun _ h => h.1.2) (fun _ h => h.1.1.2) hL30_0 hpt0' ⟨c2.FMod R2.P.i R2.P.j (c1.FMod R1.P.i R1.P.j v.val), hf2⟩).trans hT2r.symm
  have hCf1 : O1.coneFrame 0 ≠ 0 := by rcases h4rc_mod hO1 with ⟨W, hWn, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩; exact hne 0 (mem_of_mem_nhds hWn)
  have hCf2 : O2.coneFrame 0 ≠ 0 := by rcases h4rc_mod hO2 with ⟨W, hWn, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩; exact hne 0 (mem_of_mem_nhds hWn)
  have hqAngleD : ((R.P.angle q 0, R.P.angle q 1), 1) ∈ O1'.modDom 0 a :=
    (h4rc_sp_srcSub R (by rw [h4rc_fin2_eta]; exact (hVs (by have h := hs.1; change ![((h1RootOpMarkV1 Is zs).1).1, ((h1RootOpMarkV1 Is zs).1).2] ∈ Vs at h; rw [hps, h4rc_fin2_eta] at h; exact h)).1) one_ne_zero).1.1
  have hKs1 : O1.skyFrame 0 i (R.P.angle q 0, R.P.angle q 1) ≠ 0 := (h4rc_skyFrame_ne hMod1 i _ ((h4rc_ref_cone hRef1).2.2.1 a hqAngleD)).2
  have hKs2 : O2.skyFrame 0 j q2 ≠ 0 := (h4rc_skyFrame_ne hMod2 j _ (by have h := hD2.1.1.1; rwa [h10] at h)).2
  have hCalIn : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by change (1 : ℂ) * 0 = 0 * 0; rw [mul_zero, mul_zero]⟩, fun h => not_le.mpr (zero_lt_one' ℝ) (by have h2 : (1 : ℂ).re ≤ 0 := h.2; rwa [Complex.one_re] at h2)⟩
  have hNuM : h1ProjectiveFlatReadV1 (C2.flat 0) Im zm ≠ 0 := div_ne_zero ((C2.flat_iso 0 ⟨R2.s, R2.source_base⟩).2.1 Im zm hzm) ((C2.flat_iso 0 ⟨R2.s, R2.source_base⟩).2.1 ((false, false), false) f1CalibratedConePt hCalIn)
  have hNuS : h1ProjectiveFlatReadV1 (C1'.flat 0) Is zs ≠ 0 := by rw [hFl1]; exact div_ne_zero ((C1.flat_iso 0 ⟨R1.s, R1.source_base⟩).2.1 Is zs hzs) ((C1.flat_iso 0 ⟨R1.s, R1.source_base⟩).2.1 ((false, false), false) f1CalibratedConePt hCalIn)
  have hUeq : g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 (R.P.angle q 0, R.P.angle q 1)) a) =
      c2.affHom.unit j k (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q2) j) * c1.affHom.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (R.P.angle q 0, R.P.angle q 1)) i) :=
    hUnitComp a b (R.P.angle q 0, R.P.angle q 1) q2 (q 0, q 1)
      (((h4rc_mod0 hO1').2.1 a _ 1).mp hqAngleD).2
      (((hMod2.2.1 j q2 1).mp (by have h := hD2.1.1.1; rwa [h10] at h)).2)
      (((h4rc_mod0 hO3').2.1 b (q 0, q 1) 1).mp (by rw [congrArg (fun x => ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom x b) hg0.symm]; exact (h4rc_sp_tgtSub R (by rw [h4rc_fin2_eta]; exact R.in_parent hq) one_ne_zero).1.1)).2
      (hF1' (R.P.angle q 0, R.P.angle q 1) (by rw [congrArg (fun x => O3'.Q x (O3'.modPatch b).1 (O3'.modPatch b).2 (q 0, q 1)) hg0.symm]; exact (h4rc_sp_ang R (R.in_parent hq)).2.2)) hM2'
  have hCfR : R2.contactFactor q * R1.contactFactor R1.center = R.contactFactor q := by
    have h1c' : (R1.center 0, R1.center 1) = q2 := by rw [h1c]; rfl
    exact h4rc_cf_mul_full hKs1 hKs2 (by rw [h1i, h1j, hA1q]) (by rw [h2i, h2j, hA2q, h1c']) hUeq
      (by rw [h1i, hA1q]) ((h4rc_ref_cone hRef1).2.2.2 a _)
      (by rw [h2i, hA2q, h1c']) (by rw [h1j, h1c']; exact congrArg (fun x => O2.skyFrame x j q2) h10)
      (by rw [h2j]; exact congrArg (fun x => O3.skyFrame x k (q 0, q 1)) h20)
      ((congrArg (fun x => O3'.skyFrame x b (q 0, q 1)) hg0).trans ((h4rc_ref_cone hRef3).2.2.2 b _))
  have hMain : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hg0.symm ▸ C3') R.target_base R.target_index) (g.base 0) (Set.mem_singleton _) ((hg0.symm ▸ C3').flat (g.base 0)) It zt ⟨R.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨F3 a b v.val, hf⟩⟩) * h1ProjectiveFlatReadV1 (C1'.flat 0) Is zs =
      ((O3'.coneFrame (g.base 0) / O1'.coneFrame 0) * R.contactFactor q) * h1GermSlitReadV1 (h4SingleRootSliceLineV1 C1' R.source_base R.source_index) 0 (Set.mem_singleton _) (C1'.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) * h1ProjectiveFlatReadV1 ((hg0.symm ▸ C3').flat (g.base 0)) It zt :=
    h4rc_slit_chain_full hNuM hCf1 hCf2 hTgtEq hMidEq hSrcEq
      (congrArg (fun f => h1ProjectiveFlatReadV1 f Is zs) hFl1)
      (congrArg (fun f => h1ProjectiveFlatReadV1 f Im zm) hT1.2.2.2.1)
      (congrArg (fun f => h1ProjectiveFlatReadV1 f It zt) hT2.2.2.2.1)
      ((congrArg (fun f => h1ProjectiveFlatReadV1 f It zt) hT3.2.2.2.1).trans (congrArg (fun f => h1ProjectiveFlatReadV1 f It zt) hFl3))
      (congrFun (h4rc_ref_cone hRef1).2.1 0) (congrArg O2.coneFrame h10) (congrArg O3.coneFrame h20)
      ((congrArg O3'.coneFrame hg0).trans (congrFun (h4rc_ref_cone hRef3).2.1 0)) hCfR hEq1 hEq2
  refine ⟨hMain, fun hSrcMark => ?_⟩
  rw [hps, hpt]; dsimp only [H4RootedPhysicalSliceWindowV1.contactFactor] at hMain
  exact h4rc_slit_mark_full hNuS hCf1 hKs1 (congrFun (h4rc_ref_cone hRef1).2.1 0) ((h4rc_ref_cone hRef1).2.2.2 a _) hMain (by rwa [hps] at hSrcMark)

private lemma h4rc_part1_op_all (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => c1.affHom.base 0) r2}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => c2.affHom.base 0) r3}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h1PhiOp : ∀ a b, O1'.phiOp a b = O1.phiOp (p1 a) (p1 b))
    (h1COp : ∀ a b c, O1'.COp a b c = O1.COp (p1 a) (p1 b) (p1 c))
    (h3P : ∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b) ∧ O3'.cY a b = O3.cY (p3 a) (p3 b))
    (h3PhiOp : ∀ a b, O3'.phiOp a b = O3.phiOp (p3 a) (p3 b))
    (h3COp : ∀ a b c, O3'.COp a b c = O3.COp (p3 a) (p3 b) (p3 c))
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 Ct2)
    (hgArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g (c2.spin * c1.spin))
    (hgInvV : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a → atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a)
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧ Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)))
    (hDov : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2)))
    (hD3 : ∀ a1 a2 a3 b1 b2 b3, opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆ opCompD3 O2 O3 c2.affHom (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3) (opCompD3 O1 O2 c1.affHom (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) :
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 => f1ZProd 0 0 (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))
    (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b) (k3 a b) (opCompPhaseMap O1' g a b)) ∧
    (∀ a1 a2 b1 b2, let Dov := opCompDov O1' O3' g a1 a2 b1 b2; f1ZIsAnalytic 0 Dov (T3 a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (T3 a1 a2 b1 b2) ∧ f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T3 a1 a2 b1 b2)) (T3 a1 a2 b1 b2)) f1ZOne ∧ f1ZEqOn Dov (f1ZProd 0 0 (T3 a1 a2 b1 b2) (f1ZAdjoint 0 (T3 a1 a2 b1 b2))) f1ZOne ∧ ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1'.UOp a2 → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov → Set.MapsTo (fun q => opCompPhaseMap O1' g a2 b2 (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) V_tgt V_src → ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k3 a1 b1 (O1'.phiOp a1 a2 P)) (f1ZProd m 0 (f1ZProd 0 m (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (k3 a2 b2 P))) (f1ZAdjoint 0 (T3 a1 a2 b1 b2)))) ∧
    (∀ a1 a2 a3 b1 b2 b3, f1ZEqOn (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3) (f1ZProd 0 0 (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3))) (O3'.COp b1 b2 b3)) (f1ZProd 0 0 (k3 a1 b1 (O1'.COp a1 a2 a3)) (T3 a1 a3 b1 b3))) := by
  intro k3 T3
  rcases hc1 with ⟨h1Arr, _, _, _, hc1k, hc1T, hc1C, _⟩
  rcases hc2 with ⟨h2Arr, _, _, _, hc2k, hc2T, hc2C, _⟩
  have hAt2 := h4rc_at hO2
  have hOcG := h4rc_comp_open_conic hO1' hO3' hgArr; have hOc1 := h4rc_comp_open_conic hO1 hO2 h1Arr; have hOc2 := h4rc_comp_open_conic hO2 hO3 h2Arr
  have hDtgtO : ∀ a b, opCompDtgt O1' O3' g a b = {q ∈ opCompDtgt O1' O3' g a b | atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a ∈ g.Vsrc a} := fun a b => Set.ext fun q => ⟨fun h => ⟨h, hgInvV a b _ h.2.1 h.2.2.1⟩, fun h => h.1⟩
  have hDovO : ∀ a1' a2' b1' b2', opCompDov O1' O3' g a1' a2' b1' b2' = {q ∈ opCompDov O1' O3' g a1' a2' b1' b2' | atlasCoord O1'.phiY (g.fInv (b1', f1PhaseToContact q)) a1' ∈ g.Vsrc a1' ∧ atlasCoord O1'.phiY (g.fInv (b2', O3'.phiY b1' b2' (f1PhaseToContact q))) a2' ∈ g.Vsrc a2'} := fun a1' a2' b1' b2' => Set.ext fun q => ⟨fun h => ⟨h, hgInvV a1' b1' _ h.2.1 h.2.2.2.1, hgInvV a2' b2' _ h.2.2.1 h.2.2.2.2.1⟩, fun h => h.1⟩
  have hD3O : ∀ a1' a2' a3' b1' b2' b3', opCompD3 O1' O3' g a1' a2' a3' b1' b2' b3' = {q ∈ opCompD3 O1' O3' g a1' a2' a3' b1' b2' b3' | atlasCoord O1'.phiY (g.fInv (b1', f1PhaseToContact q)) a1' ∈ g.Vsrc a1' ∧ atlasCoord O1'.phiY (g.fInv (b2', O3'.phiY b1' b2' (f1PhaseToContact q))) a2' ∈ g.Vsrc a2' ∧ atlasCoord O1'.phiY (g.fInv (b3', O3'.phiY b1' b3' (f1PhaseToContact q))) a3' ∈ g.Vsrc a3'} := fun a1' a2' a3' b1' b2' b3' => Set.ext fun q => ⟨fun h => ⟨h, hgInvV a1' b1' _ h.2.1 h.2.2.2.2.1, hgInvV a2' b2' _ h.2.2.1 h.2.2.2.2.2.1, hgInvV a3' b3' _ h.2.2.2.1 h.2.2.2.2.2.2.1⟩, fun h => h.1⟩
  have hc1U : ∀ i1 i2 j1 j2, g5IsNormalizedUnitary (opCompDov O1 O2 c1.affHom i1 i2 j1 j2) (c1.TOp i1 i2 j1 j2) := fun i1 i2 j1 j2 => ⟨(hc1T i1 i2 j1 j2).1, (hc1T i1 i2 j1 j2).2.1, (hc1T i1 i2 j1 j2).2.2.1, (hc1T i1 i2 j1 j2).2.2.2.1⟩
  have hc2U : ∀ j1 j2 k1 k2, g5IsNormalizedUnitary (opCompDov O2 O3 c2.affHom j1 j2 k1 k2) (c2.TOp j1 j2 k1 k2) := fun j1 j2 k1 k2 => ⟨(hc2T j1 j2 k1 k2).1, (hc2T j1 j2 k1 k2).2.1, (hc2T j1 j2 k1 k2).2.2.1, (hc2T j1 j2 k1 k2).2.2.2.1⟩
  have hDov21 : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O3' g a1 a2 b1 b2 → opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q ∈ {q ∈ opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2) | atlasCoord O1.phiY (c1.affHom.fInv (mid b1, f1PhaseToContact q)) (p1 a1) ∈ c1.affHom.Vsrc (p1 a1) ∧ atlasCoord O1.phiY (c1.affHom.fInv (mid b2, O2.phiY (mid b1) (mid b2) (f1PhaseToContact q))) (p1 a2) ∈ c1.affHom.Vsrc (p1 a2)} := fun a1 a2 b1 b2 q hq => by
    have hD := hDov a1 a2 b1 b2; have hO2op := (hD.2.1 hq).1
    have hq20 : (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q).2 0 ≠ 0 := (h4rc_uop hO2 (mid b1)).1 ((hO2.1.2.1 (mid b1) (mid b2)).2.2 hO2op)
    have hC2' := h4rc_comp_phase_comm hO2 hO3 h2Arr (hD.1 hq).1 (hD.1 hq).2.1 (hD.1 hq).2.2.1 (hD.1 hq).2.2.2.1 (hD.1 hq).2.2.2.2.1 (hD.2.2 q hq).1 (hD.2.2 q hq).2
    have hY22 : O2.phiY (mid b1) (mid b2) (f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q)) = f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b2) (p3 b2) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) := by
      rw [(h3P b1 b2).1, (h3P b1 b2).2, hC2']; exact (h4rc_recovers _ (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 (h4rc_lb hO2) ((h4rc_oop hO2 _ _).1 hO2op))) hq20)).symm
    exact ⟨hD.2.1 hq, (hDtgt a1 b1).2.2.2 q ⟨(hO3'.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩, by rw [hY22]; exact (hDtgt a2 b2).2.2.2 _ ((hOcG.2.1 a1 a2 b1 b2).2.2 ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.1⟩).1⟩
  refine ⟨fun a b => ?_, fun a1 a2 b1 b2 => ?_, fun a1 a2 a3 b1 b2 b3 => ?_⟩
  · let Um := {q ∈ opCompDtgt O1 O2 c1.affHom (p1 a) (mid b) | atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact q)) (p1 a) ∈ c1.affHom.Vsrc (p1 a) ∧ opCompPhaseMap O1 c1.affHom (p1 a) (mid b) q ∈ O1'.UOp a}
    have hUmo : IsOpen Um := h4rc_isOpen_iff ((hOc1.1 (p1 a) (mid b)).2.2.isOpen_inter_preimage (hOc1.1 (p1 a) (mid b)).1 (hO1'.1.1 a).1) fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    have hUmc : f1IsConic Um := fun q hq c hc => ⟨((hOc1.1 (p1 a) (mid b)).2.1 q ⟨hq.1, hq.2.1⟩ c hc).1, ((hOc1.1 (p1 a) (mid b)).2.1 q ⟨hq.1, hq.2.1⟩ c hc).2, by rw [h4rc_opPhase_smul _ _ _ _ hc]; exact (hO1'.1.1 a).2 _ hq.2.2 c hc⟩
    have hC := h4rc_sheaf_comp hUmo hUmc (fun q hq => ⟨(hDtgt a b).2.1 hq, (hDtgt a b).2.2.2 q hq, by rw [← (hDtgt a b).2.2.1 q hq]; exact hq.2.2.2⟩) ((hOc1.1 (p1 a) (mid b)).2.2.mono fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc) (h4rc_sheaf_mono (hRef1.1 a).2.2 (fun _ h => h.1) (hc1k (p1 a) (mid b))) (h4rc_sheaf_mono (fun _ h => h.1.1) (hDtgt a b).1 (hc2k (mid b) (p3 b)))
    exact fun V1 V2 h1o h1c h1s h2o h2c h2s hM => by
      have hEq := hC V1 V2 h1o h1c h1s h2o h2c h2s (fun q hq => by change opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q) ∈ V1; rw [← (hDtgt a b).2.2.1 q (h2s hq)]; exact hM hq)
      exact ⟨hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, fun m P hP => ⟨(hEq.2.2.2.2.1 m P hP).1, fun q hq => by rw [(hEq.2.2.2.2.1 m P hP).2 q hq]; change f1Principal m P (opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) = _; rw [← (hDtgt a b).2.2.1 q (h2s hq)]⟩, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2⟩
  · set i1 := p1 a1; set i2 := p1 a2; set j1 := mid b1; set j2 := mid b2; set k1 := p3 b1; set k2 := p3 b2
    let Um1 := {q ∈ opCompDtgt O1 O2 c1.affHom i1 j1 | atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) i1 ∈ c1.affHom.Vsrc i1}
    let Um2 := {q ∈ opCompDov O1 O2 c1.affHom i2 i1 j2 j1 | atlasCoord O1.phiY (c1.affHom.fInv (j2, f1PhaseToContact q)) i2 ∈ c1.affHom.Vsrc i2 ∧ atlasCoord O1.phiY (c1.affHom.fInv (j1, O2.phiY j2 j1 (f1PhaseToContact q))) i1 ∈ c1.affHom.Vsrc i1}
    let Dm := {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 | atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) i1 ∈ c1.affHom.Vsrc i1 ∧ atlasCoord O1.phiY (c1.affHom.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ c1.affHom.Vsrc i2}
    let Dt := opCompDov O1' O3' g a1 a2 b1 b2; let Ut2 := opCompDov O1' O3' g a2 a1 b2 b1
    have hDtO : IsOpen Dt := by rw [show Dt = _ from hDovO a1 a2 b1 b2]; exact (hOcG.2.1 a1 a2 b1 b2).1
    have hDtC : f1IsConic Dt := by rw [show Dt = _ from hDovO a1 a2 b1 b2]; exact (hOcG.2.1 a1 a2 b1 b2).2.1
    have hUt2O : IsOpen Ut2 := by rw [show Ut2 = _ from hDovO a2 a1 b2 b1]; exact (hOcG.2.1 a2 a1 b2 b1).1
    have hUt2C : f1IsConic Ut2 := by rw [show Ut2 = _ from hDovO a2 a1 b2 b1]; exact (hOcG.2.1 a2 a1 b2 b1).2.1
    have hSymMap : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) Dm Um2 := fun q hq => by
      have hY12 := (h4rc_oop hO2 j1 j2).1 hq.1.1
      have hRec : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) := h4rc_recovers (O2.phiY j1 j2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 (h4rc_lb hO2) hY12)) ((h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)))
      have hInv := hAt2.2.2.2.2.2.1 j1 j2 _ hY12; have hC12 := h4rc_comp_phase_comm hO1 hO2 h1Arr hq.1.1 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1 hq.2.1 hq.2.2
      exact ⟨⟨(h4rc_oop hO2 j1 j2).2 hq.1.1, by rw [hRec]; exact hq.1.2.2.1, by rw [hRec, hInv]; exact hq.1.2.1, by rw [hRec]; exact hq.1.2.2.2.2.1, by rw [hRec, hInv]; exact hq.1.2.2.2.1, by rw [hC12]; exact (h4rc_oop hO1 i1 i2).2 hq.1.2.2.2.2.2.1, by rw [h4rc_sym_comp hO2 ((h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)) hY12 (hAt2.2.2.2.2.1 j1 j2 hY12), h4rc_sym_id hO2 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)]; exact (hO1.1.2.1 i1 i2).2.2 hq.1.2.2.2.2.2.1⟩, by rw [hRec]; exact hq.2.2, by rw [hRec, hInv]; exact hq.2.1⟩
    have hSymMapT : Set.MapsTo (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2)) Dt Ut2 := fun q hq => by
      have hY12 := (h4rc_oop hO3' b1 b2).1 hq.1
      have hRec : f1PhaseToContact (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q) = O3'.phiY b1 b2 (f1PhaseToContact q) := h4rc_recovers (O3'.phiY b1 b2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero (h4rc_c_ne (h4rc_at hO3') (h4rc_lb hO3') hY12)) ((h4rc_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq.1)))
      have hInv := (h4rc_at hO3').2.2.2.2.2.1 b1 b2 _ hY12; have hC12 := h4rc_comp_phase_comm hO1' hO3' hgArr hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 (hgInvV a1 b1 _ hq.2.1 hq.2.2.2.1) (hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.1)
      exact ⟨(h4rc_oop hO3' b1 b2).2 hq.1, by rw [hRec]; exact hq.2.2.1, by rw [hRec, hInv]; exact hq.2.1, by rw [hRec]; exact hq.2.2.2.2.1, by rw [hRec, hInv]; exact hq.2.2.2.1, by rw [hC12]; exact (h4rc_oop hO1' a1 a2).2 hq.2.2.2.2.2.1, by rw [h4rc_sym_comp hO3' ((h4rc_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq.1)) hY12 ((h4rc_at hO3').2.2.2.2.1 b1 b2 hY12), h4rc_sym_id hO3' ((hO3'.1.2.1 b1 b2).2.2 hq.1)]; exact (hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
    have hRes := hOpComp.1 (O1.UOp i1) (O1.OOp i2 i1) Um1 Um2 (opCompDtgt O1' O3' g a1 b1) Ut2 (O1.OOp i1 i2) Dm Dt ∅ ∅ ∅
      (opCompPhaseMap O1 c1.affHom i1 j1) (opCompPhaseMap O1 c1.affHom i2 j2) (opCompPhaseMap O2 c2.affHom j1 k1) (opCompPhaseMap O2 c2.affHom j2 k2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2))
      (c1.kOp i1 j1) (c1.kOp i2 j2) (c2.kOp j1 k1) (c2.kOp j2 k2) (O1.phiOp i1 i2) (O2.phiOp j1 j2) (O3'.phiOp b1 b2)
      (c1.TOp i1 i2 j1 j2) (c1.TOp i2 i1 j2 j1) f1ZZero (c2.TOp j1 j2 k1 k2) (c2.TOp j2 j1 k2 k1) f1ZZero f1ZZero f1ZZero f1ZZero
      (hO1.1.1 i1).1 (hO1.1.1 i1).2 (hO1.1.2.1 i2 i1).1 (hO1.1.2.1 i2 i1).2.1 (hOc1.1 i1 j1).1 (hOc1.1 i1 j1).2.1 (hOc1.2.1 i2 i1 j2 j1).1 (hOc1.2.1 i2 i1 j2 j1).2.1
      (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).1) (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).2.1) hUt2O hUt2C
      (hO1.1.2.1 i1 i2).1 (hO1.1.2.1 i1 i2).2.1 (hO1.1.2.1 i1 i2).2.2 (hOc1.2.1 i1 i2 j1 j2).1 (hOc1.2.1 i1 i2 j1 j2).2.1 (fun _ h => ⟨⟨(hO2.1.2.1 j1 j2).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩)
      hDtO hDtC (fun _ h => ⟨(hO3'.1.2.1 b1 b2).2.2 h.1, h.2.1, h.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 h.2.2.2.2.2.1⟩)
      isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) isOpen_empty (fun _ h => h.elim) (Set.empty_subset _)
      (fun _ h => h.1.2.2.2) (fun _ h => h.1.2.2.2.2.2.1) (fun q hq => ⟨(hDtgt a1 b1).2.1 hq, (hDtgt a1 b1).2.2.2 q hq⟩) (hDov21 a2 a1 b2 b1)
      (fun _ h => (h4rc_oop hO1 i1 i2).2 h) hSymMap hSymMapT (fun _ h => h.1.2.2.2.2.2.1) (hDov21 a1 a2 b1 b2) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
      (hOc1.1 i1 j1).2.2 (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc) ((hOc1.1 i2 j2).2.2.mono fun _ h => ⟨⟨(hO2.1.2.1 j2 j1).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i1).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩) (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc)
      ((hOc2.1 j2 k2).2.2.mono fun q hq => ⟨(hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b1).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq.2.2.2.2.2.1⟩, ((hDov a2 a1 b2 b1).2.2 q hq).1⟩) (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc)
      ((h4rc_sym_cont (hAt2.2.2.2.1 j1 j2).continuousOn ((h4rc_lb hO2).1 j1 j2).continuousOn fun _ hy => h4rc_c_ne hAt2 (h4rc_lb hO2) hy).mono fun _ h => ⟨(h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 h.1.1), (h4rc_oop hO2 j1 j2).1 h.1.1⟩) (fun _ _ _ hc => h4rc_sym_smul _ _ hc)
      (h4rc_sheaf_mono Set.Subset.rfl (fun _ h => h.1) (hc1k i1 j1)) (h4rc_sheaf_mono (hO1.1.2.1 i2 i1).2.2 (fun _ (h : _ ∈ Um2) => (⟨(hO2.1.2.1 j2 j1).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i1).2.2 h.1.2.2.2.2.2.1⟩ : _ ∈ opCompDtgt O1 O2 c1.affHom i2 j2)) (hc1k i2 j2))
      (h4rc_sheaf_mono (fun _ h => h.1.1) (hDtgt a1 b1).1 (hc2k j1 k1)) (h4rc_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1) (fun q hq => (hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b1).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq.2.2.2.2.2.1⟩) (hc2k j2 k2))
      (h4rc_sheaf_mono (hO1.1.2.1 i2 i1).2.2 Set.Subset.rfl (hO1.2.1 i1 i2)) (h4rc_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1) (fun _ h => h.1.1) (hO2.2.1 j1 j2)) (h4rc_sheaf_mono (fun _ h => (hO3'.1.2.1 b2 b1).2.2 h.1) (fun _ h => h.1) (hO3'.2.1 b1 b2))
      (h4rc_unit_mono (hOc1.2.1 i1 i2 j1 j2).1 (hOc1.2.1 i1 i2 j1 j2).2.1 (fun _ h => h.1) (hc1U i1 i2 j1 j2)) (h4rc_unit_mono (hOc1.2.1 i2 i1 j2 j1).1 (hOc1.2.1 i2 i1 j2 j1).2.1 (fun _ h => h.1) (hc1U i2 i1 j2 j1)) h4rc_empty_unit
      (h4rc_unit_mono hDtO hDtC (hDov a1 a2 b1 b2).1 (hc2U j1 j2 k1 k2)) (h4rc_unit_mono hUt2O hUt2C (hDov a2 a1 b2 b1).1 (hc2U j2 j1 k2 k1)) h4rc_empty_unit
      h4rc_empty_unit.1 h4rc_empty_unit.1 h4rc_empty_unit.1
      (fun Vs Vm hso hsc hss hmo hmc hms hM m P hP => (hc1T i1 i2 j1 j2).2.2.2.2 Vs Vm hso hsc (hss.trans (hO1.1.2.1 i2 i1).2.2) hmo hmc (hms.trans fun _ h => h.1) hM m P hP)
      (fun Vm Vt hmo hmc hms hto htc hts hM m P hP => by rw [h3PhiOp b1 b2]; exact (hc2T j1 j2 k1 k2).2.2.2.2 Vm Vt hmo hmc (hms.trans fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1) hto htc (hts.trans (hDov a1 a2 b1 b2).1) (by rw [← (h3P b1 b2).1, ← (h3P b1 b2).2]; exact hM) m P hP)
      (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    refine ⟨hRes.2.1.1, hRes.2.1.2.1, hRes.2.1.2.2.1, hRes.2.1.2.2.2, fun Vs Vt hso hsc hss hto htc hts hM m P hP => ?_⟩
    rw [h1PhiOp a1 a2]
    refine hRes.2.2.1 (Vs ∩ O1.OOp i2 i1) Vt (hso.inter (hO1.1.2.1 i2 i1).1) (fun q hq c hc => ⟨hsc q hq.1 c hc, (hO1.1.2.1 i2 i1).2.1 q hq.2 c hc⟩) Set.inter_subset_right hto htc hts
      (fun q hq => by have hq2 := hSymMapT (hts hq); change opCompPhaseMap O1 c1.affHom (p1 a2) (mid b2) (opCompPhaseMap O2 c2.affHom (mid b2) (p3 b2) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) ∈ Vs ∩ O1.OOp i2 i1; rw [← (hDtgt a2 b2).2.2.1 _ ⟨(hO3'.1.2.1 b2 b1).2.2 hq2.1, hq2.2.1, hq2.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq2.2.2.2.2.2.1⟩]; exact ⟨hM hq, (hRef1.2.1 a2 a1).2 hq2.2.2.2.2.2.1⟩)
      (fun q hq => by have hD := hDov a1 a2 b1 b2; have hC := h4rc_comp_phase_comm hO2 hO3 h2Arr (hD.1 (hts hq)).1 (hD.1 (hts hq)).2.1 (hD.1 (hts hq)).2.2.1 (hD.1 (hts hq)).2.2.2.1 (hD.1 (hts hq)).2.2.2.2.1 (hD.2.2 q (hts hq)).1 (hD.2.2 q (hts hq)).2; rw [← (h3P b1 b2).1, ← (h3P b1 b2).2] at hC; change opCompPhaseMap O2 c2.affHom (mid b2) (p3 b2) _ ∈ Um2; rw [hC]; exact hSymMap (hDov21 a1 a2 b1 b2 q (hts hq)))
      (fun q hq => by have hD := hDov a1 a2 b1 b2; have hC := h4rc_comp_phase_comm hO2 hO3 h2Arr (hD.1 (hts hq)).1 (hD.1 (hts hq)).2.1 (hD.1 (hts hq)).2.2.1 (hD.1 (hts hq)).2.2.2.1 (hD.1 (hts hq)).2.2.2.2.1 (hD.2.2 q (hts hq)).1 (hD.2.2 q (hts hq)).2; rw [← (h3P b1 b2).1, ← (h3P b1 b2).2] at hC; exact hC)
      m P (h4rc_zAn_mono (hso.inter (hO1.1.2.1 i2 i1).1) (fun q hq c hc => ⟨hsc q hq.1 c hc, (hO1.1.2.1 i2 i1).2.1 q hq.2 c hc⟩) Set.inter_subset_left hP)
  · set i1 := p1 a1; set i2 := p1 a2; set i3 := p1 a3; set j1 := mid b1; set j2 := mid b2; set j3 := mid b3; set k1 := p3 b1; set k2 := p3 b2; set k3' := p3 b3
    let Um1 := {q ∈ opCompDtgt O1 O2 c1.affHom i1 j1 | atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) i1 ∈ c1.affHom.Vsrc i1}
    let Um2 := {q ∈ opCompDov O1 O2 c1.affHom i2 i3 j2 j3 | atlasCoord O1.phiY (c1.affHom.fInv (j2, f1PhaseToContact q)) i2 ∈ c1.affHom.Vsrc i2 ∧ atlasCoord O1.phiY (c1.affHom.fInv (j3, O2.phiY j2 j3 (f1PhaseToContact q))) i3 ∈ c1.affHom.Vsrc i3}
    let D3m := {q ∈ opCompD3 O1 O2 c1.affHom i1 i2 i3 j1 j2 j3 | atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) i1 ∈ c1.affHom.Vsrc i1 ∧ atlasCoord O1.phiY (c1.affHom.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ c1.affHom.Vsrc i2 ∧ atlasCoord O1.phiY (c1.affHom.fInv (j3, O2.phiY j1 j3 (f1PhaseToContact q))) i3 ∈ c1.affHom.Vsrc i3}
    let D3t := opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3; let Ut2 := opCompDov O1' O3' g a2 a3 b2 b3
    have hD3tO : IsOpen D3t := by rw [show D3t = _ from hD3O a1 a2 a3 b1 b2 b3]; exact (hOcG.2.2 a1 a2 a3 b1 b2 b3).1
    have hD3tC : f1IsConic D3t := by rw [show D3t = _ from hD3O a1 a2 a3 b1 b2 b3]; exact (hOcG.2.2 a1 a2 a3 b1 b2 b3).2.1
    have hUt2O : IsOpen Ut2 := by rw [show Ut2 = _ from hDovO a2 a3 b2 b3]; exact (hOcG.2.1 a2 a3 b2 b3).1
    have hUt2C : f1IsConic Ut2 := by rw [show Ut2 = _ from hDovO a2 a3 b2 b3]; exact (hOcG.2.1 a2 a3 b2 b3).2.1
    have h3in : ∀ q ∈ D3t, q ∈ opCompDov O1' O3' g a1 a2 b1 b2 ∧ q ∈ opCompDov O1' O3' g a1 a3 b1 b3 ∧ f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q ∈ Ut2 := fun q hq =>
      let h := ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1, hgInvV a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1⟩
      ⟨((hOcG.2.2 a1 a2 a3 b1 b2 b3).2.2.1 h).1, ((hOcG.2.2 a1 a2 a3 b1 b2 b3).2.2.2.1 h).1, ((hOcG.2.2 a1 a2 a3 b1 b2 b3).2.2.2.2 h).1⟩
    have hM3 : Set.MapsTo (opCompPhaseMap O2 c2.affHom j1 k1) D3t D3m := fun q hq =>
      ⟨(hD3 a1 a2 a3 b1 b2 b3).2 hq, (hDov21 a1 a2 b1 b2 q (h3in q hq).1).2.1, (hDov21 a1 a2 b1 b2 q (h3in q hq).1).2.2, (hDov21 a1 a3 b1 b3 q (h3in q hq).2.1).2.2⟩
    have hRes := (hOpComp.1 (O1.UOp i1) (O1.OOp i2 i3) Um1 Um2 (opCompDtgt O1' O3' g a1 b1) Ut2 (O1.O3Op i1 i2 i3) D3m D3t (O1.O3Op i1 i2 i3) D3m D3t
      (opCompPhaseMap O1 c1.affHom i1 j1) (opCompPhaseMap O1 c1.affHom i2 j2) (opCompPhaseMap O2 c2.affHom j1 k1) (opCompPhaseMap O2 c2.affHom j2 k2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2))
      (c1.kOp i1 j1) (c1.kOp i2 j2) (c2.kOp j1 k1) (c2.kOp j2 k2) (O1.phiOp i1 i2) (O2.phiOp j1 j2) (O3'.phiOp b1 b2)
      (c1.TOp i1 i2 j1 j2) (c1.TOp i2 i3 j2 j3) (c1.TOp i1 i3 j1 j3) (c2.TOp j1 j2 k1 k2) (c2.TOp j2 j3 k2 k3') (c2.TOp j1 j3 k1 k3')
      (O1.COp i1 i2 i3) (O2.COp j1 j2 j3) (O3.COp k1 k2 k3')
      (hO1.1.1 i1).1 (hO1.1.1 i1).2 (hO1.1.2.1 i2 i3).1 (hO1.1.2.1 i2 i3).2.1 (hOc1.1 i1 j1).1 (hOc1.1 i1 j1).2.1 (hOc1.2.1 i2 i3 j2 j3).1 (hOc1.2.1 i2 i3 j2 j3).2.1
      (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).1) (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).2.1) hUt2O hUt2C
      (hO1.1.2.2.1 i1 i2 i3).1 (hO1.1.2.2.1 i1 i2 i3).2.1 ((hO1.1.2.2.1 i1 i2 i3).2.2.1.trans (hO1.1.2.1 i1 i2).2.2)
      (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => let h1 := (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.1 h; ⟨⟨(hO2.1.2.1 j1 j2).2.2 h1.1.1, h1.1.2.1, h1.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 h1.1.2.2.2.2.2.1⟩, h1.2.1⟩)
      hD3tO hD3tC (fun q hq => let h1 := (h3in q hq).1; ⟨(hO3'.1.2.1 b1 b2).2.2 h1.1, h1.2.1, h1.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 h1.2.2.2.2.2.1⟩)
      (hO1.1.2.2.1 i1 i2 i3).1 (hO1.1.2.2.1 i1 i2 i3).2.1 Set.Subset.rfl (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 Set.Subset.rfl
      hD3tO hD3tC Set.Subset.rfl
      (fun _ h => h.1.2.2.2) (fun _ h => h.1.2.2.2.2.2.1) (fun q hq => ⟨(hDtgt a1 b1).2.1 hq, (hDtgt a1 b1).2.2.2 q hq⟩) (hDov21 a2 a3 b2 b3)
      (hO1.2.2.2.2.2.2.1 i1 i2 i3) (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.2.2 (fun q hq => (h3in q hq).2.2) (fun _ h => h.1.2.2.2.2.2.2.2) hM3 (fun _ h => h.1.2.2.2.2.2.2.2) hM3
      (fun q hq => (h3in q hq).2.2) (fun q hq => hDov21 a2 a3 b2 b3 _ (h3in q hq).2.2)
      (hOc1.1 i1 j1).2.2 (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc) ((hOc1.1 i2 j2).2.2.mono fun _ h => ⟨⟨(hO2.1.2.1 j2 j3).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i3).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩) (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc)
      ((hOc2.1 j2 k2).2.2.mono fun q hq => ⟨(hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a3).2.2 hq.2.2.2.2.2.1⟩, ((hDov a2 a3 b2 b3).2.2 q hq).1⟩) (fun _ _ _ hc => h4rc_opPhase_smul _ _ _ _ hc)
      ((h4rc_sym_cont (hAt2.2.2.2.1 j1 j2).continuousOn ((h4rc_lb hO2).1 j1 j2).continuousOn fun _ hy => h4rc_c_ne hAt2 (h4rc_lb hO2) hy).mono fun _ h => ⟨(h4rc_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 ((hO2.1.2.2.1 j1 j2 j3).2.2.1 h.1.1)), (h4rc_oop hO2 j1 j2).1 ((hO2.1.2.2.1 j1 j2 j3).2.2.1 h.1.1)⟩) (fun _ _ _ hc => h4rc_sym_smul _ _ hc)
      (h4rc_sheaf_mono Set.Subset.rfl (fun _ h => h.1) (hc1k i1 j1)) (h4rc_sheaf_mono (hO1.1.2.1 i2 i3).2.2 (fun _ (h : _ ∈ Um2) => (⟨(hO2.1.2.1 j2 j3).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i3).2.2 h.1.2.2.2.2.2.1⟩ : _ ∈ opCompDtgt O1 O2 c1.affHom i2 j2)) (hc1k i2 j2))
      (h4rc_sheaf_mono (fun _ h => h.1.1) (hDtgt a1 b1).1 (hc2k j1 k1)) (h4rc_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1) (fun q hq => (hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a3).2.2 hq.2.2.2.2.2.1⟩) (hc2k j2 k2))
      (h4rc_sheaf_mono (hO1.1.2.1 i2 i3).2.2 (hO1.1.2.2.1 i1 i2 i3).2.2.1 (hO1.2.1 i1 i2)) (h4rc_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1) (fun _ h => (hO2.1.2.2.1 j1 j2 j3).2.2.1 h.1.1) (hO2.2.1 j1 j2)) (h4rc_sheaf_mono (fun _ h => (hO3'.1.2.1 b2 b3).2.2 h.1) (fun _ h => (hO3'.1.2.2.1 b1 b2 b3).2.2.1 h.1) (hO3'.2.1 b1 b2))
      (h4rc_unit_mono (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => ((hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.1 h).1) (hc1U i1 i2 j1 j2))
      (h4rc_unit_mono (hOc1.2.1 i2 i3 j2 j3).1 (hOc1.2.1 i2 i3 j2 j3).2.1 (fun _ h => h.1) (hc1U i2 i3 j2 j3))
      (h4rc_unit_mono (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => ((hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.2.1 h).1) (hc1U i1 i3 j1 j3))
      (h4rc_unit_mono hD3tO hD3tC (fun q hq => (hDov a1 a2 b1 b2).1 (h3in q hq).1) (hc2U j1 j2 k1 k2))
      (h4rc_unit_mono hUt2O hUt2C (hDov a2 a3 b2 b3).1 (hc2U j2 j3 k2 k3'))
      (h4rc_unit_mono hD3tO hD3tC (fun q hq => (hDov a1 a3 b1 b3).1 (h3in q hq).2.1) (hc2U j1 j3 k1 k3'))
      (hO1.1.2.2.2.2.2.2.2.1 i1 i2 i3).1 (h4rc_zAn_mono (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => h.1.1) (hO2.1.2.2.2.2.2.2.2.1 j1 j2 j3).1) (h4rc_zAn_mono hD3tO hD3tC (fun q hq => hRef3.2.2.1 b1 b2 b3 hq.1) (hO3.1.2.2.2.2.2.2.2.1 k1 k2 k3').1)
      (fun Vs Vm hso hsc hss hmo hmc hms hM m P hP => (hc1T i1 i2 j1 j2).2.2.2.2 Vs Vm hso hsc (hss.trans (hO1.1.2.1 i2 i3).2.2) hmo hmc (hms.trans fun _ h => ((hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.1 h).1) hM m P hP)
      (fun Vm Vt hmo hmc hms hto htc hts hM m P hP => by rw [h3PhiOp b1 b2]; exact (hc2T j1 j2 k1 k2).2.2.2.2 Vm Vt hmo hmc (hms.trans fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1) hto htc (hts.trans fun q hq => (hDov a1 a2 b1 b2).1 (h3in q hq).1) (by rw [← (h3P b1 b2).1, ← (h3P b1 b2).2]; exact hM) m P hP)
      (fun d q hq => hc1C i1 i2 i3 j1 j2 j3 d q hq.1) (fun d q hq => by rw [h3PhiOp b1 b2]; exact hc2C j1 j2 j3 k1 k2 k3' d q ((hD3 a1 a2 a3 b1 b2 b3).1 hq))).2.2.2
    rw [h1COp a1 a2 a3, h3COp b1 b2 b3]; exact hRes

theorem S_h_4c2c_rooted_composition_mod_slit_helper_v1_v1
    (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1) :
    T_h_4c2c_rooted_composition_mod_slit_helper_v1 :=
  ⟨h4rc_part1_op_all hOpComp, h4rc_comp_mod4, h4rc_comp_mod5, h4rc_comp_slit hSlitProp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
