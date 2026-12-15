module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_mod_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_slice_sheaf_module_maps_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private abbrev H2Mod4Prop {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym) (F : ι → κ → OpModSec → OpModSec) : Prop :=
  ∀ i j,
    (∀ W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (F i j m1) (F i j m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (F i j (opModAdd m1 m2)) (opModAdd (F i j m1) (F i j m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (F i j (opModSmul c v)) (opModSmul c (F i j v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F i j v))) ∧
    (∃ inv : OpModSec → OpModSec, ∀ W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
        opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
        opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
        opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
      (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (F i j v)) v) ∧
      (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (F i j (inv v)) v)) ∧
    (∀ U_src U_tgt W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
      OpModDomLiftsInto O1 0 i U_src W_src → OpModDomLiftsInto O2 (h.base 0) j U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (F i j (O1.modAct 0 i P v)) (O2.modAct (h.base 0) j (k i j P) (F i j v)))

private abbrev H2Mod5Prop {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (T : ι → ι → κ → κ → F1ZSym) (F : ι → κ → OpModSec → OpModSec) : Prop :=
  ∀ i1 i2 j1 j2 W_src W_ov,
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 O1 O2 h i2 j2 ∩ opModDomOv O1 0 i2 i1 →
    IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
    W_ov ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 →
    (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1) (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
      (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
    ∀ d v, opModIsAnalytic d W_src v → opModEqOn W_ov (F i1 j1 (O1.tauMod 0 i1 i2 v))
      (O2.modAct (h.base 0) j1 (T i1 i2 j1 j2) (O2.tauMod (h.base 0) j1 j2 (F i2 j2 v)))

private lemma h2_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h2_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h2_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h2_cal hO).1.1

private lemma h2_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloLineBundle O.UY O.OY O.phiY O.cY :=
  (h2_cal hO).1.2.1.1

private lemma h2_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_localSkyData_at_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h2_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩
  rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h2_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩
  rcases h2_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o) (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o,
    fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩,
    fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma h2_loc_sky {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x :=
  (hLoc.choose_spec.2.2.2 x (mem_of_mem_nhds hLoc.choose_spec.1)).1

private lemma h2_loc_mod {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x :=
  (hLoc.choose_spec.2.2.2 x (mem_of_mem_nhds hLoc.choose_spec.1)).2.2

private lemma h2_ref_near_zero {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {R : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O R ref) :
    h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h2_modAct_congr {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P1 P2 m1 m2, OpModDomLiftsInto O x i U W →
      f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (O.modAct x i P1 m1) (O.modAct x i P2 m2) := hM.2.2.2.2.1

private lemma h2_modAct_an {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P v, OpModDomLiftsInto O x i U W →
      f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (O.modAct x i P v) := hM.2.2.2.2.2.1

private lemma h2_modAct_prod {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m1 m2 d P Q v, OpModDomLiftsInto O x i U W →
      f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (O.modAct x i (f1ZProd m1 m2 P Q) v) (O.modAct x i P (O.modAct x i Q v)) := hM.2.2.2.2.2.2.2.1

private lemma h2_tauMod_an {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i j W_src W_tgt, OpModOvPair O x i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (O.tauMod x i j m1) (O.tauMod x i j m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (O.tauMod x i j (opModAdd m1 m2))
          (opModAdd (O.tauMod x i j m1) (O.tauMod x i j m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (O.tauMod x i j (opModSmul c v)) (opModSmul c (O.tauMod x i j v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (O.tauMod x i j v)) :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_isOpen_iff {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hT : IsOpen T) (h : ∀ x, x ∈ S ↔ x ∈ T) : IsOpen S := (Set.ext h).symm ▸ hT

private lemma h2_arr_vsrc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := ha.2.2.2.2.1

private lemma h2_arr_vtgt {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q (h.base 0) ab1 ab2 z} := ha.2.2.2.2.2.1

private lemma h2_arr_f {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f := ha.2.2.2.2.2.2.1

private lemma h2_arr_fInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv := ha.2.2.2.2.2.2.2.1

private lemma h2_arr_invOfFwd {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p := ha.2.2.2.2.2.2.2.2.1

private lemma h2_arr_fwdOfInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    ∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p →
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q := ha.2.2.2.2.2.2.2.2.2.1

private lemma h2_arr_diff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    ∀ (i : ι) (j : κ),
      DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
      DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} := ha.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_arr_unitNe {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s)
    (i : ι) (y : P9Pt) (j : κ) (hy : y ∈ h.Vsrc i) (hj : AtlasInChart C2.O (h.f (i, y)) j) :
    h.unit i j y ≠ 0 := (ha.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1

private lemma h2_arr_coc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    ∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
      y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame C1.O C1.phi (i, y) (i2, y2) →
      AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
      let y' := atlasCoord C2.phi (h.f (i, y)) j
      h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
      (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 =
        (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y' := ha.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_sp_srcOpen {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : IsOpen R.P.source := R.P.spec.2.1

private lemma h2_sp_srcSub {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ R.P.source) (h2 : pt.2 ≠ 0) :
    pt ∈ h4ModSrcAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.1 ⟨h1, h2⟩

private lemma h2_sp_tgtSub {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius)
    (h2 : pt.2 ≠ 0) : pt ∈ h4ModTgtAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.2.1 ⟨h1, h2⟩

private lemma h2_sp_angCont {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ContinuousOn R.P.angle (Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) :=
  R.P.spec.2.2.2.2.2.1.continuousOn

private lemma h2_sp_angInvCont {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ContinuousOn R.P.angleInv R.P.source := R.P.spec.2.2.2.2.2.2.1.continuousOn

private lemma h2_sp_ang {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ}
    (hq : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) :
    R.P.angle q ∈ R.P.source ∧ R.P.angleInv (R.P.angle q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1))
        (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)) :=
  R.P.spec.2.2.2.2.2.2.2.1 q hq

private lemma h2_sp_angInv {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ}
    (hq : q ∈ R.P.source) :
    R.P.angleInv q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius ∧
      R.P.angle (R.P.angleInv q) = q :=
  R.P.spec.2.2.2.2.2.2.2.2.1 q hq

private lemma h2_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h2_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} {j : ι}
    (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h2_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h2_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt}
    {phi1 : ι → ι → P9Pt → P9Pt} {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {phi2 : κ → κ → P9Pt → P9Pt} (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p p' : ι × P9Pt} {q q' : κ × P9Pt}
    (hp : AtlasSame O1 phi1 p p') (hq : AtlasSame O2 phi2 q q')
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h2_same_trans hAt1 (h2_same_symm hAt1 hp) hpp0, hp0V, h2_same_trans hAt2 hfp0q hq⟩

private lemma h2_mapsTo_eval {ι κ : Type} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 → AtlasSame O1 phi1 p q →
      AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1) (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; h2_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h2_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c) {i j : ι} {y : P9Pt}
    (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h2_open_atlasIn {ι κ : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
      ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
      (h2_same_trans hAt' (h2_same_symm hAt' (h2_in_same_coord hEvIn.self_of_nhds)) (h2_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2,
      (h2_same_trans hAt' (h2_in_same_coord (hW0sub (hWsub hz).1.1)) (h2_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (h2_same_trans hAt' (h2_same_symm hAt' (h2_in_same_coord hEv'.self_of_nhds))
          (h2_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 := ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k') (g := phi' k' k) hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv', hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)] with w hw' hwO
      exact (h2_same_trans hAt' (h2_in_same_coord hw') (h2_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (h2_same_trans hAt' (h2_in_same_coord (hW0sub (hWsub hz).1.1)) (h2_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy; (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩

private lemma h2_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_cancel_left₀ (y 2) ht | 3 => mul_div_cancel_left₀ (y 3) ht | 4 => rfl

private lemma h2_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun | 0 => rfl | 1 => mul_assoc c t (y 2) | 2 => mul_assoc c t (y 3))

private lemma h2_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_mul_left (q.2 1) (q.2 0) hc | 3 => mul_div_mul_left (q.2 2) (q.2 0) hc | 4 => rfl

private lemma h2_sym_smul (Φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect Φ cF (q.1, c • q.2) = ((f1ContactSymplect Φ cF q).1, c • (f1ContactSymplect Φ cF q).2) := by
  simp only [f1ContactSymplect, h2_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (cF (f1PhaseToContact q))⁻¹ c (q.2 0), h2_c2p_smul]

private lemma h2_opPhase_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) = ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  simp only [opCompPhaseMap, h2_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)) c (q.2 0), h2_c2p_smul]

private lemma h2_p2c_cont : ContinuousOn f1PhaseToContact f1ConicSector :=
  have hf : ∀ k : Fin 3, ContinuousOn (fun q : F1PhasePt => q.1 k) f1ConicSector := fun k => ((continuous_apply k).comp continuous_fst).continuousOn
  have hp : ∀ k : Fin 3, ContinuousOn (fun q : F1PhasePt => q.2 k) f1ConicSector := fun k => ((continuous_apply k).comp continuous_snd).continuousOn
  continuousOn_pi.mpr fun | 0 => hf 0 | 1 => hf 1 | 2 => (hp 1).div (hp 0) fun _ h => h | 3 => (hp 2).div (hp 0) fun _ h => h | 4 => hf 2

private lemma h2_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) :=
  Continuous.prodMk
    (continuous_pi fun
      | 0 => ((continuous_apply (0 : Fin 5)).comp continuous_fst : Continuous fun p : P9Pt × ℂ => p.1 0)
      | 1 => ((continuous_apply (1 : Fin 5)).comp continuous_fst : Continuous fun p : P9Pt × ℂ => p.1 1)
      | 2 => ((continuous_apply (4 : Fin 5)).comp continuous_fst : Continuous fun p : P9Pt × ℂ => p.1 4))
    (continuous_pi fun
      | 0 => (continuous_snd : Continuous fun p : P9Pt × ℂ => p.2)
      | 1 => (continuous_snd.mul ((continuous_apply (2 : Fin 5)).comp continuous_fst) : Continuous fun p : P9Pt × ℂ => p.2 * p.1 2)
      | 2 => (continuous_snd.mul ((continuous_apply (3 : Fin 5)).comp continuous_fst) : Continuous fun p : P9Pt × ℂ => p.2 * p.1 3))

private lemma h2_sym_cont {U : Set P9Pt} {Φ : P9Pt → P9Pt} {cF : P9Pt → ℂ}
    (hΦ : ContinuousOn Φ U) (hcF : ContinuousOn cF U) (hNe : ∀ y ∈ U, cF y ≠ 0) :
    ContinuousOn (f1ContactSymplect Φ cF) {q ∈ f1ConicSector | f1PhaseToContact q ∈ U} :=
  h2_c2p_cont.comp_continuousOn <| ContinuousOn.prodMk (hΦ.comp (h2_p2c_cont.mono fun _ h => h.1) fun _ h => h.2)
    (((hcF.comp (h2_p2c_cont.mono fun _ h => h.1) fun _ h => h.2).inv₀ fun _ hq => hNe _ hq.2).mul ((continuous_apply 0).comp continuous_snd).continuousOn)

private lemma h2_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by ext a; fin_cases a <;> rfl

private lemma h2_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h2_cone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) ∧ ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  ⟨(hVo.preimage h2_pairC).inter (isOpen_ne.preimage continuous_snd),
   fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩⟩

private lemma h2_p1p1Coord_refl (σ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord σ σ q = q := by
  simp only [p1p1Coord, p1FactorCoord, ite_true]

private lemma h2_p1p1Coord_inv {σ τ : P1P1Chart} {q : ℂ × ℂ} :
    p1p1Coord τ σ (p1p1Coord σ τ q) = q := by
  ext <;> dsimp only [p1p1Coord, p1FactorCoord]
  · by_cases h : σ.1 = τ.1 <;> simp [h, Ne.symm, inv_inv]
  · by_cases h : σ.2 = τ.2 <;> simp [h, Ne.symm, inv_inv]

private lemma h2_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
    else Or.inr ⟨he, h1 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
    else Or.inr ⟨he, h2 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩⟩

private lemma h2_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1,
   fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw])
      fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw])
      fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])⟩

private lemma h2_modDomOv_mem {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (h1 : pt ∈ O.modDom x i)
    (h2 : (O.modPatch i).1 ≠ (O.modPatch j).1 → pt.1.1 ≠ 0)
    (h3 : (O.modPatch i).2 ≠ (O.modPatch j).2 → pt.1.2 ≠ 0)
    (h4 : (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ O.modDom x j) :
    pt ∈ opModDomOv O x i j := by
  have hMod := h2_loc_mod hLoc; have hI := (hMod.2.1 i pt.1 pt.2).mp h1; have hJ := (hMod.2.1 j _ pt.2).mp h4
  have hInJ := (h2_same_trans (h2_at hO) ((h2_loc_sky hLoc).1 _ _ _ _ _ _ (h2_p1p1Same_coord h2 h3)) (h2_in_same_coord hJ.2)).1
  exact ⟨h1, h2, h3, hI.2, hInJ, ((hLoc.choose_spec.2.2.2 x (mem_of_mem_nhds hLoc.choose_spec.1)).2.1 _ _ pt.1 pt.2 hI.1).2.1 i j hI.2 hInJ, h4⟩

private lemma h2_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h2_mod_an_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec} (hSub : W1 ⊆ W2)
    (hWo : IsOpen W1) (hWc : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hm : opModIsAnalytic d W2 m) : opModIsAnalytic d W1 m :=
  ⟨fun d0 hd x hx => hm.1 d0 hd x (hSub hx),
   hWo.preimage ((((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd),
   fun _ hqt c hc => (hWc _ hqt).2 c hc, fun _ hqt => (hWc _ hqt).1,
   fun r => ⟨(hm.2.2.2.2.1 r).1.mono fun _ hx => hSub hx, fun qt hqt c hc => (hm.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
   fun K hK hKW => hm.2.2.2.2.2 K hK (hKW.trans fun _ hx => hSub hx)⟩

private lemma h2_mod_add_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) : opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun d0 hd x hx => by simp only [opModAdd, h1.1 d0 hd x hx, h2.1 d0 hd x hx, add_zero],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨(h1.2.2.2.2.1 r).1.add (h2.2.2.2.2.1 r).1, fun qt hqt c hc => by
      have ha := (h1.2.2.2.2.1 r).2 qt hqt c hc; have hb := (h2.2.2.2.2.1 r).2 qt hqt c hc
      dsimp only [h3ModPiece, opModToH3Form, opModAdd] at ha hb ⊢; rw [ha, hb, mul_add]⟩,
    fun K hK hKW => ?_⟩
  rcases h1.2.2.2.2.2 K hK hKW with ⟨M1, A1, hM1, hA1, hB1⟩
  rcases h2.2.2.2.2.2 K hK hKW with ⟨M2, A2, hM2, hA2, hB2⟩
  exact ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r qt hqt =>
    ((norm_add_le _ _).trans (add_le_add (hB1 r qt hqt) (hB2 r qt hqt))).trans <| by
      rw [add_mul, add_mul]; exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))⟩

private lemma h2_mod_smul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun d0 hd x hx => by simp only [opModSmul, hv.1 d0 hd x hx, mul_zero], hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1, fun qt hqt c' hc' => by
      have ha := (hv.2.2.2.2.1 r).2 qt hqt c' hc'; dsimp only [h3ModPiece, opModToH3Form, opModSmul] at ha ⊢; rw [ha, mul_left_comm]⟩,
    fun K hK hKW => ?_⟩
  rcases hv.2.2.2.2.2 K hK hKW with ⟨M, A, hM, hA, hB⟩
  exact ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => by
    have hb := hB r qt hqt; dsimp only [opModToH3Form, opModSmul] at hb ⊢
    rw [norm_mul, mul_assoc ‖c‖ M, mul_assoc ‖c‖ (M * A ^ r)]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)⟩

private lemma h2_alg_phase_comm {u1 u2 c1 c2 q : ℂ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (h : u2 * c1 = c2 * u1) : u2 * (c2⁻¹ * q) = c1⁻¹ * (u1 * q) := by
  apply mul_left_cancel₀ hc1; apply mul_left_cancel₀ hc2
  calc c2 * (c1 * (u2 * (c2⁻¹ * q))) = (c2 * c2⁻¹) * (u2 * c1) * q := by ring
    _ = c2 * u1 * q := by rw [mul_inv_cancel₀ hc2, one_mul, h]
    _ = c2 * (c1 * (c1⁻¹ * (u1 * q))) := by rw [← mul_assoc c1, mul_inv_cancel₀ hc1, one_mul]; ring

private lemma h2_comp_phase_comm {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt} (hq : q ∈ O2.OOp j1 j2)
    (hy1 : f1PhaseToContact q ∈ h.Vtgt j1) (hy2 : O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2)
    (hi1 : AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1)
    (hi2 : AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hV1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hV2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2) :
    opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) := by
  have hAt1 := h2_at hO1; have hAt2 := h2_at hO2; have hLB1 := h2_lb hO1; have hLB2 := h2_lb hO2
  let y1' := f1PhaseToContact q; let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 y1')) i2
  have hO12 := (h2_oop hO2 j1 j2).1 hq; have hq0 : q.2 0 ≠ 0 := (h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq)
  have hS12 := h2_same_trans hAt1 (h2_same_symm hAt1 (h2_in_same_coord hi1))
    (h2_same_trans hAt1 ((h2_arr_fInv hArr).1 (j1, y1') (j2, O2.phiY j1 j2 y1') hy1 hy2 ⟨hO12, rfl⟩) (h2_in_same_coord hi2))
  have hF1 := h2_mapsTo_eval hAt2 (h2_arr_f hArr).1 hV1
    ((h2_arr_fwdOfInv hArr) _ _ ⟨(j1, y1'), h2_same_refl hAt2 ((hAt2.2.1 j1 j2).2 hO12), hy1, h2_in_same_coord hi1⟩)
  have hF2 := h2_mapsTo_eval hAt2 (h2_arr_f hArr).1 hV2
    ((h2_arr_fwdOfInv hArr) _ _ ⟨(j2, O2.phiY j1 j2 y1'), h2_same_refl hAt2 ((hAt2.2.1 j2 j1).2 (hAt2.2.2.2.2.1 j1 j2 hO12)), hy2, h2_in_same_coord hi2⟩)
  have hCoc := ((h2_arr_coc hArr) i1 i2 j1 j2 y1 y2 hV1 hV2 hS12 hF1.1 hF2.1).1
  dsimp only [opToCalibratedAffine] at hCoc hF1; rw [show atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' from hF1.2] at hCoc
  have hRec1 := h2_recovers (O2.phiY j1 j2 y1') (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 hLB2 hO12)) hq0)
  have hRec2 := h2_recovers y1 (mul_ne_zero (h2_arr_unitNe hArr i1 y1 j1 hV1 hF1.1) hq0)
  dsimp only [opCompPhaseMap, f1ContactSymplect]; rw [hRec1, hRec2]
  change f1ContactToPhase y2 (h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0)) =
    f1ContactToPhase (O1.phiY i1 i2 y1) ((O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0))
  rw [hS12.2]; congr 1; exact h2_alg_phase_comm (h2_c_ne hAt1 hLB1 hS12.1) (h2_c_ne hAt2 hLB2 hO12) hCoc

private lemma h2_comp_open_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s) :
    let U := fun i j => {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
    let Dov := fun i1 i2 j1 j2 => {q ∈ opCompDov O1 O2 h i1 i2 j1 j2 |
      atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1 ∧
      atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2}
    (∀ i j, IsOpen (U i j) ∧ f1IsConic (U i j) ∧ ContinuousOn (opCompPhaseMap O1 h i j) (U i j)) ∧
    (∀ i1 i2 j1 j2, IsOpen (Dov i1 i2 j1 j2) ∧ f1IsConic (Dov i1 i2 j1 j2) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2)) := by
  intro U Dov; have hAt1 := h2_at hO1; have hAt2 := h2_at hO2; have hLB2 := h2_lb hO2
  have hU : ∀ i j, IsOpen (U i j) ∧ f1IsConic (U i j) ∧ ContinuousOn (opCompPhaseMap O1 h i j) (U i j) := fun i j => by
    have hA := h2_open_atlasIn hAt1 (fun j' => ((h2_arr_vtgt hArr).1 j').1) (h2_arr_fInv hArr) j i
    let B := {q ∈ O2.UOp j | f1PhaseToContact q ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, f1PhaseToContact q)) i ∧
      atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
    have hBo : IsOpen B := h2_isOpen_iff ((h2_p2c_cont.mono (h2_uop hO2 j).1).isOpen_inter_preimage (hO2.1.1 j).1
      (hA.2.isOpen_inter_preimage hA.1 ((h2_arr_vsrc hArr).1 i).1))
      fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨a, ⟨b, c⟩, d⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
    have hCc : ContinuousOn (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) B :=
      (hA.2.mono fun (_ : P9Pt) (hy : _ ∈ {y | y ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y)) i ∧
        atlasCoord O1.phiY (h.fInv (j, y)) i ∈ h.Vsrc i}) => ⟨hy.1, hy.2.1⟩).comp
        (h2_p2c_cont.mono fun _ hq => (h2_uop hO2 j).1 hq.1) fun _ hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩
    have hCp : ContinuousOn (opCompPhaseMap O1 h i j) B := h2_c2p_cont.comp_continuousOn <| ContinuousOn.prodMk hCc
      ((((h2_arr_diff hArr) i j).1.continuousOn.comp hCc fun _ hq => ⟨hq.2.2.2, (h2_mapsTo_eval hAt2 (h2_arr_f hArr).1 hq.2.2.2
        ((h2_arr_fwdOfInv hArr) _ _ ⟨(j, f1PhaseToContact _), h2_same_refl hAt2 (((h2_arr_vtgt hArr).1 j).2 hq.2.1),
          hq.2.1, h2_in_same_coord hq.2.2.1⟩)).1⟩).mul ((continuous_apply 0).comp continuous_snd).continuousOn)
    exact ⟨h2_isOpen_iff (hCp.isOpen_inter_preimage hBo (hO1.1.1 i).1)
        fun _ => ⟨fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨⟨a, b, c, e⟩, d⟩, fun ⟨⟨a, b, c, e⟩, d⟩ => ⟨⟨a, b, c, d⟩, e⟩⟩,
      fun q hq c hc => ⟨⟨(hO2.1.1 j).2 q hq.1.1 c hc, by rw [h2_p2c_smul hc]; exact hq.1.2.1,
        by rw [h2_p2c_smul hc]; exact hq.1.2.2.1, by rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 c hc⟩,
        by rw [h2_p2c_smul hc]; exact hq.2⟩,
      hCp.mono fun _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.2⟩⟩
  have hSymC : ∀ j1 j2, ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := fun j1 j2 =>
    (h2_sym_cont (hAt2.2.2.2.1 j1 j2).continuousOn (hLB2.1 j1 j2).continuousOn fun _ hy => h2_c_ne hAt2 hLB2 hy).mono
      fun _ hq => ⟨(h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq), (h2_oop hO2 j1 j2).1 hq⟩
  refine ⟨hU, fun i1 i2 j1 j2 => ?_⟩
  have hMap : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2) := fun q hq => by
    have hRec : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 hLB2 ((h2_oop hO2 j1 j2).1 hq.1.1))) ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)))
    exact ⟨⟨(hO2.1.2.1 j2 j1).2.2 ((h2_oop hO2 j1 j2).2 hq.1.1), by rw [hRec]; exact hq.1.2.2.1,
      by rw [hRec]; exact hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.2⟩, by rw [hRec]; exact hq.2.2⟩
  have hEq : Dov i1 i2 j1 j2 = (O2.OOp j1 j2 ∩ U i1 j1) ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (U i2 j2) ∩
      (opCompPhaseMap O1 h i1 j1) ⁻¹' (O1.OOp i1 i2) := Set.ext fun q =>
    ⟨fun hq => ⟨⟨⟨hq.1.1, ⟨(hO2.1.2.1 j1 j2).2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 hq.1.2.2.2.2.2.1⟩, hq.2.1⟩, hMap hq⟩, hq.1.2.2.2.2.2.1⟩,
     fun ⟨⟨⟨hO2op, hU1⟩, hU2⟩, hO1op⟩ => by
       have hY2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
         h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 hLB2 ((h2_oop hO2 j1 j2).1 hO2op))) ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO2op)))
       exact ⟨⟨hO2op, hU1.1.2.1, by have h' := hU2.1.2.1; rwa [hY2] at h', hU1.1.2.2.1, by have h' := hU2.1.2.2.1; rwa [hY2] at h',
         hO1op, hU2.1.2.2.2⟩, hU1.2, by have h' := hU2.2; rwa [hY2] at h'⟩⟩
  have hOpen : IsOpen (Dov i1 i2 j1 j2) := by
    rw [hEq]
    have hO12 := ((hSymC j1 j2).mono fun _ h => h.1).isOpen_inter_preimage ((hO2.1.2.1 j1 j2).1.inter (hU i1 j1).1) (hU i2 j2).1
    exact ((hU i1 j1).2.2.mono fun _ h => h.1.2).isOpen_inter_preimage hO12 (hO1.1.2.1 i1 i2).1
  exact ⟨hOpen, fun q hq c hc => by
    rw [hEq] at hq ⊢
    exact ⟨⟨⟨(hO2.1.2.1 j1 j2).2.1 q hq.1.1.1 c hc, (hU i1 j1).2.1 q hq.1.1.2 c hc⟩,
      by change f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, c • q.2) ∈ U i2 j2; rw [h2_sym_smul _ _ hc]; exact (hU i2 j2).2.1 _ hq.1.2 c hc⟩,
      by change opCompPhaseMap O1 h i1 j1 (q.1, c • q.2) ∈ O1.OOp i1 i2; rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.2 c hc⟩, hMap⟩

private lemma h2_dtgt_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0)
    (hq : q ∈ opCompDtgt O1 O2 h i j) : (q.1, c • q.2) ∈ opCompDtgt O1 O2 h i j :=
  ⟨(hO2.1.1 j).2 q hq.1 c hc, by rw [h2_p2c_smul hc]; exact hq.2.1,
   by rw [h2_p2c_smul hc]; exact hq.2.2.1, by rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1.1.1 i).2 _ hq.2.2.2 c hc⟩

private lemma h2_modDom_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hMod2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (i : ι) (j : κ)
    {q : ℂ × ℂ} {t c : ℂ} (hc : c ≠ 0) :
    ((q, t) ∈ opCompModDtgtV2 O1 O2 h i j → (q, c * t) ∈ opCompModDtgtV2 O1 O2 h i j) ∧
    ((q, t) ∈ opCompModDsrcV2 O1 O2 h i j → (q, c * t) ∈ opCompModDsrcV2 O1 O2 h i j) :=
  have hMod1 := h2_loc_mod (h2_localSkyData_at_zero hO1)
  have hS : ∀ q1, (q1, t) ∈ opCompModDsrc O1 O2 h i j → (q1, c * t) ∈ opCompModDsrc O1 O2 h i j := fun q1 hs =>
    ⟨((hMod1.1 i).2 (q1, t) hs.1).2 c hc, hs.2.1, hs.2.2.1, hs.2.2.2.1,
     by rw [mul_left_comm (h.unit i j _)⁻¹ c t, h2_c2p_smul]; exact h2_dtgt_conic hO1 hO2 hc hs.2.2.2.2⟩
  have hT : ∀ q2, (q2, t) ∈ opCompModDtgt O1 O2 h i j → (q2, c * t) ∈ opCompModDtgt O1 O2 h i j := fun q2 ht =>
    ⟨((hMod2.1 j).2 (q2, t) ht.1).2 c hc, ht.2.1, by rw [h2_c2p_smul]; exact h2_dtgt_conic hO1 hO2 hc ht.2.2⟩
  ⟨fun ⟨h1, q1, h2, hM⟩ => ⟨hT q h1, q1, hS q1 h2, hM⟩, fun ⟨h1, q2, h2, hM⟩ => ⟨hS q h1, q2, hT q2 h2, hM⟩⟩

private lemma h2_skyUniq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x) {s t : Bool} {q1 q2 : ℂ × ℂ}
    (h : AtlasSame O.OY O.phiY (O.Q x s t q1) (O.Q x s t q2)) : q1 = q2 := by
  have hr := h2_p1p1Same_eq_coord (hSky.2.1.1 s t q1 s t q2 h); rw [hr.2.2, h2_p1p1Coord_refl]

private lemma h2_mapUniq_src {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {q1 q1' q2 : ℂ × ℂ}
    (hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2))
    (hB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1') (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    q1 = q1' := by
  have hAt1 := h2_at hO1; have hAt2 := h2_at hO2
  rcases (h2_arr_invOfFwd hArr) _ _ hA with ⟨p2, hS2, hp2V, hI1⟩
  rcases (h2_arr_invOfFwd hArr) _ _ hB with ⟨p2', hS2', hp2V', hI2⟩
  exact h2_skyUniq (h2_loc_sky (h2_localSkyData_at_zero hO1))
    (h2_same_trans hAt1 (h2_same_symm hAt1 hI1)
      (h2_same_trans hAt1 ((h2_arr_fInv hArr).1 p2 p2' hp2V hp2V' (h2_same_trans hAt2 (h2_same_symm hAt2 hS2) hS2')) hI2))

private lemma h2_mapUniq_tgt {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {q1 q2 q2' : ℂ × ℂ}
    (hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2))
    (hB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2')) :
    q2 = q2' := by
  have hAt1 := h2_at hO1; have hAt2 := h2_at hO2
  rcases hA with ⟨p1, hS1, hp1V, hF1⟩; rcases hB with ⟨p1', hS1', hp1V', hF2⟩
  exact h2_skyUniq hSky2 (h2_same_trans hAt2 (h2_same_symm hAt2 hF1)
    (h2_same_trans hAt2 ((h2_arr_f hArr).1 p1 p1' hp1V hp1V' (h2_same_trans hAt1 (h2_same_symm hAt1 hS1) hS1')) hF2))

private lemma h2_lift_ref {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hRef : IsOpFiniteRefinementV2 O R ref)
    (hRefNear : h4IsOpRefinementNear O R ref x) {a : κ} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto R x a U W) : OpModDomLiftsInto O x (ref a) U W :=
  ⟨hL.1, hL.2.1, hL.2.2.1.trans (hRef.1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
   hL.2.2.2.2.2.1.trans (hRefNear.self_of_nhds.2.2.1 a), fun pt hpt => by
     have hS := h2_same_symm (h2_at hO) ((hRefNear.self_of_nhds.1 _ _ _).2 a (hL.2.2.2.2.2.2 pt hpt).1).1
     rw [(hRef.1 a).1] at hS
     exact ⟨hS.1, by rw [show atlasCoord O.phiY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) (ref a) =
       atlasCoord R.phiY (R.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a from hS.2, ← (hRef.1 a).1]; exact (hL.2.2.2.2.2.2 pt hpt).2⟩⟩

private lemma h2_tgt1_of_tgt {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    {i : ι} {j : κ} {q : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hD : (q, t) ∈ opCompModDtgtV2 O1 O2 h i j) : (q, 1) ∈ h4ModTgtAtV1 O1 O2 h 0 i j := by
  change (q, 1) ∈ opCompModDtgtV2 O1 O2 h i j
  rw [← inv_mul_cancel₀ ht]; exact (h2_modDom_conic hO1 hO2 hMod2 i j (inv_ne_zero ht)).1 hD

private lemma h2_tgt1_of_src {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    {i : ι} {j : κ} {q1 q2 : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hD : (q1, t) ∈ opCompModDsrcV2 O1 O2 h i j)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    (q2, 1) ∈ h4ModTgtAtV1 O1 O2 h 0 i j := by
  change (q2, 1) ∈ opCompModDtgtV2 O1 O2 h i j
  have h1 : (q1, 1) ∈ opCompModDsrcV2 O1 O2 h i j := by
    rw [← inv_mul_cancel₀ ht]; exact (h2_modDom_conic hO1 hO2 (h2_loc_mod hLoc2) i j (inv_ne_zero ht)).2 hD
  rcases h1.2 with ⟨q', hq', hM'⟩
  have hqeq := h2_mapUniq_tgt hO1 hO2 (h2_loc_sky hLoc2) hArr hM hM'; subst hqeq; exact ⟨hq', q1, h1.1, hM⟩

private lemma h2_win_angle_eq {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {i : ι} {j : κ} (hi : R.P.i = i) (hj : R.P.j = j) {q1 q2 : ℂ × ℂ}
    (hq : (![q2.1, q2.2] : H3ModQ) ∈ R.window)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    (R.P.angle ![q2.1, q2.2] 0, R.P.angle ![q2.1, q2.2] 1) = q1 ∧ R.P.angle ![q2.1, q2.2] = ![q1.1, q1.2] := by
  subst hi; subst hj
  have heq := h2_mapUniq_src hO1 hO2 hArr (h2_sp_ang R (R.in_parent hq)).2.2 hM
  exact ⟨heq, funext fun | 0 => congrArg Prod.fst heq | 1 => congrArg Prod.snd heq⟩

private lemma h2_win_pair {ι κ α β : Type} [Fintype α] [Fintype β]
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
  exact ⟨(h2_cone_open hBso).1, (h2_cone_open hBso).2, fun _ hpt => h2_sp_srcSub R (hBsSub hpt.1) hpt.2,
    (h2_cone_open hBto).1, (h2_cone_open hBto).2, fun _ hpt => h2_sp_tgtSub R (R.in_parent (hBtSub hpt.1)) hpt.2,
    fun pt hpt => ⟨(R.P.angle ![pt.1.1, pt.1.2] 0, R.P.angle ![pt.1.1, pt.1.2] 1),
      ⟨by rw [h2_fin2_eta]; exact hAng hpt.1, hpt.2⟩, (h2_sp_ang R (R.in_parent (hBtSub hpt.1))).2.2⟩⟩

private lemma h2_ov_transp {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i1 i2 i1' i2' : ι}
    {W2 W1 : Set ((ℂ × ℂ) × ℂ)} (h1 : i1 = i1') (h2 : i2 = i2') (hOv : OpModOvPair O x i1 i2 W2 W1) :
    OpModOvPair O x i1' i2' W2 W1 := by subst h1; subst h2; exact hOv

private lemma h2_lift_transp {ι : Type} {O : IndependentOperatorTuple ι} {x x' : MPt} {i i' : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} (hx : x = x') (hi : i = i') (L : OpModDomLiftsInto O x i U W) :
    OpModDomLiftsInto O x' i' U W := by subst hx; subst hi; exact L

private lemma h2_dov_of_ov {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {i1 i2 : ι} {j1 j2 : κ} {Ws1 Ws2 Wt1 Wt2 : Set ((ℂ × ℂ) × ℂ)}
    (hPr1 : OpCompModPair O1 O2 h i1 j1 Ws1 Wt1) (hPr2 : OpCompModPair O1 O2 h i2 j2 Ws2 Wt2)
    (hOv : OpModOvPair O2 (h.base 0) j1 j2 Wt2 Wt1)
    (hLift : ∀ pt ∈ Wt1, f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1) pt.2 ∈ opCompDov O1 O2 h i1 i2 j1 j2) :
    Wt1 ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 := fun pt hpt =>
  let hOv1 := hOv.2.2.2.2.2.1 hpt; let hP2 := hPr2.2.2.2.2.2.1 (hOv.2.2.2.2.2.2 pt hpt)
  ⟨⟨(hPr1.2.2.2.2.2.1 hpt).1, hOv1.2.1, hOv1.2.2.1, hOv1.2.2.2.2.1, hP2.1, hLift pt hpt⟩,
   hPr1.2.2.2.2.2.1 hpt, hP2⟩

private lemma h2_m5_step {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym} {T : ι → ι → κ → κ → F1ZSym} {F : ι → κ → OpModSec → OpModSec}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (hM5 : H2Mod5Prop O1 O2 h T F)
    (R1 : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {i1 i2 : ι} {j1 j2 : κ} (hi1 : R1.P.i = i1) (hj1 : R1.P.j = j1)
    {Bs1 Bs2 Bt1 : Set H3ModQ} {Wt2 : Set ((ℂ × ℂ) × ℂ)}
    (hBs2o : IsOpen Bs2) (hBt1o : IsOpen Bt1) (hBt1sub : Bt1 ⊆ R1.window) (hA1m : Set.MapsTo R1.P.angle Bt1 Bs1)
    (hOvS : OpModOvPair O1 0 i1 i2 (h1SymbolCone Bs2) (h1SymbolCone Bs1))
    (hPr12 : OpCompModPair O1 O2 h i2 j2 (h1SymbolCone Bs2) Wt2)
    (hDov : h1SymbolCone Bt1 ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Bs2) v) :
    opModEqOn (h1SymbolCone Bt1) (F i1 j1 (O1.tauMod 0 i1 i2 v))
      (O2.modAct (h.base 0) j1 (T i1 i2 j1 j2) (O2.tauMod (h.base 0) j1 j2 (F i2 j2 v))) := by
  subst hi1; subst hj1
  exact hM5 R1.P.i i2 R1.P.j j2 (h1SymbolCone Bs2) (h1SymbolCone Bt1)
    (h2_cone_open hBs2o) (fun _ h => ⟨hPr12.2.2.1 h, hOvS.2.2.1 h⟩) (h2_cone_open hBt1o) hDov
    (fun pt' hpt' q1 hM1' => by
      have hq1eq := h2_mapUniq_src hO1 hO2 hArr hM1' (h2_sp_ang R1 (R1.in_parent (hBt1sub hpt'.1))).2.2
      subst hq1eq
      exact hOvS.2.2.2.2.2.2 ((R1.P.angle ![pt'.1.1, pt'.1.2] 0, R1.P.angle ![pt'.1.1, pt'.1.2] 1), pt'.2)
        ⟨by rw [h2_fin2_eta]; exact hA1m hpt'.1, hpt'.2⟩)
    d v hv

private lemma h2_ref_sym_eq {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hR : IsIndependentOperatorObjectV2 Lam R) (hRef : IsOpFiniteRefinementV2 O R ref)
    {a b : κ} {q : F1PhasePt} (hq : q ∈ R.OOp a b) :
    f1ContactSymplect (R.phiY a b) (R.cY a b) q =
    f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b)) q := by
  have h := hRef.2.2.2.2.2.2.1 a b (f1PhaseToContact q) ((h2_oop hR a b).1 hq)
  dsimp only [f1ContactSymplect]; rw [h.1, h.2.1]

private lemma h2_comp_mod4
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2_pb : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {k1 : ι₁ → ι₂ → F1ZSym → F1ZSym} {F1 : ι₁ → ι₂ → OpModSec → OpModSec}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {F2 : ι₂ → ι₃ → OpModSec → OpModSec}
    {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2pb : MPt → ι₂ → H3ModQ → Prop} {r3x : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2_pb) (fun _ => (0 : MPt)) r2pb}
    {C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => h2.base 0) r3x}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2_pb)
    (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hLoc3 : h4HasLocalSkyModuleDataV1 O3 (h2.base 0))
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (hRef3Near : h4IsOpRefinementNear O3 O3' p3 (h2.base 0))
    (h10 : h1.base 0 = 0) (hg0 : g.base 0 = h2.base 0)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb) rho1 E1 phi1 psi1 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 h2 s2)
    (hk1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2_pb h1 i j) (k1 i j) (opCompPhaseMap O1 h1 i j))
    (hk3 : ∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b) (k2 (mid b) (p3 b) ∘ k1 (p1 a) (mid b)) (opCompPhaseMap O1' g a b))
    (hF1M4 : H2Mod4Prop O1 O2_pb h1 k1 F1)
    (hF2M4 : H2Mod4Prop O2_pb O3 h2 k2 F2)
    (hP1 : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2_pb h1 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := h1) (k := k1) C1 (h10.symm ▸ C2_pb), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hP2 : ∀ j k q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O2_pb O3 h2 0 j k →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := h2) (k := k2) C2_pb C3_x3, P.P.i = j ∧ P.P.j = k ∧ P.center = ![q.1, q.2])
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2_pb h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q))) (p1 a) ∈ h1.Vsrc (p1 a)))
    (hModStep : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ,
      (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2_pb h1 (p1 a) (mid b) ∩ opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
        (O3.Q (h2.base 0) (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
          (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
          (O3'.Q (h2.base 0) (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
          (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)) :
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => F2 (mid b) (p3 b) ∘ F1 (p1 a) (mid b)
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => k2 (mid b) (p3 b) ∘ k1 (p1 a) (mid b)
    ∀ a b,
      (∀ W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (F3 a b m1) (F3 a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (F3 a b (opModAdd m1 m2)) (opModAdd (F3 a b m1) (F3 a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (F3 a b (opModSmul c v)) (opModSmul c (F3 a b v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F3 a b v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ W_src W_tgt, OpCompModBiPair O1' O3' g a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 → opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 → opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v → opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (F3 a b v)) v) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (F3 a b (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt →
        OpModDomLiftsInto O1' 0 a U_src W_src → OpModDomLiftsInto O3' (g.base 0) b U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt O1' O3' g a b → Set.MapsTo (opCompPhaseMap O1' g a b) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (F3 a b (O1'.modAct 0 a P v)) (O3'.modAct (g.base 0) b (k3 a b P) (F3 a b v))) := by
  intro F3 k3 a b
  have hAt1 := h2_at hO1; have hAt2 := h2_at hO2
  have hMod1 := h2_loc_mod (h2_localSkyData_at_zero hO1); have hMod2 := h2_loc_mod (h2_localSkyData_at_zero hO2)
  have hMod1' := h2_loc_mod (h2_localSkyData_at_zero hO1')
  have hModSrcStep : ∀ pt1, pt1 ∈ opCompModDsrcV2 O1' O3' g a b → ∃ q2 q3 : ℂ × ℂ,
      (q3, pt1.2) ∈ opCompModDtgtV2 O1' O3' g a b ∧
      AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
        (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt1.1) (O3'.Q (h2.base 0) (O3'.modPatch b).1 (O3'.modPatch b).2 q3) ∧
      (q2, pt1.2) ∈ opCompModDtgtV2 O1 O2_pb h1 (p1 a) (mid b) ∩ opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
      AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
        (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 pt1.1) (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) ∧
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (O3.Q (h2.base 0) (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) :=
    fun pt1 hpt1 => by
      rcases hpt1.2 with ⟨q3, hq3, hMg⟩; have hq3v : (q3, pt1.2) ∈ opCompModDtgtV2 O1' O3' g a b := ⟨hq3, pt1.1, hpt1.1, hMg⟩
      rw [hg0] at hMg; rcases hModStep a b (q3, pt1.2) hq3v with ⟨q2, hD2, hM2q, hF1⟩; exact ⟨q2, q3, hq3v, hMg, hD2, hF1 pt1.1 hMg, hM2q⟩
  have hMkWm : ∀ W_src W_tgt : Set ((ℂ × ℂ) × ℂ), OpCompModPair O1' O3' g a b W_src W_tgt →
      ∃ W_m : Set ((ℂ × ℂ) × ℂ), OpCompModPair O1 O2_pb h1 (p1 a) (mid b) W_src W_m ∧
        OpCompModPair O2_pb O3 h2 (mid b) (p3 b) W_m W_tgt ∧
        (OpCompModBiPair O1' O3' g a b W_src W_tgt →
          OpCompModBiPair O1 O2_pb h1 (p1 a) (mid b) W_src W_m ∧ OpCompModBiPair O2_pb O3 h2 (mid b) (p3 b) W_m W_tgt) :=
    fun W_src W_tgt hPr => by
      let i := p1 a; let j := mid b; let k := p3 b
      let W_m : Set ((ℂ × ℂ) × ℂ) := {pt2 ∈ opCompModDtgtV2 O1 O2_pb h1 i j ∩ opCompModDsrcV2 O2_pb O3 h2 j k |
        (∃ q1, (q1, pt2.2) ∈ W_src ∧ AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2_pb.Q 0 (O2_pb.modPatch j).1 (O2_pb.modPatch j).2 pt2.1)) ∧
        (∃ q3, (q3, pt2.2) ∈ W_tgt ∧ AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
          (O2_pb.Q 0 (O2_pb.modPatch j).1 (O2_pb.modPatch j).2 pt2.1) (O3.Q (h2.base 0) (O3.modPatch k).1 (O3.modPatch k).2 q3))}
      have hWmo : IsOpen W_m := isOpen_iff_mem_nhds.mpr fun ⟨q2, t⟩ ⟨⟨hD1, hD2⟩, ⟨q1, hq1, hM1'⟩, ⟨q3, hq3, hM2'⟩⟩ => by
        have htne : t ≠ 0 := (hPr.2.2.2.2.1 (q3, t) hq3).1
        rcases hP1 i j q2 (h2_tgt1_of_tgt hO1 hO2 (h10.symm ▸ hMod2) htne hD1) with ⟨R1, hR1i, hR1j, hR1c⟩
        rcases hP2 j k q3 (h2_tgt1_of_src hO2 hO3 h2Arr hLoc3 htne hD2 hM2') with ⟨R2, hR2i, hR2j, hR2c⟩
        have hq2W : (![q2.1, q2.2] : H3ModQ) ∈ R1.window := by rw [← hR1c]; exact Metric.mem_ball_self R1.positive_radius
        have hq3W : (![q3.1, q3.2] : H3ModQ) ∈ R2.window := by rw [← hR2c]; exact Metric.mem_ball_self R2.positive_radius
        have hq2B := R1.in_parent hq2W; have hq3B := R2.in_parent hq3W
        have hAng1 := (h2_win_angle_eq hO1 hO2 h1Arr R1 hR1i hR1j hq2W (by rw [h10]; exact hM1')).1
        have hAng2 := (h2_win_angle_eq hO2 hO3 h2Arr R2 hR2i hR2j hq3W hM2').2
        have hq2S : (![q2.1, q2.2] : H3ModQ) ∈ R2.P.source := by rw [← hAng2]; exact (h2_sp_ang R2 hq3B).1
        have hInv2 : (R2.P.angleInv ![q2.1, q2.2] 0, R2.P.angleInv ![q2.1, q2.2] 1) = q3 := by rw [← hAng2, (h2_sp_ang R2 hq3B).2.1]; rfl
        have hO1n : IsOpen {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ Metric.ball ![R1.P.center.1, R1.P.center.2] R1.P.radius ∧
            p.2 ≠ 0 ∧ ((R1.P.angle ![p.1.1, p.1.2] 0, R1.P.angle ![p.1.1, p.1.2] 1), p.2) ∈ W_src} :=
          have hC1 : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => ((R1.P.angle ![p.1.1, p.1.2] 0, R1.P.angle ![p.1.1, p.1.2] 1), p.2))
              {p | (![p.1.1, p.1.2] : H3ModQ) ∈ Metric.ball ![R1.P.center.1, R1.P.center.2] R1.P.radius ∧ p.2 ≠ 0} :=
            (((continuous_apply 0).continuousOn.comp ((h2_sp_angCont R1).comp h2_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _).prodMk
              ((continuous_apply 1).continuousOn.comp ((h2_sp_angCont R1).comp h2_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _)).prodMk continuous_snd.continuousOn
          h2_isOpen_iff (hC1.isOpen_inter_preimage ((Metric.isOpen_ball.preimage h2_pairC).inter (isOpen_ne.preimage continuous_snd)) hPr.1)
            fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
        have hO2n : IsOpen {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ R2.P.source ∧ p.2 ≠ 0 ∧
            ((R2.P.angleInv ![p.1.1, p.1.2] 0, R2.P.angleInv ![p.1.1, p.1.2] 1), p.2) ∈ W_tgt} :=
          have hC2 : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => ((R2.P.angleInv ![p.1.1, p.1.2] 0, R2.P.angleInv ![p.1.1, p.1.2] 1), p.2))
              {p | (![p.1.1, p.1.2] : H3ModQ) ∈ R2.P.source ∧ p.2 ≠ 0} :=
            (((continuous_apply 0).continuousOn.comp ((h2_sp_angInvCont R2).comp h2_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _).prodMk
              ((continuous_apply 1).continuousOn.comp ((h2_sp_angInvCont R2).comp h2_pairC.continuousOn fun _ h => h.1) fun _ _ => Set.mem_univ _)).prodMk continuous_snd.continuousOn
          h2_isOpen_iff (hC2.isOpen_inter_preimage (((h2_sp_srcOpen R2).preimage h2_pairC).inter (isOpen_ne.preimage continuous_snd)) hPr.2.2.2.1)
            fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
        refine Filter.mem_of_superset ((hO1n.inter hO2n).mem_nhds ⟨⟨hq2B, htne, by rwa [hAng1]⟩, ⟨hq2S, htne, by rwa [hInv2]⟩⟩) fun p ⟨⟨hp1, hpne, hpSrc⟩, ⟨hp2, _, hpTgt⟩⟩ =>
          ⟨⟨by rw [← hR1i, ← hR1j]; exact h2_sp_tgtSub R1 hp1 hpne, by rw [← hR2i, ← hR2j]; exact h2_sp_srcSub R2 hp2 hpne⟩,
           ⟨_, hpSrc, by rw [← hR1i, ← hR1j, congrArg (fun x => O2_pb.Q x (O2_pb.modPatch R1.P.j).1 (O2_pb.modPatch R1.P.j).2 p.1) h10.symm]; exact (h2_sp_ang R1 hp1).2.2⟩,
           ⟨_, hpTgt, by
             have h2' := h2_sp_angInv R2 hp2
             rw [← hR2i, ← hR2j,
               congrArg (fun q => O2_pb.Q 0 (O2_pb.modPatch R2.P.i).1 (O2_pb.modPatch R2.P.i).2 q)
                 (show p.1 = (R2.P.angle (R2.P.angleInv ![p.1.1, p.1.2]) 0, R2.P.angle (R2.P.angleInv ![p.1.1, p.1.2]) 1) by rw [h2'.2]; rfl)]
             exact (h2_sp_ang R2 h2'.1).2.2⟩⟩
      have hWmc : ∀ pt ∈ W_m, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_m := fun pt ⟨⟨h1', h2'⟩, ⟨q1, hq1, hM1'⟩, ⟨q3, hq3, hM2'⟩⟩ =>
        ⟨(hPr.2.1 _ hq1).1, fun c hc => ⟨⟨(h2_modDom_conic hO1 hO2 (h10.symm ▸ hMod2) i j hc).1 h1', (h2_modDom_conic hO2 hO3 (h2_loc_mod hLoc3) j k hc).2 h2'⟩,
          ⟨q1, (hPr.2.1 _ hq1).2 c hc, hM1'⟩, ⟨q3, (hPr.2.2.2.2.1 _ hq3).2 c hc, hM2'⟩⟩⟩
      have hPr1 : OpCompModPair O1 O2_pb h1 i j W_src W_m := ⟨hPr.1, hPr.2.1, fun pt hpt => by
          rcases hModSrcStep pt (hPr.2.2.1 hpt) with ⟨q2, _, _, _, hD, hM1', _⟩; rcases hD.1.2 with ⟨q1', hq1', hM1''⟩
          have := h2_mapUniq_src hO1 hO2 h1Arr (by rw [h10]; exact hM1') hM1''; subst this; exact ⟨hq1', q2, hD.1.1, by rw [h10]; exact hM1'⟩,
        hWmo, hWmc, fun _ h => h.1.1, fun pt2 hpt2 => let ⟨q1, hq1, hM1'⟩ := hpt2.2.1; ⟨q1, hq1, by rw [h10]; exact hM1'⟩⟩
      have hPr2 : OpCompModPair O2_pb O3 h2 j k W_m W_tgt := ⟨hWmo, hWmc, fun _ h => h.1.2, hPr.2.2.2.1, hPr.2.2.2.2.1,
        fun pt3 hpt3 => by
          rcases hModStep a b pt3 (hPr.2.2.2.2.2.1 hpt3) with ⟨q2, hD, hM2', _⟩; rcases hD.2.2 with ⟨q3', hq3', hM2''⟩
          have := h2_mapUniq_tgt hO2 hO3 (h2_loc_sky hLoc3) h2Arr hM2' hM2''; subst this; exact ⟨hq3', q2, hD.2.1, hM2'⟩,
        fun pt3 hpt3 => by
          rcases hModStep a b pt3 (hPr.2.2.2.2.2.1 hpt3) with ⟨q2, hD, hM2', hF1⟩; rcases hPr.2.2.2.2.2.2 pt3 hpt3 with ⟨q1, hq1, hMg⟩
          rw [hg0] at hMg; exact ⟨q2, ⟨hD, ⟨q1, hq1, hF1 q1 hMg⟩, ⟨pt3.1, hpt3, hM2'⟩⟩, hM2'⟩⟩
      exact ⟨W_m, hPr1, hPr2, fun hBi => ⟨⟨hPr1, fun pt1 hpt1 => by
          rcases hBi.2 pt1 hpt1 with ⟨q3, hq3, hMg⟩; rw [hg0] at hMg; rcases hModStep a b (q3, pt1.2) (hPr.2.2.2.2.2.1 hq3) with ⟨q2, hD, hM2', hF1⟩
          exact ⟨q2, ⟨hD, ⟨pt1.1, hpt1, hF1 pt1.1 hMg⟩, ⟨q3, hq3, hM2'⟩⟩, by rw [h10]; exact hF1 pt1.1 hMg⟩⟩,
        ⟨hPr2, fun pt2 hpt2 => let ⟨q3, hq3, hM2'⟩ := hpt2.2.2; ⟨q3, hq3, hM2'⟩⟩⟩⟩
  have hModPair : ∀ W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (F3 a b m1) (F3 a b m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (F3 a b (opModAdd m1 m2)) (opModAdd (F3 a b m1) (F3 a b m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (F3 a b (opModSmul c v)) (opModSmul c (F3 a b v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F3 a b v)) := fun W_src W_tgt hPr => by
    rcases hMkWm W_src W_tgt hPr with ⟨W_m, h1', h2', _⟩
    have hA1 := (hF1M4 (p1 a) (mid b)).1 W_src W_m h1'; have hA2 := (hF2M4 (mid b) (p3 b)).1 W_m W_tgt h2'
    exact ⟨fun d m1 m2 h1m h2m heq => hA2.1 d _ _ (hA1.2.2.2 d m1 h1m) (hA1.2.2.2 d m2 h2m) (hA1.1 d m1 m2 h1m h2m heq),
      fun d m1 m2 h1m h2m d' pt hpt => (hA2.1 d _ _ (hA1.2.2.2 d _ (h2_mod_add_an h1m h2m)) (h2_mod_add_an (hA1.2.2.2 d m1 h1m) (hA1.2.2.2 d m2 h2m)) (hA1.2.1 d m1 m2 h1m h2m) d' pt hpt).trans (hA2.2.1 d _ _ (hA1.2.2.2 d m1 h1m) (hA1.2.2.2 d m2 h2m) d' pt hpt),
      fun d c v hv d' pt hpt => (hA2.1 d _ _ (hA1.2.2.2 d _ (h2_mod_smul_an hv)) (h2_mod_smul_an (hA1.2.2.2 d v hv)) (hA1.2.2.1 d c v hv) d' pt hpt).trans (hA2.2.2.1 d c _ (hA1.2.2.2 d v hv) d' pt hpt),
      fun d v hv => hA2.2.2.2 d _ (hA1.2.2.2 d v hv)⟩
  rcases (hF1M4 (p1 a) (mid b)).2.1 with ⟨inv1, hI1⟩; rcases (hF2M4 (mid b) (p3 b)).2.1 with ⟨inv2, hI2⟩
  refine ⟨hModPair, ⟨inv1 ∘ inv2, fun W_src W_tgt hBi => by
      rcases hMkWm W_src W_tgt hBi.1 with ⟨W_m, _, _, hB⟩; rcases hB hBi with ⟨hB1, hB2⟩
      have h1' := hI1 W_src W_m hB1; have h2' := hI2 W_m W_tgt hB2
      have hA1 := (hF1M4 (p1 a) (mid b)).1 W_src W_m hB1.1; have hA2 := (hF2M4 (mid b) (p3 b)).1 W_m W_tgt hB2.1
      exact ⟨fun d m1 m2 h1m h2m heq => h1'.1 d _ _ (h2'.2.2.2.1 d m1 h1m) (h2'.2.2.2.1 d m2 h2m) (h2'.1 d m1 m2 h1m h2m heq),
        fun d m1 m2 h1m h2m d' pt hpt => (h1'.1 d _ _ (h2'.2.2.2.1 d _ (h2_mod_add_an h1m h2m)) (h2_mod_add_an (h2'.2.2.2.1 d m1 h1m) (h2'.2.2.2.1 d m2 h2m)) (h2'.2.1 d m1 m2 h1m h2m) d' pt hpt).trans (h1'.2.1 d _ _ (h2'.2.2.2.1 d m1 h1m) (h2'.2.2.2.1 d m2 h2m) d' pt hpt),
        fun d c v hv d' pt hpt => (h1'.1 d _ _ (h2'.2.2.2.1 d _ (h2_mod_smul_an hv)) (h2_mod_smul_an (h2'.2.2.2.1 d v hv)) (h2'.2.2.1 d c v hv) d' pt hpt).trans (h1'.2.2.1 d c _ (h2'.2.2.2.1 d v hv) d' pt hpt),
        fun d v hv => h1'.2.2.2.1 d _ (h2'.2.2.2.1 d v hv),
        fun d v hv d' pt hpt => (h1'.1 d _ _ (h2'.2.2.2.1 d _ (hA2.2.2.2 d _ (hA1.2.2.2 d v hv))) (hA1.2.2.2 d v hv) (h2'.2.2.2.2.1 d _ (hA1.2.2.2 d v hv)) d' pt hpt).trans (h1'.2.2.2.2.1 d v hv d' pt hpt),
        fun d v hv d' pt hpt => (hA2.1 d _ _ (hA1.2.2.2 d _ (h1'.2.2.2.1 d _ (h2'.2.2.2.1 d v hv))) (h2'.2.2.2.1 d v hv) (h1'.2.2.2.2.2 d _ (h2'.2.2.2.1 d v hv)) d' pt hpt).trans (h2'.2.2.2.2.2 d v hv d' pt hpt)⟩⟩,
    fun U_src U_tgt W_src W_tgt hPr hLs hLt hUsub hUmap m d P v hP hv => by
      rcases hMkWm W_src W_tgt hPr with ⟨W_m, h1', h2', _⟩
      let U_m : Set F1PhasePt := {q ∈ opCompDtgt O1 O2_pb h1 (p1 a) (mid b) | opCompPhaseMap O1 h1 (p1 a) (mid b) q ∈ U_src ∧
        atlasCoord O1.phiY (h1.fInv (mid b, f1PhaseToContact q)) (p1 a) ∈ h1.Vsrc (p1 a)}
      have hOc1 := (h2_comp_open_conic hO1 hO2 h1Arr).1 (p1 a) (mid b)
      have hUmo : IsOpen U_m := h2_isOpen_iff (hOc1.2.2.isOpen_inter_preimage hOc1.1 hLs.1) fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
      have hUmc : f1IsConic U_m := fun q hq c hc => ⟨(hOc1.2.1 q ⟨hq.1, hq.2.2⟩ c hc).1, by rw [h2_opPhase_smul _ _ _ _ hc]; exact hLs.2.1 _ hq.2.1 c hc, (hOc1.2.1 q ⟨hq.1, hq.2.2⟩ c hc).2⟩
      have hLs1 := h2_lift_ref hO1 hRef1 (h2_ref_near_zero hRef1) hLs
      have hLt' := h2_lift_transp hg0 rfl hLt; have hLt3 := h2_lift_ref hO3 hRef3 hRef3Near hLt'
      have hLm : OpModDomLiftsInto O2_pb 0 (mid b) U_m W_m := ⟨hUmo, hUmc, fun _ h => h.1.1, h1'.2.2.2.1, h1'.2.2.2.2.1,
        fun _ h => by have h' := (h1'.2.2.2.2.2.1 h).1.1; rwa [h10] at h', fun pt2 hpt2 => by
          have hDt := (h1'.2.2.2.2.2.1 hpt2).1; rcases h1'.2.2.2.2.2.2 pt2 hpt2 with ⟨q1, hq1, hM1'⟩; have hq1D := (h1'.2.2.1 hq1).1
          dsimp only [opCompModDtgt] at hDt; rw [h10] at hDt hM1'
          have hY1 : atlasCoord O1.phiY (h1.fInv (mid b, atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 pt2.1) (mid b))) (p1 a) =
              atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) :=
            (h2_mapsTo_eval hAt1 (h2_arr_fInv h1Arr).1 (by have h' := hDt.2.2.2.1; rwa [h2_recovers _ (h1'.2.2.2.2.1 pt2 hpt2).1] at h')
              ((h2_arr_invOfFwd h1Arr) _ _ (h2_mapsTo_congr hAt1 hAt2 (h2_in_same_coord hq1D.2.1) (h2_in_same_coord hDt.2.1) hM1'))).2
          have hU1 := h2_arr_unitNe h1Arr _ _ _ hq1D.2.2.1 hq1D.2.2.2.1
          exact ⟨hDt.2.1, hDt.2.2, by
              dsimp only [opCompPhaseMap]
              rw [h2_recovers _ (h1'.2.2.2.2.1 pt2 hpt2).1, hY1]
              exact (hLs1.2.2.2.2.2.2 (q1, h1.unit (p1 a) (mid b) _ * pt2.2) ((hLs1.2.2.2.2.1 _ hq1).2 _ hU1)).2,
            by rw [h2_recovers _ (h1'.2.2.2.2.1 pt2 hpt2).1, hY1]; exact hq1D.2.2.1⟩⟩
      have hT2m : Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b)) U_tgt U_m := fun q hq =>
        ⟨(hDtgt a b).2.1 (hUsub hq), by rw [← (hDtgt a b).2.2.1 q (hUsub hq)]; exact hUmap hq, (hDtgt a b).2.2.2 q (hUsub hq)⟩
      have hP1a : f1ZIsAnalytic m U_m (k1 (p1 a) (mid b) P) :=
        ((hk1 (p1 a) (mid b) U_src U_m hLs.1 hLs.2.1 hLs1.2.2.1 hUmo hUmc (fun _ h => h.1) (fun _ h => h.2.1)).2.2.2.2.1 m P hP).1
      have hP3a : f1ZIsAnalytic m U_tgt (k3 a b P) :=
        ((hk3 a b U_src U_tgt hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUsub hUmap).2.2.2.2.1 m P hP).1
      have hS1 := (hF1M4 (p1 a) (mid b)).2.2 U_src U_m W_src W_m h1' hLs1 (h2_lift_transp h10.symm rfl hLm) (fun _ h => h.1) (fun _ h => h.2.1) m d P v hP hv
      have hS2 := (hF2M4 (mid b) (p3 b)).2.2 U_m U_tgt W_m W_tgt h2' hLm hLt3 (hUsub.trans (hDtgt a b).1) hT2m m d _ _ hP1a (((hF1M4 (p1 a) (mid b)).1 W_src W_m h1').2.2.2 d v hv)
      rw [h10] at hS1
      have hA1 := (hF1M4 (p1 a) (mid b)).1 W_src W_m h1'; have hA2 := (hF2M4 (mid b) (p3 b)).1 W_m W_tgt h2'
      have hM1an' := h2_modAct_an hMod1 (p1 a) U_src W_src m d P v hLs1 hP hv
      have hM1'an := h2_modAct_an hMod1' a U_src W_src m d P v hLs hP hv
      have hM2an := h2_modAct_an hMod2 (mid b) U_m W_m m d _ _ hLm hP1a (hA1.2.2.2 d v hv)
      have hRefAct1 := (h2_ref_near_zero hRef1).self_of_nhds.2.2.2.1 a U_src W_src m d P v hLs hP hv
      have hStep0 := (hModPair W_src W_tgt hPr).1 (m + d) _ _ hM1'an hM1an' hRefAct1
      have hRefAct3 := hRef3Near.self_of_nhds.2.2.2.1 b U_tgt W_tgt m d (k3 a b P) (F3 a b v) hLt' hP3a ((hModPair W_src W_tgt hPr).2.2.2 d v hv)
      intro d' pt hpt; rw [hg0]
      exact (hStep0 d' pt hpt).trans (((hA2.1 (m + d) _ _ (hA1.2.2.2 _ _ hM1an') hM2an hS1 d' pt hpt).trans (hS2 d' pt hpt)).trans (hRefAct3 d' pt hpt).symm)⟩

private lemma h2_comp_mod5
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2_pb : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {k1 : ι₁ → ι₂ → F1ZSym → F1ZSym} {T1 : ι₁ → ι₁ → ι₂ → ι₂ → F1ZSym} {F1 : ι₁ → ι₂ → OpModSec → OpModSec}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {T2 : ι₂ → ι₂ → ι₃ → ι₃ → F1ZSym} {F2 : ι₂ → ι₃ → OpModSec → OpModSec}
    {g : CalibratedAffineHom (Fin m) (Fin n)} {s3 : FullSpinGroup.Spin}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2pb : MPt → ι₂ → H3ModQ → Prop} {r3x : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2_pb) (fun _ => (0 : MPt)) r2pb}
    {C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => h2.base 0) r3x}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2_pb)
    (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hLoc3 : h4HasLocalSkyModuleDataV1 O3 (h2.base 0)) (hLoc3' : h4HasLocalSkyModuleDataV1 O3' (h2.base 0))
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (hRef3Near : h4IsOpRefinementNear O3 O3' p3 (h2.base 0))
    (h10 : h1.base 0 = 0) (hg0 : g.base 0 = h2.base 0)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb) rho1 E1 phi1 psi1 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 h2 s2)
    (hgArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s3)
    (hk2 : ∀ j k, f1IsSheafLocalOpMap (O2_pb.UOp j) (opCompDtgt O2_pb O3 h2 j k) (k2 j k) (opCompPhaseMap O2_pb h2 j k))
    (hT1an0 : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2_pb h1 i1 i2 j1 j2) (T1 i1 i2 j1 j2))
    (hT2an0 : ∀ j1 j2 k1 k2', f1ZIsAnalytic 0 (opCompDov O2_pb O3 h2 j1 j2 k1 k2') (T2 j1 j2 k1 k2'))
    (hT3an0 : ∀ a1 a2 b1 b2, f1ZIsAnalytic 0 (opCompDov O1' O3' g a1 a2 b1 b2)
      (f1ZProd 0 0 (k2 (mid b1) (p3 b1) (T1 (p1 a1) (p1 a2) (mid b1) (mid b2))) (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))))
    (hF1M4 : H2Mod4Prop O1 O2_pb h1 k1 F1)
    (hF2M4 : H2Mod4Prop O2_pb O3 h2 k2 F2)
    (hF1M5 : H2Mod5Prop O1 O2_pb h1 T1 F1)
    (hF2M5 : H2Mod5Prop O2_pb O3 h2 T2 F2)
    (hM1 : h4HasSliceGluedModuleMapsV1 O1 O2_pb h1 k1 T1 C1 (h10.symm ▸ C2_pb))
    (hM2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3)
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2_pb h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q))) (p1 a) ∈ h1.Vsrc (p1 a)))
    (hDov : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2_pb h1 (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2_pb.phiY (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ h2.Vsrc (mid b2)))
    (hModStep : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ,
      (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2_pb h1 (p1 a) (mid b) ∩ opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
        (O3.Q (h2.base 0) (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
          (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
          (O3'.Q (h2.base 0) (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
          (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)) :
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => F2 (mid b) (p3 b) ∘ F1 (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      f1ZProd 0 0 (k2 (mid b1) (p3 b1) (T1 (p1 a1) (p1 a2) (mid b1) (mid b2))) (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))
    H2Mod5Prop O1' O3' g T3 F3 := by
  intro F3 T3 a1 a2 b1 b2 W_src W_ov hWso hWss hWovo hWovs hMap d v hv d' pt0 hpt0
  rcases hM1 with ⟨_, _, _, _, hP1, _, _, _, _, _, _, _, _, _, hOv1⟩
  rcases hM2 with ⟨_, _, _, _, hP2, _, _, _, _, _, _, _, _, _, hOv2⟩
  have hAt2 := h2_at hO2; have hAt3 := h2_at hO3
  have hLoc1' := h2_localSkyData_at_zero hO1'
  have hMod1 := h2_loc_mod (h2_localSkyData_at_zero hO1); have hMod2 := h2_loc_mod (h2_localSkyData_at_zero hO2)
  have hMod3 := h2_loc_mod hLoc3; have hMod1' := h2_loc_mod hLoc1'; have hMod3' := h2_loc_mod hLoc3'
  set i1 := p1 a1; set i2 := p1 a2; set j1 := mid b1; set j2 := mid b2; set k1' := p3 b1; set k2' := p3 b2
  let x3 := h2.base 0
  have hDov0 := hWovs hpt0; have ht0 := (hWovo.2 pt0 hpt0).1
  set q3_1 := pt0.1; set q3_2 := p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) q3_1
  rcases hModStep a1 b1 pt0 hDov0.2.1 with ⟨q2_1, hD21, hM21, hF11⟩
  rcases hModStep a2 b2 (q3_2, pt0.2) hDov0.2.2 with ⟨q2_2, hD22, hM22, hF12⟩
  dsimp only at hM22
  rcases hP1 i1 j1 q2_1 (h2_tgt1_of_tgt hO1 hO2 (h10.symm ▸ hMod2) ht0 hD21.1) with ⟨R11, h11i, h11j, h11c⟩
  rcases hP1 i2 j2 q2_2 (h2_tgt1_of_tgt hO1 hO2 (h10.symm ▸ hMod2) ht0 hD22.1) with ⟨R12, h12i, h12j, h12c⟩
  rcases hP2 j1 k1' q3_1 (h2_tgt1_of_src hO2 hO3 h2Arr hLoc3 ht0 hD21.2 hM21) with ⟨R21, h21i, h21j, h21c⟩
  rcases hP2 j2 k2' q3_2 (h2_tgt1_of_src hO2 hO3 h2Arr hLoc3 ht0 hD22.2 hM22) with ⟨R22, h22i, h22j, h22c⟩
  have h31B : (![q3_1.1, q3_1.2] : H3ModQ) ∈ R21.window := by rw [← h21c]; exact Metric.mem_ball_self R21.positive_radius
  have h32B : (![q3_2.1, q3_2.2] : H3ModQ) ∈ R22.window := by rw [← h22c]; exact Metric.mem_ball_self R22.positive_radius
  have h21B : (![q2_1.1, q2_1.2] : H3ModQ) ∈ R11.window := by rw [← h11c]; exact Metric.mem_ball_self R11.positive_radius
  have h22B : (![q2_2.1, q2_2.2] : H3ModQ) ∈ R12.window := by rw [← h12c]; exact Metric.mem_ball_self R12.positive_radius
  have hA21 := (h2_win_angle_eq hO2 hO3 h2Arr R21 h21i h21j h31B hM21).2
  have hA22 := (h2_win_angle_eq hO2 hO3 h2Arr R22 h22i h22j h32B hM22).2
  have hP3same0 : P1P1Same (O3.modPatch k1').1 (O3.modPatch k1').2 q3_1 (O3.modPatch k2').1 (O3.modPatch k2').2 q3_2 := by
    dsimp only [q3_2]; rw [← (hRef3.1 b1).1, ← (hRef3.1 b2).1]
    exact h2_p1p1Same_coord (σ := O3'.modPatch b1) (τ := O3'.modPatch b2) (q := q3_1) hDov0.1.2.1 hDov0.1.2.2.1
  have hP3same : P1P1Same (O3.modPatch R21.P.j).1 (O3.modPatch R21.P.j).2 (R21.center 0, R21.center 1)
      (O3.modPatch R22.P.j).1 (O3.modPatch R22.P.j).2 (R22.center 0, R22.center 1) := by rw [h21j, h22j, h21c, h22c]; exact hP3same0
  have hP2same : P1P1Same (O2_pb.modPatch R11.P.j).1 (O2_pb.modPatch R11.P.j).2 (R11.center 0, R11.center 1)
      (O2_pb.modPatch R12.P.j).1 (O2_pb.modPatch R12.P.j).2 (R12.center 0, R12.center 1) := by
    rw [h11j, h12j, h11c, h12c]
    have hS3 := (h2_loc_sky hLoc3).1 _ _ q3_1 _ _ q3_2 hP3same0
    have hM22' := h2_mapsTo_congr hAt2 hAt3 (h2_same_refl hAt2 (h2_in_mem hAt2 ((hMod2.2.1 j2 _ _).mp (by have h := hD22.1.1.1; rwa [h10] at h)).2).1) (h2_same_symm hAt3 hS3) hM22
    rcases (h2_arr_invOfFwd h2Arr) _ _ hM21 with ⟨p3', hS31, hp3V, hI1⟩
    rcases (h2_arr_invOfFwd h2Arr) _ _ hM22' with ⟨p3'', hS32, hp3V', hI2⟩
    exact (h2_loc_sky (h2_localSkyData_at_zero hO2)).2.1.1 _ _ q2_1 _ _ q2_2
      (h2_same_trans hAt2 (h2_same_symm hAt2 hI1) (h2_same_trans hAt2 ((h2_arr_fInv h2Arr).1 p3' p3'' hp3V hp3V' (h2_same_trans hAt3 (h2_same_symm hAt3 hS31) hS32)) hI2))
  have hQ3ov : IsOpen {z : H3ModQ | ((z 0, z 1), pt0.2) ∈ W_ov} := hWovo.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hQ1src : IsOpen {z : H3ModQ | ((z 0, z 1), pt0.2) ∈ W_src} := hWso.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hNt1o : IsOpen {w ∈ R21.P.source | R21.P.angleInv w ∈ R21.window ∧ ((R21.P.angleInv w 0, R21.P.angleInv w 1), pt0.2) ∈ W_ov} :=
    (h2_sp_angInvCont R21).isOpen_inter_preimage (h2_sp_srcOpen R21) (Metric.isOpen_ball.inter hQ3ov)
  rcases hDov0.2.1.2 with ⟨q1_1, hq1_1D, hMg1⟩
  have hq12 := hMap pt0 hpt0 q1_1 hMg1; have hS1 := hWss hq12; rw [hg0] at hMg1
  have h1ne1 : (O1'.modPatch a1).1 ≠ (O1'.modPatch a2).1 → q1_1.1 ≠ 0 :=
    fun h h0 => hS1.2.2.1 h.symm (by simp only [p1p1Coord, p1FactorCoord, eq_false h, ite_false, h0, inv_zero])
  have h1ne2 : (O1'.modPatch a1).2 ≠ (O1'.modPatch a2).2 → q1_1.2 ≠ 0 :=
    fun h h0 => hS1.2.2.2.1 h.symm (by simp only [p1p1Coord, p1FactorCoord, eq_false h, ite_false, h0, inv_zero])
  have hR11q1 : (R11.P.angle R11.center 0, R11.P.angle R11.center 1) = q1_1 := by
    rw [h11c]; exact (h2_win_angle_eq hO1 hO2 h1Arr R11 h11i h11j h21B (by rw [h10]; exact hF11 _ hMg1)).1
  have hR12in : R12.P.angle R12.center ∈ {z : H3ModQ | ((z 0, z 1), pt0.2) ∈ W_src} := by
    have hMg2 := h2_mapsTo_congr (h2_at hO1') (h2_at hO3')
      ((h2_loc_sky hLoc1').1 _ _ q1_1 _ _ _ (h2_p1p1Same_coord (σ := O1'.modPatch a1) (τ := O1'.modPatch a2) h1ne1 h1ne2))
      ((h2_loc_sky hLoc3').1 _ _ q3_1 _ _ q3_2 (h2_p1p1Same_coord (σ := O3'.modPatch b1) (τ := O3'.modPatch b2) hDov0.1.2.1 hDov0.1.2.2.1)) hMg1
    have hEq := (h2_win_angle_eq hO1 hO2 h1Arr R12 h12i h12j h22B (by rw [h10]; exact hF12 _ hMg2)).1
    change ((R12.P.angle R12.center 0, R12.P.angle R12.center 1), pt0.2) ∈ W_src; rw [h12c, hEq]; exact hq12
  have hR11in : R11.center ∈ {w ∈ R21.P.source | R21.P.angleInv w ∈ R21.window ∧ ((R21.P.angleInv w 0, R21.P.angleInv w 1), pt0.2) ∈ W_ov} := by
    rw [h11c, ← hA21]; exact ⟨(h2_sp_ang R21 (R21.in_parent h31B)).1, by rw [(h2_sp_ang R21 (R21.in_parent h31B)).2.1]; exact h31B, by rw [(h2_sp_ang R21 (R21.in_parent h31B)).2.1]; exact hpt0⟩
  rcases hOv1 R11 R12 R11.center (Metric.mem_ball_self R11.positive_radius) R12.center (Metric.mem_ball_self R12.positive_radius) hP2same _ _ hQ1src hNt1o hR12in hR11in with
    ⟨Bs1, Bs2, Bm1, Bm2, _, _, Um1, _, hBs1o, hBs2o, hBm1o, hBm2o, _, _, hLm1, _, _, _, hM1in, hM2in, hBs1sub, hBs2sub, hBm1sub, hBm2sub, hBs2Ns, _, hOvS, hOvM, hA11m, _, hA12m, _, _, _⟩
  let Bs1' : Set H3ModQ := {z ∈ Bs1 | ((z 0, z 1), pt0.2) ∈ O1'.modDom 0 a1}
  have hBs1'o : IsOpen Bs1' := hBs1o.inter ((hMod1'.1 a1).1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const))
  let Bm1_0 : Set H3ModQ := {w ∈ Bm1 | R11.P.angle w ∈ Bs1'}
  have hBm1_0o : IsOpen Bm1_0 := (((h2_sp_angCont R11).mono (hBm1sub.trans R11.in_parent)).isOpen_inter_preimage hBm1o hBs1'o)
  have hNt2o : IsOpen {z ∈ R21.window | R21.P.angle z ∈ Bm1_0 ∧ ((z 0, z 1), pt0.2) ∈ W_ov} :=
    h2_isOpen_iff ((((h2_sp_angCont R21).mono R21.in_parent).isOpen_inter_preimage Metric.isOpen_ball hBm1_0o).inter hQ3ov)
      fun _ => ⟨fun ⟨h1', h2', h3'⟩ => ⟨⟨h1', h2'⟩, h3'⟩, fun ⟨⟨h1', h2'⟩, h3'⟩ => ⟨h1', h2', h3'⟩⟩
  have hM1c : R11.center ∈ Bm1 := by simpa [h2_fin2_eta] using hM1in.1
  have hR11in0 : R11.center ∈ Bm1_0 := ⟨hM1c, hA11m hM1c, by rw [hR11q1]; exact hq1_1D.1⟩
  rcases hOv2 R21 R22 R21.center (Metric.mem_ball_self R21.positive_radius) R22.center (Metric.mem_ball_self R22.positive_radius) hP3same Bm2 _ hBm2o hNt2o
      (by rw [h22c, hA22, ← h12c, ← h2_fin2_eta R12.center]; exact hM2in.1)
      ⟨Metric.mem_ball_self R21.positive_radius, by rw [h21c, hA21, ← h11c]; exact hR11in0, by rw [h21c]; exact hpt0⟩ with
    ⟨Bm1', Bm2', Bt1, Bt2, _, _, Ut1, _, hBm1'o, hBm2'o, hBt1o, hBt2o, _, _, hLt1, _, _, _, hT1in, _, hBm1'sub, hBm2'sub, hBt1sub, hBt2sub, hBm2'sub2, hBt1Nt, hOvM', hOvT, hA21m, _, hA22m, _, _, _⟩
  let Bm1s := {w ∈ Bm1_0 ∩ Bm1' | R21.P.angleInv w ∈ Bt1}
  have hBm1so : IsOpen Bm1s := h2_isOpen_iff (((h2_sp_angInvCont R21).isOpen_inter_preimage (h2_sp_srcOpen R21) hBt1o).inter (hBm1_0o.inter hBm1'o))
    fun _ => ⟨fun ⟨⟨h1', h2'⟩, h3'⟩ => ⟨⟨hBm1'sub h2', h3'⟩, h1', h2'⟩, fun ⟨⟨_, h3'⟩, h1', h2'⟩ => ⟨⟨h1', h2'⟩, h3'⟩⟩
  let Ws1 := h1SymbolCone Bs1'; let Ws2 := h1SymbolCone Bs2; let Wm1 := h1SymbolCone Bm1s
  let Wm2 := h1SymbolCone Bm2; let Wm2' := h1SymbolCone Bm2'; let Wt1 := h1SymbolCone Bt1
  have hWs2Sub : Ws2 ⊆ W_src := fun pt hpt => by have h := (hWso.2 _ (hBs2Ns hpt.1)).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
  have hWt1Sub : Wt1 ⊆ W_ov := fun pt hpt => by have h := (hWovo.2 _ (hBt1Nt hpt.1).2.2).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
  have hpt0Wt1 : pt0 ∈ Wt1 := ⟨by change ![pt0.1.1, pt0.1.2] ∈ Bt1; rw [← h21c, ← h2_fin2_eta R21.center]; exact hT1in.1, ht0⟩
  have hPr11 := h2_win_pair R11 h11i h11j hBs1'o hBm1so (fun _ h => hBs1sub h.1) (fun _ h => hBm1sub h.1.1.1) (fun _ h => h.1.1.2)
  have hPr21 := h2_win_pair R21 h21i h21j hBm1so hBt1o (fun _ h => hBm1'sub h.1.2) hBt1sub (fun u hu => ⟨⟨(hBt1Nt hu).2.1, hA21m hu⟩, by rw [(h2_sp_ang R21 (R21.in_parent (hBt1sub hu))).2.1]; exact hu⟩)
  have hPr12 := h2_win_pair R12 h12i h12j hBs2o hBm2o hBs2sub hBm2sub hA12m
  have hPr22 := h2_win_pair R22 h22i h22j hBm2'o hBt2o hBm2'sub hBt2sub hA22m
  have hOc1 := (h2_comp_open_conic hO1 hO2 h1Arr).2 i1 i2 j1 j2; have hOc2 := (h2_comp_open_conic hO2 hO3 h2Arr).2 j1 j2 k1' k2'
  let Um := Um1 ∩ {q ∈ opCompDov O1 O2_pb h1 i1 i2 j1 j2 | atlasCoord O1.phiY (h1.fInv (j1, f1PhaseToContact q)) i1 ∈ h1.Vsrc i1 ∧ atlasCoord O1.phiY (h1.fInv (j2, O2_pb.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h1.Vsrc i2}
  let Ut := Ut1 ∩ {q ∈ opCompDov O2_pb O3 h2 j1 j2 k1' k2' | atlasCoord O2_pb.phiY (h2.fInv (k1', f1PhaseToContact q)) j1 ∈ h2.Vsrc j1 ∧ atlasCoord O2_pb.phiY (h2.fInv (k2', O3.phiY k1' k2' (f1PhaseToContact q))) j2 ∈ h2.Vsrc j2 ∧ opCompPhaseMap O2_pb h2 j1 k1' q ∈ Um}
  have hUmo : IsOpen Um := hLm1.1.inter hOc1.1; have hUmc : f1IsConic Um := fun q hq c hc => ⟨hLm1.2.1 q hq.1 c hc, hOc1.2.1 q hq.2 c hc⟩
  have hUto : IsOpen Ut := hLt1.1.inter (h2_isOpen_iff (((h2_comp_open_conic hO2 hO3 h2Arr).1 j1 k1' |>.2.2.mono fun q h => ⟨⟨(hO3.1.2.1 k1' k2').2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO2.1.2.1 j1 j2).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩).isOpen_inter_preimage hOc2.1 hUmo) fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩)
  have hUtc : f1IsConic Ut := fun q hq c hc => ⟨hLt1.2.1 q hq.1 c hc, (hOc2.2.1 q ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ c hc).1, (hOc2.2.1 q ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ c hc).2.1, (hOc2.2.1 q ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ c hc).2.2, by rw [h2_opPhase_smul _ _ _ _ hc]; exact hUmc _ hq.2.2.2.2 c hc⟩
  have hLm1' := h2_lift_transp h10 h11j hLm1; have hLt1' := h2_lift_transp rfl h21j hLt1
  have hWm1Lift : OpModDomLiftsInto O2_pb 0 j1 Um Wm1 := ⟨hUmo, hUmc, fun _ h => (hO2.1.2.1 j1 j2).2.2 h.2.1.1, (h2_cone_open hBm1so).1, (h2_cone_open hBm1so).2,
    fun _ h => by have h' := (hPr11.2.2.2.2.2.1 h).1.1; rwa [h10] at h', fun pt hpt => by
      have hL := hLm1'.2.2.2.2.2.2 pt ⟨hpt.1.1.1.1, hpt.2⟩; refine ⟨hL.1, hL.2, ?_⟩
      let q3v := R21.P.angleInv ![pt.1.1, pt.1.2]; let q3 : ℂ × ℂ := (q3v 0, q3v 1)
      have hq3 : (q3, pt.2) ∈ opCompModDovV2 O1' O3' g a1 a2 b1 b2 := hWovs (hWt1Sub ⟨by change ![q3v 0, q3v 1] ∈ Bt1; rw [h2_fin2_eta]; exact hpt.1.2, hpt.2⟩)
      have hD := hDov a1 a2 b1 b2; have hPh3 : f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2 ∈ opCompDov O1' O3' g a1 a2 b1 b2 := by have h := hq3.1.2.2.2.2.2; rwa [hg0] at h
      have hP2m := hD.2.1 hPh3; set qp := opCompPhaseMap O2_pb h2 j1 k1' (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2)
      have hU2ne : qp.2 0 ≠ 0 := (h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hP2m.1)
      have hIn3 := (hMod3'.2.1 b1 _ _).mp (by have h := hq3.2.1.1.1; rwa [hg0] at h)
      have hS3 := h2_same_symm hAt3 ((hRef3Near.self_of_nhds.1 _ _ _).2 b1 hIn3.2).1
      have hRecQp : f1PhaseToContact qp = atlasCoord O2_pb.phiY (h2.fInv (k1', f1PhaseToContact (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2))) j1 := h2_recovers _ hU2ne
      have hY2 : f1PhaseToContact qp = atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 pt.1) j1 := by
        have h2' := h2_sp_angInv R21 (hBm1'sub hpt.1.1.2)
        have h2m : AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 pt.1) (O3.Q x3 (O3.modPatch k1').1 (O3.modPatch k1').2 q3) := by
          rw [show pt.1 = (R21.P.angle (R21.P.angleInv ![pt.1.1, pt.1.2]) 0, R21.P.angle (R21.P.angleInv ![pt.1.1, pt.1.2]) 1) by rw [h2'.2]; rfl, ← h21i, ← h21j]; exact (h2_sp_ang R21 h2'.1).2.2
        have hM := h2_mapsTo_congr hAt2 hAt3 (h2_in_same_coord hL.1) (by rw [← (hRef3.1 b1).1]; exact hS3) h2m
        have hEv := h2_mapsTo_eval hAt2 (h2_arr_fInv h2Arr).1 (by have h := (hD.1 hPh3).2.1; rwa [h2_recovers _ hpt.2] at h) ((h2_arr_invOfFwd h2Arr) _ _ hM)
        rw [hRecQp, h2_recovers _ hpt.2]; exact hEv.2
      have hEqP : f1ContactToPhase (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 pt.1) j1) pt.2 = (qp.1, (pt.2 / qp.2 0) • qp.2) := by
        have hQpForm : qp = f1ContactToPhase (f1PhaseToContact qp) (qp.2 0) := by change f1ContactToPhase _ (qp.2 0) = _; rw [hRecQp]
        calc f1ContactToPhase (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 pt.1) j1) pt.2
            = f1ContactToPhase (f1PhaseToContact qp) ((pt.2 / qp.2 0) * qp.2 0) := by rw [← hY2, div_mul_cancel₀ _ hU2ne]
          _ = _ := by rw [h2_c2p_smul, ← hQpForm]
      rw [hEqP]; refine hOc1.2.1 qp ⟨hP2m, (hDtgt a1 b1).2.2.2 _ (by have h := hq3.2.1.1.2.2; rwa [hg0] at h), ?_⟩ _ (div_ne_zero hpt.2 hU2ne)
      have hY22 : O2_pb.phiY j1 j2 (f1PhaseToContact qp) = f1PhaseToContact (opCompPhaseMap O2_pb h2 j2 k2' (f1ContactSymplect (O3.phiY k1' k2') (O3.cY k1' k2') (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2))) := by
        rw [h2_comp_phase_comm hO2 hO3 h2Arr (hD.1 hPh3).1 (hD.1 hPh3).2.1 (hD.1 hPh3).2.2.1 (hD.1 hPh3).2.2.2.1 (hD.1 hPh3).2.2.2.2.1 (hD.2.2 _ hPh3).1 (hD.2.2 _ hPh3).2]
        exact (h2_recovers (O2_pb.phiY j1 j2 (f1PhaseToContact qp)) (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 (h2_lb hO2) ((h2_oop hO2 j1 j2).1 hP2m.1))) hU2ne)).symm
      rw [hY22]
      have hInvG : ∀ a' b' (q' : ℂ × ℂ), (q', pt.2) ∈ opCompModDtgtV2 O1' O3' g a' b' →
          atlasCoord O1'.phiY (g.fInv (b', atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b').1 (O3'.modPatch b').2 q') b')) a' ∈ g.Vsrc a' := fun a' b' q' h' => by
        rcases h'.2 with ⟨q1', hq1', hMg'⟩; have h1' := h'.1; dsimp only [opCompModDtgt] at h1'; rw [hg0] at h1' hMg'
        have hEv := h2_mapsTo_eval (h2_at hO1') (h2_arr_fInv hgArr).1 (by have hv' := h1'.2.2.2.1; rwa [h2_recovers _ hpt.2] at hv')
          ((h2_arr_invOfFwd hgArr) _ _ (h2_mapsTo_congr (h2_at hO1') (h2_at hO3') (h2_in_same_coord hq1'.2.1) (h2_in_same_coord h1'.2.1) hMg'))
        rw [show atlasCoord O1'.phiY (g.fInv (b', atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b').1 (O3'.modPatch b').2 q') b')) a' =
          atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a').1 (O1'.modPatch a').2 q1') a' from hEv.2]; exact hq1'.2.2.1
      have hY32 : O3'.phiY b1 b2 (f1PhaseToContact (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 q3) b1) pt.2)) =
          atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b2).1 (O3'.modPatch b2).2 (p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) q3)) b2 := by
        have hIn32 : AtlasInChart O3'.OY (O3'.Q x3 (O3'.modPatch b2).1 (O3'.modPatch b2).2 (p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) q3)) b2 := by have h := hq3.2.2.1.2.1; rwa [hg0] at h
        rw [h2_recovers _ hpt.2]; exact (h2_same_trans (h2_at hO3') (h2_same_symm (h2_at hO3') (h2_in_same_coord hIn3.2))
          (h2_same_trans (h2_at hO3') ((h2_loc_sky hLoc3').1 _ _ q3 _ _ _ (h2_p1p1Same_coord (σ := O3'.modPatch b1) (τ := O3'.modPatch b2) hq3.1.2.1 hq3.1.2.2.1)) (h2_in_same_coord hIn32))).2
      have hG2 := ((h2_comp_open_conic hO1' hO3' hgArr).2 a1 a2 b1 b2).2.2 ⟨hPh3, by rw [h2_recovers _ hpt.2]; exact hInvG a1 b1 q3 hq3.2.1, by rw [hY32]; exact hInvG a2 b2 _ hq3.2.2⟩
      rw [← h2_ref_sym_eq hO3' hRef3 hPh3.1]; exact (hDtgt a2 b2).2.2.2 _ hG2.1⟩
  have hWt1Lift : OpModDomLiftsInto O3 x3 k1' Ut Wt1 := ⟨hUto, hUtc, fun _ h => (hO3.1.2.1 k1' k2').2.2 h.2.1.1, (h2_cone_open hBt1o).1, (h2_cone_open hBt1o).2,
    fun _ h => (hPr21.2.2.2.2.2.1 h).1.1, fun pt hpt => by
      have hq3 := hWovs (hWt1Sub hpt); have hD := hDov a1 a2 b1 b2; have hL := hLt1'.2.2.2.2.2.2 pt hpt
      have hIn := (hMod3'.2.1 b1 _ _).mp (by have h := hq3.2.1.1.1; rwa [hg0] at h)
      have hS3 := h2_same_symm hAt3 ((hRef3Near.self_of_nhds.1 _ _ _).2 b1 hIn.2).1
      have hEqY3 : atlasCoord O3.phiY (O3.Q x3 (O3.modPatch k1').1 (O3.modPatch k1').2 pt.1) k1' = atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1 := by rw [← (hRef3.1 b1).1]; exact hS3.2
      have hPh3 : f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2 ∈ opCompDov O1' O3' g a1 a2 b1 b2 := by have h := hq3.1.2.2.2.2.2; rwa [hg0] at h
      set qp := opCompPhaseMap O2_pb h2 j1 k1' (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2)
      have hU2ne : qp.2 0 ≠ 0 := (h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 (hD.2.1 hPh3).1)
      let q2 : ℂ × ℂ := (R21.P.angle ![pt.1.1, pt.1.2] 0, R21.P.angle ![pt.1.1, pt.1.2] 1)
      have hA21in : (q2, pt.2) ∈ Wm1 := ⟨⟨⟨by change ![q2.1, q2.2] ∈ Bm1_0; dsimp only [q2]; rw [h2_fin2_eta]; exact (hBt1Nt hpt.1).2.1,
        by change ![q2.1, q2.2] ∈ Bm1'; dsimp only [q2]; rw [h2_fin2_eta]; exact hA21m hpt.1⟩,
        by change R21.P.angleInv ![q2.1, q2.2] ∈ Bt1; dsimp only [q2]; rw [h2_fin2_eta, (h2_sp_ang R21 (R21.in_parent (hBt1sub hpt.1))).2.1]; exact hpt.1⟩, hpt.2⟩
      have hRecQp : f1PhaseToContact qp = atlasCoord O2_pb.phiY (h2.fInv (k1', f1PhaseToContact (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2))) j1 := h2_recovers _ hU2ne
      have hY2 : f1PhaseToContact qp = atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 q2) j1 := by
        have h2m : AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 q2) (O3.Q x3 (O3.modPatch k1').1 (O3.modPatch k1').2 pt.1) := by
          rw [← h21i, ← h21j]; exact (h2_sp_ang R21 (R21.in_parent (hBt1sub hpt.1))).2.2
        have hM := h2_mapsTo_congr hAt2 hAt3 (h2_in_same_coord (hWm1Lift.2.2.2.2.2.2 _ hA21in).1) (by rw [← (hRef3.1 b1).1]; exact hS3) h2m
        have hS := h2_mapsTo_eval hAt2 (h2_arr_fInv h2Arr).1 (by have h := (hD.1 hPh3).2.1; rw [h2_recovers _ hpt.2] at h; exact h) ((h2_arr_invOfFwd h2Arr) _ _ hM)
        rw [hRecQp, h2_recovers _ hpt.2]; exact hS.2
      have hInUm : qp ∈ Um := by
        have hQpForm : qp = f1ContactToPhase (f1PhaseToContact qp) (qp.2 0) := by change f1ContactToPhase _ (qp.2 0) = _; rw [hRecQp]
        have hEqP : qp = ((f1ContactToPhase (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 q2) j1) pt.2).1,
            (qp.2 0 / pt.2) • (f1ContactToPhase (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 q2) j1) pt.2).2) := by
          calc qp = f1ContactToPhase (f1PhaseToContact qp) (qp.2 0) := hQpForm
            _ = f1ContactToPhase (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j1).1 (O2_pb.modPatch j1).2 q2) j1) ((qp.2 0 / pt.2) * pt.2) := by rw [hY2, div_mul_cancel₀ _ hpt.2]
            _ = _ := h2_c2p_smul _ _ _
        rw [hEqP]; exact hUmc _ (hWm1Lift.2.2.2.2.2.2 _ hA21in).2 _ (div_ne_zero hU2ne hpt.2)
      exact ⟨hL.1, hL.2, by rw [hEqY3]; exact hD.1 hPh3, by rw [hEqY3]; exact (hD.2.2 _ hPh3).1, by rw [hEqY3]; exact (hD.2.2 _ hPh3).2, by rw [hEqY3]; exact hInUm⟩⟩
  have hOvS0 := h2_ov_transp h11i h12i hOvS
  have hOvS' : OpModOvPair O1 0 i1 i2 Ws2 Ws1 := ⟨hOvS0.1, hOvS0.2.1, hOvS0.2.2.1, (h2_cone_open hBs1'o).1, (h2_cone_open hBs1'o).2, fun _ h => hOvS0.2.2.2.2.2.1 ⟨h.1.1, h.2⟩, fun pt hpt => hOvS0.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩⟩
  have hOvS'_ref : OpModOvPair O1' 0 a1 a2 Ws2 Ws1 := ⟨hOvS'.1, hOvS'.2.1, fun _ h => (hWss (hWs2Sub h)).2, hOvS'.2.2.2.1, hOvS'.2.2.2.2.1,
    fun pt hpt => by
      have hM := hOvS'.2.2.2.2.2.1 hpt; have hD1' : pt ∈ O1'.modDom 0 a1 := by have h := ((hMod1'.1 a1).2 _ hpt.1.2).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
      have hD2' : (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) pt.1, pt.2) ∈ O1'.modDom 0 a2 := by
        rw [(hRef1.1 a1).1, (hRef1.1 a2).1]; exact (hWss (hWs2Sub (hOvS'.2.2.2.2.2.2 pt hpt))).2.1
      exact h2_modDomOv_mem hO1' hLoc1' hD1' (by rw [(hRef1.1 a1).1, (hRef1.1 a2).1]; exact hM.2.1) (by rw [(hRef1.1 a1).1, (hRef1.1 a2).1]; exact hM.2.2.1) hD2',
    fun pt hpt => by rw [(hRef1.1 a1).1, (hRef1.1 a2).1]; exact hOvS'.2.2.2.2.2.2 pt hpt⟩
  have hOvM0 : OpModOvPair O2_pb 0 j1 j2 Wm2 (h1SymbolCone Bm1) := by have h := h2_ov_transp h11j h12j hOvM; rwa [h10] at h
  have hOvM1 : OpModOvPair O2_pb 0 j1 j2 Wm2 Wm1 := ⟨hOvM0.1, hOvM0.2.1, hOvM0.2.2.1, (h2_cone_open hBm1so).1, (h2_cone_open hBm1so).2, fun _ h => hOvM0.2.2.2.2.2.1 ⟨h.1.1.1.1, h.2⟩, fun pt hpt => hOvM0.2.2.2.2.2.2 pt ⟨hpt.1.1.1.1, hpt.2⟩⟩
  have hOvM2' := h2_ov_transp h21i h22i hOvM'; have hOvT' := h2_ov_transp h21j h22j hOvT
  have hv2 : opModIsAnalytic d Ws2 v := h2_mod_an_mono hWs2Sub (h2_cone_open hBs2o).1 (h2_cone_open hBs2o).2 hv
  have hTau1An := (h2_tauMod_an hMod1 i1 i2 Ws2 Ws1 hOvS').2.2.2 d v hv2
  have hTau1'An := (h2_tauMod_an hMod1' a1 a2 Ws2 Ws1 hOvS'_ref).2.2.2 d v hv2
  have hTau1Ref := (h2_ref_near_zero hRef1).self_of_nhds.2.2.2.2.1 a1 a2 Ws2 Ws1 d v hOvS'_ref hv2
  have hF12An := ((hF1M4 i2 j2).1 Ws2 Wm2 hPr12).2.2.2 d v hv2
  have hF12An' : opModIsAnalytic d Wm2' (F1 i2 j2 v) := h2_mod_an_mono (W2 := Wm2) (fun pt (h : pt ∈ Wm2') => (⟨hBm2'sub2 h.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Bm2 ∧ pt.2 ≠ 0)) (h2_cone_open hBm2'o).1 (h2_cone_open hBm2'o).2 hF12An
  have hTau2An := (h2_tauMod_an hMod2 j1 j2 Wm2 Wm1 hOvM1).2.2.2 d _ hF12An
  have hT1An : f1ZIsAnalytic 0 Um (T1 i1 i2 j1 j2) := h2_zAn_mono hUmo hUmc (fun _ h => h.2.1) (hT1an0 i1 i2 j1 j2)
  have hT2An : f1ZIsAnalytic 0 Ut (T2 j1 j2 k1' k2') := h2_zAn_mono hUto hUtc (fun _ h => h.2.1) (hT2an0 j1 j2 k1' k2')
  have hkT1An : f1ZIsAnalytic 0 Ut (k2 j1 k1' (T1 i1 i2 j1 j2)) :=
    ((hk2 j1 k1' Um Ut hUmo hUmc hWm1Lift.2.2.1 hUto hUtc (fun _ h => ⟨(hO3.1.2.1 k1' k2').2.2 h.2.1.1, h.2.1.2.1, h.2.1.2.2.2.1, (hO2.1.2.1 j1 j2).2.2 h.2.1.2.2.2.2.2.1⟩) (fun _ h => h.2.2.2.2)).2.2.2.2.1 0 _ hT1An).1
  have hF32An : opModIsAnalytic d (h1SymbolCone Bt2) (F3 a2 b2 v) := ((hF2M4 j2 k2').1 Wm2' (h1SymbolCone Bt2) hPr22).2.2.2 d _ hF12An'
  have hTau3An := (h2_tauMod_an hMod3 k1' k2' (h1SymbolCone Bt2) Wt1 hOvT').2.2.2 d _ hF32An
  have hWm1Dov := h2_dov_of_ov hPr11 hPr12 (by rw [h10]; exact hOvM1) fun pt hpt => by rw [h10]; exact (hWm1Lift.2.2.2.2.2.2 pt hpt).2.2.1
  have hWt1Dov2 := h2_dov_of_ov hPr21 hPr22 hOvT' fun pt hpt => (hWt1Lift.2.2.2.2.2.2 pt hpt).2.2.1
  have hStep1 : opModEqOn Wt1 (F3 a1 b1 (O1'.tauMod 0 a1 a2 v)) (F3 a1 b1 (O1.tauMod 0 i1 i2 v)) :=
    ((hF2M4 j1 k1').1 Wm1 Wt1 hPr21).1 d _ _ (((hF1M4 i1 j1).1 Ws1 Wm1 hPr11).2.2.2 d _ hTau1'An) (((hF1M4 i1 j1).1 Ws1 Wm1 hPr11).2.2.2 d _ hTau1An) (((hF1M4 i1 j1).1 Ws1 Wm1 hPr11).1 d _ _ hTau1'An hTau1An hTau1Ref)
  have hStep2 : opModEqOn Wt1 (F3 a1 b1 (O1.tauMod 0 i1 i2 v)) (F2 j1 k1' (O2_pb.modAct 0 j1 (T1 i1 i2 j1 j2) (O2_pb.tauMod 0 j1 j2 (F1 i2 j2 v)))) :=
    ((hF2M4 j1 k1').1 Wm1 Wt1 hPr21).1 d _ _ (((hF1M4 i1 j1).1 Ws1 Wm1 hPr11).2.2.2 d _ hTau1An)
      (by rw [← zero_add d]; exact h2_modAct_an hMod2 j1 Um Wm1 0 d _ _ hWm1Lift hT1An hTau2An)
      (by have h := h2_m5_step hO1 hO2 h1Arr hF1M5 R11 h11i h11j hBs2o hBm1so (fun _ h => hBm1sub h.1.1.1) (fun _ h => h.1.1.2) hOvS' hPr12 hWm1Dov hv2; rwa [h10] at h)
  have hStep3 : opModEqOn Wt1 (F2 j1 k1' (O2_pb.modAct 0 j1 (T1 i1 i2 j1 j2) (O2_pb.tauMod 0 j1 j2 (F1 i2 j2 v))))
      (O3.modAct x3 k1' (k2 j1 k1' (T1 i1 i2 j1 j2)) (F2 j1 k1' (O2_pb.tauMod 0 j1 j2 (F1 i2 j2 v)))) :=
    (hF2M4 j1 k1').2.2 Um Ut Wm1 Wt1 hPr21 hWm1Lift hWt1Lift (fun _ h => ⟨(hO3.1.2.1 k1' k2').2.2 h.2.1.1, h.2.1.2.1, h.2.1.2.2.2.1, (hO2.1.2.1 j1 j2).2.2 h.2.1.2.2.2.2.2.1⟩) (fun _ h => h.2.2.2.2) 0 d _ _ hT1An hTau2An
  have hStep4 : opModEqOn Wt1 (O3.modAct x3 k1' (k2 j1 k1' (T1 i1 i2 j1 j2)) (F2 j1 k1' (O2_pb.tauMod 0 j1 j2 (F1 i2 j2 v))))
      (O3.modAct x3 k1' (k2 j1 k1' (T1 i1 i2 j1 j2)) (O3.modAct x3 k1' (T2 j1 j2 k1' k2') (O3.tauMod x3 k1' k2' (F3 a2 b2 v)))) :=
    h2_modAct_congr hMod3 k1' Ut Wt1 0 d _ _ _ _ hWt1Lift hkT1An hkT1An (((hF2M4 j1 k1').1 Wm1 Wt1 hPr21).2.2.2 d _ hTau2An)
      (by rw [← zero_add d]; exact h2_modAct_an hMod3 k1' Ut Wt1 0 d _ _ hWt1Lift hT2An hTau3An) (fun _ _ _ => rfl)
      (h2_m5_step hO2 hO3 h2Arr hF2M5 R21 h21i h21j hBm2'o hBt1o hBt1sub hA21m hOvM2' hPr22 hWt1Dov2 hF12An')
  have hStep5 := h2_modAct_prod hMod3 k1' Ut Wt1 0 0 d _ _ _ hWt1Lift hkT1An hT2An hTau3An
  -- Final refinement swap `O3.modAct x3 k1' _ (O3.tauMod x3 k1' k2' _) = O3'.modAct x3 b1 _ (O3'.tauMod x3 b1 b2 _)` at `pt0`.
  let Bt2' : Set H3ModQ := {u ∈ Bt2 | ((u 0, u 1), pt0.2) ∈ O3'.modDom x3 b2 ∧ (p1p1Coord (O3'.modPatch b2) (O3'.modPatch b1) (u 0, u 1), pt0.2) ∈ O3'.modDom x3 b1}
  have hP12Cont : ContinuousOn (fun u : H3ModQ => (p1p1Coord (O3'.modPatch b2) (O3'.modPatch b1) (u 0, u 1), pt0.2)) Bt2 := by
    have hC : ∀ (s t : Bool) (c : H3ModQ → ℂ), Continuous c → (∀ u ∈ Bt2, s ≠ t → c u ≠ 0) → ContinuousOn (fun u => p1FactorCoord s t (c u)) Bt2 := fun s t c hc hne => by
      dsimp only [p1FactorCoord]
      by_cases hst : s = t
      · simp only [hst, ite_true]; exact hc.continuousOn
      · simp only [hst, ite_false]; exact hc.continuousOn.inv₀ fun u hu => hne u hu hst
    exact ((hC _ _ (fun u => u 0) (continuous_apply 0) fun u hu hne => by
      have h := hOvT'.2.2.1 (⟨by rw [h2_fin2_eta]; exact hu, ht0⟩ : ((u 0, u 1), pt0.2) ∈ h1SymbolCone Bt2)
      rw [(hRef3.1 b2).1, (hRef3.1 b1).1] at hne; exact h.2.1 hne).prodMk
      (hC _ _ (fun u => u 1) (continuous_apply 1) fun u hu hne => by
        have h := hOvT'.2.2.1 (⟨by rw [h2_fin2_eta]; exact hu, ht0⟩ : ((u 0, u 1), pt0.2) ∈ h1SymbolCone Bt2)
        rw [(hRef3.1 b2).1, (hRef3.1 b1).1] at hne; exact h.2.2.1 hne)).prodMk continuousOn_const
  have hBt2'o : IsOpen Bt2' := h2_isOpen_iff ((hBt2o.inter ((hMod3'.1 b2).1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const))).inter (hP12Cont.isOpen_inter_preimage hBt2o (hMod3'.1 b1).1))
    fun _ => ⟨fun ⟨h1', h2', h3'⟩ => ⟨⟨h1', h2'⟩, h1', h3'⟩, fun ⟨⟨h1', h2'⟩, _, h3'⟩ => ⟨h1', h2', h3'⟩⟩
  have hOvT'_ref : OpModOvPair O3' x3 b1 b2 (h1SymbolCone Bt2') Wt1 :=
    ⟨(h2_cone_open hBt2'o).1, (h2_cone_open hBt2'o).2, fun pt hpt => by
        have hM := hOvT'.2.2.1 ⟨hpt.1.1, hpt.2⟩
        have hD2 : pt ∈ O3'.modDom x3 b2 := by have h := ((hMod3'.1 b2).2 _ hpt.1.2.1).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
        have hD1 : (p1p1Coord (O3'.modPatch b2) (O3'.modPatch b1) pt.1, pt.2) ∈ O3'.modDom x3 b1 := by have h := ((hMod3'.1 b1).2 _ hpt.1.2.2).2 (pt.2 / pt0.2) (div_ne_zero hpt.2 ht0); dsimp only at h; rwa [div_mul_cancel₀ _ ht0] at h
        exact h2_modDomOv_mem hO3' hLoc3' hD2 (by rw [(hRef3.1 b2).1, (hRef3.1 b1).1]; exact hM.2.1) (by rw [(hRef3.1 b2).1, (hRef3.1 b1).1]; exact hM.2.2.1) hD1,
      hOvT'.2.2.2.1, hOvT'.2.2.2.2.1, fun pt hpt => by
        have hD := hWovs (hWt1Sub hpt); have h1' : pt ∈ O3'.modDom x3 b1 := by have h := hD.2.1.1.1; rwa [hg0] at h
        have h2' : (p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) pt.1, pt.2) ∈ O3'.modDom x3 b2 := by have h := hD.2.2.1.1; rwa [hg0] at h
        exact h2_modDomOv_mem hO3' hLoc3' h1' hD.1.2.1 hD.1.2.2.1 h2',
      fun pt hpt => by
        have h0 := hOvT'.2.2.2.2.2.2 pt hpt; have hD := hWovs (hWt1Sub hpt)
        have h1' : (pt.1, pt0.2) ∈ O3'.modDom x3 b1 := by have h := ((hMod3'.1 b1).2 pt (by have h' := hD.2.1.1.1; rwa [hg0] at h')).2 (pt0.2 / pt.2) (div_ne_zero ht0 hpt.2); rwa [div_mul_cancel₀ _ hpt.2] at h
        have h2' : (p1p1Coord (O3'.modPatch b1) (O3'.modPatch b2) pt.1, pt0.2) ∈ O3'.modDom x3 b2 := by have h := ((hMod3'.1 b2).2 _ (by have h' := hD.2.2.1.1; rwa [hg0] at h')).2 (pt0.2 / pt.2) (div_ne_zero ht0 hpt.2); dsimp only at h; rwa [div_mul_cancel₀ _ hpt.2] at h
        exact ⟨⟨by rw [(hRef3.1 b1).1, (hRef3.1 b2).1]; exact h0.1, by exact h2',
          by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h2_p1p1Coord_inv]; exact h1'⟩, hpt.2⟩⟩
  have hF32An' : opModIsAnalytic d (h1SymbolCone Bt2') (F3 a2 b2 v) :=
    h2_mod_an_mono (W2 := h1SymbolCone Bt2) (fun _ (h : _ ∈ h1SymbolCone Bt2') => (⟨h.1.1, h.2⟩ : _ ∈ h1SymbolCone Bt2)) (h2_cone_open hBt2'o).1 (h2_cone_open hBt2'o).2 hF32An
  have hTau3'An := (h2_tauMod_an hMod3' b1 b2 (h1SymbolCone Bt2') Wt1 hOvT'_ref).2.2.2 d _ hF32An'
  have hTau3Ref := hRef3Near.self_of_nhds.2.2.2.2.1 b1 b2 (h1SymbolCone Bt2') Wt1 d _ hOvT'_ref hF32An'
  let Ut' := Ut ∩ opCompDov O1' O3' g a1 a2 b1 b2
  have hUt'sub : Ut' ⊆ opCompDov O1' O3' g a1 a2 b1 b2 := Set.inter_subset_right
  have hUt'o' : IsOpen Ut' := hUto.inter (hT3an0 a1 a2 b1 b2).2.1
  have hUt'c' : f1IsConic Ut' := fun q hq c hc => ⟨hUtc q hq.1 c hc, (hT3an0 a1 a2 b1 b2).2.2.1 q hq.2 c hc⟩
  have hWt1Lift' : OpModDomLiftsInto O3' x3 b1 Ut' Wt1 := ⟨hUt'o', hUt'c', fun _ h => (hO3'.1.2.1 b1 b2).2.2 h.2.1,
    (h2_cone_open hBt1o).1, (h2_cone_open hBt1o).2, fun _ h => by have h' := (hWovs (hWt1Sub h)).2.1.1.1; rwa [hg0] at h',
    fun pt hpt => by
      have hD := hWovs (hWt1Sub hpt); have hPh : f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1) pt.2 ∈ opCompDov O1' O3' g a1 a2 b1 b2 := by have h := hD.1.2.2.2.2.2; rwa [hg0] at h
      have hIn3' : AtlasInChart O3'.OY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1 := by have h := hD.2.1.1.2.1; rwa [hg0] at h
      have hS3 := h2_same_symm hAt3 ((hRef3Near.self_of_nhds.1 _ _ _).2 b1 hIn3').1
      have hEqY3 : atlasCoord O3.phiY (O3.Q x3 (O3.modPatch k1').1 (O3.modPatch k1').2 pt.1) k1' = atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt.1) b1 := by rw [← (hRef3.1 b1).1]; exact hS3.2
      exact ⟨hIn3', by rw [← hEqY3]; exact (hWt1Lift.2.2.2.2.2.2 pt hpt).2, hPh⟩⟩
  have hT3An' : f1ZIsAnalytic 0 Ut' (T3 a1 a2 b1 b2) := h2_zAn_mono hUt'o' hUt'c' hUt'sub (hT3an0 a1 a2 b1 b2)
  have hRefAct3 := hRef3Near.self_of_nhds.2.2.2.1 b1 Ut' Wt1 0 d (T3 a1 a2 b1 b2) (O3'.tauMod x3 b1 b2 (F3 a2 b2 v)) hWt1Lift' hT3An' hTau3'An
  have hAct3Swap := h2_modAct_congr hMod3 k1' Ut' Wt1 0 d (T3 a1 a2 b1 b2) (T3 a1 a2 b1 b2) (O3'.tauMod x3 b1 b2 (F3 a2 b2 v)) (O3.tauMod x3 k1' k2' (F3 a2 b2 v))
    (h2_lift_ref hO3 hRef3 hRef3Near hWt1Lift') hT3An' hT3An' hTau3'An hTau3An (fun _ _ _ => rfl) hTau3Ref
  rw [hg0]
  exact ((hStep1 d' pt0 hpt0Wt1).trans ((hStep2 d' pt0 hpt0Wt1).trans ((hStep3 d' pt0 hpt0Wt1).trans (hStep4 d' pt0 hpt0Wt1)))).trans
    ((hStep5 d' pt0 hpt0Wt1).symm.trans ((hAct3Swap d' pt0 hpt0Wt1).symm.trans (hRefAct3 d' pt0 hpt0Wt1).symm))

/-- Proof of S2 Helper H2b (`T_h_4c2c_moving_comp_mod_helper_v1`). -/
theorem S_h_4c2c_moving_comp_mod_helper_v1_v1
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1) :
    T_h_4c2c_moving_comp_mod_helper_v1 := by
  dsimp only [T_h_4c2c_moving_comp_mod_helper_v1]
  intro Lam ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ m n O1 O2 O3 O1' O3' p1 p3 mid rho2 rho3
    E2 E3 phi2 psi2 phi3 psi3 c1 h2 s2 k2 T2 F2 g s3 r1 r2x r2pb r3x
    C1 C2_x2 C2_pb C3_x3 hg0
    hO1 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near
    hStd1 hStd2_pb hStd3 hr1 hr2pb hr3x hFl1 hFl2_pb hFl3
    hc1 h2Arr hk2 hT2 hF2src hgArr hk3Sh hT3an0 hDtgt hDov hModStep
  let O2_pb := h4ReindexPointV1 O2 c1.affHom.base
  let h1_pb : CalibratedAffineHom ι₁ ι₂ := { c1.affHom with base := id }
  have hJacId : ActualNonlinearMetricPullback.jacobian id 0 = 1 := by
    change LinearMap.toMatrix' (fderiv ℂ id (0 : Point)).toLinearMap = 1
    rw [fderiv_id]; exact LinearMap.toMatrix'_id
  have hDId : HasFDerivAt (id : Point → Point)
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id 0 * (1 : Matrix Index Index ℂ)) *
        FullSpinGroup.vectorMatrix (1 : FullSpinGroup.Spin))).toContinuousLinearMap 0 := by
    rw [hJacId, mul_one, FullSpinGroup.vectorMatrix_one, one_mul]
    have hIdL : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap = ContinuousLinearMap.id ℂ Point := by
      ext v; simp [Matrix.toLin'_one]
    rw [hIdL]; exact hasFDerivAt_id 0
  have h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb)
      1 (fun _ => 1) id id h1_pb 1 :=
    ⟨analyticAt_id, Metric.mem_ball_self zero_lt_one, rfl, hDId, hc1.1.2.2.2.2⟩
  have hLoc1 := h2_localSkyData_at_zero hO1
  have hLoc2_pb := h2_localSkyData_at_zero hO2_pb
  have hM1 : h4HasSliceGluedModuleMapsV1 O1 O2_pb h1_pb c1.kOp c1.TOp C1 C2_pb :=
    hGluing O1 O2_pb h1_pb 1 c1.kOp hO1 hO2_pb h1Arr hc1.2.2.2.2.1 h1Arr.1.continuousAt
      h1Arr.2.2.2.2.2.2.2.2.2.2.2.2.2 hLoc1 hLoc2_pb
      (fun s t u => let ⟨i, h1, h2', hi⟩ := (h2_loc_mod hLoc1).2.2.2.1 s t u; ⟨i, h1, h2', hi, hc1.2.2.1 _ _ _ i hi⟩)
      (fun s t u => let ⟨j, h1, h2', hj⟩ := (h2_loc_mod hLoc2_pb).2.2.2.1 s t u; ⟨j, h1, h2', hj, (hc1.2.2.2.1 _ _ _ j hj).1⟩)
      c1.TOp hc1.2.2.2.2.2.1 C1 C2_pb hStd1 hStd2_pb
      (fun i _ q hq => hr1 i ![q.1, q.2] hq.1.1) (fun _ j q hq => hr2pb j ![q.1, q.2] hq.1.1) hFl1 hFl2_pb
  have h2Bundle : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3 ∧
      H2Mod4Prop O2_pb O3 h2 k2 F2 ∧ H2Mod5Prop O2_pb O3 h2 T2 F2 := by
    rcases hF2src with ⟨M2, hF2eq⟩ | hc2_x2
    · subst hF2eq
      have hSh := hSheaf h2Arr hO2_pb hO3 hLoc2_pb hLoc3 M2
      exact ⟨M2, fun j k => ⟨(hSh.1 j k).1, ⟨_, (hSh.1 j k).2.1⟩, (hSh.1 j k).2.2⟩, hSh.2⟩
    · have M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3 :=
        hGluing O2_pb O3 h2 s2 k2 hO2_pb hO3 h2Arr hk2 h2Arr.1.continuousAt
          h2Arr.2.2.2.2.2.2.2.2.2.2.2.2.2 hLoc2_pb hLoc3
          (fun s t u => let ⟨j, h1, h2', hj⟩ := (h2_loc_mod hLoc2_pb).2.2.2.1 s t u; ⟨j, h1, h2', hj, hc2_x2.2.2.1 _ _ _ j hj⟩)
          (fun s t u => let ⟨k, h1, h2', hk⟩ := (h2_loc_mod hLoc3).2.2.2.1 s t u; ⟨k, h1, h2', hk, (hc2_x2.2.2.2.1 _ _ _ k hk).1⟩)
          T2 hT2 C2_pb C3_x3 hStd2_pb hStd3
          (fun j _ q hq => hr2pb j ![q.1, q.2] hq.1.1) (fun _ k q hq => hr3x k ![q.1, q.2] hq.1.1) hFl2_pb hFl3
      exact ⟨M2, hc2_x2.2.2.2.2.2.2.2.1, hc2_x2.2.2.2.2.2.2.2.2.1⟩
  rcases h2Bundle with ⟨hM2, hF2M4, hF2M5⟩
  have ⟨_, _, _, _, hP1, _⟩ := hM1
  have ⟨_, _, _, _, hP2, _⟩ := hM2
  exact ⟨h2_comp_mod4 hO1 hO2_pb hO3 hO1' hLoc3 hRef1 hRef3 hRef3Near rfl hg0 h1Arr h2Arr
      hc1.2.2.2.2.1 hk3Sh hc1.2.2.2.2.2.2.2.1 hF2M4 hP1 hP2 hDtgt hModStep,
    h2_comp_mod5 hO1 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near rfl hg0 h1Arr h2Arr hgArr
      hk2 (fun i1 i2 j1 j2 => (hc1.2.2.2.2.2.1 i1 i2 j1 j2).1) (fun j1 j2 k1 k2' => (hT2 j1 j2 k1 k2').1) hT3an0
      hc1.2.2.2.2.2.2.2.1 hF2M4 hc1.2.2.2.2.2.2.2.2.1 hF2M5 hM1 hM2 hDtgt hDov hModStep⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
