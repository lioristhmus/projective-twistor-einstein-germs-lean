module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_and_central_spin_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_fixed_sky_closed_star_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_mod_slit_helper_v1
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

private lemma h4rc_isOpen_iff {α : Type*} [TopologicalSpace α] {S T : Set α} (hT : IsOpen T) (h : ∀ x, x ∈ S ↔ x ∈ T) : IsOpen S := (Set.ext h).symm ▸ hT

private lemma h4rc_cmp_vsrc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := hc.2.2.2.1

private lemma h4rc_cmp_f {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f := hc.2.2.2.2.2.1

private lemma h4rc_cmp_fInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv := hc.2.2.2.2.2.2.1

private lemma h4rc_cmp_invOfFwd {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q → AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p := hc.2.2.2.2.2.2.2.1

private lemma h4rc_cmp_fwdOfInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : ∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p → AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q := hc.2.2.2.2.2.2.2.2.1

private lemma h4rc_cmp_unitNe {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 := fun i y j hy hj => (hc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1

private lemma h4rc_cmp_coc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 → AtlasSame C1.O C1.phi (i, y) (i2, y2) → AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 (atlasCoord C2.phi (h.f (i, y)) j) * h.unit i j y ∧ (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 = (C2.c j j2 (atlasCoord C2.phi (h.f (i, y)) j))⁻¹ * h.shift i j y + C2.a j j2 (atlasCoord C2.phi (h.f (i, y)) j) := hc.2.2.2.2.2.2.2.2.2.2.2.1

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

private lemma h4rc_sp_srcSub {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ R.P.source) (h2 : pt.2 ≠ 0) : pt ∈ h4ModSrcAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.1 ⟨h1, h2⟩

private lemma h4rc_sp_ang {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop} {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ} (hq : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) :
    R.P.angle q ∈ R.P.source ∧ R.P.angleInv (R.P.angle q) = q ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)) := R.P.spec.2.2.2.2.2.2.2.1 q hq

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

private lemma h4rc_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : atlasCoord phi p q.1 = q.2 := h.2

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

private lemma h4rc_in_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {V : ι → Set P9Pt} {p q : ι × P9Pt} (h : AtlasSame O phi p q) (hp : AtlasIn O phi V p) : AtlasIn O phi V q :=
  let ⟨r, hpr, hr⟩ := hp; ⟨r, h4rc_same_trans hAt (h4rc_same_symm hAt h) hpr, hr⟩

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

private lemma h4rc_nbhd_inter {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {S : Set (ι × P9Pt)} {V1 V2 : ι → Set P9Pt} (hAt : IsHoloAtlas 5 U O phi) (h1 : IsAtlasNbhd U O phi V1 S) (h2 : IsAtlasNbhd U O phi V2 S) :
    IsAtlasNbhd U O phi (fun i => {y ∈ V1 i | ∃ j, y ∈ O i j ∧ phi i j y ∈ V2 j}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, j, hyO, hphi⟩ =>
      Filter.mem_of_superset (((h1.1 i).1.inter ((hAt.2.2.2.1 i j).continuousOn.isOpen_inter_preimage (hAt.2.1 i j).1 (h2.1 j).1)).mem_nhds ⟨hy1, hyO, hphi⟩)
        fun _ ⟨hz1, hzO, hz2⟩ => ⟨hz1, j, hzO, hz2⟩, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  rcases h1.2 p hp with ⟨q1, hpq1, hq1⟩; rcases h2.2 p hp with ⟨q2, hpq2, hq2⟩
  have hq12 := h4rc_same_trans hAt (h4rc_same_symm hAt hpq1) hpq2
  exact ⟨q1, hpq1, hq1, q2.1, hq12.1, by rw [hq12.2]; exact hq2⟩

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

private lemma h4rc_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by ext a; fin_cases a <;> rfl

private lemma h4rc_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩ else Or.inr ⟨he, h1 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩ else Or.inr ⟨he, h2 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩⟩

private lemma h4rc_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1, fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw]) fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw]) fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])⟩

private lemma h4rc_localSkyData_at_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4rc_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩; rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h4rc_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩; rcases h4rc_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o) (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o, fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩, fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma h4rc_refinement_near_zero {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) : h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h4rc_alg_symm {u1 u2 c12 c21 a12 a21 s1 s2 : ℂ} (hu2 : u2 ≠ 0) (hc21 : c21 ≠ 0)
    (h1c : c12 * c21 = 1) (h1a : a12 + c12⁻¹ * a21 = 0) (hu : u2 * c21 = u1) (hs : u2⁻¹ * a21 + s2 = s1) :
    u1⁻¹ * a12 + s1 = s2 := by
  have hc12 : c12 = c21⁻¹ := eq_inv_of_mul_eq_one_left h1c
  have ha : a12 = -(c12⁻¹ * a21) := eq_neg_of_add_eq_zero_left h1a
  have hs' : s2 = s1 - u2⁻¹ * a21 := eq_sub_of_add_eq' hs
  rw [ha, ← hu, mul_inv, hc12, inv_inv, hs']; field_simp [hu2, hc21]; ring

private lemma h4rc_alg_trans {u2 u3 c23 a12 a23 a13 s1 s2 s3 : ℂ} (hu3 : u3 ≠ 0) (hc23 : c23 ≠ 0)
    (ha : a23 + c23⁻¹ * a12 = a13) (hu : u3 * c23 = u2) (hs12 : u2⁻¹ * a12 + s2 = s1) (hs23 : u3⁻¹ * a23 + s3 = s2) :
    u3⁻¹ * a13 + s3 = s1 := by
  rw [← ha, ← hs12, ← hs23, ← hu]; field_simp [hu3, hc23]; ring

private lemma h4rc_alg_eval {u2 u2' c2 a2 s1 s1' s2 s2' : ℂ} (hu2' : u2' ≠ 0) (hc2 : c2 ≠ 0)
    (hu : u2' * c2 = u2) (h1 : s1' = c2⁻¹ * s1 + a2) (h2 : u2'⁻¹ * a2 + s2' = s2) :
    u2'⁻¹ * s1' + s2' = u2⁻¹ * s1 + s2 := by
  rw [h1, ← h2, ← hu, mul_inv]; field_simp [hu2', hc2]; ring

private lemma h4rc_alg_coc {u1' u2 u2' c2 c3 a1 a2 a3 s1 s1' s2 s2' : ℂ}
    (hu1' : u1' ≠ 0) (hu2 : u2 ≠ 0) (hu2' : u2' ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (h1s : u1'⁻¹ * a1 + s1' = c2⁻¹ * s1 + a2) (h2u : u2' * c2 = c3 * u2) (h2s : u2'⁻¹ * a2 + s2' = c3⁻¹ * s2 + a3) :
    (u2' * u1')⁻¹ * a1 + (u2'⁻¹ * s1' + s2') = c3⁻¹ * (u2⁻¹ * s1 + s2) + a3 := by
  calc (u2' * u1')⁻¹ * a1 + (u2'⁻¹ * s1' + s2')
      = u2'⁻¹ * (u1'⁻¹ * a1 + s1') + s2' := by field_simp [hu2', hu1']; ring
    _ = (u2' * c2)⁻¹ * s1 + (u2'⁻¹ * a2 + s2') := by rw [h1s]; field_simp [hu2', hc2]; ring
    _ = c3⁻¹ * (u2⁻¹ * s1 + s2) + a3 := by rw [h2u, h2s]; field_simp [hu2, hc3]; ring

private lemma h4rc_alg_germ {u1 u2 c12 ar1 ar2 a12 s0 s1 s2 : ℂ} (hu2 : u2 ≠ 0) (hc12 : c12 ≠ 0)
    (ha : a12 + c12⁻¹ * ar1 = ar2) (hu : u2 * c12 = u1) (hs1 : u1⁻¹ * ar1 + s1 = s0) (hs2 : u2⁻¹ * ar2 + s2 = s0) :
    u2⁻¹ * a12 + s2 = s1 := by
  have h1 : s1 = s0 - u1⁻¹ * ar1 := eq_sub_of_add_eq' hs1
  have h2 : s2 = s0 - u2⁻¹ * ar2 := eq_sub_of_add_eq' hs2
  rw [h1, h2, ← ha, ← hu]; field_simp [hu2, hc12]; ring

private lemma h4rc_alg_assoc {u2 u3 s1 s2 s3 : ℂ} (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0) :
    u3⁻¹ * (u2⁻¹ * s1 + s2) + s3 = (u3 * u2)⁻¹ * s1 + (u3⁻¹ * s2 + s3) := by
  field_simp [hu2, hu3]; ring

private lemma h4rc_alg_shift_diff {x1 x2 y1 y2 z : ℂ} (h1 : z = x1 + y1) (h2 : z = x2 + y2) :
    y1 + x1 = y2 + x2 := by rw [add_comm y1, add_comm y2, ← h1, h2]

private lemma h4rc_alg_phase_comm {u1 u2 c1 c2 q : ℂ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (h : u2 * c1 = c2 * u1) :
    u2 * (c2⁻¹ * q) = c1⁻¹ * (u1 * q) := by
  apply mul_left_cancel₀ hc1; apply mul_left_cancel₀ hc2
  calc c2 * (c1 * (u2 * (c2⁻¹ * q))) = (c2 * c2⁻¹) * (u2 * c1) * q := by ring
    _ = c2 * u1 * q := by rw [mul_inv_cancel₀ hc2, one_mul, h]
    _ = c2 * (c1 * (c1⁻¹ * (u1 * q))) := by rw [← mul_assoc c1, mul_inv_cancel₀ hc1, one_mul]; ring

private lemma h4rc_affGerm_symm {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 : CalibratedAffineHom ι κ}
    (hU2 : ∀ i y j, y ∈ h2.Vsrc i → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y ≠ 0)
    (hEq : CalibratedAffineComparisonGermEq C1 C2 h1 h2) : CalibratedAffineComparisonGermEq C1 C2 h2 h1 := by
  rcases hEq with ⟨hBase, W, hW, hWin, hMap, hUS⟩
  refine ⟨hBase.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hMap p q hp).symm, fun i i2 j y y2 hy2 hy1 hW1 hSame hj2 hj1 => ?_⟩
  have hSame' := h4rc_same_symm hC1.1.1 hSame
  rcases hUS i2 i j y2 y hy1 hy2 (h4rc_in_same hC1.1.1 hSame hW1) hSame' hj1 hj2 with ⟨hu, hs⟩
  have h1c := hC1.1.2.1.1.2.2 i2 i i2 y2 hSame'.1 (by rw [hSame'.2]; exact hSame.1); rw [hSame'.2, hC1.1.2.1.1.2.1 i2 y2 ((hC1.1.1.2.1 i2 i).2 hSame'.1)] at h1c
  have h1a := hC1.2.2.2.1.2.2 i2 i i2 y2 hSame'.1 (by rw [hSame'.2]; exact hSame.1); rw [hSame'.2, hC1.2.2.2.1.2.1 i2 y2 ((hC1.1.1.2.1 i2 i).2 hSame'.1)] at h1a
  exact ⟨by rw [← hu, mul_assoc, mul_comm (C1.c i2 i y2), h1c, mul_one],
    h4rc_alg_symm (hU2 i y j hy2 hj2) (h4rc_c_ne hC1.1.1 hC1.1.2.1.1 hSame'.1) h1c h1a.symm hu hs⟩

private lemma h4rc_affGerm_trans {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) {h1 h2 h3 : CalibratedAffineHom ι κ}
    (hR2 : ∀ p q : ι × P9Pt, p.2 ∈ h2.Vsrc p.1 → q.2 ∈ h2.Vsrc q.1 → AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h2.f p) (h2.f q))
    (hU3 : ∀ i y j, y ∈ h3.Vsrc i → AtlasInChart C2.O (h3.f (i, y)) j → h3.unit i j y ≠ 0)
    (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) (h23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  rcases h12 with ⟨hB12, W1, hW1, hIn1, hMap1, hUS1⟩; rcases h23 with ⟨hB23, W2, hW2, hIn2, hMap2, hUS2⟩
  let W := fun i => {y ∈ W1 i | ∃ j, y ∈ C1.O i j ∧ C1.phi i j y ∈ W2 j}
  have hto1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p := fun _ ⟨q, hpq, hq⟩ => ⟨q, hpq, hq.1⟩
  have hto2 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W2 p := fun _ ⟨q, hpq, _, j, hO, hq2⟩ => ⟨(j, C1.phi q.1 j q.2), h4rc_same_trans hC1.1.1 hpq ⟨hO, rfl⟩, hq2⟩
  refine ⟨hB12.trans hB23, W, h4rc_nbhd_inter hC1.1.1 hW1 hW2, fun p hp => ⟨(hIn1 p (hto1 p hp)).1, (hIn2 p (hto2 p hp)).2⟩,
    fun p q hp => (hMap1 p q (hto1 p hp)).trans (hMap2 p q (hto2 p hp)), fun i i3 j y y3 hy1 hy3 hWp hSame hj1 hj3 => ?_⟩
  rcases (hIn1 (i, y) (hto1 _ hWp)).2 with ⟨⟨i2, y2⟩, hS12, hy2V⟩; have hS23 := h4rc_same_trans hC1.1.1 (h4rc_same_symm hC1.1.1 hS12) hSame
  have hj2 : AtlasInChart C2.O (h2.f (i2, y2)) j := (h4rc_mapsTo_eval hC2.1.1 hR2 hy2V (h4rc_mapsTo_congr hC1.1.1 hC2.1.1 hS12
    (h4rc_same_refl hC2.1.1 (h4rc_in_mem hC2.1.1 hj1).2) ((hMap1 _ _ (hto1 _ hWp)).mp ⟨(i, y), h4rc_same_refl hC1.1.1 ((hC1.1.1.2.1 i i3).2 hSame.1), hy1, h4rc_in_same_coord hj1⟩))).1
  rcases hUS1 i i2 j y y2 hy1 hy2V (hto1 _ hWp) hS12 hj1 hj2 with ⟨hu12, hs12⟩
  rcases hUS2 i2 i3 j y2 y3 hy2V hy3 (h4rc_in_same hC1.1.1 hS12 (hto2 _ hWp)) hS23 hj2 hj3 with ⟨hu23, hs23⟩
  have hc_coc : C1.c i2 i3 y2 * C1.c i i2 y = C1.c i i3 y := by have := hC1.1.2.1.1.2.2 i i2 i3 y hS12.1 (by rw [hS12.2]; exact hS23.1); rwa [hS12.2] at this
  have ha_coc : C1.a i2 i3 y2 + (C1.c i2 i3 y2)⁻¹ * C1.a i i2 y = C1.a i i3 y := by have := (hC1.2.2.2.1.2.2 i i2 i3 y hS12.1 (by rw [hS12.2]; exact hS23.1)).symm; rwa [hS12.2] at this
  have hc23 := h4rc_c_ne hC1.1.1 hC1.1.2.1.1 hS23.1
  exact ⟨by rw [← hc_coc, ← mul_assoc, hu23, hu12], h4rc_alg_trans (hU3 i3 y3 j hy3 hj3) hc23 ha_coc hu23 hs12 hs23⟩

private lemma h4rc_compAff_eval {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hM23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 → AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q))
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j → AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧ (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' = (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y + C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' → AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k → AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧ (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' = (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w + C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0)
    {i : ι₁} {j : ι₂} {k : ι₃} {y : P9Pt} (hy1 : y ∈ h12.Vsrc i) (hV1 : y ∈ C1.U i)
    (hj : AtlasInChart C2.O (h12.f (i, y)) j) (hw : atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j) (hk : AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k) :
    let w := atlasCoord C2.phi (h12.f (i, y)) j; let h13 := h4CompAffHom C2 h12 h23
    y ∈ h13.Vsrc i ∧ AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, w)) ∧
    h13.unit i k y = h23.unit j k w * h12.unit i j y ∧ h13.shift i k y = (h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w := by
  intro w h13; have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧ atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' := ⟨j, hj, hw⟩
  set j' := hex.choose; set w' := atlasCoord C2.phi (h12.f (i, y)) j'
  have hSW := h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 (h4rc_in_same_coord hj)) (h4rc_in_same_coord hex.choose_spec.1)
  have hSF := hM23 (j', w') (j, w) hex.choose_spec.2 hw (h4rc_same_symm hC2.1.1 hSW)
  have hk' : AtlasInChart C3.O (h23.f (j', w')) k := (h4rc_same_trans hC3.1.1 hSF (h4rc_in_same_coord hk)).1
  have h1 := hCoc12 i i j j' y y hy1 hy1 (h4rc_same_refl hC1.1.1 hV1) hj hex.choose_spec.1
  rw [hC1.1.2.1.1.2.1 i y hV1, mul_one, hC1.2.2.2.1.2.1 i y hV1, mul_zero, zero_add] at h1
  have h2 := hCoc23 j j' k k w w' hw hex.choose_spec.2 hSW hk hk'
  have hwkU := (h4rc_in_mem hC3.1.1 hk).2
  rw [hC3.1.2.1.1.2.1 k _ hwkU, one_mul, inv_one, one_mul, hC3.2.2.2.1.2.1 k _ hwkU, add_zero] at h2
  refine ⟨⟨hy1, hex⟩, by dsimp only [h13, h4CompAffHom]; rw [dite_eq_left hex]; exact hSF,
    by simp only [h13, h4CompAffHom, dite_eq_left hex]; change h23.unit j' k w' * h12.unit i j' y = _; rw [h1.1, ← mul_assoc, h2.1], ?_⟩
  simp only [h13, h4CompAffHom, dite_eq_left hex]; change (h23.unit j' k w')⁻¹ * h12.shift i j' y + h23.shift j' k w' = _
  exact h4rc_alg_eval (hU23 j' w' k hex.choose_spec.2 hk') (h4rc_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1) h2.1 h1.2 h2.2

private lemma h4rc_compAff_respects {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 → AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hR23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 → AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q)) :
    ∀ p q : ι₁ × P9Pt, p.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc p.1 → q.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C3.O C3.phi ((h4CompAffHom C2 h12 h23).f p) ((h4CompAffHom C2 h12 h23).f q) := by
  intro p q hp hq hsp; simp only [h4CompAffHom, dite_eq_left hp.2, dite_eq_left hq.2]
  exact hR23 _ _ hp.2.choose_spec.2 hq.2.choose_spec.2 (h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 (h4rc_in_same_coord hp.2.choose_spec.1)) (h4rc_same_trans hC2.1.1 (hR12 p q hp.1 hq.1 hsp) (h4rc_in_same_coord hq.2.choose_spec.1)))

private lemma h4rc_compAff_unit_ne {ι₁ ι₂ ι₃ : Type} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
    ∀ i y k, y ∈ (h4CompAffHom C2 h12 h23).Vsrc i → AtlasInChart C3.O ((h4CompAffHom C2 h12 h23).f (i, y)) k → (h4CompAffHom C2 h12 h23).unit i k y ≠ 0 := by
  intro i y k hy hk; simp only [h4CompAffHom, dite_eq_left hy.2] at hk ⊢; exact mul_ne_zero (hU23 _ _ k hy.2.choose_spec.2 hk) (hU12 i y _ hy.1 hy.2.choose_spec.1)

private lemma h4rc_compAff_cocycle {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 → AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j → AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧ (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' = (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y + C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' → AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k → AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧ (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' = (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w + C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
    let h13 := h4CompAffHom C2 h12 h23
    ∀ i i' k k' y y', y ∈ h13.Vsrc i → y' ∈ h13.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C3.O (h13.f (i, y)) k → AtlasInChart C3.O (h13.f (i', y')) k' →
      h13.unit i' k' y' * C1.c i i' y = C3.c k k' (atlasCoord C3.phi (h13.f (i, y)) k) * h13.unit i k y ∧ (h13.unit i' k' y')⁻¹ * C1.a i i' y + h13.shift i' k' y' = (C3.c k k' (atlasCoord C3.phi (h13.f (i, y)) k))⁻¹ * h13.shift i k y + C3.a k k' (atlasCoord C3.phi (h13.f (i, y)) k) := by
  intro h13 i i' k k' y y' hy hy' hS hk hk'; simp only [h13, h4CompAffHom, dite_eq_left hy.2, dite_eq_left hy'.2] at hk hk' ⊢
  set j := hy.2.choose; set w := atlasCoord C2.phi (h12.f (i, y)) j; set j' := hy'.2.choose; set w' := atlasCoord C2.phi (h12.f (i', y')) j'
  have hSW := h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 (h4rc_in_same_coord hy.2.choose_spec.1)) (h4rc_same_trans hC2.1.1 (hR12 (i, y) (i', y') hy.1 hy'.1 hS) (h4rc_in_same_coord hy'.2.choose_spec.1))
  have h1 := hCoc12 i i' j j' y y' hy.1 hy'.1 hS hy.2.choose_spec.1 hy'.2.choose_spec.1
  have h2 := hCoc23 j j' k k' w w' hy.2.choose_spec.2 hy'.2.choose_spec.2 hSW hk hk'
  have hu23 := hU23 j' w' k' hy'.2.choose_spec.2 hk'; have hc2 := h4rc_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1
  have hc3 : C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) ≠ 0 := left_ne_zero_of_mul (by rw [← h2.1]; exact mul_ne_zero hu23 hc2)
  exact ⟨by rw [mul_assoc, h1.1, ← mul_assoc, h2.1, mul_assoc],
    h4rc_alg_coc (hU12 i' y' j' hy'.1 hy'.2.choose_spec.1) (hU23 j w k hy.2.choose_spec.2 hk) hu23 hc2 hc3 h1.2 h2.1 h2.2⟩

private lemma h4rc_germEq_of_eval {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) {h1 h2 : CalibratedAffineHom ι κ}
    {W : ι → Set P9Pt} (hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) (hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z})
    (hR1 : ∀ p q : ι × P9Pt, p.2 ∈ h1.Vsrc p.1 → q.2 ∈ h1.Vsrc q.1 → AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h1.f p) (h1.f q))
    (hR2 : ∀ p q : ι × P9Pt, p.2 ∈ h2.Vsrc p.1 → q.2 ∈ h2.Vsrc q.1 → AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h2.f p) (h2.f q))
    (hCoc1 : ∀ i i' j j' y y', y ∈ h1.Vsrc i → y' ∈ h1.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h1.f (i, y)) j → AtlasInChart C2.O (h1.f (i', y')) j' →
      h1.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h1.f (i, y)) j) * h1.unit i j y ∧ (h1.unit i' j' y')⁻¹ * C1.a i i' y + h1.shift i' j' y' = (C2.c j j' (atlasCoord C2.phi (h1.f (i, y)) j))⁻¹ * h1.shift i j y + C2.a j j' (atlasCoord C2.phi (h1.f (i, y)) j))
    (hCoc2 : ∀ i i' j j' y y', y ∈ h2.Vsrc i → y' ∈ h2.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h2.f (i, y)) j → AtlasInChart C2.O (h2.f (i', y')) j' →
      h2.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h2.f (i, y)) j) * h2.unit i j y ∧ (h2.unit i' j' y')⁻¹ * C1.a i i' y + h2.shift i' j' y' = (C2.c j j' (atlasCoord C2.phi (h2.f (i, y)) j))⁻¹ * h2.shift i j y + C2.a j j' (atlasCoord C2.phi (h2.f (i, y)) j))
    (hU2 : ∀ i y j, y ∈ h2.Vsrc i → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y ≠ 0)
    (hEval : ∀ i y, y ∈ W i → y ∈ h1.Vsrc i ∧ y ∈ h2.Vsrc i ∧ AtlasSame C2.O C2.phi (h1.f (i, y)) (h2.f (i, y)) ∧
      ∀ j, AtlasInChart C2.O (h1.f (i, y)) j → h1.unit i j y = h2.unit i j y ∧ h1.shift i j y = h2.shift i j y) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  refine ⟨hBase, W, hW, fun _ ⟨q, hpq, hq⟩ => ⟨⟨q, hpq, (hEval q.1 q.2 hq).1⟩, ⟨q, hpq, (hEval q.1 q.2 hq).2.1⟩⟩,
    fun p q ⟨r, hpr, hr⟩ => let he := hEval r.1 r.2 hr
      ⟨fun ⟨p0, hpp0, hp01, hf⟩ => ⟨r, hpr, he.2.1, h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 he.2.2.1) (h4rc_same_trans hC2.1.1 (hR1 r p0 he.1 hp01 (h4rc_same_trans hC1.1.1 (h4rc_same_symm hC1.1.1 hpr) hpp0)) hf)⟩,
       fun ⟨p0, hpp0, hp02, hf⟩ => ⟨r, hpr, he.1, h4rc_same_trans hC2.1.1 he.2.2.1 (h4rc_same_trans hC2.1.1 (hR2 r p0 he.2.1 hp02 (h4rc_same_trans hC1.1.1 (h4rc_same_symm hC1.1.1 hpr) hpp0)) hf)⟩⟩,
    fun a1 a2 b y1 y2 hy1 hy2 ⟨r, hpr, hr⟩ hSame hb1 hb2 => ?_⟩
  have hEr := hEval r.1 r.2 hr; have hbr : AtlasInChart C2.O (h1.f r) b := (h4rc_same_trans hC2.1.1 (hR1 r (a1, y1) hEr.1 hy1 (h4rc_same_symm hC1.1.1 hpr)) (h4rc_in_same_coord hb1)).1
  have hC1c := hCoc1 r.1 a1 b b r.2 y1 hEr.1 hy1 (h4rc_same_symm hC1.1.1 hpr) hbr hb1
  have hbr2 : AtlasInChart C2.O (h2.f r) b := (h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 hEr.2.2.1) (h4rc_in_same_coord hbr)).1
  have hC2c := hCoc2 r.1 a2 b b r.2 y2 hEr.2.1 hy2 (h4rc_same_trans hC1.1.1 (h4rc_same_symm hC1.1.1 hpr) hSame) hbr2 hb2
  have hu1 := (h4rc_in_mem hC2.1.1 hbr).2; have hu2 := (h4rc_in_mem hC2.1.1 hbr2).2
  rw [hC2.1.2.1.1.2.1 b _ hu1, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 b _ hu1, add_zero] at hC1c
  rw [hC2.1.2.1.1.2.1 b _ hu2, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 b _ hu2, add_zero, ← (hEr.2.2.2 b hbr).1, ← (hEr.2.2.2 b hbr).2] at hC2c
  have hSra1 := h4rc_same_symm hC1.1.1 hpr
  have hc_coc : C1.c a1 a2 y1 * C1.c r.1 a1 r.2 = C1.c r.1 a2 r.2 := by have := hC1.1.2.1.1.2.2 r.1 a1 a2 r.2 hSra1.1 (by rw [hSra1.2]; exact hSame.1); rwa [hSra1.2] at this
  have ha_coc : C1.a a1 a2 y1 + (C1.c a1 a2 y1)⁻¹ * C1.a r.1 a1 r.2 = C1.a r.1 a2 r.2 := by have := (hC1.2.2.2.1.2.2 r.1 a1 a2 r.2 hSra1.1 (by rw [hSra1.2]; exact hSame.1)).symm; rwa [hSra1.2] at this
  have hc_r := h4rc_c_ne hC1.1.1 hC1.1.2.1.1 hSra1.1
  have hEqU : h2.unit a2 b y2 * C1.c a1 a2 y1 = h1.unit a1 b y1 := mul_right_cancel₀ hc_r (by rw [mul_assoc, hc_coc, hC2c.1, ← hC1c.1])
  exact ⟨hEqU, h4rc_alg_germ (hU2 a2 y2 b hy2 hb2) (h4rc_c_ne hC1.1.1 hC1.1.2.1.1 hSame.1) ha_coc hEqU hC1c.2 hC2c.2⟩

private lemma h4rc_compAff_assoc_germ {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ : Type} {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂}
    {C3 : CalibratedAffineTuple ι₃} {C4 : CalibratedAffineTuple ι₄}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) (hC3 : IsCalibratedAffineObject Lam C3) (hC4 : IsCalibratedAffineObject Lam C4)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃} {h34 : CalibratedAffineHom ι₃ ι₄}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {s1 s2 s3 : FullSpinGroup.Spin}
    (h1 : IsCalibratedAffinePhysicalArrow C1 C2 rho1 E1 phi1 psi1 h12 s1) (h10 : h12.base 0 = 0)
    (h2 : IsCalibratedAffinePhysicalArrow C2 C3 rho2 E2 phi2 psi2 h23 s2) (h20 : h23.base 0 = 0)
    (h3 : IsCalibratedAffinePhysicalArrow C3 C4 rho3 E3 phi3 psi3 h34 s3) :
    CalibratedAffineComparisonGermEq C1 C4 (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34) (h4CompAffHom C2 h12 (h4CompAffHom C3 h23 h34)) := by
  let h13 := h4CompAffHom C2 h12 h23; let h24 := h4CompAffHom C3 h23 h34
  have hR13 := h4rc_compAff_respects hC2 (h4rc_arr_f h1).1 (h4rc_arr_f h2).1; have hR24 := h4rc_compAff_respects hC3 (h4rc_arr_f h2).1 (h4rc_arr_f h3).1
  have hU1 := h4rc_arr_unitNe h1; have hU2 := h4rc_arr_unitNe h2; have hU3 := h4rc_arr_unitNe h3
  have hCoc13 := h4rc_compAff_cocycle hC2 (h4rc_arr_f h1).1 (h4rc_arr_coc h1) (h4rc_arr_coc h2) hU1 hU2
  have hCoc24 := h4rc_compAff_cocycle hC3 (h4rc_arr_f h2).1 (h4rc_arr_coc h2) (h4rc_arr_coc h3) hU2 hU3
  have hW : IsAtlasNbhd C1.U C1.O C1.phi (fun i => {y ∈ h12.Vsrc i | ∃ j, AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j ∧
      ∃ k, AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∧ atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∈ h34.Vsrc k}) {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, j, hj, hw, k, hk, hz⟩ => ?_, fun _ hy => ((h4rc_arr_vsrc h1).1 i).2 hy.1⟩, fun p ⟨a, b, z, hp⟩ => ?_⟩
    · have hA := h4rc_open_atlasIn hC2.1.1 (fun i' => ((h4rc_arr_vsrc h1).1 i').1) (h4rc_arr_f h1) i j; have hB := h4rc_open_atlasIn hC3.1.1 (fun j' => ((h4rc_arr_vsrc h2).1 j').1) (h4rc_arr_f h2) j k
      have hO1 : IsOpen {y ∈ h12.Vsrc i | AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j} :=
        h4rc_isOpen_iff (hA.2.isOpen_inter_preimage hA.1 ((h4rc_arr_vsrc h2).1 j).1) fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
      have hO2 : IsOpen {w ∈ h23.Vsrc j | AtlasInChart C3.O (h23.f (j, w)) k ∧ atlasCoord C3.phi (h23.f (j, w)) k ∈ h34.Vsrc k} :=
        h4rc_isOpen_iff (hB.2.isOpen_inter_preimage hB.1 ((h4rc_arr_vsrc h3).1 k).1) fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
      exact Filter.mem_of_superset (((hA.2.mono fun _ h => ⟨h.1, h.2.1⟩).isOpen_inter_preimage hO1 hO2).mem_nhds ⟨⟨hy1, hj, hw⟩, hw, hk, hz⟩) fun _ hy' => ⟨hy'.1.1, j, hy'.1.2.1, hy'.1.2.2, k, hy'.2.2.1, hy'.2.2.2⟩
    · subst hp; rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr12⟩; rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨s1, s2, hs23⟩
      rcases (h4rc_arr_vsrc h1).2 (C1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨⟨p1i, p1y⟩, hp1s, hp1V⟩
      rcases (h4rc_arr_vsrc h2).2 (C2.Q 0 (r1 a z.1).1 (r2 b z.2).1 ((r1 a z.1).2, (r2 b z.2).2)) ⟨_, _, _, rfl⟩ with ⟨⟨q2i, q2y⟩, hq2s, hq2V⟩
      have hM1 := h4rc_mapsTo_eval hC2.1.1 (h4rc_arr_f h1).1 hp1V (h4rc_mapsTo_congr hC1.1.1 hC2.1.1 hp1s (by rw [h10]; exact hq2s) (hr12 a b z).1)
      rcases (h4rc_arr_vsrc h3).2 (C3.Q 0 _ _ _) ⟨_, _, _, rfl⟩ with ⟨⟨q3i, q3y⟩, hq3s, hq3V⟩
      have hM2 := h4rc_mapsTo_eval hC3.1.1 (h4rc_arr_f h2).1 hq2V (h4rc_mapsTo_congr hC2.1.1 hC3.1.1 hq2s (by rw [h20]; exact hq3s) (hs23 _ _ _).1)
      exact ⟨(p1i, p1y), hp1s, hp1V, q2i, hM1.1, by rw [h4rc_same_coord hM1]; exact hq2V, q3i, by rw [h4rc_same_coord hM1]; exact hM2.1, by rw [h4rc_same_coord hM1, h4rc_same_coord hM2]; exact hq3V⟩
  refine h4rc_germEq_of_eval hC1 hC4 Filter.EventuallyEq.rfl hW (h4rc_compAff_respects hC3 hR13 (h4rc_arr_f h3).1) (h4rc_compAff_respects hC2 (h4rc_arr_f h1).1 hR24)
    (h4rc_compAff_cocycle hC3 hR13 hCoc13 (h4rc_arr_coc h3) (h4rc_compAff_unit_ne hU1 hU2) hU3) (h4rc_compAff_cocycle hC2 (h4rc_arr_f h1).1 (h4rc_arr_coc h1) hCoc24 hU1 (h4rc_compAff_unit_ne hU2 hU3))
    (h4rc_compAff_unit_ne hU1 (h4rc_compAff_unit_ne hU2 hU3)) fun i y ⟨hy1, j, hj, hw, k, hk, hz⟩ => ?_
  let w := atlasCoord C2.phi (h12.f (i, y)) j; let z := atlasCoord C3.phi (h23.f (j, w)) k
  have h13e := h4rc_compAff_eval hC1 hC2 hC3 (h4rc_arr_f h2).1 (h4rc_arr_coc h1) (h4rc_arr_coc h2) hU2 hy1 (((h4rc_arr_vsrc h1).1 i).2 hy1) hj hw hk
  have h13k := h4rc_same_trans hC3.1.1 h13e.2.1 (h4rc_in_same_coord hk); have h13keq : atlasCoord C3.phi (h13.f (i, y)) k = z := h13k.2
  have h24_in : w ∈ h24.Vsrc j := ⟨hw, k, hk, hz⟩
  have hFL : AtlasSame C4.O C4.phi ((h4CompAffHom C3 h13 h34).f (i, y)) (h34.f (k, z)) := by
    have hex : ∃ k', AtlasInChart C3.O (h13.f (i, y)) k' ∧ atlasCoord C3.phi (h13.f (i, y)) k' ∈ h34.Vsrc k' := ⟨k, h13k.1, by rwa [h13keq]⟩
    dsimp only [h4CompAffHom]; rw [dite_eq_left hex]
    exact (h4rc_arr_f h3).1 _ (k, z) hex.choose_spec.2 hz (h4rc_same_trans hC3.1.1 (h4rc_same_symm hC3.1.1 (h4rc_in_same_coord hex.choose_spec.1)) h13k)
  have hFR : AtlasSame C4.O C4.phi ((h4CompAffHom C2 h12 h24).f (i, y)) (h34.f (k, z)) := by
    have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧ atlasCoord C2.phi (h12.f (i, y)) j' ∈ h24.Vsrc j' := ⟨j, hj, h24_in⟩
    simp only [h4CompAffHom, dite_eq_left hex]
    exact h4rc_same_trans hC4.1.1 (hR24 _ (j, w) hex.choose_spec.2 h24_in (h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 (h4rc_in_same_coord hex.choose_spec.1)) (h4rc_in_same_coord hj)))
      (by dsimp only [h24, h4CompAffHom]; rw [dite_eq_left h24_in.2]; exact (h4rc_arr_f h3).1 _ (k, z) h24_in.2.choose_spec.2 hz (h4rc_same_trans hC3.1.1 (h4rc_same_symm hC3.1.1 (h4rc_in_same_coord h24_in.2.choose_spec.1)) (h4rc_in_same_coord hk)))
  refine ⟨⟨h13e.1, k, h13k.1, by rwa [h13keq]⟩, ⟨hy1, j, hj, h24_in⟩, h4rc_same_trans hC4.1.1 hFL (h4rc_same_symm hC4.1.1 hFR), fun l hl => ?_⟩
  have hl34 := (h4rc_same_trans hC4.1.1 (h4rc_same_symm hC4.1.1 hFL) (h4rc_in_same_coord hl)).1
  have hLe := h4rc_compAff_eval hC1 hC3 hC4 (h4rc_arr_f h3).1 hCoc13 (h4rc_arr_coc h3) hU3 h13e.1 (((h4rc_arr_vsrc h1).1 i).2 hy1) h13k.1 (by rwa [h13keq]) (by rwa [h13keq])
  have h24e := h4rc_compAff_eval hC2 hC3 hC4 (h4rc_arr_f h3).1 (h4rc_arr_coc h2) (h4rc_arr_coc h3) hU3 hw (((h4rc_arr_vsrc h2).1 j).2 hw) hk hz hl34
  have hRe := h4rc_compAff_eval hC1 hC2 hC4 hR24 (h4rc_arr_coc h1) hCoc24 (h4rc_compAff_unit_ne hU2 hU3) hy1 (((h4rc_arr_vsrc h1).1 i).2 hy1) hj h24_in (h4rc_same_trans hC4.1.1 h24e.2.1 (h4rc_in_same_coord hl34)).1
  rw [hLe.2.2.1, hLe.2.2.2, hRe.2.2.1, hRe.2.2.2, h13keq, h13e.2.2.1, h13e.2.2.2, h24e.2.2.1, h24e.2.2.2]
  exact ⟨(mul_assoc _ _ _).symm, h4rc_alg_assoc (hU2 j w k hw hk) (hU3 k z l hz hl34)⟩

private lemma h4rc_idAff_cocycle {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι} (hC : IsCalibratedAffineObject Lam C) :
    ∀ j j' k k' w w', w ∈ (idCalibratedAffineHom C).Vsrc j → w' ∈ (idCalibratedAffineHom C).Vsrc j' → AtlasSame C.O C.phi (j, w) (j', w') →
      AtlasInChart C.O ((idCalibratedAffineHom C).f (j, w)) k → AtlasInChart C.O ((idCalibratedAffineHom C).f (j', w')) k' →
      (idCalibratedAffineHom C).unit j' k' w' * C.c j j' w = C.c k k' (atlasCoord C.phi ((idCalibratedAffineHom C).f (j, w)) k) * (idCalibratedAffineHom C).unit j k w ∧
      ((idCalibratedAffineHom C).unit j' k' w')⁻¹ * C.a j j' w + (idCalibratedAffineHom C).shift j' k' w' = (C.c k k' (atlasCoord C.phi ((idCalibratedAffineHom C).f (j, w)) k))⁻¹ * (idCalibratedAffineHom C).shift j k w + C.a k k' (atlasCoord C.phi ((idCalibratedAffineHom C).f (j, w)) k) :=
  fun j j' k k' w w' _ _ hS hk hk' => by
    have h1 := hC.1.2.1.1.2.2 j j' k' w hS.1 (by rw [hS.2]; exact hk')
    have h2 := hC.1.2.1.1.2.2 j k k' w hk (h4rc_same_trans hC.1.1 (h4rc_same_symm hC.1.1 (h4rc_in_same_coord hk)) (h4rc_same_trans hC.1.1 hS (h4rc_in_same_coord hk'))).1
    have h3 := hC.2.2.2.1.2.2 j j' k' w hS.1 (by rw [hS.2]; exact hk')
    have h4 := hC.2.2.2.1.2.2 j k k' w hk (h4rc_same_trans hC.1.1 (h4rc_same_symm hC.1.1 (h4rc_in_same_coord hk)) (h4rc_same_trans hC.1.1 hS (h4rc_in_same_coord hk'))).1
    have hSeq : C.phi j j' w = w' := hS.2; rw [hSeq] at h1 h3
    dsimp only [idCalibratedAffineHom, atlasCoord, id]; exact ⟨by rw [h1, h2], h4rc_alg_shift_diff h3 h4⟩

private lemma h4rc_compAff_idR_germ {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} (hArr : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C2 h (idCalibratedAffineHom C2)) h := by
  have hUh : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 := h4rc_arr_unitNe hArr
  have hUi : ∀ j w k, w ∈ (idCalibratedAffineHom C2).Vsrc j → AtlasInChart C2.O ((idCalibratedAffineHom C2).f (j, w)) k → (idCalibratedAffineHom C2).unit j k w ≠ 0 := fun _ _ _ _ hk => h4rc_c_ne hC2.1.1 hC2.1.2.1.1 hk
  refine h4rc_germEq_of_eval hC1 hC2 Filter.EventuallyEq.rfl (h4rc_arr_vsrc hArr) (h4rc_compAff_respects hC2 (h4rc_arr_f hArr).1 fun _ _ _ _ h => h) (h4rc_arr_f hArr).1
    (h4rc_compAff_cocycle hC2 (h4rc_arr_f hArr).1 (h4rc_arr_coc hArr) (h4rc_idAff_cocycle hC2) hUh hUi) (h4rc_arr_coc hArr) hUh fun i y hy => ?_
  rcases (h4rc_arr_f hArr).2 (i, y) hy with ⟨j, hEv, _⟩; have hjU := (h4rc_in_mem hC2.1.1 hEv.self_of_nhds).2
  have hEv' := h4rc_compAff_eval (h12 := h) (h23 := idCalibratedAffineHom C2) hC1 hC2 hC2 (fun _ _ _ _ h => h) (h4rc_arr_coc hArr) (h4rc_idAff_cocycle hC2) hUi hy (((h4rc_arr_vsrc hArr).1 i).2 hy) hEv.self_of_nhds hjU (by change _ ∈ C2.O j j; rw [(hC2.1.1.2.2.1 j).1]; exact hjU)
  refine ⟨hEv'.1, hy, h4rc_same_trans hC2.1.1 hEv'.2.1 (h4rc_same_symm hC2.1.1 (h4rc_in_same_coord hEv.self_of_nhds)), fun k hk => ?_⟩
  have hk0 := (h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 (h4rc_same_trans hC2.1.1 hEv'.2.1 (h4rc_same_symm hC2.1.1 (h4rc_in_same_coord hEv.self_of_nhds)))) (h4rc_in_same_coord hk)).1
  have hkU := (h4rc_in_mem hC2.1.1 hk0).2
  have hEk := h4rc_compAff_eval (h12 := h) (h23 := idCalibratedAffineHom C2) hC1 hC2 hC2 (fun _ _ _ _ h => h) (h4rc_arr_coc hArr) (h4rc_idAff_cocycle hC2) hUi hy (((h4rc_arr_vsrc hArr).1 i).2 hy) hk0 hkU (by change _ ∈ C2.O k k; rw [(hC2.1.1.2.2.1 k).1]; exact hkU)
  rw [hEk.2.2.1, hEk.2.2.2]; simp only [idCalibratedAffineHom, hC2.1.2.1.1.2.1 k _ hkU, hC2.2.2.2.1.2.1 k _ hkU, one_mul, inv_one, add_zero, and_self]

private lemma h4rc_compAff_idL_germ {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} (hArr : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C1 (idCalibratedAffineHom C1) h) h := by
  have hUh : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 := h4rc_arr_unitNe hArr
  have hUi : ∀ j w k, w ∈ (idCalibratedAffineHom C1).Vsrc j → AtlasInChart C1.O ((idCalibratedAffineHom C1).f (j, w)) k → (idCalibratedAffineHom C1).unit j k w ≠ 0 := fun _ _ _ _ hk => h4rc_c_ne hC1.1.1 hC1.1.2.1.1 hk
  refine h4rc_germEq_of_eval hC1 hC2 Filter.EventuallyEq.rfl (h4rc_arr_vsrc hArr) (h4rc_compAff_respects hC1 (fun _ _ _ _ h => h) (h4rc_arr_f hArr).1) (h4rc_arr_f hArr).1
    (h4rc_compAff_cocycle hC1 (fun _ _ _ _ h => h) (h4rc_idAff_cocycle hC1) (h4rc_arr_coc hArr) hUi hUh) (h4rc_arr_coc hArr) hUh fun i y hy => ?_
  have hyU := ((h4rc_arr_vsrc hArr).1 i).2 hy; rcases (h4rc_arr_f hArr).2 (i, y) hy with ⟨j0, hEv, _⟩
  have hI0 : AtlasInChart C1.O ((idCalibratedAffineHom C1).f (i, y)) i := by change y ∈ C1.O i i; rw [(hC1.1.1.2.2.1 i).1]; exact hyU
  have hY0 : atlasCoord C1.phi ((idCalibratedAffineHom C1).f (i, y)) i = y := (hC1.1.1.2.2.1 i).2 y hyU
  have hE0 := h4rc_compAff_eval (h12 := idCalibratedAffineHom C1) (h23 := h) hC1 hC1 hC2 (h4rc_arr_f hArr).1 (h4rc_idAff_cocycle hC1) (h4rc_arr_coc hArr) hUh hyU hyU hI0 (by rwa [hY0]) (by rw [hY0]; exact hEv.self_of_nhds)
  have hE0s : AtlasSame C2.O C2.phi ((h4CompAffHom C1 (idCalibratedAffineHom C1) h).f (i, y)) (h.f (i, y)) := by have h := hE0.2.1; rwa [hY0] at h
  refine ⟨hE0.1, hy, hE0s, fun k hk => ?_⟩
  have hEk := h4rc_compAff_eval (h12 := idCalibratedAffineHom C1) (h23 := h) hC1 hC1 hC2 (h4rc_arr_f hArr).1 (h4rc_idAff_cocycle hC1) (h4rc_arr_coc hArr) hUh hyU hyU hI0 (by rwa [hY0]) (by rw [hY0]; exact (h4rc_same_trans hC2.1.1 (h4rc_same_symm hC2.1.1 hE0s) (h4rc_in_same_coord hk)).1)
  rw [hEk.2.2.1, hEk.2.2.2, hY0]; simp only [idCalibratedAffineHom, hC1.1.2.1.1.2.1 i y hyU, hC1.2.2.2.1.2.1 i y hyU, mul_one, mul_zero, zero_add, and_self]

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

private lemma h4rc_op_restrict (hExactRes : T_h_4c2c_exact_chosen_operator_restriction_v1)
    {Lam : ℂ} {ι : Type} {n : ℕ} (O : IndependentOperatorTuple ι) (ref : Fin n → ι) (U : Fin n → Set P9Pt)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hUo : ∀ a, IsOpen (U a)) (hUsub : ∀ a, U a ⊆ O.UY (ref a)) (hCov : h4c2c_chartsCoverSky O 0 ref U) :
    ∃ (R : IndependentOperatorTuple (Fin n)) (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
      IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧ R.UY = U ∧
      (∀ a b, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
      (∀ a b, R.phiY a b = O.phiY (ref a) (ref b) ∧ R.cY a b = O.cY (ref a) (ref b)) ∧
      (∀ a b, R.phiOp a b = O.phiOp (ref a) (ref b)) ∧ (∀ a b c, R.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
      (∀ x a, R.modAct x a = O.modAct x (ref a)) ∧ (∀ x a b, R.tauMod x a b = O.tauMod x (ref a) (ref b)) ∧
      h_to.base = id ∧ h_from.base = id ∧ h_from.Vsrc = U ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
      (∀ a i y, h_from.unit a i y = O.cY (ref a) i y ∧ h_from.shift a i y = O.u1Shift (ref a) i y) ∧
      (∀ i, h_to.Vsrc i = {y ∈ O.UY i | ∃ a, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ U a}) ∧
      h_to.Vtgt = U ∧ h_to.fInv = (fun p => (ref p.1, p.2)) ∧ (∀ i a y, h_to.unit i a y = O.cY i (ref a) y ∧ h_to.shift i a y = O.u1Shift i (ref a) y) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) := by
  rcases hExactRes Lam ι n O ref U hO hUo hUsub hCov with ⟨Q, hOY, _, _, _, hCU, hPhiOp, hCOp, hModAct, hTauMod⟩
  set R := Q.object; have hC := h4rc_cal hO; have hAt := h4rc_at hO; have hAtR := h4rc_at Q.independent; have hCR := h4rc_cal Q.independent
  let h_from : CalibratedAffineHom (Fin n) ι := ⟨Q.fromHom.base, Q.fromHom.Vsrc, Q.fromHom.Vtgt, Q.fromHom.f, Q.fromHom.fInv, Q.fromHom.unit, fun a i y => O.u1Shift (ref a) i y⟩
  let h_to : CalibratedAffineHom ι (Fin n) := ⟨Q.toHom.base, Q.toHom.Vsrc, Q.toHom.Vtgt, Q.toHom.f, Q.toHom.fInv, Q.toHom.unit, fun i a y => O.u1Shift i (ref a) y⟩
  have hToSame : ∀ i a y, y ∈ h_to.Vsrc i → AtlasInChart R.OY (h_to.f (i, y)) a → AtlasSame O.OY O.phiY (i, y) (ref a, atlasCoord R.phiY (h_to.f (i, y)) a) := fun i a y hy ha => by
    have hM := (h4rc_cmp_invOfFwd Q.forward) (i, y) (a, atlasCoord R.phiY (Q.toHom.f (i, y)) a) ⟨(i, y), h4rc_same_refl hAt (((h4rc_cmp_vsrc Q.forward).1 i).2 hy), hy, h4rc_in_same_coord ha⟩
    have haU : atlasCoord R.phiY (Q.toHom.f (i, y)) a ∈ U a := by have := (h4rc_in_mem hAtR ha).2; rwa [Q.chart] at this
    have hE := h4rc_mapsTo_eval hAt (h4rc_cmp_fInv Q.forward).1 (by show atlasCoord R.phiY (Q.toHom.f (i, y)) a ∈ Q.toHom.Vtgt a; rw [Q.toTgt]; exact haU) hM
    rw [Q.toInv] at hE; exact h4rc_same_symm hAt hE
  have ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, _⟩ := Q.backward
  have ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, _⟩ := Q.forward
  have hFromC : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9,
     fun a i => ⟨(b10 a i).1, (hC.2.2.2.1.1 (ref a) i).mono fun y hy => by have := hy.2; dsimp only [AtlasInChart, opToCalibratedAffine, h_from] at this ⊢; rw [Q.fromMap] at this; exact this⟩,
     b11,
     fun a1 a2 i1 i2 y1 y2 hy1 hy2 hS hi1 hi2 => ⟨(b12 a1 a2 i1 i2 y1 y2 hy1 hy2 hS hi1 hi2).1, by
       dsimp only [opToCalibratedAffine, h_from] at hS hi1 hi2 ⊢; rw [Q.fromMap] at hi1 hi2 ⊢
       have h1 : y1 ∈ O.OY (ref a1) (ref a2) := (Q.finite.2.1 a1 a2).1 hS.1; have h2 : O.phiY (ref a1) (ref a2) y1 = y2 := by rw [← Q.phi]; exact hS.2
       have hA1 := hC.2.2.2.1.2.2 (ref a1) (ref a2) i2 y1 h1 (by dsimp only [opToCalibratedAffine]; rw [h2]; exact hi2)
       have hS12 := h4rc_same_trans hAt (h4rc_same_symm hAt (h4rc_in_same_coord hi1)) (h4rc_same_trans hAt ⟨h1, h2⟩ (h4rc_in_same_coord hi2))
       have hA2 := hC.2.2.2.1.2.2 (ref a1) i1 i2 y1 hi1 hS12.1
       dsimp only [opToCalibratedAffine, atlasCoord] at hA1 hA2 ⊢
       rw [Q.fromUnit, (hCU a1 a2).2, ← h2]; exact h4rc_alg_shift_diff hA1 hA2⟩,
     by filter_upwards [Q.finite.2.2.2.2.1, hC.2.2.2.2.1] with x hRx hOtau
        refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun a i ha _ _ hiQ => ?_⟩⟩
        · rcases (hRx ab1 ab2 z).1 with ⟨a0, ha0, hSa0⟩
          have ha0U : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ U a0 := by have := (h4rc_in_mem hAtR ha0).2; rwa [Q.chart] at this
          exact ⟨(a0, _), h4rc_in_same_coord ha0, by show _ ∈ Q.fromHom.Vsrc a0; rw [Q.fromSrc]; exact ha0U, by dsimp only [opToCalibratedAffine, h_from]; rw [Q.fromMap, Q.fromBase]; exact hSa0⟩
        · have hSa := (hRx ab1 ab2 z).2 a ha; have hSym := h4rc_same_symm hAt hSa.1
          dsimp only [opToCalibratedAffine, h_from] at hiQ ⊢; rw [Q.fromBase] at hiQ ⊢; rw [Q.fromUnit]
          change O.tau x ab1 ab2 z i = (O.cY (ref a) i (atlasCoord R.phiY (R.Q x ab1 ab2 z) a))⁻¹ * R.tau x ab1 ab2 z a + O.u1Shift (ref a) i (atlasCoord R.phiY (R.Q x ab1 ab2 z) a)
          rw [hSa.2, show atlasCoord R.phiY (R.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) from hSym.2.symm]
          exact hOtau.2.2.2.1 ab1 ab2 z (ref a) i hSym.1 hiQ⟩
  have hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to :=
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9,
     fun i a => ⟨(f10 i a).1, (hC.2.2.2.1.1 i (ref a)).mono fun y hy => (hToSame i a y hy.1 hy.2).1⟩,
     f11,
     fun i1 i2 a1 a2 y1 y2 hy1 hy2 hS ha1 ha2 => ⟨(f12 i1 i2 a1 a2 y1 y2 hy1 hy2 hS ha1 ha2).1, by
       dsimp only [opToCalibratedAffine, h_to] at hS ha1 ha2 ⊢
       have hS1 := hToSame i1 a1 y1 hy1 ha1; have hS2 := hToSame i2 a2 y2 hy2 ha2
       have hA1 := hC.2.2.2.1.2.2 i1 i2 (ref a2) y1 hS.1 (by dsimp only [opToCalibratedAffine]; rw [show O.phiY i1 i2 y1 = y2 from hS.2]; exact hS2.1)
       have hS12 := h4rc_same_trans hAt (h4rc_same_symm hAt hS1) (h4rc_same_trans hAt hS hS2)
       have hA2 := hC.2.2.2.1.2.2 i1 (ref a1) (ref a2) y1 hS1.1 (by dsimp only [opToCalibratedAffine]; rw [show O.phiY i1 (ref a1) y1 = atlasCoord R.phiY (Q.toHom.f (i1, y1)) a1 from hS1.2]; exact hS12.1)
       dsimp only [opToCalibratedAffine] at hA1 hA2
       rw [Q.toUnit, (hCU a1 a2).1, (hCU a1 a2).2, ← show O.phiY i1 i2 y1 = y2 from hS.2, ← show O.phiY i1 (ref a1) y1 = atlasCoord R.phiY (Q.toHom.f (i1, y1)) a1 from hS1.2]
       exact h4rc_alg_shift_diff hA1 hA2⟩,
     by filter_upwards [Q.finite.2.2.2.2.1, hC.2.2.2.2.1] with x hRx hOtau
        refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i a hi hy ha haQ => ?_⟩⟩
        · dsimp only [opToCalibratedAffine, h_to]; rw [Q.toBase]
          rcases (hRx ab1 ab2 z).1 with ⟨a0, ha0, hSa0⟩
          have ha0U : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ U a0 := by have := (h4rc_in_mem hAtR ha0).2; rwa [Q.chart] at this
          have hy0 : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ O.UY (ref a0) := hUsub a0 ha0U
          have hyTo : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ Q.toHom.Vsrc (ref a0) := by rw [Q.toSrc]; exact ⟨hy0, a0, by rw [(hAt.2.2.1 _).1]; exact hy0, by rw [(hAt.2.2.1 _).2 _ hy0]; exact ha0U⟩
          exact ⟨(ref a0, _), h4rc_same_symm hAt hSa0, hyTo, h4rc_same_trans hAtR (h4rc_mapsTo_eval hAtR (h4rc_cmp_f Q.forward).1 hyTo ((h4rc_cmp_fwdOfInv Q.forward) _ _ ⟨(a0, _), h4rc_same_refl hAtR (h4rc_in_mem hAtR ha0).2, by show _ ∈ Q.toHom.Vtgt a0; rw [Q.toTgt]; exact ha0U, by dsimp only [opToCalibratedAffine]; rw [Q.toInv]; exact h4rc_same_refl hAt hy0⟩)) (h4rc_same_symm hAtR (h4rc_in_same_coord ha0))⟩
        · dsimp only [opToCalibratedAffine, h_to] at hi hy ha haQ ⊢; rw [Q.toBase] at haQ ⊢
          have hSa := (hRx ab1 ab2 z).2 a haQ
          change R.tau x ab1 ab2 z a = (Q.toHom.unit i a (atlasCoord O.phiY (O.Q x ab1 ab2 z) i))⁻¹ * O.tau x ab1 ab2 z i + O.u1Shift i (ref a) (atlasCoord O.phiY (O.Q x ab1 ab2 z) i)
          rw [Q.toUnit, hSa.2]; exact hOtau.2.2.2.1 ab1 ab2 z i (ref a) hi (h4rc_same_symm hAt hSa.1).1⟩
  have hG2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) := by
    have hUfrom : ∀ a y i, y ∈ h_from.Vsrc a → AtlasInChart O.OY (h_from.f (a, y)) i → h_from.unit a i y ≠ 0 := h4rc_cmp_unitNe hFromC
    have hUto : ∀ i w b, w ∈ h_to.Vsrc i → AtlasInChart R.OY (h_to.f (i, w)) b → h_to.unit i b w ≠ 0 := h4rc_cmp_unitNe hToC
    refine h4rc_germEq_of_eval hCR hCR (Filter.EventuallyEq.of_eq (funext fun _ => by simp only [h4CompAffHom, h_from, h_to, idCalibratedAffineHom, Q.fromBase, Q.toBase, id_eq])) (h4rc_cmp_vsrc hFromC)
      (h4rc_compAff_respects hC (h4rc_cmp_f hFromC).1 (h4rc_cmp_f hToC).1) (fun _ _ _ _ h => h) (h4rc_compAff_cocycle hC (h4rc_cmp_f hFromC).1 (h4rc_cmp_coc hFromC) (h4rc_cmp_coc hToC) hUfrom hUto)
      (h4rc_idAff_cocycle hCR) (fun _ _ _ _ hk => h4rc_c_ne hAtR (h4rc_lb Q.independent) hk) fun a y hy => ?_
    have hyU : y ∈ U a := by change y ∈ Q.fromHom.Vsrc a at hy; rwa [Q.fromSrc] at hy
    have hyR : y ∈ R.UY a := by rw [show R.UY = U from Q.chart]; exact hyU
    have hyO : y ∈ O.UY (ref a) := hUsub a hyU
    have hi : AtlasInChart O.OY (h_from.f (a, y)) (ref a) := by show (h_from.f (a, y)).2 ∈ O.OY (h_from.f (a, y)).1 (ref a); dsimp only [h_from]; rw [Q.fromMap, (hAt.2.2.1 (ref a)).1]; exact hyO
    have hyeq : atlasCoord O.phiY (h_from.f (a, y)) (ref a) = y := by show O.phiY (h_from.f (a, y)).1 (ref a) (h_from.f (a, y)).2 = y; dsimp only [h_from]; rw [Q.fromMap]; exact (hAt.2.2.1 (ref a)).2 y hyO
    have hyTo : atlasCoord O.phiY (h_from.f (a, y)) (ref a) ∈ h_to.Vsrc (ref a) := by rw [hyeq]; show y ∈ Q.toHom.Vsrc (ref a); rw [Q.toSrc]; exact ⟨hyO, a, by rw [(hAt.2.2.1 _).1]; exact hyO, by rw [(hAt.2.2.1 _).2 y hyO]; exact hyU⟩
    have hFto : AtlasSame R.OY R.phiY (h_to.f (ref a, atlasCoord O.phiY (h_from.f (a, y)) (ref a))) (a, y) := by
      rw [hyeq]; exact h4rc_mapsTo_eval hAtR (h4rc_cmp_f hToC).1 (by rwa [← hyeq]) ((h4rc_cmp_fwdOfInv hToC) _ _ ⟨(a, y), h4rc_same_refl hAtR hyR, by show y ∈ Q.toHom.Vtgt a; rw [Q.toTgt]; exact hyU, by dsimp only [opToCalibratedAffine, h_to]; rw [Q.toInv]; exact h4rc_same_refl hAt hyO⟩)
    have hEv := h4rc_compAff_eval hCR hC hCR (h4rc_cmp_f hToC).1 (h4rc_cmp_coc hFromC) (h4rc_cmp_coc hToC) hUto hy hyR hi hyTo hFto.1
    refine ⟨hEv.1, hyR, h4rc_same_trans hAtR hEv.2.1 hFto, fun b hb => ?_⟩
    have hb2 := (h4rc_same_trans hAtR (h4rc_same_symm hAtR hFto) (h4rc_same_trans hAtR (h4rc_same_symm hAtR hEv.2.1) (h4rc_in_same_coord hb))).1
    have hEb := h4rc_compAff_eval hCR hC hCR (h4rc_cmp_f hToC).1 (h4rc_cmp_coc hFromC) (h4rc_cmp_coc hToC) hUto hy hyR hi hyTo (h4rc_same_trans hAtR hFto (h4rc_in_same_coord hb2)).1
    rw [hEb.2.2.1, hEb.2.2.2]; dsimp only [opToCalibratedAffine, h_from, h_to, idCalibratedAffineHom]
    have ha0 : O.u1Shift (ref a) (ref a) y = 0 := hC.2.2.2.1.2.1 (ref a) y hyO
    rw [hyeq, Q.fromUnit, Q.toUnit, (hCU a b).1, (hCU a b).2, (h4rc_lb hO).2.1 (ref a) y hyO, ha0]
    exact ⟨mul_one _, by rw [mul_zero, zero_add]⟩
  exact ⟨R, h_to, h_from, Q.independent, Q.finite, Q.chart, hOY, fun a b => ⟨Q.phi a b, (hCU a b).1⟩, hPhiOp, hCOp, hModAct, hTauMod,
    Q.toBase, Q.fromBase, Q.fromSrc, Q.fromMap, fun a i y => ⟨Q.fromUnit a i y, rfl⟩, Q.toSrc, Q.toTgt, Q.toInv, fun i a y => ⟨Q.toUnit i a y, rfl⟩, hToC, hFromC, hG2⟩

private lemma h4rc_sky_patch_parent {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) (j : ι) :
    ∃ V : Set P9Pt, IsOpen V ∧ V ⊆ O.UY j ∧ ∀ (s t : Bool) (z : ℂ × ℂ), AtlasInChart O.OY (O.Q 0 s t z) j →
      (atlasCoord O.phiY (O.Q 0 s t z) j ∈ V ↔ (s ≠ (O.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (O.modPatch j).2 → z.2 ≠ 0)) := by
  set τ := O.modPatch j; have hC := h4rc_cal hO; have hAt := h4rc_at hO; have hSky := hC.1.2.2.2.self_of_nhds
  rcases hC.1.2.2.1 with ⟨Wh, hWhn, hQh⟩; let ok : Bool → Bool → ℂ × ℂ → Prop := fun s t z => (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0)
  have hP1tr : ∀ (u1 u2 u3 : Bool) (x1 x2 x3 : ℂ), P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := fun u1 u2 u3 x1 x2 x3 h1 h2 =>
    h1.elim (fun ⟨rfl, rfl⟩ => h2) fun ⟨hn1, hx1, h1e⟩ => h2.elim (fun ⟨rfl, rfl⟩ => Or.inr ⟨hn1, hx1, h1e⟩) fun ⟨hn2, _, h2e⟩ => Or.inl ⟨by cases u1 <;> cases u2 <;> cases u3 <;> simp_all, by rw [h2e, h1e, inv_inv]⟩
  have hOk_same : ∀ {a b s t : Bool} {z w : ℂ × ℂ}, P1P1Same a b z s t w → ok s t w → ok a b z := fun {a b s t z w} hs hw =>
    let hc := h4rc_p1p1Same_coord (σ := (s, t)) (τ := τ) (q := w) hw.1 hw.2
    let hr := h4rc_p1p1Same_eq_coord ⟨hP1tr a s τ.1 z.1 w.1 _ hs.1 hc.1, hP1tr b t τ.2 z.2 w.2 _ hs.2 hc.2⟩; ⟨hr.1, hr.2.1⟩
  let V : Set P9Pt := {y ∈ O.UY j | ∀ s t z, AtlasSame O.OY O.phiY (O.Q 0 s t z) (j, y) → ok s t z}
  have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun y hy => by
    let K : Bool → Bool → Set (ℂ × ℂ) := fun a b => (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ∩ {w | ok a b w}ᶜ
    have hKo : ∀ a b, IsOpen {w : ℂ × ℂ | ok a b w} := fun a b =>
      IsOpen.inter (by by_cases h : a = τ.1
                       · exact h4rc_isOpen_iff isOpen_univ fun _ => ⟨fun _ => trivial, fun _ hn => (hn h).elim⟩
                       · exact h4rc_isOpen_iff (isClosed_singleton.preimage continuous_fst).isOpen_compl fun _ => ⟨fun f h0 => f h h0, fun f _ => f⟩)
        (by by_cases h : b = τ.2
            · exact h4rc_isOpen_iff isOpen_univ fun _ => ⟨fun _ => trivial, fun _ hn => (hn h).elim⟩
            · exact h4rc_isOpen_iff (isClosed_singleton.preimage continuous_snd).isOpen_compl fun _ => ⟨fun f h0 => f h h0, fun f _ => f⟩)
    have hAvoid : ∀ a b, ∀ᶠ y' in 𝓝 y, ∀ w ∈ K a b, ¬ AtlasSame O.OY O.phiY (O.Q 0 a b w) (j, y') := fun a b => by
      by_contra hNot; rw [Metric.eventually_nhds_iff] at hNot; push Not at hNot
      choose ym hym wm hwm hSm using fun m : ℕ => hNot (1 / ((m : ℝ) + 1)) (by positivity)
      rcases (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).inter_right (hKo a b).isClosed_compl).tendsto_subseq hwm with ⟨w0, hw0, φ, hφm, hφt⟩
      rcases hQh a b (0, w0) ⟨mem_of_mem_nhds hWhn, trivial⟩ with ⟨k, hEv, hDf⟩
      have hEvY : Tendsto (fun m => ym (φ m)) atTop (𝓝 y) := Metric.tendsto_atTop.mpr fun ε hε => let ⟨N, hN⟩ := exists_nat_one_div_lt hε; ⟨N, fun m hm => (hym (φ m)).trans_le (le_trans (one_div_le_one_div_of_le (by positivity) (by have hle : N + 1 ≤ φ m + 1 := Nat.add_le_add_right (hm.trans (hφm.id_le m)) 1; exact_mod_cast hle)) hN.le)⟩
      rcases Filter.eventually_atTop.mp ((tendsto_const_nhds.prodMk_nhds hφt).eventually hEv) with ⟨N, hN⟩
      let s : ℕ → P9Pt := fun m => atlasCoord O.phiY (O.Q 0 a b (wm (φ (m + N)))) k
      have hS1 : ∀ m, AtlasSame O.OY O.phiY (k, s m) (j, ym (φ (m + N))) := fun m => h4rc_same_trans hAt (h4rc_same_symm hAt (h4rc_in_same_coord (hN (m + N) (Nat.le_add_left _ _)))) (hSm (φ (m + N)))
      have hEvY' : Tendsto (fun m => ym (φ (m + N))) atTop (𝓝 y) := hEvY.comp (tendsto_add_atTop_nat N)
      have hSame0 := hAt.2.2.2.2.2.2.2 k j _ (h4rc_in_mem hAt hEv.self_of_nhds).2 y hy.1 ⟨s, fun m => (hS1 m).1, hDf.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hφt.comp (tendsto_add_atTop_nat N))), by simpa only [fun m => (hS1 m).2] using hEvY'⟩
      exact hw0.2 (hy.2 a b w0 (h4rc_same_trans hAt (h4rc_in_same_coord hEv.self_of_nhds) hSame0))
    filter_upwards [(hAt.1 j).mem_nhds hy.1, hAvoid false false, hAvoid false true, hAvoid true false, hAvoid true true] with y' hyU h00 h01 h10 h11
    refine ⟨hyU, fun s t z hz => ?_⟩
    have hUnit : ∀ (u : Bool) (ζ : ℂ), ∃ (u' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same u ζ u' ξ := fun u ζ =>
      if h : ‖ζ‖ ≤ 1 then ⟨u, ζ, h, Or.inl ⟨rfl, rfl⟩⟩ else ⟨!u, ζ⁻¹, by rw [norm_inv, inv_le_one_iff₀]; exact Or.inr (le_of_not_ge h), Or.inr ⟨by cases u <;> decide, fun h0 => h (by simp [h0]), rfl⟩⟩
    rcases hUnit s z.1 with ⟨a, w1, hw1, hs1⟩; rcases hUnit t z.2 with ⟨b, w2, hw2, hs2⟩
    apply hOk_same (s := a) (t := b) (w := (w1, w2)) ⟨hs1, hs2⟩; by_contra hbad
    have hwK : (w1, w2) ∈ K a b := ⟨⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1, by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2⟩, hbad⟩
    have hE := h4rc_same_trans hAt (h4rc_same_symm hAt (hSky.1 s t z a b (w1, w2) ⟨hs1, hs2⟩)) hz
    match a, b with
    | false, false => exact h00 _ hwK hE | false, true => exact h01 _ hwK hE | true, false => exact h10 _ hwK hE | true, true => exact h11 _ hwK hE
  exact ⟨V, hVo, fun _ h => h.1, fun s t z hz => ⟨fun h => h.2 s t z (h4rc_in_same_coord hz), fun hok =>
    ⟨(h4rc_in_mem hAt hz).2, fun a b w hw => hOk_same (hSky.2.1.1 _ _ _ _ _ _ (h4rc_same_trans hAt hw (h4rc_same_symm hAt (h4rc_in_same_coord hz)))) hok⟩⟩⟩

private lemma h4rc_pullback_physArrow {Lam : ℂ} {ι₁ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O3 : IndependentOperatorTuple ι₃} {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {U1 : Fin m → Set P9Pt} {U3 : Fin n → Set P9Pt}
    {h_from1 : CalibratedAffineHom (Fin m) ι₁} {h_to3 : CalibratedAffineHom ι₃ (Fin n)}
    {rho3 : ℝ} {E3 : Point → Matrix Index Index ℂ} {phi3 psi3 : Point → Point} {h3 : CalibratedAffineHom ι₁ ι₃} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3) (h1U : O1'.UY = U1) (h3U : O3'.UY = U3)
    (h1OY : ∀ a b, O1'.OY a b = {y ∈ O1.OY (p1 a) (p1 b) | y ∈ U1 a ∧ O1.phiY (p1 a) (p1 b) y ∈ U1 b})
    (h3OY : ∀ a b, O3'.OY a b = {y ∈ O3.OY (p3 a) (p3 b) | y ∈ U3 a ∧ O3.phiY (p3 a) (p3 b) y ∈ U3 b})
    (h1P : ∀ a b, O1'.phiY a b = O1.phiY (p1 a) (p1 b) ∧ O1'.cY a b = O1.cY (p1 a) (p1 b))
    (h3P : ∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b) ∧ O3'.cY a b = O3.cY (p3 a) (p3 b))
    (hFrom1B : h_from1.base = id) (hFrom1V : h_from1.Vsrc = U1) (hFrom1f : h_from1.f = fun p => (p1 p.1, p.2))
    (hFrom1US : ∀ a i y, h_from1.unit a i y = O1.cY (p1 a) i y ∧ h_from1.shift a i y = O1.u1Shift (p1 a) i y)
    (hFrom1C : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hTo3B : h_to3.base = id) (hTo3V : ∀ k, h_to3.Vsrc k = {y ∈ O3.UY k | ∃ b, y ∈ O3.OY k (p3 b) ∧ O3.phiY k (p3 b) y ∈ U3 b})
    (hTo3Tgt : h_to3.Vtgt = U3) (hTo3Inv : h_to3.fInv = fun p => (p3 p.1, p.2))
    (hTo3US : ∀ k b y, h_to3.unit k b y = O3.cY k (p3 b) y ∧ h_to3.shift k b y = O3.u1Shift k (p3 b) y)
    (hTo3C : IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3)
    (hU1sub : ∀ a, U1 a ⊆ h3.Vsrc (p1 a)) (hU3sub : ∀ b, U3 b ⊆ h3.Vtgt (p3 b)) (h30 : h3.base 0 = 0)
    (hSkySurj : ∀ ab1 ab2 z, ∃ a1 b1 z1, AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (O1.Q 0 a1 b1 z1) (O3.Q 0 ab1 ab2 z))
    (h3Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h3 s) :
    ∃ g : CalibratedAffineHom (Fin m) (Fin n), g.base = h3.base ∧ (∀ a, g.Vsrc a ⊆ U1 a) ∧ (∀ b, g.Vtgt b ⊆ U3 b) ∧
      (∀ a b y, g.unit a b y = h3.unit (p1 a) (p3 b) y) ∧ (∀ p, p.2 ∈ g.Vsrc p.1 → AtlasSame O3.OY O3.phiY (h3.f (p1 p.1, p.2)) (p3 (g.f p).1, (g.f p).2)) ∧
      (∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q → AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2)) ∧
      (∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a → atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a) ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s ∧
      (∀ ab1 ab2 z a, AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a → atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a) ∧
      (∀ ab1 ab2 z b, AtlasInChart O3'.OY (O3'.Q 0 ab1 ab2 z) b → atlasCoord O3'.phiY (O3'.Q 0 ab1 ab2 z) b ∈ g.Vtgt b) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3') g (h4CompAffHom (opToCalibratedAffine O3) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h3) h_to3) := by
  subst h1U; subst h3U
  have hC1 := h4rc_cal hO1; have hC3 := h4rc_cal hO3; have hC1' := h4rc_cal hO1'; have hC3' := h4rc_cal hO3'
  have hAt1 := h4rc_at hO1; have hAt3 := h4rc_at hO3; have hAt1' := h4rc_at hO1'; have hAt3' := h4rc_at hO3'
  have hLift1 : ∀ p q : Fin m × P9Pt, AtlasSame O1'.OY O1'.phiY p q → AtlasSame O1.OY O1.phiY (p1 p.1, p.2) (p1 q.1, q.2) := fun p q h => ⟨(hRef1.2.1 p.1 q.1).1 h.1, by rw [← (h1P p.1 q.1).1]; exact h.2⟩
  have hLift3 : ∀ p q : Fin n × P9Pt, AtlasSame O3'.OY O3'.phiY p q → AtlasSame O3.OY O3.phiY (p3 p.1, p.2) (p3 q.1, q.2) := fun p q h => ⟨(hRef3.2.1 p.1 q.1).1 h.1, by rw [← (h3P p.1 q.1).1]; exact h.2⟩
  have hDrop1 : ∀ p q : Fin m × P9Pt, p.2 ∈ O1'.UY p.1 → q.2 ∈ O1'.UY q.1 → AtlasSame O1.OY O1.phiY (p1 p.1, p.2) (p1 q.1, q.2) → AtlasSame O1'.OY O1'.phiY p q :=
    fun p q hp hq h => ⟨by rw [h1OY]; exact ⟨h.1, hp, by rw [h.2]; exact hq⟩, by rw [(h1P p.1 q.1).1]; exact h.2⟩
  have hDrop3 : ∀ p q : Fin n × P9Pt, p.2 ∈ O3'.UY p.1 → q.2 ∈ O3'.UY q.1 → AtlasSame O3.OY O3.phiY (p3 p.1, p.2) (p3 q.1, q.2) → AtlasSame O3'.OY O3'.phiY p q :=
    fun p q hp hq h => ⟨by rw [h3OY]; exact ⟨h.1, hp, by rw [h.2]; exact hq⟩, by rw [(h3P p.1 q.1).1]; exact h.2⟩
  have h0m : Fin m := ((h4rc_ref_sky hRef1) false false (0, 0)).1.choose; have h0n : Fin n := ((h4rc_ref_sky hRef3) false false (0, 0)).1.choose
  let Vsrc : Fin m → Set P9Pt := fun a => {y ∈ O1'.UY a | ∃ b : Fin n, AtlasInChart O3.OY (h3.f (p1 a, y)) (p3 b) ∧ atlasCoord O3.phiY (h3.f (p1 a, y)) (p3 b) ∈ O3'.UY b}
  let Vtgt : Fin n → Set P9Pt := fun b => {y ∈ O3'.UY b | ∃ a : Fin m, AtlasInChart O1.OY (h3.fInv (p3 b, y)) (p1 a) ∧ atlasCoord O1.phiY (h3.fInv (p3 b, y)) (p1 a) ∈ O1'.UY a}
  let f : Fin m × P9Pt → Fin n × P9Pt := fun p => if h : ∃ b : Fin n, AtlasInChart O3.OY (h3.f (p1 p.1, p.2)) (p3 b) ∧ atlasCoord O3.phiY (h3.f (p1 p.1, p.2)) (p3 b) ∈ O3'.UY b then (h.choose, atlasCoord O3.phiY (h3.f (p1 p.1, p.2)) (p3 h.choose)) else (h0n, 0)
  let fInv : Fin n × P9Pt → Fin m × P9Pt := fun q => if h : ∃ a : Fin m, AtlasInChart O1.OY (h3.fInv (p3 q.1, q.2)) (p1 a) ∧ atlasCoord O1.phiY (h3.fInv (p3 q.1, q.2)) (p1 a) ∈ O1'.UY a then (h.choose, atlasCoord O1.phiY (h3.fInv (p3 q.1, q.2)) (p1 h.choose)) else (h0m, 0)
  let g : CalibratedAffineHom (Fin m) (Fin n) := ⟨h3.base, Vsrc, Vtgt, f, fInv, fun a b y => h3.unit (p1 a) (p3 b) y, fun a b y => h3.shift (p1 a) (p3 b) y⟩
  have hV1o : ∀ a, IsOpen (Vsrc a) ∧ Vsrc a ⊆ O1'.UY a := fun a => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyU, b, hb, hw⟩ => by
    have hA := h4rc_open_atlasIn hAt3 (fun i => ((h4rc_arr_vsrc h3Arr).1 i).1) (h4rc_arr_f h3Arr) (p1 a) (p3 b)
    exact Filter.mem_of_superset (((hAt1'.1 a).inter (hA.2.isOpen_inter_preimage hA.1 (hAt3'.1 b))).mem_nhds ⟨hyU, ⟨hU1sub a hyU, hb⟩, hw⟩) fun _ hz => ⟨hz.1, b, hz.2.1.2, hz.2.2⟩, fun _ h => h.1⟩
  have hV2o : ∀ b, IsOpen (Vtgt b) ∧ Vtgt b ⊆ O3'.UY b := fun b => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyU, a, ha, hw⟩ => by
    have hA := h4rc_open_atlasIn hAt1 (fun k => ((h4rc_arr_vtgt h3Arr).1 k).1) (h4rc_arr_fInv h3Arr) (p3 b) (p1 a)
    exact Filter.mem_of_superset (((hAt3'.1 b).inter (hA.2.isOpen_inter_preimage hA.1 (hAt1'.1 a))).mem_nhds ⟨hyU, ⟨hU3sub b hyU, ha⟩, hw⟩) fun _ hz => ⟨hz.1, a, hz.2.1.2, hz.2.2⟩, fun _ h => h.1⟩
  have hfSame : ∀ p, p.2 ∈ Vsrc p.1 → (f p).2 ∈ O3'.UY (f p).1 ∧ AtlasSame O3.OY O3.phiY (h3.f (p1 p.1, p.2)) (p3 (f p).1, (f p).2) := fun p hp => by simp only [f, dite_eq_left hp.2]; exact ⟨hp.2.choose_spec.2, h4rc_in_same_coord hp.2.choose_spec.1⟩
  have hInvSame : ∀ q, q.2 ∈ Vtgt q.1 → (fInv q).2 ∈ O1'.UY (fInv q).1 ∧ AtlasSame O1.OY O1.phiY (h3.fInv (p3 q.1, q.2)) (p1 (fInv q).1, (fInv q).2) := fun q hq => by simp only [fInv, dite_eq_left hq.2]; exact ⟨hq.2.choose_spec.2, h4rc_in_same_coord hq.2.choose_spec.1⟩
  have hfMap : IsAtlasMapOn O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f := ⟨fun p q hp hq hS => hDrop3 _ _ (hfSame p hp).1 (hfSame q hq).1 (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 (hfSame p hp).2) (h4rc_same_trans hAt3 ((h4rc_arr_f h3Arr).1 _ _ (hU1sub p.1 hp.1) (hU1sub q.1 hq.1) (hLift1 p q hS)) (hfSame q hq).2)),
    fun ⟨a, y⟩ hy => by
      rcases hy.2 with ⟨b, hb, hw⟩; rcases (h4rc_arr_f h3Arr).2 (p1 a, y) (hU1sub a hy.1) with ⟨k, hEvk, hDf⟩
      have hkb := (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 (h4rc_in_same_coord hEvk.self_of_nhds)) (h4rc_in_same_coord hb)).1
      have hA := h4rc_open_atlasIn hAt3 (fun i => ((h4rc_arr_vsrc h3Arr).1 i).1) (h4rc_arr_f h3Arr) (p1 a) (p3 b)
      have hNh : ∀ᶠ y' in 𝓝 y, y' ∈ Vsrc a ∧ AtlasInChart O3.OY (h3.f (p1 a, y')) (p3 b) ∧ atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b) ∈ O3'.UY b ∧ AtlasInChart O3.OY (h3.f (p1 a, y')) k ∧ atlasCoord O3.phiY (h3.f (p1 a, y')) k ∈ O3.OY k (p3 b) := by
        filter_upwards [(hV1o a).1.mem_nhds hy, (hA.2.isOpen_inter_preimage hA.1 (hAt3'.1 b)).mem_nhds ⟨⟨hU1sub a hy.1, hb⟩, hw⟩, hEvk, hDf.continuousAt.preimage_mem_nhds ((hAt3.2.1 k (p3 b)).1.mem_nhds hkb)] with y' h1 h2 h3 h4; exact ⟨h1, h2.1.2, h2.2, h3, h4⟩
      refine ⟨b, hNh.mono fun y' h => (hDrop3 (f (a, y')) (b, atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b)) (hfSame _ h.1).1 h.2.2.1 (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 (hfSame _ h.1).2) (h4rc_in_same_coord h.2.1))).1, ?_⟩
      dsimp only [opToCalibratedAffine] at hDf
      exact (((hAt3.2.2.2.1 k (p3 b)).differentiableAt ((hAt3.2.1 k (p3 b)).1.mem_nhds hkb)).comp y hDf).congr_of_eventuallyEq (hNh.mono fun y' h => by
        have h1 := (hDrop3 (f (a, y')) (b, atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b)) (hfSame _ h.1).1 h.2.2.1 (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 (hfSame _ h.1).2) (h4rc_in_same_coord h.2.1))).2
        have h2 := (h4rc_same_trans hAt3 (h4rc_in_same_coord h.2.2.2.1) (h4rc_in_same_coord h.2.2.2.2)).2
        exact h1.trans h2)⟩
  have hInvMap : IsAtlasMapOn O3'.OY O3'.phiY O1'.OY O1'.phiY Vtgt fInv := ⟨fun p q hp hq hS => hDrop1 _ _ (hInvSame p hp).1 (hInvSame q hq).1 (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 (hInvSame p hp).2) (h4rc_same_trans hAt1 ((h4rc_arr_fInv h3Arr).1 _ _ (hU3sub p.1 hp.1) (hU3sub q.1 hq.1) (hLift3 p q hS)) (hInvSame q hq).2)),
    fun ⟨b, y⟩ hy => by
      rcases hy.2 with ⟨a, ha, hw⟩; rcases (h4rc_arr_fInv h3Arr).2 (p3 b, y) (hU3sub b hy.1) with ⟨i, hEvi, hDf⟩
      have hia := (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 (h4rc_in_same_coord hEvi.self_of_nhds)) (h4rc_in_same_coord ha)).1
      have hA := h4rc_open_atlasIn hAt1 (fun k => ((h4rc_arr_vtgt h3Arr).1 k).1) (h4rc_arr_fInv h3Arr) (p3 b) (p1 a)
      have hNh : ∀ᶠ y' in 𝓝 y, y' ∈ Vtgt b ∧ AtlasInChart O1.OY (h3.fInv (p3 b, y')) (p1 a) ∧ atlasCoord O1.phiY (h3.fInv (p3 b, y')) (p1 a) ∈ O1'.UY a ∧ AtlasInChart O1.OY (h3.fInv (p3 b, y')) i ∧ atlasCoord O1.phiY (h3.fInv (p3 b, y')) i ∈ O1.OY i (p1 a) := by
        filter_upwards [(hV2o b).1.mem_nhds hy, (hA.2.isOpen_inter_preimage hA.1 (hAt1'.1 a)).mem_nhds ⟨⟨hU3sub b hy.1, ha⟩, hw⟩, hEvi, hDf.continuousAt.preimage_mem_nhds ((hAt1.2.1 i (p1 a)).1.mem_nhds hia)] with y' h1 h2 h3 h4; exact ⟨h1, h2.1.2, h2.2, h3, h4⟩
      refine ⟨a, hNh.mono fun y' h => (hDrop1 (fInv (b, y')) (a, atlasCoord O1.phiY (h3.fInv (p3 b, y')) (p1 a)) (hInvSame _ h.1).1 h.2.2.1 (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 (hInvSame _ h.1).2) (h4rc_in_same_coord h.2.1))).1, ?_⟩
      dsimp only [opToCalibratedAffine] at hDf
      exact (((hAt1.2.2.2.1 i (p1 a)).differentiableAt ((hAt1.2.1 i (p1 a)).1.mem_nhds hia)).comp y hDf).congr_of_eventuallyEq (hNh.mono fun y' h => by
        have h1 := (hDrop1 (fInv (b, y')) (a, atlasCoord O1.phiY (h3.fInv (p3 b, y')) (p1 a)) (hInvSame _ h.1).1 h.2.2.1 (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 (hInvSame _ h.1).2) (h4rc_in_same_coord h.2.1))).2
        have h2 := (h4rc_same_trans hAt1 (h4rc_in_same_coord h.2.2.2.1) (h4rc_in_same_coord h.2.2.2.2)).2
        exact h1.trans h2)⟩
  have hDown : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f p q → AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2) :=
    fun p q ⟨p0, hpS, hp0V, hfp0⟩ => ⟨(p1 p0.1, p0.2), hLift1 p p0 hpS, hU1sub p0.1 hp0V.1, h4rc_same_trans hAt3 (hfSame p0 hp0V).2 (hLift3 _ q hfp0)⟩
  have hUp : ∀ p q, p.2 ∈ O1'.UY p.1 → q.2 ∈ O3'.UY q.1 → AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2) → AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f p q := fun p q hp hq hM =>
    have hE := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h3Arr).1 (hU1sub p.1 hp) hM
    have hpV : p.2 ∈ Vsrc p.1 := ⟨hp, q.1, hE.1, by rw [h4rc_same_coord hE]; exact hq⟩
    ⟨p, h4rc_same_refl hAt1' hp, hpV, hDrop3 _ q (hfSame p hpV).1 hq (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 (hfSame p hpV).2) hE)⟩
  have hBi : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f p q ↔ AtlasMapsTo O3'.OY O3'.phiY O1'.OY O1'.phiY Vtgt fInv q p := fun p q =>
    ⟨fun ⟨p0, hpS, hp0V, hfp0⟩ => let q0 := f p0; have hq0U := (hfSame p0 hp0V).1
      have hInvE := h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv h3Arr).1 (hU3sub q0.1 hq0U) ((h4rc_arr_invOfFwd h3Arr) _ _ ⟨(p1 p0.1, p0.2), h4rc_same_refl hAt1 (((h4rc_arr_vsrc h3Arr).1 _).2 (hU1sub p0.1 hp0V.1)), hU1sub p0.1 hp0V.1, (hfSame p0 hp0V).2⟩)
      have hq0V : q0.2 ∈ Vtgt q0.1 := ⟨hq0U, p0.1, hInvE.1, by rw [h4rc_same_coord hInvE]; exact hp0V.1⟩
      ⟨q0, h4rc_same_symm hAt3' hfp0, hq0V, h4rc_same_trans hAt1' (hDrop1 _ p0 (hInvSame q0 hq0V).1 hp0V.1 (h4rc_same_trans hAt1 (h4rc_same_symm hAt1 (hInvSame q0 hq0V).2) hInvE)) (h4rc_same_symm hAt1' hpS)⟩,
     fun ⟨q0, hqS, hq0V, hfq0⟩ => let p0 := fInv q0; have hp0U := (hInvSame q0 hq0V).1
      have hFE := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h3Arr).1 (hU1sub p0.1 hp0U) ((h4rc_arr_fwdOfInv h3Arr) _ _ ⟨(p3 q0.1, q0.2), h4rc_same_refl hAt3 (((h4rc_arr_vtgt h3Arr).1 _).2 (hU3sub q0.1 hq0V.1)), hU3sub q0.1 hq0V.1, (hInvSame q0 hq0V).2⟩)
      have hp0V : p0.2 ∈ Vsrc p0.1 := ⟨hp0U, q0.1, hFE.1, by rw [h4rc_same_coord hFE]; exact hq0V.1⟩
      ⟨p0, h4rc_same_symm hAt1' hfq0, hp0V, h4rc_same_trans hAt3' (hDrop3 _ q0 (hfSame p0 hp0V).1 hq0V.1 (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 (hfSame p0 hp0V).2) hFE)) (h4rc_same_symm hAt3' hqS)⟩⟩
  have hQ3cov := (h3Arr.1.continuousAt.tendsto.mono_right (by rw [h30])).eventually hRef3.2.2.2.2.1
  have hSky : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
      AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q x ab1 ab2 z) (O3'.Q (g.base x) a' b' z') ∧
      ∀ a b, AtlasInChart O1'.OY (O1'.Q x ab1 ab2 z) a → let y := atlasCoord O1'.phiY (O1'.Q x ab1 ab2 z) a
        y ∈ g.Vsrc a → AtlasInChart O3'.OY (g.f (a, y)) b → AtlasInChart O3'.OY (O3'.Q (g.base x) a' b' z') b →
        O3'.tau (g.base x) a' b' z' b = (g.unit a b y)⁻¹ * O1'.tau x ab1 ab2 z a + g.shift a b y := by
    filter_upwards [h3Arr.2.2.2.2.2.2.2.2.2.2.2.2.2, hRef1.2.2.2.2.1, hQ3cov] with x ⟨r1, r2, hr⟩ h1x h3x
    refine ⟨r1, r2, fun ab1 ab2 z => ?_⟩
    rcases (h1x ab1 ab2 z).1 with ⟨a0, ha0, hSa0⟩; rcases (h3x (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)).1 with ⟨b0, hb0, hSb0⟩
    refine ⟨h4rc_mapsTo_congr hAt1' hAt3' (h4rc_same_symm hAt1' (h4rc_in_same_coord ha0)) (h4rc_same_symm hAt3' (h4rc_in_same_coord hb0))
      (hUp (a0, _) (b0, _) (h4rc_in_mem hAt1' ha0).2 (h4rc_in_mem hAt3' hb0).2
        (h4rc_mapsTo_congr hAt1 hAt3 (h4rc_same_symm hAt1 hSa0) (h4rc_same_symm hAt3 hSb0) (hr ab1 ab2 z).1)), fun a b ha hy hb hbQ => ?_⟩
    have hSa := (h1x ab1 ab2 z).2 a ha; have hSb := (h3x _ _ _).2 b hbQ; have hEqY : atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (p1 a) = atlasCoord O1'.phiY (O1'.Q x ab1 ab2 z) a := (h4rc_same_symm hAt1 hSa.1).2
    rw [hSb.2, hSa.2]; have hT := (hr ab1 ab2 z).2 (p1 a) (p3 b) (h4rc_same_symm hAt1 hSa.1).1 (by dsimp only [opToCalibratedAffine]; rw [hEqY]; exact hU1sub a hy.1)
      (by dsimp only [opToCalibratedAffine]; rw [hEqY]; exact (h4rc_same_trans hAt3 (hfSame (a, _) hy).2 (hLift3 _ (b, _) (h4rc_in_same_coord hb))).1) (h4rc_same_symm hAt3 hSb.1).1
    dsimp only [opToCalibratedAffine, g] at hT ⊢; rwa [hEqY] at hT
  have hSrc0 : ∀ ab1 ab2 z a, AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a → atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a := fun ab1 ab2 z a ha => by
    rcases hSky.self_of_nhds with ⟨r1, r2, hr⟩; have hya : atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ O1'.UY a := (h4rc_in_mem hAt1' ha).2
    rcases (hQ3cov.self_of_nhds (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)).1 with ⟨b0, hb0, _⟩
    have hD := hDown (a, atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a) (b0, atlasCoord O3'.phiY (O3'.Q (g.base 0) _ _ _) b0)
      (h4rc_mapsTo_congr hAt1' hAt3' (h4rc_in_same_coord ha) (h4rc_in_same_coord hb0) (hr ab1 ab2 z).1)
    have hE := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h3Arr).1 (hU1sub a hya) hD
    exact ⟨hya, b0, hE.1, by rw [h4rc_same_coord hE]; exact (h4rc_in_mem hAt3' hb0).2⟩
  have hTgt0 : ∀ ab1 ab2 z b, AtlasInChart O3'.OY (O3'.Q 0 ab1 ab2 z) b → atlasCoord O3'.phiY (O3'.Q 0 ab1 ab2 z) b ∈ g.Vtgt b := fun ab1 ab2 z b hb => by
    have hwb : atlasCoord O3'.phiY (O3'.Q 0 ab1 ab2 z) b ∈ O3'.UY b := (h4rc_in_mem hAt3' hb).2
    rcases hSkySurj ab1 ab2 z with ⟨a1, b1, z1, hM⟩; rcases ((h4rc_ref_sky hRef1) a1 b1 z1).1 with ⟨a0, ha0, hSa0⟩
    have hE := h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv h3Arr).1 (hU3sub b hwb) ((h4rc_arr_invOfFwd h3Arr) _ _ (h4rc_mapsTo_congr hAt1 hAt3 (h4rc_same_symm hAt1 hSa0) (h4rc_same_symm hAt3 (((h4rc_ref_sky hRef3) ab1 ab2 z).2 b hb).1) hM))
    exact ⟨hwb, a0, hE.1, by rw [h4rc_same_coord hE]; exact (h4rc_in_mem hAt1' ha0).2⟩
  have hInvVsrc : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a → atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a := fun a b y hy ha =>
    have hya : atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ O1'.UY a := (h4rc_in_mem hAt1' ha).2
    have hE := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h3Arr).1 (hU1sub a hya) (hDown (a, atlasCoord O1'.phiY (g.fInv (b, y)) a) (b, y) ((hBi _ _).mpr ⟨(b, y), h4rc_same_refl hAt3' ((hV2o b).2 hy), hy, h4rc_in_same_coord ha⟩))
    ⟨hya, b, hE.1, by rw [h4rc_same_coord hE]; exact hy.1⟩
  have hGarr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s := by
    refine ⟨h3Arr.1, h3Arr.2.1, h3Arr.2.2.1, h3Arr.2.2.2.1,
      ⟨hV1o, fun p ⟨a1, b1, z1, hp⟩ => by subst hp; rcases ((h4rc_ref_sky hRef1) a1 b1 z1).1 with ⟨a0, ha0, _⟩; exact ⟨(a0, _), h4rc_in_same_coord ha0, hSrc0 a1 b1 z1 a0 ha0⟩⟩,
      ⟨hV2o, fun q ⟨a1, b1, z1, hq⟩ => by subst hq; rw [show g.base 0 = 0 from h30]; rcases ((h4rc_ref_sky hRef3) a1 b1 z1).1 with ⟨b0, hb0, _⟩; exact ⟨(b0, _), h4rc_in_same_coord hb0, hTgt0 a1 b1 z1 b0 hb0⟩⟩,
      hfMap, hInvMap, fun p q => (hBi p q).mp, fun p q => (hBi p q).mpr,
      fun a b => ⟨((h4rc_arr_diff h3Arr) (p1 a) (p3 b)).1.mono fun y ⟨hy, hb⟩ => ⟨hU1sub a hy.1, (h4rc_same_trans hAt3 (hfSame (a, y) hy).2 (hLift3 _ (b, _) (h4rc_in_same_coord hb))).1⟩,
        ((h4rc_arr_diff h3Arr) (p1 a) (p3 b)).2.mono fun y ⟨hy, hb⟩ => ⟨hU1sub a hy.1, (h4rc_same_trans hAt3 (hfSame (a, y) hy).2 (hLift3 _ (b, _) (h4rc_in_same_coord hb))).1⟩⟩,
      fun a y b hy hb => ?_, fun a1 a2 b1 b2 y1 y2 hy1 hy2 hS hb1 hb2 => ?_, hSky⟩
    · have hS3 := h4rc_same_trans hAt3 (hfSame (a, y) hy).2 (hLift3 _ (b, _) (h4rc_in_same_coord hb)); have hPb := h3Arr.2.2.2.2.2.2.2.2.2.2.2.1 (p1 a) y (p3 b) (hU1sub a hy.1) hS3.1
      have hEvEq : (fun y' => atlasCoord O3'.phiY (g.f (a, y')) b) =ᶠ[𝓝 y] (fun y' => atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b)) := by
        filter_upwards [(h4rc_open_atlasIn hAt3' (fun a' => (hV1o a').1) hfMap a b).1.mem_nhds ⟨hy, hb⟩] with y' ⟨hy', hb'⟩
        exact (h4rc_same_trans hAt3 (hfSame (a, y') hy').2 (hLift3 _ (b, _) (h4rc_in_same_coord hb'))).2.symm
      exact ⟨hPb.1, fun w => by dsimp only [opToCalibratedAffine, g]; rw [hEvEq.fderiv_eq, hRef3.2.2.2.2.2.2.2.1 b _ (h4rc_in_mem hAt3' hb).2, hRef1.2.2.2.2.2.2.2.1 a y hy.1, show atlasCoord O3'.phiY (f (a, y)) b = atlasCoord O3.phiY (h3.f (p1 a, y)) (p3 b) from hS3.2.symm]; exact hPb.2 w⟩
    · have hS31 := h4rc_same_trans hAt3 (hfSame (a1, y1) hy1).2 (hLift3 _ (b1, _) (h4rc_in_same_coord hb1)); have hS32 := h4rc_same_trans hAt3 (hfSame (a2, y2) hy2).2 (hLift3 _ (b2, _) (h4rc_in_same_coord hb2))
      have hC1s := (hRef1.2.2.2.2.2.2.1 a1 a2 y1 hS.1).2; have hC3s := (hRef3.2.2.2.2.2.2.1 b1 b2 _ (h4rc_same_trans hAt3' (h4rc_same_symm hAt3' (h4rc_in_same_coord hb1)) (h4rc_same_trans hAt3' (hfMap.1 _ _ hy1 hy2 hS) (h4rc_in_same_coord hb2))).1).2
      dsimp only [opToCalibratedAffine, g]; rw [hC1s.1, hC1s.2, hC3s.1, hC3s.2, show atlasCoord O3'.phiY (f (a1, y1)) b1 = atlasCoord O3.phiY (h3.f (p1 a1, y1)) (p3 b1) from hS31.2.symm]
      exact (h4rc_arr_coc h3Arr) (p1 a1) (p1 a2) (p3 b1) (p3 b2) y1 y2 (hU1sub a1 hy1.1) (hU1sub a2 hy2.1) (hLift1 _ _ hS) hS31.1 hS32.1
  have hGerm : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3') g (h4CompAffHom (opToCalibratedAffine O3) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h3) h_to3) := by
    have hUfrom : ∀ a y i, y ∈ h_from1.Vsrc a → AtlasInChart O1.OY (h_from1.f (a, y)) i → h_from1.unit a i y ≠ 0 := h4rc_cmp_unitNe hFrom1C
    have hU3 : ∀ i y k, y ∈ h3.Vsrc i → AtlasInChart O3.OY (h3.f (i, y)) k → h3.unit i k y ≠ 0 := h4rc_arr_unitNe h3Arr
    have hUto3 : ∀ k w b, w ∈ h_to3.Vsrc k → AtlasInChart O3'.OY (h_to3.f (k, w)) b → h_to3.unit k b w ≠ 0 := h4rc_cmp_unitNe hTo3C
    have hCoc1 := h4rc_compAff_cocycle hC1 (h4rc_cmp_f hFrom1C).1 (h4rc_cmp_coc hFrom1C) (h4rc_arr_coc h3Arr) hUfrom hU3
    refine h4rc_germEq_of_eval hC1' hC3' (Filter.EventuallyEq.of_eq (funext fun _ => by simp only [g, h4CompAffHom, hFrom1B, hTo3B, id_eq])) (h4rc_arr_vsrc hGarr) hfMap.1
      (h4rc_compAff_respects hC3 (h4rc_compAff_respects hC1 (h4rc_cmp_f hFrom1C).1 (h4rc_arr_f h3Arr).1) (h4rc_cmp_f hTo3C).1) (h4rc_arr_coc hGarr)
      (h4rc_compAff_cocycle hC3 (h4rc_compAff_respects hC1 (h4rc_cmp_f hFrom1C).1 (h4rc_arr_f h3Arr).1) hCoc1 (h4rc_cmp_coc hTo3C) (h4rc_compAff_unit_ne hUfrom hU3) hUto3)
      (h4rc_compAff_unit_ne (h4rc_compAff_unit_ne hUfrom hU3) hUto3) fun a y hy => ?_
    have hyU : y ∈ O1'.UY a := (hV1o a).2 hy; have hyO1 : y ∈ O1.UY (p1 a) := (hRef1.1 a).2.1 hyU
    have hSF : AtlasSame O1.OY O1.phiY (h_from1.f (a, y)) (p1 a, y) := by rw [hFrom1f]; exact h4rc_same_refl hAt1 hyO1
    have hF := hfSame (a, y) hy; set b0 := (f (a, y)).1; set w0 := (f (a, y)).2
    have hw0O3 : w0 ∈ O3.UY (p3 b0) := (hRef3.1 b0).2.1 hF.1
    have hw0To3 : w0 ∈ h_to3.Vsrc (p3 b0) := by rw [hTo3V]; exact ⟨hw0O3, b0, by rw [(hAt3.2.2.1 _).1]; exact hw0O3, by rw [(hAt3.2.2.1 _).2 w0 hw0O3]; exact hF.1⟩
    have hSFeq : atlasCoord (opToCalibratedAffine O1).phi (h_from1.f (a, y)) (p1 a) = y := hSF.2
    have hM1e := h4rc_compAff_eval hC1' hC1 hC3 (h4rc_arr_f h3Arr).1 (h4rc_cmp_coc hFrom1C) (h4rc_arr_coc h3Arr) hU3 (by rw [hFrom1V]; exact hy.1) hyU hSF.1 (by rw [hSFeq]; exact hU1sub a hy.1) (by rw [hSFeq]; exact hF.2.1)
    have hM1k := h4rc_same_trans hAt3 hM1e.2.1 (by rw [hSFeq]; exact hF.2)
    have hM1keq : atlasCoord (opToCalibratedAffine O3).phi ((h4CompAffHom (opToCalibratedAffine O1) h_from1 h3).f (a, y)) (p3 b0) = w0 := hM1k.2
    have hFto3 := h4rc_mapsTo_eval hAt3' (h4rc_cmp_f hTo3C).1 hw0To3 ((h4rc_cmp_fwdOfInv hTo3C) _ _ ⟨(b0, w0), h4rc_same_refl hAt3' hF.1, by rw [hTo3Tgt]; exact hF.1, by dsimp only [opToCalibratedAffine]; rw [hTo3Inv]; exact h4rc_same_refl hAt3 hw0O3⟩)
    have hM2e := h4rc_compAff_eval hC1' hC3 hC3' (h4rc_cmp_f hTo3C).1 hCoc1 (h4rc_cmp_coc hTo3C) hUto3 hM1e.1 hyU hM1k.1 (by rw [hM1keq]; exact hw0To3) (by rw [hM1keq]; exact hFto3.1)
    refine ⟨hy, hM2e.1, h4rc_same_symm hAt3' (h4rc_same_trans hAt3' hM2e.2.1 (by rw [hM1keq]; exact hFto3)), fun b hb => ?_⟩
    have hM2b := h4rc_compAff_eval hC1' hC3 hC3' (h4rc_cmp_f hTo3C).1 hCoc1 (h4rc_cmp_coc hTo3C) hUto3 hM1e.1 hyU hM1k.1 (by rw [hM1keq]; exact hw0To3) (by rw [hM1keq]; exact (h4rc_same_trans hAt3' hFto3 (h4rc_in_same_coord hb)).1)
    have h3c := (h4rc_arr_coc h3Arr) (p1 a) (p1 a) (p3 b0) (p3 b) y y (hU1sub a hy.1) (hU1sub a hy.1) (h4rc_same_refl hAt1 hyO1) hF.2.1 (h4rc_same_trans hAt3 hF.2 (hLift3 _ _ (h4rc_in_same_coord hb))).1
    have h1a0 : O1.u1Shift (p1 a) (p1 a) y = 0 := hC1.2.2.2.1.2.1 (p1 a) y hyO1
    dsimp only [opToCalibratedAffine] at h3c
    rw [show atlasCoord O3.phiY (h3.f (p1 a, y)) (p3 b0) = w0 from hF.2.2, (h4rc_lb hO1).2.1 (p1 a) y hyO1, mul_one, h1a0, mul_zero, zero_add] at h3c
    rw [hM2b.2.2.1, hM2b.2.2.2, hM1keq, hM1e.2.2.1, hM1e.2.2.2, hSFeq, (hFrom1US a (p1 a) y).1, (hFrom1US a (p1 a) y).2, (hTo3US (p3 b0) b w0).1, (hTo3US (p3 b0) b w0).2, (h4rc_lb hO1).2.1 (p1 a) y hyO1, h1a0]
    exact ⟨by rw [mul_one, ← h3c.1], by rw [mul_zero, zero_add, ← h3c.2]⟩
  exact ⟨g, rfl, fun _ _ h => h.1, fun _ _ h => h.1, fun _ _ _ => rfl, fun p hp => (hfSame p hp).2, hDown, hInvVsrc, hGarr, hSrc0, hTgt0, hGerm⟩

private lemma h4rc_atlas_eq_symm {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    {x y : MPt} {Cx : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r}
    {Cy : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => y) r}
    (h : ∀ h0 : x = y, h0 ▸ Cx = Cy) (h0 : y = x) : h0 ▸ Cy = Cx := by subst h0; exact (h rfl).symm

private lemma h4rc_atlas_std_of_eq {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    {x y : MPt} {Cx : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r}
    {Cy : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => y) r}
    (hxy : x = y) (hEq : hxy ▸ Cx = Cy) (hStd : h4RootSliceStandardAtV1 Cx) : h4RootSliceStandardAtV1 Cy := by
  subst hxy; subst hEq; exact hStd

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

private lemma h4rc_gluing_of_comp (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym} {T : ι → ι → κ → κ → F1ZSym} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) rt)
    (h0 : h.base 0 = 0) (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A)
    (hSrc : ∀ ab1 ab2 z i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i → atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h.Vsrc i)
    (hTgt : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) j → atlasCoord O2.phiY (O2.Q (h.base 0) ab1 ab2 z) j ∈ h.Vtgt j)
    (hk : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (k i j) (opCompPhaseMap O1 h i j))
    (hT : ∀ i1 i2 j1 j2, let Dov := opCompDov O1 O2 h i1 i2 j1 j2; f1ZIsAnalytic 0 Dov (T i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (T i1 i2 j1 j2) ∧ f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T i1 i2 j1 j2)) (T i1 i2 j1 j2)) f1ZOne ∧ f1ZEqOn Dov (f1ZProd 0 0 (T i1 i2 j1 j2) (f1ZAdjoint 0 (T i1 i2 j1 j2))) f1ZOne ∧ ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov → Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src → ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k i1 j1 (O1.phiOp i1 i2 P)) (f1ZProd m 0 (f1ZProd 0 m (T i1 i2 j1 j2) (O2.phiOp j1 j2 (k i2 j2 P))) (f1ZAdjoint 0 (T i1 i2 j1 j2))))
    (hStd1 : h4RootSliceStandardAtV1 Cs) (hStd2 : h4RootSliceStandardAtV1 Ct)
    (hrs : ∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i q) (hrt : ∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j → rt 0 j q)
    (hFl1 : Cs.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0)
    (hFl2 : Ct.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0) :
    h4HasSliceGluedModuleMapsV1 O1 O2 h k T Cs (h0.symm ▸ Ct) :=
  hGluing O1 O2 h A k hO1 hO2 hArr hk hArr.1.continuousAt hArr.2.2.2.2.2.2.2.2.2.2.2.2.2 (h4rc_localSkyData_at_zero hO1) (by rw [h0]; exact h4rc_localSkyData_at_zero hO2)
    (fun s t u => let ⟨i, h1, h2, hi⟩ := (h4rc_mod0 hO1).2.2.2.1 s t u; ⟨i, h1, h2, hi, hSrc _ _ _ i hi⟩)
    (fun s t u => by rw [h0]; rcases (h4rc_mod0 hO2).2.2.2.1 s t u with ⟨j, h1, h2, hj⟩; refine ⟨j, h1, h2, hj, ?_⟩; have ht := hTgt _ _ _ j (by rw [h0]; exact hj); rwa [h0] at ht)
    T hT Cs (h0.symm ▸ Ct) hStd1 ((h4rc_transp_atlas h0 Ct).2.2.2.2.1 hStd2) (fun i _ q hq => hrs i ![q.1, q.2] hq.1.1)
    (fun _ j q hq => by rw [h0]; exact hrt j ![q.1, q.2] (by rw [← h0]; exact hq.1.1)) hFl1 (by rw [(h4rc_transp_atlas h0 Ct).2.2.2.1, h0]; exact hFl2)

private lemma h4rc_part1_sky_surj {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (hc2 : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (hM1g : h4HasSliceGluedModuleMapsV1 O1 O2 c1.affHom c1.kOp c1.TOp C1 (h10.symm ▸ C2))
    (hM2g : h4HasSliceGluedModuleMapsV1 O2 O3 c2.affHom c2.kOp c2.TOp C2 (h20.symm ▸ C3)) :
    let h3 := h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
    (∀ ab1 ab2 z, ∃ a1 b1 z1, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 a1 b1 z1) (O2.Q 0 ab1 ab2 z)) ∧
    (∀ ab1 ab2 z, ∃ a2 b2 z2, AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 a2 b2 z2) (O3.Q 0 ab1 ab2 z)) ∧
    (∀ ab1 ab2 z, ∃ a1 b1 z1, AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (O1.Q 0 a1 b1 z1) (O3.Q 0 ab1 ab2 z)) := by
  intro h3
  have hC1 := h4rc_cal hO1; have hC2 := h4rc_cal hO2; have hC3 := h4rc_cal hO3; have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3
  have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2; have hMod3 := h4rc_mod0 hO3; have h1Arr := hc1.1; have h2Arr := hc2.1
  have hSkySurj1 : ∀ ab1 ab2 z, ∃ a1 b1 z1, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 a1 b1 z1) (O2.Q 0 ab1 ab2 z) := by
    rcases hM1g with ⟨cov1, _, _, hCov1', _⟩; intro a b w; rcases hCov1' a b w with ⟨R1, _, w1, hSw, hw1⟩
    have hA1 := h4rc_sp_ang R1 (R1.in_parent hw1)
    have hM1s : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle ![w1.1, w1.2] 0, R1.P.angle ![w1.1, w1.2] 1)) (O2.Q 0 (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 w1) := by
      rw [congrArg (fun x => O2.Q x (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 w1) h10.symm]; exact hA1.2.2
    exact ⟨(O1.modPatch R1.P.i).1, (O1.modPatch R1.P.i).2, (R1.P.angle ![w1.1, w1.2] 0, R1.P.angle ![w1.1, w1.2] 1),
      h4rc_mapsTo_congr hAt1 hAt2 (h4rc_same_refl hAt1 (h4rc_in_mem hAt1 ((hMod1.2.1 _ _ 1).mp (h4rc_sp_srcSub R1 (by rw [h4rc_fin2_eta]; exact hA1.1) one_ne_zero).1.1).2).1) (h4rc_same_symm hAt2 (hC2.1.2.2.2.self_of_nhds.1 _ _ w _ _ w1 hSw)) hM1s⟩
  have hSkySurj2 : ∀ ab1 ab2 z, ∃ a2 b2 z2, AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 a2 b2 z2) (O3.Q 0 ab1 ab2 z) := by
    rcases hM2g with ⟨cov2, _, _, hCov2', _⟩; intro a b w; rcases hCov2' a b w with ⟨R2, _, w2, hSw, hw2⟩
    have hA2 := h4rc_sp_ang R2 (R2.in_parent hw2)
    have hM2s : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch R2.P.i).1 (O2.modPatch R2.P.i).2 (R2.P.angle ![w2.1, w2.2] 0, R2.P.angle ![w2.1, w2.2] 1)) (O3.Q 0 (O3.modPatch R2.P.j).1 (O3.modPatch R2.P.j).2 w2) := by
      rw [congrArg (fun x => O3.Q x (O3.modPatch R2.P.j).1 (O3.modPatch R2.P.j).2 w2) h20.symm]; exact hA2.2.2
    exact ⟨(O2.modPatch R2.P.i).1, (O2.modPatch R2.P.i).2, (R2.P.angle ![w2.1, w2.2] 0, R2.P.angle ![w2.1, w2.2] 1),
      h4rc_mapsTo_congr hAt2 hAt3 (h4rc_same_refl hAt2 (h4rc_in_mem hAt2 ((hMod2.2.1 _ _ 1).mp (h4rc_sp_srcSub R2 (by rw [h4rc_fin2_eta]; exact hA2.1) one_ne_zero).1.1).2).1) (h4rc_same_symm hAt3 (hC3.1.2.2.2.self_of_nhds.1 _ _ w _ _ w2 hSw)) hM2s⟩
  refine ⟨hSkySurj1, hSkySurj2, fun ab1 ab2 z => ?_⟩
  rcases hSkySurj2 ab1 ab2 z with ⟨a2, b2, z2, hM2'⟩; rcases hSkySurj1 a2 b2 z2 with ⟨a1, b1, z1, hM1'⟩
  rcases hMod1.2.2.2.1 a1 b1 z1 with ⟨i, h1n1, h1n2, hi⟩; rcases hMod2.2.2.2.1 a2 b2 z2 with ⟨j, h2n1, h2n2, hj⟩; rcases hMod3.2.2.2.1 ab1 ab2 z with ⟨k, h3n1, h3n2, hk⟩
  have hQ1 := hC1.1.2.2.2.self_of_nhds.1 _ _ z1 _ _ _ (h4rc_p1p1Same_coord (σ := (a1, b1)) (τ := O1.modPatch i) h1n1 h1n2); have hQ2 := hC2.1.2.2.2.self_of_nhds.1 _ _ z2 _ _ _ (h4rc_p1p1Same_coord (σ := (a2, b2)) (τ := O2.modPatch j) h2n1 h2n2); have hQ3 := hC3.1.2.2.2.self_of_nhds.1 _ _ z _ _ _ (h4rc_p1p1Same_coord (σ := (ab1, ab2)) (τ := O3.modPatch k) h3n1 h3n2)
  have hEv1 := h4rc_mapsTo_eval hAt2 (h4rc_arr_f h1Arr).1 (hc1.2.2.1 _ _ _ i hi) (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_same_trans hAt1 hQ1 (h4rc_in_same_coord hi)) (h4rc_same_trans hAt2 hQ2 (h4rc_in_same_coord hj)) hM1')
  have hEv2 := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h2Arr).1 (hc2.2.2.1 _ _ _ j hj) (h4rc_mapsTo_congr hAt2 hAt3 (h4rc_same_trans hAt2 hQ2 (h4rc_in_same_coord hj)) (h4rc_same_trans hAt3 hQ3 (h4rc_in_same_coord hk)) hM2')
  have hEv1c : atlasCoord (opToCalibratedAffine O2).phi (c1.affHom.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (p1p1Coord (a1, b1) (O1.modPatch i) z1)) i)) j = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (p1p1Coord (a2, b2) (O2.modPatch j) z2)) j := hEv1.2
  have hCe := h4rc_compAff_eval hC1 hC2 hC3 (h4rc_arr_f h2Arr).1 (h4rc_arr_coc h1Arr) (h4rc_arr_coc h2Arr) (h4rc_arr_unitNe h2Arr) (hc1.2.2.1 _ _ _ i hi) (((h4rc_arr_vsrc h1Arr).1 i).2 (hc1.2.2.1 _ _ _ i hi)) hEv1.1 (by rw [hEv1c]; exact hc2.2.2.1 _ _ _ j hj) (by rw [hEv1c]; exact hEv2.1)
  exact ⟨a1, b1, z1, ⟨(i, _), h4rc_same_trans hAt1 hQ1 (h4rc_in_same_coord hi), hCe.1, h4rc_same_trans hAt3 hCe.2.1 (by rw [hEv1c]; exact h4rc_same_trans hAt3 hEv2 (h4rc_same_symm hAt3 (h4rc_same_trans hAt3 hQ3 (h4rc_in_same_coord hk))))⟩⟩

private lemma h4rc_part1_o3_closed_star
    (hExactRes : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hClosedStar : T_h_4c2c_exact_fixed_sky_closed_star_cover_v1)
    {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} [Fintype ι₂] [Fintype ι₃]
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho1 E1 phi1 psi1 c1.affHom c1.spin)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (h1Tgt : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) j → atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1 ab2 z) j ∈ c1.affHom.Vtgt j)
    (h2Src : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q 0 ab1 ab2 z) j → atlasCoord O2.phiY (O2.Q 0 ab1 ab2 z) j ∈ c2.affHom.Vsrc j)
    (h2Tgt : ∀ ab1 ab2 z k, AtlasInChart O3.OY (O3.Q (c2.affHom.base 0) ab1 ab2 z) k → atlasCoord O3.phiY (O3.Q (c2.affHom.base 0) ab1 ab2 z) k ∈ c2.affHom.Vtgt k)
    (h3Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom) (c2.spin * c1.spin))
    (hSkySurj2 : ∀ ab1 ab2 z, ∃ a2 b2 z2, AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 a2 b2 z2) (O3.Q 0 ab1 ab2 z)) :
    let h3 := h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
    ∃ (n : ℕ) (p3 : Fin n → ι₃) (mid : Fin n → ι₂) (U3 : Fin n → Set P9Pt) (Vp2 : ι₂ → Set P9Pt)
      (O3' : IndependentOperatorTuple (Fin n)) (h_to3 : CalibratedAffineHom ι₃ (Fin n)) (h_from3 : CalibratedAffineHom (Fin n) ι₃),
      IsIndependentOperatorObjectV2 Lam O3' ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
      O3'.UY = U3 ∧
      (∀ a b, O3'.OY a b = {y ∈ O3.OY (p3 a) (p3 b) | y ∈ U3 a ∧ O3.phiY (p3 a) (p3 b) y ∈ U3 b}) ∧
      (∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b) ∧ O3'.cY a b = O3.cY (p3 a) (p3 b)) ∧
      (∀ a b, O3'.phiOp a b = O3.phiOp (p3 a) (p3 b)) ∧
      (∀ a b c, O3'.COp a b c = O3.COp (p3 a) (p3 b) (p3 c)) ∧
      (∀ x a, O3'.modAct x a = O3.modAct x (p3 a)) ∧
      (∀ x a b, O3'.tauMod x a b = O3.tauMod x (p3 a) (p3 b)) ∧
      h_to3.base = id ∧ h_from3.base = id ∧
      (∀ k, h_to3.Vsrc k = {y ∈ O3.UY k | ∃ b, y ∈ O3.OY k (p3 b) ∧ O3.phiY k (p3 b) y ∈ U3 b}) ∧
      h_to3.Vtgt = U3 ∧ h_to3.fInv = (fun p => (p3 p.1, p.2)) ∧
      (∀ k b y, h_to3.unit k b y = O3.cY k (p3 b) y ∧ h_to3.shift k b y = O3.u1Shift k (p3 b) y) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3') (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3) (idCalibratedAffineHom (opToCalibratedAffine O3')) ∧
      (∀ j s t z, AtlasInChart O2.OY (O2.Q 0 s t z) j → (atlasCoord O2.phiY (O2.Q 0 s t z) j ∈ Vp2 j ↔ ((s ≠ (O2.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (O2.modPatch j).2 → z.2 ≠ 0)))) ∧
      (∀ b w, w ∈ U3 b → w ∈ O3.UY (p3 b) ∧ w ∈ c2.affHom.Vtgt (p3 b) ∧ w ∈ h3.Vtgt (p3 b) ∧
        AtlasInChart O2.OY (c2.affHom.fInv (p3 b, w)) (mid b) ∧
        atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b) ∈ c2.affHom.Vsrc (mid b) ∩ c1.affHom.Vtgt (mid b) ∧
        atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
        f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) 1 ∈ O2.UOp (mid b)) ∧
      (∀ b1 b2 b3, (O3'.OY b1 b2).Nonempty → (O3'.OY b1 b3).Nonempty → ∀ w ∈ U3 b1,
        f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, w)) (mid b1)) 1 ∈ O2.OOp (mid b1) (mid b2) ∧
        f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, w)) (mid b1)) 1 ∈ O2.O3Op (mid b1) (mid b2) (mid b3)) ∧
      (∀ b w, w ∈ U3 b → c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) ≠ 0) := by
  intro h3
  have hC2 := h4rc_cal hO2; have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3
  have hMod2 := h4rc_mod0 hO2; have hMod3 := h4rc_mod0 hO3
  choose Vp2 hVp2o _ hVp2iff using fun j => h4rc_sky_patch_parent hO2 j
  let N0 := Fintype.card (ι₃ × ι₂); let e0 : Fin N0 ≃ ι₃ × ι₂ := (Fintype.equivFin (ι₃ × ι₂)).symm
  let ref0 : Fin N0 → ι₃ := fun r => (e0 r).1; let mid0 : Fin N0 → ι₂ := fun r => (e0 r).2
  let V3_0 : Fin N0 → Set P9Pt := fun r => {w ∈ O3.UY (ref0 r) | w ∈ c2.affHom.Vtgt (ref0 r) ∧ w ∈ h3.Vtgt (ref0 r) ∧ AtlasInChart O2.OY (c2.affHom.fInv (ref0 r, w)) (mid0 r) ∧
    atlasCoord O2.phiY (c2.affHom.fInv (ref0 r, w)) (mid0 r) ∈ c2.affHom.Vsrc (mid0 r) ∩ c1.affHom.Vtgt (mid0 r) ∩ Vp2 (mid0 r) ∧ f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r, w)) (mid0 r)) 1 ∈ O2.UOp (mid0 r)}
  have hV3_0o : ∀ r, IsOpen (V3_0 r) := fun r =>
    have hA := h4rc_open_atlasIn hAt2 (fun k => ((h4rc_arr_vtgt h2Arr).1 k).1) (h4rc_arr_fInv h2Arr) (ref0 r) (mid0 r)
    h4rc_isOpen_iff ((((hAt3.1 (ref0 r)).inter ((h4rc_arr_vtgt h3Arr).1 (ref0 r)).1).inter (hA.2.isOpen_inter_preimage hA.1 ((((h4rc_arr_vsrc h2Arr).1 (mid0 r)).1.inter ((h4rc_arr_vtgt h1Arr).1 (mid0 r)).1).inter (hVp2o (mid0 r))))).inter (((h4rc_c2p_cont.comp (continuous_id.prodMk continuous_const)).comp_continuousOn hA.2).isOpen_inter_preimage hA.1 (hO2.1.1 (mid0 r)).1))
      fun _ => ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩, ⟨h2, h4⟩, h6⟩, fun ⟨⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩, _, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  have hCov3_0 : h4c2c_chartsCoverSky O3 0 ref0 V3_0 := fun s t z => by
    rcases hMod3.2.2.2.1 s t z with ⟨k, h3n1, h3n2, hk⟩; rcases hSkySurj2 (O3.modPatch k).1 (O3.modPatch k).2 (p1p1Coord (s, t) (O3.modPatch k) z) with ⟨a2, b2, z2, hM2'⟩
    rcases hMod2.2.2.2.1 a2 b2 z2 with ⟨j, h2n1, h2n2, hj⟩
    have hwk : atlasCoord O3.phiY (O3.Q 0 (O3.modPatch k).1 (O3.modPatch k).2 (p1p1Coord (s, t) (O3.modPatch k) z)) k ∈ c2.affHom.Vtgt k := by
      have h := h2Tgt _ _ _ k (by rw [h20]; exact hk); rwa [h20] at h
    have hw1 : atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (p1p1Coord (a2, b2) (O2.modPatch j) z2)) j ∈ c1.affHom.Vtgt j := by
      have h := h1Tgt _ _ _ j (by rw [h10]; exact hj); rwa [h10] at h
    refine ⟨Fintype.equivFin (ι₃ × ι₂) (k, j), by simp only [ref0, e0, Equiv.symm_apply_apply]; exact h3n1, by simp only [ref0, e0, Equiv.symm_apply_apply]; exact h3n2, by simp only [ref0, e0, Equiv.symm_apply_apply]; exact hk, ?_⟩
    simp only [V3_0, ref0, mid0, e0, Equiv.symm_apply_apply]
    have hInv := h4rc_mapsTo_eval hAt2 (h4rc_arr_fInv h2Arr).1 hwk ((h4rc_arr_invOfFwd h2Arr) _ _ (h4rc_mapsTo_congr hAt2 hAt3 (h4rc_same_trans hAt2 (hC2.1.2.2.2.self_of_nhds.1 _ _ z2 _ _ _ (h4rc_p1p1Same_coord (σ := (a2, b2)) (τ := O2.modPatch j) h2n1 h2n2)) (h4rc_in_same_coord hj)) (h4rc_in_same_coord hk) hM2'))
    have hInvc : atlasCoord O2.phiY (c2.affHom.fInv (k, atlasCoord O3.phiY (O3.Q 0 (O3.modPatch k).1 (O3.modPatch k).2 (p1p1Coord (s, t) (O3.modPatch k) z)) k)) j = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (p1p1Coord (a2, b2) (O2.modPatch j) z2)) j := hInv.2
    exact ⟨((h4rc_arr_vtgt h2Arr).1 k).2 hwk, hwk, ⟨hwk, j, hInv.1, by change atlasCoord O2.phiY _ j ∈ _; rw [hInvc]; exact hw1⟩, hInv.1,
      ⟨⟨by rw [hInvc]; exact h2Src _ _ _ j hj, by rw [hInvc]; exact hw1⟩, by rw [hInvc]; exact (hVp2iff j _ _ _ hj).mpr ⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩⟩,
      by rw [hInvc]; exact (h4rc_ph hO2 _ _ _ 1 one_ne_zero).1 j hj⟩
  rcases h4rc_op_restrict hExactRes O3 ref0 V3_0 hO3 hV3_0o (fun _ _ h => h.1) hCov3_0 with ⟨O3_0, _, _, hO3_0, hRef3_0, h3_0U, h3_0OY, h3_0P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hIn30 : ∀ r w, w ∈ O3_0.UY r → w ∈ V3_0 r := fun r w h => by rwa [h3_0U] at h
  have hRhoEx : ∀ (r1 : Fin N0) (w0 : P9Pt), w0 ∈ O3_0.UY r1 → ∃ ρ > 0, Metric.ball w0 ρ ⊆ O3_0.UY r1 ∧
      (∀ r2 : Fin N0, f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w0)) (mid0 r1)) 1 ∈ O2.OOp (mid0 r1) (mid0 r2) → ∀ w ∈ Metric.ball w0 ρ, f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w)) (mid0 r1)) 1 ∈ O2.OOp (mid0 r1) (mid0 r2)) ∧
      (∀ r2 r3 : Fin N0, f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w0)) (mid0 r1)) 1 ∈ O2.O3Op (mid0 r1) (mid0 r2) (mid0 r3) → ∀ w ∈ Metric.ball w0 ρ, f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w)) (mid0 r1)) 1 ∈ O2.O3Op (mid0 r1) (mid0 r2) (mid0 r3)) := fun r1 w0 hw0 => by
    have hA := h4rc_open_atlasIn hAt2 (fun k => ((h4rc_arr_vtgt h2Arr).1 k).1) (h4rc_arr_fInv h2Arr) (ref0 r1) (mid0 r1)
    have hCont : ContinuousAt (fun w => f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w)) (mid0 r1)) 1) w0 := ((h4rc_c2p_cont.comp (continuous_id.prodMk continuous_const)).comp_continuousOn hA.2).continuousAt (hA.1.mem_nhds ⟨(hIn30 r1 w0 hw0).2.1, (hIn30 r1 w0 hw0).2.2.2.1⟩)
    have hEv2 : ∀ r2 : Fin N0, ∀ᶠ w in 𝓝 w0, f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w0)) (mid0 r1)) 1 ∈ O2.OOp (mid0 r1) (mid0 r2) → f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w)) (mid0 r1)) 1 ∈ O2.OOp (mid0 r1) (mid0 r2) := fun r2 =>
      if h : f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w0)) (mid0 r1)) 1 ∈ O2.OOp (mid0 r1) (mid0 r2) then (hCont.eventually ((hO2.1.2.1 _ _).1.mem_nhds h)).mono fun _ hw _ => hw else Filter.Eventually.of_forall fun _ h' => (h h').elim
    have hEv3 : ∀ p : Fin N0 × Fin N0, ∀ᶠ w in 𝓝 w0, f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w0)) (mid0 r1)) 1 ∈ O2.O3Op (mid0 r1) (mid0 p.1) (mid0 p.2) → f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w)) (mid0 r1)) 1 ∈ O2.O3Op (mid0 r1) (mid0 p.1) (mid0 p.2) := fun p =>
      if h : f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (ref0 r1, w0)) (mid0 r1)) 1 ∈ O2.O3Op (mid0 r1) (mid0 p.1) (mid0 p.2) then (hCont.eventually ((hO2.1.2.2.1 _ _ _).1.mem_nhds h)).mono fun _ hw _ => hw else Filter.Eventually.of_forall fun _ h' => (h h').elim
    rcases Metric.eventually_nhds_iff.mp (Filter.inter_mem ((h4rc_at hO3_0).1 r1 |>.mem_nhds hw0) (Filter.inter_mem (Filter.eventually_all.mpr hEv2) (Filter.eventually_all.mpr hEv3))) with ⟨ρ, hρ, hSub⟩
    exact ⟨ρ, hρ, fun w hw => (hSub hw).1, fun r2 h w hw => (hSub hw).2.1 r2 h, fun r2 r3 h w hw => (hSub hw).2.2 (r2, r3) h⟩
  let ρ : Fin N0 → P9Pt → ℝ := fun r1 w0 => if h : w0 ∈ O3_0.UY r1 then (hRhoEx r1 w0 h).choose else 1
  rcases h4rc_mod hO3_0 with ⟨W30, hW30n, _, hM30, _⟩
  rcases hClosedStar Lam N0 (opToCalibratedAffine O3_0) O3_0.modPatch W30 ρ (h4rc_cal hO3_0) hW30n (fun x hx s t z => (hM30 x hx).2.2.2.1 s t z) (fun r1 s t z _ => by dsimp only [ρ]; split_ifs with h'; exact (hRhoEx r1 _ h').choose_spec.1; exact one_pos) with ⟨n, ref', center, rad, hRad, _, hCov3', hStar⟩
  let p3 : Fin n → ι₃ := fun b => ref0 (ref' b); let mid : Fin n → ι₂ := fun b => mid0 (ref' b); let U3 : Fin n → Set P9Pt := fun b => Metric.ball (center b) (rad b)
  have hU3sub0 : ∀ b, U3 b ⊆ O3_0.UY (ref' b) := fun b _ h => (hRad b).2 (Metric.ball_subset_closedBall h)
  have hCov3 : h4c2c_chartsCoverSky O3 0 p3 U3 := fun s t z => by
    rcases hCov3' s t z with ⟨b, hn1, hn2, hb, hbu⟩; have hS0 := ((h4rc_ref_sky hRef3_0) _ _ _).2 (ref' b) hb
    have hIn : AtlasInChart O3.OY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 (p1p1Coord (s, t) (O3.modPatch (p3 b)) z)) (p3 b) := by rw [← (hRef3_0.1 (ref' b)).1]; exact (h4rc_same_symm hAt3 hS0.1).1
    have hEq0 : atlasCoord O3.phiY (O3.Q 0 (O3_0.modPatch (ref' b)).1 (O3_0.modPatch (ref' b)).2 (p1p1Coord (s, t) (O3_0.modPatch (ref' b)) z)) (p3 b) = atlasCoord O3_0.phiY (O3_0.Q 0 (O3_0.modPatch (ref' b)).1 (O3_0.modPatch (ref' b)).2 (p1p1Coord (s, t) (O3_0.modPatch (ref' b)) z)) (ref' b) := (h4rc_same_symm hAt3 hS0.1).2
    exact ⟨b, by dsimp only [p3]; rw [← (hRef3_0.1 (ref' b)).1]; exact hn1, by dsimp only [p3]; rw [← (hRef3_0.1 (ref' b)).1]; exact hn2, hIn, by change atlasCoord O3.phiY _ (p3 b) ∈ Metric.ball (center b) (rad b); rw [← (hRef3_0.1 (ref' b)).1, hEq0]; exact hbu⟩
  rcases h4rc_op_restrict hExactRes O3 p3 U3 hO3 (fun _ => Metric.isOpen_ball) (fun b w h => (hIn30 (ref' b) w (hU3sub0 b h)).1) hCov3 with
    ⟨O3', h_to3, h_from3, hO3', hRef3, h3U, h3OY, h3P, h3PhiOp, h3COp, h3ModAct, h3TauMod, hTo3B, hFrom3B, _, _, _, hTo3V, hTo3Tgt, hTo3Inv, hTo3US, hTo3C, hFrom3C, hG3⟩
  have hStar23 : ∀ b1 b2 b3, (O3'.OY b1 b2).Nonempty → (O3'.OY b1 b3).Nonempty → ∀ w ∈ U3 b1,
      f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, w)) (mid b1)) 1 ∈ O2.OOp (mid b1) (mid b2) ∧
      f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, w)) (mid b1)) 1 ∈ O2.O3Op (mid b1) (mid b2) (mid b3) := fun b1 b2 b3 ⟨w2, hw2⟩ ⟨w3, hw3⟩ w hw => by
    have hOn : ∀ b, (O3'.OY b1 b).Nonempty → ({y ∈ U3 b1 | y ∈ O3_0.OY (ref' b1) (ref' b) ∧ O3_0.phiY (ref' b1) (ref' b) y ∈ U3 b} : Set P9Pt).Nonempty := fun b ⟨w', hw'⟩ => by
      rw [h3OY b1 b] at hw'
      exact ⟨w', hw'.2.1, by rw [h3_0OY]; exact ⟨hw'.1, hIn30 _ _ (hU3sub0 b1 hw'.2.1), hIn30 _ _ (hU3sub0 b hw'.2.2)⟩, by rw [(h3_0P _ _).1]; exact hw'.2.2⟩
    have hO11 : (O3'.OY b1 b1).Nonempty := ⟨center b1, by rw [h3OY]; exact ⟨by rw [(hAt3.2.2.1 _).1]; exact (hIn30 _ _ (hU3sub0 b1 (Metric.mem_ball_self (hRad b1).1))).1, Metric.mem_ball_self (hRad b1).1, by rw [(hAt3.2.2.1 _).2 _ (hIn30 _ _ (hU3sub0 b1 (Metric.mem_ball_self (hRad b1).1))).1]; exact Metric.mem_ball_self (hRad b1).1⟩⟩
    rcases hStar b1 with ⟨s, t, z, hSt⟩; have hS1 := hSt b1 (hOn b1 hO11); have hS2 := hSt b2 (hOn b2 ⟨w2, hw2⟩); have hS3 := hSt b3 (hOn b3 ⟨w3, hw3⟩)
    have hw0U := (h4rc_in_mem (h4rc_at hO3_0) hS1.1).2; have hW0B := hS1.2 (Metric.ball_subset_closedBall hw)
    rcases hSkySurj2 s t z with ⟨a2, b2', z2, hM2'⟩
    have hQ2in : ∀ b (hb : AtlasInChart O3_0.OY (O3_0.Q 0 s t z) (ref' b)), AtlasInChart O2.OY (O2.Q 0 a2 b2' z2) (mid b) ∧ atlasCoord O2.phiY (O2.Q 0 a2 b2' z2) (mid b) = atlasCoord O2.phiY (c2.affHom.fInv (p3 b, atlasCoord O3_0.phiY (O3_0.Q 0 s t z) (ref' b))) (mid b) := fun b hb => by
      have hwb := hIn30 _ _ (h4rc_in_mem (h4rc_at hO3_0) hb).2; have hSb := (((h4rc_ref_sky hRef3_0) s t z).2 (ref' b) hb).1
      have hI := h4rc_mapsTo_eval hAt2 (h4rc_arr_fInv h2Arr).1 hwb.2.1 ((h4rc_arr_invOfFwd h2Arr) _ _ (h4rc_mapsTo_congr hAt2 hAt3 (h4rc_same_refl hAt2 (by rcases hMod2.2.2.2.1 a2 b2' z2 with ⟨j, h1, h2, hj⟩; exact (h4rc_in_mem hAt2 (h4rc_same_trans hAt2 (hC2.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4rc_p1p1Same_coord h1 h2)) (h4rc_in_same_coord hj)).1).1)) (h4rc_same_symm hAt3 hSb) hM2'))
      have hEq := h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hI) (h4rc_in_same_coord hwb.2.2.2.1); exact ⟨hEq.1, hEq.2⟩
    have h1 := hQ2in b1 hS1.1; have h2 := hQ2in b2 hS2.1; have h3' := hQ2in b3 hS3.1
    have hAt2 : f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, atlasCoord O3_0.phiY (O3_0.Q 0 s t z) (ref' b1))) (mid b1)) 1 ∈ O2.OOp (mid b1) (mid b2) := by rw [← h1.2]; exact (h4rc_ph hO2 a2 b2' z2 1 one_ne_zero).2.1 _ _ h1.1 h2.1
    have hAt3' : f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, atlasCoord O3_0.phiY (O3_0.Q 0 s t z) (ref' b1))) (mid b1)) 1 ∈ O2.O3Op (mid b1) (mid b2) (mid b3) := by rw [← h1.2]; exact (h4rc_ph hO2 a2 b2' z2 1 one_ne_zero).2.2.1 _ _ _ h1.1 h2.1 h3'.1
    have hW0B' : w ∈ Metric.ball (atlasCoord O3_0.phiY (O3_0.Q 0 s t z) (ref' b1)) (hRhoEx (ref' b1) _ hw0U).choose := by
      dsimp only [ρ, opToCalibratedAffine] at hW0B hw0U; rwa [dite_eq_left hw0U] at hW0B
    exact ⟨(hRhoEx (ref' b1) _ hw0U).choose_spec.2.2.1 (ref' b2) hAt2 w hW0B', (hRhoEx (ref' b1) _ hw0U).choose_spec.2.2.2 (ref' b2) (ref' b3) hAt3' w hW0B'⟩
  have hU2ne_b : ∀ b w, w ∈ U3 b → c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) ≠ 0 := fun b w hw => by
    have hw0 := hIn30 _ _ (hU3sub0 b hw)
    exact h4rc_arr_unitNe h2Arr _ _ _ hw0.2.2.2.2.1.1.1 (h4rc_mapsTo_eval hAt3 (h4rc_arr_f h2Arr).1 hw0.2.2.2.2.1.1.1 ((h4rc_arr_fwdOfInv h2Arr) _ _ ⟨(p3 b, w), h4rc_same_refl hAt3 hw0.1, hw0.2.1, h4rc_in_same_coord hw0.2.2.2.1⟩)).1
  exact ⟨n, p3, mid, U3, Vp2, O3', h_to3, h_from3, hO3', hRef3, h3U, h3OY, h3P, h3PhiOp, h3COp, h3ModAct, h3TauMod, hTo3B, hFrom3B, hTo3V, hTo3Tgt, hTo3Inv, hTo3US, hTo3C, hFrom3C, hG3, hVp2iff,
    fun b w hw => let hw0 := hIn30 _ _ (hU3sub0 b hw); ⟨hw0.1, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1, hw0.2.2.2.2.1.1, hw0.2.2.2.2.1.2, hw0.2.2.2.2.2⟩, hStar23, hU2ne_b⟩

private lemma h4rc_part1_star_domains {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂} {U3 : Fin n → Set P9Pt} {Vp2 : ι₂ → Set P9Pt}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h3U : O3'.UY = U3) (h3P : ∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b) ∧ O3'.cY a b = O3.cY (p3 a) (p3 b))
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho1 E1 phi1 psi1 c1.affHom c1.spin)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (hgArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g (c2.spin * c1.spin))
    (hgV1 : ∀ a, g.Vsrc a ⊆ (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).Vsrc (p1 a))
    (hgV3 : ∀ b, g.Vtgt b ⊆ U3 b)
    (hgU : ∀ a b y, g.unit a b y = (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).unit (p1 a) (p3 b) y)
    (hgDown : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q → AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).Vsrc (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).f (p1 p.1, p.2) (p3 q.1, q.2))
    (hgInvV : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a → atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a)
    (hU3prop : ∀ b w, w ∈ U3 b → w ∈ O3.UY (p3 b) ∧ w ∈ c2.affHom.Vtgt (p3 b) ∧ w ∈ (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).Vtgt (p3 b) ∧
      AtlasInChart O2.OY (c2.affHom.fInv (p3 b, w)) (mid b) ∧
      atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b) ∈ c2.affHom.Vsrc (mid b) ∩ c1.affHom.Vtgt (mid b) ∧
      atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
      f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) 1 ∈ O2.UOp (mid b))
    (hStar23 : ∀ b1 b2 b3, (O3'.OY b1 b2).Nonempty → (O3'.OY b1 b3).Nonempty → ∀ w ∈ U3 b1,
      f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, w)) (mid b1)) 1 ∈ O2.OOp (mid b1) (mid b2) ∧
      f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, w)) (mid b1)) 1 ∈ O2.O3Op (mid b1) (mid b2) (mid b3))
    (hU2ne_b : ∀ b w, w ∈ U3 b → c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) ≠ 0) :
    (∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧ Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a))) ∧
    (∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2))) ∧
    (∀ a1 a2 a3 b1 b2 b3, opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆ opCompD3 O2 O3 c2.affHom (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3) (opCompD3 O1 O2 c1.affHom (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) := by
  subst h3U
  have hC1 := h4rc_cal hO1; have hC2 := h4rc_cal hO2; have hC3 := h4rc_cal hO3; have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3
  have hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧ Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)) := fun a b => by
    have hFact : ∀ q ∈ opCompDtgt O1' O3' g a b, q ∈ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧ f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q) = atlasCoord O2.phiY (c2.affHom.fInv (p3 b, f1PhaseToContact q)) (mid b) ∧
        AtlasInChart O1.OY (c1.affHom.fInv (mid b, atlasCoord O2.phiY (c2.affHom.fInv (p3 b, f1PhaseToContact q)) (mid b))) (p1 a) ∧
        atlasCoord O1.phiY (c1.affHom.fInv (mid b, atlasCoord O2.phiY (c2.affHom.fInv (p3 b, f1PhaseToContact q)) (mid b))) (p1 a) = atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a ∧
        opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q) := fun q hq => by
      have hwU := hgV3 b hq.2.1; have hw0 := hU3prop b _ hwU; have hq0 := (h4rc_uop hO3' b).1 hq.1; have hu2 := hU2ne_b b _ hwU
      have hIn2 : opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q ∈ O2.UOp (mid b) := by dsimp only [opCompPhaseMap]; rw [← mul_one (c2.affHom.unit (mid b) (p3 b) _ * q.2 0), h4rc_c2p_smul]; exact (hO2.1.1 (mid b)).2 _ hw0.2.2.2.2.2.2 _ (mul_ne_zero hu2 hq0)
      have hY2 : f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q) = atlasCoord O2.phiY (c2.affHom.fInv (p3 b, f1PhaseToContact q)) (mid b) := h4rc_recovers _ (mul_ne_zero hu2 hq0)
      have hy1U := hgV1 a (hgInvV a b _ hq.2.1 hq.2.2.1)
      have hM3 := hgDown (a, _) (b, f1PhaseToContact q) ((h4rc_arr_fwdOfInv hgArr) _ _ ⟨(b, _), h4rc_same_refl (h4rc_at hO3') hwU, hq.2.1, h4rc_in_same_coord hq.2.2.1⟩)
      have hF2 := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h2Arr).1 hw0.2.2.2.2.1.1 ((h4rc_arr_fwdOfInv h2Arr) _ _ ⟨(p3 b, _), h4rc_same_refl hAt3 hw0.1, hw0.2.1, h4rc_in_same_coord hw0.2.2.2.1⟩)
      have hF1 := h4rc_mapsTo_eval hAt2 (h4rc_arr_f h1Arr).1 hy1U.1 (by
        rcases hM3 with ⟨p0, hpS, hp0V, hf0⟩
        have hf0' : AtlasSame O3.OY O3.phiY (c2.affHom.f (hp0V.2.choose, atlasCoord O2.phiY (c1.affHom.f p0) hp0V.2.choose)) (p3 b, f1PhaseToContact q) := by
          dsimp only [h4CompAffHom] at hf0; rwa [dite_eq_left hp0V.2] at hf0
        exact ⟨p0, hpS, hp0V.1, h4rc_same_trans hAt2 (h4rc_in_same_coord hp0V.2.choose_spec.1) (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 (h4rc_mapsTo_eval hAt2 (h4rc_arr_fInv h2Arr).1 hw0.2.1 ((h4rc_arr_invOfFwd h2Arr) (hp0V.2.choose, atlasCoord O2.phiY (c1.affHom.f p0) hp0V.2.choose) (p3 b, f1PhaseToContact q) ⟨(hp0V.2.choose, atlasCoord O2.phiY (c1.affHom.f p0) hp0V.2.choose), h4rc_same_refl hAt2 (((h4rc_arr_vsrc h2Arr).1 _).2 hp0V.2.choose_spec.2), hp0V.2.choose_spec.2, hf0'⟩))) (h4rc_in_same_coord hw0.2.2.2.1))⟩)
      have hF1c : atlasCoord (opToCalibratedAffine O2).phi (c1.affHom.f (p1 a, atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a)) (mid b) = atlasCoord O2.phiY (c2.affHom.fInv (p3 b, f1PhaseToContact q)) (mid b) := hF1.2
      have hInv1 := h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv h1Arr).1 hw0.2.2.2.2.1.2 ((h4rc_arr_invOfFwd h1Arr) _ _ ⟨(p1 a, _), h4rc_same_refl hAt1 (((h4rc_arr_vsrc h1Arr).1 _).2 hy1U.1), hy1U.1, hF1⟩)
      have hCe := h4rc_compAff_eval hC1 hC2 hC3 (h4rc_arr_f h2Arr).1 (h4rc_arr_coc h1Arr) (h4rc_arr_coc h2Arr) (h4rc_arr_unitNe h2Arr) hy1U.1 (((h4rc_arr_vsrc h1Arr).1 _).2 hy1U.1) hF1.1 (by rw [hF1c]; exact hw0.2.2.2.2.1.1) (by rw [hF1c]; exact hF2.1)
      refine ⟨⟨(hRef3.1 b).2.2 hq.1, hw0.2.1, hw0.2.2.2.1, hIn2⟩, hY2, hInv1.1, hInv1.2, ?_⟩
      have hInv1c : atlasCoord O1.phiY (c1.affHom.fInv (mid b, atlasCoord O2.phiY (c2.affHom.fInv (p3 b, f1PhaseToContact q)) (mid b))) (p1 a) = atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a := hInv1.2
      dsimp only [opCompPhaseMap]; rw [h4rc_recovers _ (mul_ne_zero hu2 hq0), hInv1c, hgU, hCe.2.2.1, hF1c]; congr 1
      change c2.affHom.unit _ _ _ * c1.affHom.unit _ _ _ * q.2 0 = c1.affHom.unit _ _ _ * (c2.affHom.unit _ _ _ * q.2 0)
      rw [mul_assoc, mul_left_comm]
    exact ⟨fun q hq => (hFact q hq).1, fun q hq => let h := hFact q hq; ⟨h.1.2.2.2, by rw [h.2.1]; exact (hU3prop b _ (hgV3 b hq.2.1)).2.2.2.2.1.2, by rw [h.2.1]; exact h.2.2.1, by rw [← h.2.2.2.2]; exact (hRef1.1 a).2.2 hq.2.2.2⟩, fun q hq => (hFact q hq).2.2.2.2, fun q hq => by rw [(hFact q hq).2.1, (hFact q hq).2.2.2.1]; exact (hgV1 a (hgInvV a b _ hq.2.1 hq.2.2.1)).1⟩
  have hDov : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2)) := fun a1 a2 b1 b2 => by
    have hSub : ∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, q ∈ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧ opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q ∈ opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2) ∧
        atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2) := fun q hq => by
      have hw1 := hgV3 b1 hq.2.1; have hw2 : O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q) ∈ O3'.UY b2 := by rw [← (h3P b1 b2).1]; exact hgV3 b2 hq.2.2.1
      have h01 := hU3prop b1 _ hw1; have h02 := hU3prop b2 _ hw2; have hq0 := (h4rc_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq.1); have hu2 := hU2ne_b b1 _ hw1
      have hO2op : opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q ∈ O2.OOp (mid b1) (mid b2) := by
        dsimp only [opCompPhaseMap]; rw [← mul_one (c2.affHom.unit (mid b1) (p3 b1) _ * q.2 0), h4rc_c2p_smul]
        exact (hO2.1.2.1 _ _).2.1 _ (hStar23 b1 b2 b2 ⟨_, (h4rc_oop hO3' b1 b2).1 hq.1⟩ ⟨_, (h4rc_oop hO3' b1 b2).1 hq.1⟩ _ hw1).1 _ (mul_ne_zero hu2 hq0)
      have hqD1 : q ∈ opCompDtgt O1' O3' g a1 b1 := ⟨(hO3'.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
      have hqD2 : f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q ∈ opCompDtgt O1' O3' g a2 b2 := (((h4rc_comp_open_conic hO1' hO3' hgArr).2.1 a1 a2 b1 b2).2.2 ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.1⟩).1
      have hComm2 := h4rc_comp_phase_comm hO2 hO3 h2Arr ((hRef3.2.1 b1 b2).2 hq.1) h01.2.1 h02.2.1 h01.2.2.2.1 h02.2.2.2.1 h01.2.2.2.2.1.1 h02.2.2.2.2.1.1
      rw [← (h3P b1 b2).1, ← (h3P b1 b2).2] at hComm2; have h21 := (hDtgt a1 b1).2.1 hqD1; have h22 := (hDtgt a2 b2).2.1 hqD2
      have hY22 : O2.phiY (mid b1) (mid b2) (f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q)) = f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b2) (p3 b2) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) := by
        rw [hComm2]; exact (h4rc_recovers (O2.phiY (mid b1) (mid b2) (f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q))) (mul_ne_zero (inv_ne_zero (h4rc_c_ne hAt2 (h4rc_lb hO2) ((h4rc_oop hO2 _ _).1 hO2op))) (mul_ne_zero hu2 hq0))).symm
      refine ⟨⟨(hRef3.2.1 b1 b2).2 hq.1, h01.2.1, h02.2.1, h01.2.2.2.1, h02.2.2.2.1, hO2op, by rw [← (h3P b1 b2).1, ← (h3P b1 b2).2]; exact ((hDtgt a2 b2).1 hqD2).2.2.2⟩,
        ⟨hO2op, h21.2.1, by rw [hY22]; exact h22.2.1, h21.2.2.1, by rw [hY22]; exact h22.2.2.1, by rw [← (hDtgt a1 b1).2.2.1 q hqD1]; exact (hRef1.2.1 a1 a2).2 hq.2.2.2.2.2.1, by rw [← hComm2, ← (hDtgt a2 b2).2.2.1 _ hqD2]; exact (hRef1.1 a2).2.2 hq.2.2.2.2.2.2⟩, h01.2.2.2.2.1.1, h02.2.2.2.2.1.1⟩
    exact ⟨fun q hq => (hSub q hq).1, fun q hq => (hSub q hq).2.1, fun q hq => (hSub q hq).2.2⟩
  refine ⟨hDtgt, hDov, fun a1 a2 a3 b1 b2 b3 => ?_⟩
  have hSub : ∀ q ∈ opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3, q ∈ opCompD3 O2 O3 c2.affHom (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧ opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q ∈ opCompD3 O1 O2 c1.affHom (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3) := fun q hq => by
    have hq12 := (((h4rc_comp_open_conic hO1' hO3' hgArr).2.2 a1 a2 a3 b1 b2 b3).2.2.1 ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1, hgInvV a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1⟩).1
    have hq13 := (((h4rc_comp_open_conic hO1' hO3' hgArr).2.2 a1 a2 a3 b1 b2 b3).2.2.2.1 ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1, hgInvV a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1⟩).1
    have hD12 := hDov a1 a2 b1 b2; have hD13 := hDov a1 a3 b1 b3; have hw1 := hgV3 b1 hq.2.1; have hq0 := (h4rc_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq12.1); have hu2 := hU2ne_b b1 _ hw1
    have hO2_3 : opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1) q ∈ O2.O3Op (mid b1) (mid b2) (mid b3) := by
      dsimp only [opCompPhaseMap]; rw [← mul_one (c2.affHom.unit (mid b1) (p3 b1) _ * q.2 0), h4rc_c2p_smul]
      exact (hO2.1.2.2.1 _ _ _).2.1 _ (hStar23 b1 b2 b3 ⟨_, (h4rc_oop hO3' b1 b2).1 hq12.1⟩ ⟨_, (h4rc_oop hO3' b1 b3).1 hq13.1⟩ _ hw1).2 _ (mul_ne_zero hu2 hq0)
    have hqD1 : q ∈ opCompDtgt O1' O3' g a1 b1 := ⟨(hO3'.1.2.1 b1 b2).2.2 hq12.1, hq.2.1, hq.2.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hq12.2.2.2.2.2.1⟩
    exact ⟨⟨hRef3.2.2.1 b1 b2 b3 hq.1, (hD12.1 hq12).2.1, (hD12.1 hq12).2.2.1, (hD13.1 hq13).2.2.1, (hD12.1 hq12).2.2.2.1, (hD12.1 hq12).2.2.2.2.1, (hD13.1 hq13).2.2.2.2.1, hO2_3⟩,
      ⟨hO2_3, (hD12.2.1 hq12).2.1, (hD12.2.1 hq12).2.2.1, (hD13.2.1 hq13).2.2.1, (hD12.2.1 hq12).2.2.2.1, (hD12.2.1 hq12).2.2.2.2.1, (hD13.2.1 hq13).2.2.2.2.1, by rw [← (hDtgt a1 b1).2.2.1 q hqD1]; exact hRef1.2.2.1 a1 a2 a3 hq.2.2.2.2.2.2.2⟩⟩
  exact ⟨fun q hq => (hSub q hq).1, fun q hq => (hSub q hq).2⟩

private lemma h4rc_part1_mod_step_1 {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂} {U3 : Fin n → Set P9Pt} {Vp2 : ι₂ → Set P9Pt}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3) (h3U : O3'.UY = U3)
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (hg0 : g.base 0 = 0)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho1 E1 phi1 psi1 c1.affHom c1.spin)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (h3Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom) (c2.spin * c1.spin))
    (hgV1 : ∀ a, g.Vsrc a ⊆ (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).Vsrc (p1 a))
    (hgDown : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q → AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).Vsrc (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).f (p1 p.1, p.2) (p3 q.1, q.2))
    (hgArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g (c2.spin * c1.spin))
    (hVp2iff : ∀ j s t z, AtlasInChart O2.OY (O2.Q 0 s t z) j → (atlasCoord O2.phiY (O2.Q 0 s t z) j ∈ Vp2 j ↔ ((s ≠ (O2.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (O2.modPatch j).2 → z.2 ≠ 0))))
    (hU3prop : ∀ b w, w ∈ U3 b → w ∈ O3.UY (p3 b) ∧ w ∈ c2.affHom.Vtgt (p3 b) ∧ w ∈ (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).Vtgt (p3 b) ∧
      AtlasInChart O2.OY (c2.affHom.fInv (p3 b, w)) (mid b) ∧
      atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b) ∈ c2.affHom.Vsrc (mid b) ∩ c1.affHom.Vtgt (mid b) ∧
      atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
      f1ContactToPhase (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) 1 ∈ O2.UOp (mid b))
    (hSkySurj1 : ∀ ab1 ab2 z, ∃ a1 b1 z1, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 a1 b1 z1) (O2.Q 0 ab1 ab2 z))
    (hSkySurj2 : ∀ ab1 ab2 z, ∃ a2 b2 z2, AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 a2 b2 z2) (O3.Q 0 ab1 ab2 z))
    (hU2ne_b : ∀ b w, w ∈ U3 b → c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, w)) (mid b)) ≠ 0)
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧ Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a))) :
    ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) := by
  subst h3U; intro a b pt3 hpt3
  have hC2 := h4rc_cal hO2; have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3
  have hMod2 := h4rc_mod0 hO2; have hMod3 := h4rc_mod0 hO3
  let h3 := h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
  have hpt3_1 := hpt3.1; dsimp only [opCompModDtgt] at hpt3_1; rw [hg0] at hpt3_1
  have htne := (((h4rc_mod0 hO3').1 b).2 pt3 hpt3_1.1).1; have hIn3' := hpt3_1.2.1; have hPh3 := hpt3_1.2.2
  have hS3 := ((h4rc_ref_sky hRef3) _ _ _).2 b hIn3'
  have hIn3 : AtlasInChart O3.OY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b) := by rw [← (hRef3.1 b).1]; exact (h4rc_same_symm hAt3 hS3.1).1
  have hEq3 : atlasCoord O3.phiY (O3.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) (p3 b) = atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b := (h4rc_same_symm hAt3 hS3.1).2
  have hw3U : atlasCoord O3.phiY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b) ∈ O3'.UY b := by rw [← (hRef3.1 b).1, hEq3]; exact (h4rc_in_mem (h4rc_at hO3') hIn3').2
  have hw0 := hU3prop b _ hw3U; rcases hSkySurj2 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1 with ⟨a2, b2', z2, hM2'⟩
  have hInv2 := h4rc_mapsTo_eval hAt2 (h4rc_arr_fInv h2Arr).1 hw0.2.1 ((h4rc_arr_invOfFwd h2Arr) _ _ (h4rc_mapsTo_congr hAt2 hAt3 (h4rc_same_refl hAt2 (by rcases hMod2.2.2.2.1 a2 b2' z2 with ⟨j', h1, h2, hj'⟩; exact (h4rc_in_mem hAt2 (h4rc_same_trans hAt2 (hC2.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4rc_p1p1Same_coord h1 h2)) (h4rc_in_same_coord hj')).1).1)) (h4rc_in_same_coord hIn3) hM2'))
  have hQ2in : AtlasInChart O2.OY (O2.Q 0 a2 b2' z2) (mid b) := (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hInv2) (h4rc_in_same_coord hw0.2.2.2.1)).1
  have hOk := (hVp2iff (mid b) a2 b2' z2 hQ2in).mp (by dsimp only [atlasCoord]; rw [(h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hInv2) (h4rc_in_same_coord hw0.2.2.2.1)).2]; exact hw0.2.2.2.2.2.1)
  let q2 := p1p1Coord (a2, b2') (O2.modPatch (mid b)) z2; have hQ2s := hC2.1.2.2.2.self_of_nhds.1 a2 b2' z2 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2 (h4rc_p1p1Same_coord (σ := (a2, b2')) (τ := O2.modPatch (mid b)) hOk.1 hOk.2)
  have hM2q := h4rc_mapsTo_congr hAt2 hAt3 hQ2s (h4rc_same_refl hAt3 (h4rc_in_mem hAt3 hIn3).1) hM2'
  have hIn2 : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b) := (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hQ2s) (h4rc_in_same_coord hQ2in)).1
  have hY2eq : atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b) = atlasCoord O2.phiY (c2.affHom.fInv (p3 b, atlasCoord O3.phiY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b))) (mid b) :=
    (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hQ2s) (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 hInv2) (h4rc_in_same_coord hw0.2.2.2.1))).2
  have hF1 : ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) := fun q1 ⟨p0, hpS, hp0V, hfp0⟩ => by
    rcases hSkySurj1 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2 with ⟨a1, b1, z1, hM1'⟩
    have h3eq : AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (O1.Q 0 a1 b1 z1) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) := by
      rcases hM1' with ⟨p1', h1s, h1v, h1f⟩; rcases hM2q with ⟨p2', h2s, h2v, h2f⟩; have hS2' := h4rc_same_trans hAt2 h1f h2s
      have hex : ∃ j, AtlasInChart O2.OY (c1.affHom.f p1') j ∧ atlasCoord O2.phiY (c1.affHom.f p1') j ∈ c2.affHom.Vsrc j := ⟨p2'.1, hS2'.1, by rw [h4rc_same_coord hS2']; exact h2v⟩
      exact ⟨p1', h1s, ⟨h1v, hex⟩, by dsimp only [h3, h4CompAffHom, opToCalibratedAffine]; rw [dite_eq_left hex]; exact h4rc_same_trans hAt3 ((h4rc_arr_f h2Arr).1 _ p2' hex.choose_spec.2 h2v (h4rc_same_trans hAt2 (h4rc_same_symm hAt2 (h4rc_in_same_coord hex.choose_spec.1)) hS2')) h2f⟩
    have hM3q := hgDown p0 (b, atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b) ⟨p0, h4rc_same_refl (h4rc_at hO1') (((h4rc_arr_vsrc hgArr).1 p0.1).2 hp0V), hp0V, h4rc_same_trans (h4rc_at hO3') hfp0 (h4rc_in_same_coord hIn3')⟩
    have hSameQ1 : AtlasSame O1.OY O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O1.Q 0 a1 b1 z1) := by
      have hP0 := (((h4rc_ref_sky hRef1) (O1'.modPatch a).1 (O1'.modPatch a).2 q1).2 p0.1 hpS.1).1; dsimp only [atlasCoord] at hP0; rw [hpS.2, (hRef1.1 a).1] at hP0
      have hP3 : AtlasSame O3.OY O3.phiY (p3 b, atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) := by rw [← (hRef3.1 b).1]; exact hS3.1
      rcases (h4rc_arr_invOfFwd h3Arr) _ _ (h4rc_mapsTo_congr hAt1 hAt3 hP0 hP3 hM3q) with ⟨q3a, h3aS, h3aV, hI3a⟩
      rcases (h4rc_arr_invOfFwd h3Arr) _ _ h3eq with ⟨q3b, h3bS, h3bV, hI3b⟩
      exact h4rc_same_trans hAt1 (h4rc_same_symm hAt1 hI3a) (h4rc_same_trans hAt1 ((h4rc_arr_fInv h3Arr).1 q3a q3b h3aV h3bV (h4rc_same_trans hAt3 (h4rc_same_symm hAt3 h3aS) h3bS)) hI3b)
    exact h4rc_mapsTo_congr hAt1 hAt2 (h4rc_same_symm hAt1 hSameQ1) (h4rc_same_refl hAt2 (h4rc_in_mem hAt2 hIn2).1) hM1'
  rcases hpt3.2 with ⟨q1, hq1D, hMg⟩; rw [hg0] at hMg; have hF1q := hF1 q1 hMg
  have hPh2 : f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b)) pt3.2 ∈ opCompDtgt O1 O2 c1.affHom (p1 a) (mid b) := by
    have hP := (hDtgt a b).2.1 hPh3; have hU2 := hU2ne_b b _ hw3U
    have hEq : f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b)) pt3.2 = ((opCompPhaseMap O2 c2.affHom (mid b) (p3 b) (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b) pt3.2)).1, (pt3.2 / (c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (c2.affHom.fInv (p3 b, atlasCoord O3.phiY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b))) (mid b)) * pt3.2)) • (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b) pt3.2)).2) := by
      dsimp only [opCompPhaseMap]; rw [h4rc_recovers _ htne, ← hEq3, (hRef3.1 b).1, ← h4rc_c2p_smul, show (f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b)) pt3.2).2 0 = pt3.2 from rfl, div_mul_cancel₀ _ (mul_ne_zero hU2 htne), ← hY2eq]
    rw [hEq]; exact (((h4rc_comp_open_conic hO1 hO2 h1Arr).1 (p1 a) (mid b)).2.1 _ ⟨hP, (hDtgt a b).2.2.2 _ hPh3⟩ _ (div_ne_zero htne (mul_ne_zero hU2 htne))).1
  have hS1 := ((h4rc_ref_sky hRef1) _ _ _).2 a hq1D.2.1
  have hIn1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) := by rw [← (hRef1.1 a).1]; exact (h4rc_same_symm hAt1 hS1.1).1
  have hEq1 : atlasCoord O1.phiY (O1.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (p1 a) = atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a := (h4rc_same_symm hAt1 hS1.1).2
  have hy1V : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) ∈ c1.affHom.Vsrc (p1 a) := by rw [← (hRef1.1 a).1, hEq1]; exact (hgV1 a hq1D.2.2.1).1
  have hEv1 := h4rc_mapsTo_eval hAt2 (h4rc_arr_f h1Arr).1 hy1V (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_in_same_coord hIn1) (h4rc_in_same_coord hIn2) hF1q)
  have hU1ne := h4rc_arr_unitNe h1Arr _ _ _ hy1V hEv1.1
  have hI1 := h4rc_mapsTo_eval hAt1 (h4rc_arr_fInv h1Arr).1 (by rw [hY2eq]; exact hw0.2.2.2.2.1.2) ((h4rc_arr_invOfFwd h1Arr) _ _ (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_in_same_coord hIn1) (h4rc_in_same_coord hIn2) hF1q))
  have hD2t_5 : f1ContactToPhase (atlasCoord O2.phiY (c1.affHom.f (p1 a, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) (mid b)) ((c1.affHom.unit (p1 a) (mid b) (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a)))⁻¹ * pt3.2) ∈ opCompDtgt O1 O2 c1.affHom (p1 a) (mid b) := by
    rw [show atlasCoord O2.phiY _ (mid b) = _ from hEv1.2, h4rc_c2p_smul]
    exact (((h4rc_comp_open_conic hO1 hO2 h1Arr).1 (p1 a) (mid b)).2.1 _ ⟨hPh2, by rw [h4rc_recovers _ htne, show atlasCoord O1.phiY _ (p1 a) = _ from hI1.2]; exact hy1V⟩ _ (inv_ne_zero hU1ne)).1
  have hD2t : (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) :=
    ⟨⟨by rw [h10]; exact (hMod2.2.1 (mid b) q2 pt3.2).mpr ⟨htne, hIn2⟩, by rw [h10]; exact hIn2, by rw [h10]; exact hPh2⟩, q1,
     ⟨(h4rc_ref_cone hRef1).2.2.1 a hq1D.1, hIn1, hy1V, hEv1.1, hD2t_5⟩, by rw [h10]; exact hF1q⟩
  have hEv2 := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h2Arr).1 (by rw [hY2eq]; exact hw0.2.2.2.2.1.1) (h4rc_mapsTo_congr hAt2 hAt3 (h4rc_in_same_coord hIn2) (h4rc_in_same_coord hIn3) hM2q)
  have hD2s_5 : f1ContactToPhase (atlasCoord O3.phiY (c2.affHom.f (mid b, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b))) (p3 b)) ((c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b)))⁻¹ * pt3.2) ∈ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) := by
    rw [show atlasCoord O3.phiY _ (p3 b) = _ from hEv2.2, h4rc_c2p_smul]
    exact (((h4rc_comp_open_conic hO2 hO3 h2Arr).1 (mid b) (p3 b)).2.1 _ ⟨(hDtgt a b).1 (by rw [← (hRef3.1 b).1, hEq3]; exact hPh3), by rw [h4rc_recovers _ htne]; exact hw0.2.2.2.2.1.1⟩ _ (inv_ne_zero (by rw [hY2eq]; exact hU2ne_b b _ hw3U))).1
  have hD2s : (q2, pt3.2) ∈ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) :=
    ⟨⟨(hMod2.2.1 (mid b) q2 pt3.2).mpr ⟨htne, hIn2⟩, hIn2, by rw [hY2eq]; exact hw0.2.2.2.2.1.1, hEv2.1, hD2s_5⟩,
     pt3.1, ⟨by rw [h20]; exact (hMod3.2.1 (p3 b) pt3.1 pt3.2).mpr ⟨htne, hIn3⟩, by rw [h20]; exact hIn3, by rw [h20, ← (hRef3.1 b).1, hEq3]; exact (hDtgt a b).1 hPh3⟩, by rw [h20]; exact hM2q⟩
  exact ⟨q2, ⟨hD2t, hD2s⟩, hM2q, hF1⟩

private lemma h4rc_part1_unit_comp {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho1 E1 phi1 psi1 c1.affHom c1.spin)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (h1Src : ∀ ab1 ab2 z i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i → atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ c1.affHom.Vsrc i)
    (h2Src : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q 0 ab1 ab2 z) j → atlasCoord O2.phiY (O2.Q 0 ab1 ab2 z) j ∈ c2.affHom.Vsrc j)
    (hgU : ∀ a b y, g.unit a b y = (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom).unit (p1 a) (p3 b) y) :
    ∀ a b (q1 q2 q3 : ℂ × ℂ), AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a → AtlasInChart O2.OY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b) → AtlasInChart O3'.OY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) →
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
      g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) = c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b)) * c1.affHom.unit (p1 a) (mid b) (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a)) := by
  intro a b q1 q2 q3 h1 h2 h3' hM1' hM2'
  have hC1 := h4rc_cal hO1; have hC2 := h4rc_cal hO2; have hC3 := h4rc_cal hO3; have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3
  have hS1 := ((h4rc_ref_sky hRef1) _ _ _).2 a h1; have hS3 := ((h4rc_ref_sky hRef3) _ _ _).2 b h3'
  have hIn1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) := by rw [← (hRef1.1 a).1]; exact (h4rc_same_symm hAt1 hS1.1).1
  have hIn3 : AtlasInChart O3.OY (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) (p3 b) := by rw [← (hRef3.1 b).1]; exact (h4rc_same_symm hAt3 hS3.1).1
  have hEq1 : atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a = atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) := by rw [← (hRef1.1 a).1]; exact (h4rc_same_symm hAt1 hS1.1).2.symm
  have hy1 := h1Src _ _ _ (p1 a) hIn1; have hy2 := h2Src _ _ _ (mid b) h2
  have hF1 := h4rc_mapsTo_eval hAt2 (h4rc_arr_f h1Arr).1 hy1 (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_in_same_coord hIn1) (h4rc_in_same_coord h2) hM1')
  have hF2 := h4rc_mapsTo_eval hAt3 (h4rc_arr_f h2Arr).1 hy2 (h4rc_mapsTo_congr hAt2 hAt3 (h4rc_in_same_coord h2) (h4rc_in_same_coord hIn3) hM2')
  have hF1c : atlasCoord (opToCalibratedAffine O2).phi (c1.affHom.f (p1 a, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) (mid b) = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b) := hF1.2
  have hCe := h4rc_compAff_eval hC1 hC2 hC3 (h4rc_arr_f h2Arr).1 (h4rc_arr_coc h1Arr) (h4rc_arr_coc h2Arr) (h4rc_arr_unitNe h2Arr) hy1 (((h4rc_arr_vsrc h1Arr).1 _).2 hy1) hF1.1 (by rw [hF1c]; exact hy2) (by rw [hF1c]; exact hF2.1)
  rw [hgU, hEq1, hCe.2.2.1, hF1c]

theorem S_h_4c2c_rooted_composition_and_central_spin_v1_v1
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hAsmId : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hExactRes : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hClosedStar : T_h_4c2c_exact_fixed_sky_closed_star_cover_v1)
    (hHelper : T_h_4c2c_rooted_composition_mod_slit_helper_v1) :
    T_h_4c2c_rooted_composition_and_central_spin_v1 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- (1) Rooted literal operator/module composition on a finite refinement.
    intro Lam ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ _ _ _ O1 O2 O3 rho1 rho2 rho3 E1 E2 E3 phi1 psi1 phi2 psi2 phi3 psi3 c1 c2 r1 r2 r3 C1 C2 C3 h10 h20 hO1 hO2 hO3 hStd1 hStd2 hStd3 hr1 hr2 hr3 hFl1 hFl2 hFl3 hc1 hc2 h3Arr
    have hC2 := h4rc_cal hO2; have hAt1 := h4rc_at hO1; have hAt2 := h4rc_at hO2; have hAt3 := h4rc_at hO3
    have hMod1 := h4rc_mod0 hO1; have hMod2 := h4rc_mod0 hO2; have hMod3 := h4rc_mod0 hO3; have h1Arr := hc1.1; have h2Arr := hc2.1
    let h3 := h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
    have h30 : h3.base 0 = 0 := by change c2.affHom.base (c1.affHom.base 0) = 0; rw [h10, h20]
    have hM1g := h4rc_gluing_of_comp hGluing C1 C2 h10 hO1 hO2 h1Arr hc1.2.2.1 (fun a b z j hj => (hc1.2.2.2.1 a b z j hj).1) hc1.2.2.2.2.1 hc1.2.2.2.2.2.1 hStd1 hStd2 hr1 hr2 hFl1 hFl2
    have hM2g := h4rc_gluing_of_comp hGluing C2 C3 h20 hO2 hO3 h2Arr hc2.2.2.1 (fun a b z k hk => (hc2.2.2.2.1 a b z k hk).1) hc2.2.2.2.2.1 hc2.2.2.2.2.2.1 hStd2 hStd3 hr2 hr3 hFl2 hFl3
    rcases h4rc_part1_sky_surj h10 h20 hO1 hO2 hO3 hc1 hc2 hM1g hM2g with ⟨hSkySurj1, hSkySurj2, hSkySurj3⟩
    let m := Fintype.card ι₁; let p1 : Fin m → ι₁ := (Fintype.equivFin ι₁).symm; let U1 : Fin m → Set P9Pt := fun a => h3.Vsrc (p1 a)
    have hCov1 : h4c2c_chartsCoverSky O1 0 p1 U1 := fun s t z => by
      rcases hMod1.2.2.2.1 s t z with ⟨i, hne1, hne2, hi⟩
      refine ⟨Fintype.equivFin ι₁ i, by simp only [p1, Equiv.symm_apply_apply]; exact hne1, by simp only [p1, Equiv.symm_apply_apply]; exact hne2, by simp only [p1, Equiv.symm_apply_apply]; exact hi, ?_⟩
      simp only [U1, p1, Equiv.symm_apply_apply]; have hy1 := hc1.2.2.1 _ _ _ i hi; rcases h1Arr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hr⟩
      set z1 := p1p1Coord (s, t) (O1.modPatch i) z
      rcases hMod2.2.2.2.1 (r1' (O1.modPatch i).1 z1.1).1 (r2' (O1.modPatch i).2 z1.2).1 ((r1' (O1.modPatch i).1 z1.1).2, (r2' (O1.modPatch i).2 z1.2).2) with ⟨j, h2n1, h2n2, hj⟩
      have hQ2j := h4rc_same_trans hAt2 (hC2.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4rc_p1p1Same_coord (σ := (_, _)) (τ := O2.modPatch j) h2n1 h2n2)) (h4rc_in_same_coord hj)
      have hM1r : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z1) (O2.Q 0 (r1' (O1.modPatch i).1 z1.1).1 (r2' (O1.modPatch i).2 z1.2).1 ((r1' (O1.modPatch i).1 z1.1).2, (r2' (O1.modPatch i).2 z1.2).2)) := by
        rw [congrArg (fun x => O2.Q x (r1' (O1.modPatch i).1 z1.1).1 (r2' (O1.modPatch i).2 z1.2).1 ((r1' (O1.modPatch i).1 z1.1).2, (r2' (O1.modPatch i).2 z1.2).2)) h10.symm]; exact (hr (O1.modPatch i).1 (O1.modPatch i).2 z1).1
      have hQ2s := h4rc_mapsTo_eval hAt2 (h4rc_arr_f h1Arr).1 hy1 (h4rc_mapsTo_congr hAt1 hAt2 (h4rc_in_same_coord hi) hQ2j hM1r)
      have hQ2sc : atlasCoord (opToCalibratedAffine O2).phi (c1.affHom.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z1) i)) j = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (p1p1Coord _ (O2.modPatch j) _)) j := hQ2s.2
      exact ⟨hy1, j, hQ2s.1, by rw [hQ2sc]; exact hc2.2.2.1 _ _ _ j hj⟩
    rcases h4rc_op_restrict hExactRes O1 p1 U1 hO1 (fun a => ((h4rc_arr_vsrc h3Arr).1 (p1 a)).1) (fun a => ((h4rc_arr_vsrc h3Arr).1 (p1 a)).2) hCov1 with
      ⟨O1', h_to1, h_from1, hO1', hRef1, h1U, h1OY, h1P, h1PhiOp, h1COp, h1ModAct, h1TauMod, hTo1B, hFrom1B, hFrom1V, hFrom1f, hFrom1US, _, _, _, _, hTo1C, hFrom1C, hG1⟩
    rcases h4rc_part1_o3_closed_star hExactRes hClosedStar h10 h20 hO2 hO3 h1Arr h2Arr (fun a b z j hj => (hc1.2.2.2.1 a b z j hj).1) hc2.2.2.1 (fun a b z k hk => (hc2.2.2.2.1 a b z k hk).1) h3Arr hSkySurj2 with
      ⟨n, p3, mid, U3, Vp2, O3', h_to3, h_from3, hO3', hRef3, h3U, h3OY, h3P, h3PhiOp, h3COp, h3ModAct, h3TauMod, hTo3B, hFrom3B, hTo3V, hTo3Tgt, hTo3Inv, hTo3US, hTo3C, hFrom3C, hG3, hVp2iff, hU3prop, hStar23, hU2ne_b⟩
    rcases h4rc_pullback_physArrow hO1 hO3 hO1' hO3' hRef1 hRef3 h1U h3U h1OY h3OY h1P h3P hFrom1B hFrom1V hFrom1f hFrom1US hFrom1C hTo3B hTo3V hTo3Tgt hTo3Inv hTo3US hTo3C (fun _ => Set.Subset.rfl) (fun b _ h => (hU3prop b _ h).2.2.1) h30 hSkySurj3 h3Arr with
      ⟨g, hgB, hgV1, hgV3, hgU, _, hgDown, hgInvV, hgArr, hgSrc0, hgTgt0, hgGerm⟩
    have hg0 : g.base 0 = 0 := by rw [hgB]; exact h30
    rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O1) (fun _ => (0 : MPt)) C1 0 O1' p1 (fun a q => ((q 0, q 1), 1) ∈ O1'.modDom 0 a) hAt1 hRef1 (h4rc_refinement_near_zero hRef1) hMod1 (h4rc_mod0 hO1') (fun a => hO1'.1.1 a) (fun a q hq => ⟨hq, hr1 (p1 a) q ((h4rc_ref_cone hRef1).2.2.1 a hq)⟩) with ⟨γ₁, fγ₁, C1', old1, hi1, hx1, hV1, _, hStd1', hFl1', _, hSq1', hBf1', _, _, hGerm1⟩
    rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O3) (fun _ => (0 : MPt)) C3 0 O3' p3 (fun b q => ((q 0, q 1), 1) ∈ O3'.modDom 0 b) hAt3 hRef3 (h4rc_refinement_near_zero hRef3) hMod3 (h4rc_mod0 hO3') (fun b => hO3'.1.1 b) (fun b q hq => ⟨hq, hr3 (p3 b) q ((h4rc_ref_cone hRef3).2.2.1 b hq)⟩) with ⟨γ₃, fγ₃, C3', old3, hi3, hx3, hV3, _, hStd3', hFl3', _, hSq3', hBf3', _, _, hGerm3⟩
    have hSame1 : h4SameOriginalRootSliceV1 C1 C1' old1 := ⟨fun a => ⟨hx1 a, by rw [hV1 a]; exact Set.inter_subset_left⟩, hStd1', hSq1', hBf1', fun a s hs p hp => ⟨hx1 a, ⟨(hV1 a ▸ hp.1).1, hp.2⟩, hGerm1 a s hs p hp⟩⟩
    have hSame3 : h4SameOriginalRootSliceV1 C3 C3' old3 := ⟨fun b => ⟨hx3 b, by rw [hV3 b]; exact Set.inter_subset_left⟩, hStd3', hSq3', hBf3', fun b s hs p hp => ⟨hx3 b, ⟨(hV3 b ▸ hp.1).1, hp.2⟩, hGerm3 b s hs p hp⟩⟩
    rcases h4rc_part1_star_domains hO1 hO2 hO3 hO1' hO3' hRef1 hRef3 h3U h3P h1Arr h2Arr hgArr hgV1 hgV3 hgU hgDown hgInvV hU3prop hStar23 hU2ne_b with ⟨hDtgt, hDov, hD3⟩
    have hModStep := h4rc_part1_mod_step_1 hO1 hO2 hO3 hO1' hO3' hRef1 hRef3 h3U h10 h20 hg0 h1Arr h2Arr h3Arr hgV1 hgDown hgArr hVp2iff hU3prop hSkySurj1 hSkySurj2 hU2ne_b hDtgt
    have hModSrcStep : ∀ a b pt1, pt1 ∈ opCompModDsrcV2 O1' O3' g a b → ∃ q2 q3 : ℂ × ℂ, (q3, pt1.2) ∈ opCompModDtgtV2 O1' O3' g a b ∧
        AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt1.1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) ∧
        (q2, pt1.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 pt1.1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) ∧
        AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) := fun a b pt1 hpt1 => by
      rcases hpt1.2 with ⟨q3, hq3, hMg⟩; have hq3v : (q3, pt1.2) ∈ opCompModDtgtV2 O1' O3' g a b := ⟨hq3, pt1.1, hpt1.1, hMg⟩
      rw [hg0] at hMg; rcases hModStep a b (q3, pt1.2) hq3v with ⟨q2, hD2, hM2q, hF1⟩; exact ⟨q2, q3, hq3v, hMg, hD2, hF1 pt1.1 hMg, hM2q⟩
    have hUnitComp := h4rc_part1_unit_comp (mid := mid) hO1 hO2 hO3 hRef1 hRef3 h1Arr h2Arr hc1.2.2.1 hc2.2.2.1 hgU
    clear hCov1 hSkySurj1 hSkySurj2 hSkySurj3 hStar23 hU2ne_b hU3prop hVp2iff h1OY h3OY h1P h1U h3U hFrom1V hFrom1f hFrom1US hTo3V hTo3Tgt hTo3Inv hTo3US hV1 hV3 hSq1' hSq3' hBf1' hBf3' hGerm1 hGerm3
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 => f1ZProd 0 0 (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let c3 : OpPhysicalComparison (Fin m) (Fin n) := ⟨g, c2.spin * c1.spin, k3, T3, F3⟩
    rcases hHelper.1 hO1 hO2 hO3 hO1' hO3' hRef1 hRef3 h1PhiOp h1COp h3P h3PhiOp h3COp hc1 hc2 hgArr hgInvV hDtgt hDov hD3 with ⟨hk3Sh, hT3C2, hT3C3⟩
    have ⟨_, _, _, _, hP1g, _⟩ := hM1g; have ⟨_, _, _, _, hP2g, _⟩ := hM2g
    have hMod4 := hHelper.2.1 hO1 hO2 hO3 hRef1 hRef3 (fun a => h1ModAct 0 a) (fun b => h3ModAct 0 b) h10 h20 hg0 hc1 hc2 hP1g hP2g hDtgt hModStep hModSrcStep
    have hMod5 := hHelper.2.2.1 hO1 hO2 hO3 hO1' hO3' hRef3 (fun a1 a2 => h1TauMod 0 a1 a2) (fun b => h3ModAct 0 b) (fun b1 b2 => h3TauMod 0 b1 b2) h10 h20 hg0 hgArr hc1 hc2 hM1g hM2g hDtgt hDov hModStep
    have hSlit3 := hHelper.2.2.2 hO1 hO2 hO3 hO1' hO3' hRef1 hRef3 h10 h20 hg0 hc1 hc2 hP1g hP2g hSame1 hSame3 hi1 hi3 (hFl1' 0) (hFl3' 0) (fun a b Ws Wt hPr d v hv => ((hMod4 a b).1 Ws Wt hPr).2.2.2 d v hv) hModStep hUnitComp
    have hFl1C : C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 := by rw [hFl1' 0, (h4rc_ref_cone hRef1).2.1]; exact hFl1
    have hFl3C : C3'.flat 0 ((false, false), false) f1CalibratedConePt = O3'.coneFrame 0 := by rw [hFl3' 0, (h4rc_ref_cone hRef3).2.1]; exact hFl3
    have hM3g := h4rc_gluing_of_comp hGluing C1' C3' hg0 hO1' hO3' hgArr hgSrc0 (fun a b z k hk => by rw [hg0] at hk ⊢; exact hgTgt0 a b z k hk) hk3Sh hT3C2
      (fun a _ W hWo hWs => by rw [hStd1']; exact hStd1 (old1 a) (hx1 a) W hWo (hWs.trans (hSame1.1 a).2)) (fun b _ W hWo hWs => by rw [hStd3']; exact hStd3 (old3 b) (hx3 b) W hWo (hWs.trans (hSame3.1 b).2))
      (fun _ _ h => h) (fun _ _ h => h) hFl1C hFl3C
    rcases hM3g with ⟨cov3, _, _, hCov3g, _⟩; rcases hc1.2.2.2.2.2.2.2.2.2.1 with ⟨hF1, hF1ev⟩; rcases hc2.2.2.2.2.2.2.2.2.2.1 with ⟨hF2, hF2ev⟩
    have hF3 : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ x in 𝓝 (0 : MPt), O1'.coneFrame x ≠ 0 ∧ O3'.coneFrame (g.base x) ≠ 0 ∧ f1IsConeLocalSystemIso (O3'.coneLocSys (g.base x)) (O1'.coneLocSys x) (hF x) ∧ hF x ((false, false), false) f1CalibratedConePt * O1'.coneFrame x = O3'.coneFrame (g.base x) := by
      refine ⟨fun x I z => hF2 (c1.affHom.base x) I z * hF1 x I z, ?_⟩
      filter_upwards [hF1ev, (h1Arr.1.continuousAt.tendsto.mono_right (by rw [h10])).eventually hF2ev] with x hx1 hx2
      rw [hgB, (h4rc_ref_cone hRef1).1, (h4rc_ref_cone hRef1).2.1, (h4rc_ref_cone hRef3).1, (h4rc_ref_cone hRef3).2.1]
      exact ⟨hx1.1, hx2.2.1, ⟨fun I z hz => let ⟨r1, hr1, h1⟩ := hx1.2.2.1.1 I z hz; let ⟨r2, hr2, h2⟩ := hx2.2.2.1.1 I z hz; ⟨min r1 r2, lt_min hr1 hr2, fun w hw hd => by dsimp only; rw [h2 w hw (lt_of_lt_of_le hd (min_le_right _ _)), h1 w hw (lt_of_lt_of_le hd (min_le_left _ _))]⟩,
        fun I z hz => mul_ne_zero (hx2.2.2.1.2.1 I z hz) (hx1.2.2.1.2.1 I z hz), fun I J z hz => by dsimp only; rw [mul_assoc, hx1.2.2.1.2.2 I J z hz, ← mul_assoc, hx2.2.2.1.2.2 I J z hz, mul_assoc]; rfl⟩, by rw [mul_assoc, hx1.2.2.2, hx2.2.2.2]; rfl⟩
    exact ⟨m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3, γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, hg0,
      hO1', hO3', hRef1, hRef3, hFrom1B, hFrom1C, ⟨h_to1, hTo1B, hTo1C, hG1⟩, hTo3B, hTo3C, ⟨h_from3, hFrom3B, hFrom3C, hG3⟩,
      hSame1, hSame3, hFl1C, hFl3C, hgB, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ⟨hgGerm, rfl⟩,
      ⟨hgArr, by change OpIsLocallyStandardModuleAtV2 O3' (g.base 0); rw [hg0]; exact h4rc_mod0 hO3', hgSrc0, fun ab1 ab2 z b hb => ⟨by dsimp only [c3] at hb ⊢; rw [hg0] at hb ⊢; exact hgTgt0 ab1 ab2 z b hb, fun t ht => by dsimp only [c3] at hb ⊢; rw [hg0] at hb ⊢; exact (h4rc_ph hO3' ab1 ab2 z t ht).1 b hb⟩, hk3Sh, hT3C2, hT3C3, hMod4, hMod5, hF3, ⟨cov3, hCov3g, fun R _ => hSlit3 R⟩⟩, hSlit3⟩
  · -- (2a) Associativity up to OpPhysicalHomEquivV2
    intro Lam ι₁ ι₂ ι₃ ι₄ α₁ α₄ _ _ O1 O2 O3 O4 rho1 rho2 rho3 rho E1 E2 E3 E phi1 psi1 phi2 psi2 phi3 psi3 phi psi c1 c2 c3 cL cR r1 r4 C1 C4L C4R
    dsimp only
    intro hO1 hO2 hO3 hO4 hLoc4 hStd4 hC4eq h1 h10 h2 h20 h3 hcL hcR hEqL hEqR
    exact (hFaith.1 C1 C4L C4R hO1 hO4 hLoc4 hStd4 hC4eq hcL hcR).mpr
      ⟨h4rc_affGerm_trans (h4rc_cal hO1) (h4rc_cal hO4) (h4rc_compAff_respects (h4rc_cal hO3) (h4rc_compAff_respects (h4rc_cal hO2) (h4rc_arr_f h1).1 (h4rc_arr_f h2).1) (h4rc_arr_f h3).1) (h4rc_arr_unitNe hcR.1) hEqL.1
        (h4rc_affGerm_trans (h4rc_cal hO1) (h4rc_cal hO4) (h4rc_compAff_respects (h4rc_cal hO2) (h4rc_arr_f h1).1 (h4rc_compAff_respects (h4rc_cal hO3) (h4rc_arr_f h2).1 (h4rc_arr_f h3).1)) (h4rc_arr_unitNe hcR.1) (h4rc_compAff_assoc_germ (h4rc_cal hO1) (h4rc_cal hO2) (h4rc_cal hO3) (h4rc_cal hO4) h1 h10 h2 h20 h3) (h4rc_affGerm_symm (h4rc_cal hO1) (h4rc_compAff_unit_ne (h4rc_arr_unitNe h1) (h4rc_compAff_unit_ne (h4rc_arr_unitNe h2) (h4rc_arr_unitNe h3))) hEqR.1)),
       by rw [hEqL.2, hEqR.2, mul_assoc]⟩
  · -- (2b) Left unit law up to OpPhysicalHomEquivV2
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c cL rs rt Cs Ct CtL
    dsimp only
    intro hO1 hO2 hLoc2 hStd2 hCeq hc hcL hEq
    have hb : c.affHom.base 0 = cL.affHom.base 0 := hEq.1.1.self_of_nhds.symm
    exact (hFaith.1 Cs CtL Ct hO1 hO2 (hb ▸ hLoc2) (h4rc_atlas_std_of_eq hb (hCeq hb) hStd2) (h4rc_atlas_eq_symm hCeq) hcL hc).mpr
      ⟨h4rc_affGerm_trans (h4rc_cal hO1) (h4rc_cal hO2) (h4rc_compAff_respects (h4rc_cal hO2) (h4rc_arr_f hc.1).1 fun _ _ _ _ h => h) (h4rc_arr_unitNe hc.1) hEq.1 (h4rc_compAff_idR_germ (h4rc_cal hO1) (h4rc_cal hO2) hc.1), by rw [hEq.2, one_mul]⟩
  · -- (2c) Right unit law up to OpPhysicalHomEquivV2
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c cR rs rt Cs Ct CtR
    dsimp only
    intro hO1 hO2 hLoc2 hStd2 hCeq hc hcR hEq
    have hb : c.affHom.base 0 = cR.affHom.base 0 := hEq.1.1.self_of_nhds.symm
    exact (hFaith.1 Cs CtR Ct hO1 hO2 (hb ▸ hLoc2) (h4rc_atlas_std_of_eq hb (hCeq hb) hStd2) (h4rc_atlas_eq_symm hCeq) hcR hc).mpr
      ⟨h4rc_affGerm_trans (h4rc_cal hO1) (h4rc_cal hO2) (h4rc_compAff_respects (h4rc_cal hO1) (fun _ _ _ _ h => h) (h4rc_arr_f hc.1).1) (h4rc_arr_unitNe hc.1) hEq.1 (h4rc_compAff_idL_germ (h4rc_cal hO1) (h4rc_cal hO2) hc.1), by rw [hEq.2, mul_one]⟩
  · -- (3) Saturated finite-refinement rooted identity comparison and central-spin distinction.
    intro Lam ι α _ _ O rho E phi psi r0 C0 hO hArr hStd0 hr0 hFl0
    rcases hAsmId.2 Lam ι O rho E phi psi hO hArr with ⟨n, R, ref, hR, hRef, hId1, hIdC, hNeq, hSlitAll⟩
    rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) C0 0 R ref (fun a q => ((q 0, q 1), 1) ∈ R.modDom 0 a) (h4rc_at hO) hRef (h4rc_refinement_near_zero hRef) (h4rc_mod0 hO) (h4rc_mod0 hR) (fun a => hR.1.1 a) (fun a q hq => ⟨hq, hr0 (ref a) q ((h4rc_ref_cone hRef).2.2.1 a hq)⟩) with ⟨γ, fγ, CR, oldR, _, hxR, hVR, _, hStdR', hFlR', _, hSqR', hBfR', _, _, hGermR⟩
    have hSameR : h4SameOriginalRootSliceV1 C0 CR oldR := ⟨fun a => ⟨hxR a, by rw [hVR a]; exact Set.inter_subset_left⟩, hStdR', hSqR', hBfR', fun a s hs p hp => ⟨hxR a, ⟨(hVR a ▸ hp.1).1, hp.2⟩, hGermR a s hs p hp⟩⟩
    have hStdR : h4RootSliceStandardAtV1 CR := fun a _ W hWo hWs => by rw [hStdR']; exact hStd0 (oldR a) (hxR a) W hWo (hWs.trans (hSameR.1 a).2)
    have hFlR : CR.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 := by rw [hFlR' 0, (h4rc_ref_cone hRef).2.1]; exact hFl0
    rcases h4rc_gluing_of_comp hGluing CR CR rfl hR hR hId1.1 hId1.2.2.1 (fun a b z j hj => (hId1.2.2.2.1 a b z j hj).1) hId1.2.2.2.2.1 hId1.2.2.2.2.2.1 hStdR hStdR (fun _ _ h => h) (fun _ _ h => h) hFlR hFlR with ⟨covR, _, _, hCovR, _⟩
    rcases hId1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hF1, hF1ev, _, _⟩
    rcases hIdC with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hFC, hFCev, _, _⟩
    exact ⟨n, R, ref, γ, fγ, CR, oldR, hR, hRef, hSameR, hFlR,
      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨hF1, hF1ev⟩, ⟨covR, hCovR, fun W _ => hSlitAll CR 1 W⟩⟩,
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨hFC, hFCev⟩, ⟨covR, hCovR, fun W _ => hSlitAll CR FullSpinGroup.central W⟩⟩,
      FullSpinGroup.central_ne_one, hNeq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
