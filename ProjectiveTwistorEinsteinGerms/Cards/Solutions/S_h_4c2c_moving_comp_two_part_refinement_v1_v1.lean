module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_arrow_v1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of S2 Helper H3c (`T_h_4c2c_moving_comp_two_part_refinement_v1`)

Combines `T_h_4c2c_moving_comp_two_part_cover_v1` (`h3a`) and
`T_h_4c2c_moving_comp_two_part_arrow_v1` (`h3b`) with phase-domain (`opCompDtgt`, `opCompDov`,
`opCompD3`), moving module-domain (`opCompModDtgtV2`), and contact-unit factorizations at
moving `(0, x2, x3)` across all `Lam : ℂ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private lemma h3c_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) :=
  hO.2.2.2.2.1 i

private lemma h3c_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h3c_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h3c_cal hO).1.1

private lemma h3c_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY :=
  (h3c_cal hO).1.2.1.1

private lemma h3c_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hM, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1; hM 0 (mem_of_mem_nhds hWn)

private lemma h3c_loc_mod {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x :=
  let ⟨_, hWn, _, _, hAt⟩ := hLoc; (hAt x (mem_of_mem_nhds hWn)).2.2

private lemma h3c_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h3c_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} {j : ι}
    (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h3c_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h3c_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3c_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h3c_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt}
    {phi1 : ι → ι → P9Pt → P9Pt} {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {phi2 : κ → κ → P9Pt → P9Pt} (hAt1 : IsHoloAtlas 5 U1 O1 phi1)
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    {p p' : ι × P9Pt} {q q' : κ × P9Pt} (hp : AtlasSame O1 phi1 p p')
    (hq : AtlasSame O2 phi2 q q') (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h3c_same_trans hAt1 (h3c_same_symm hAt1 hp) hpp0, hp0V, h3c_same_trans hAt2 hfp0q hq⟩

private lemma h3c_mapsTo_eval {ι κ : Type} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  h3c_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h3c_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ} (hAt : IsHoloAtlas 5 U O phi)
    (hLB : IsHoloLineBundle U O phi c) {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma h3c_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_cancel_left₀ (y 2) ht | 3 => mul_div_cancel_left₀ (y 3) ht | 4 => rfl

private lemma h3c_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun | 0 => rfl | 1 => mul_assoc c t (y 2) | 2 => mul_assoc c t (y 3))

private lemma h3c_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_mul_left (q.2 1) (q.2 0) hc | 3 => mul_div_mul_left (q.2 2) (q.2 0) hc | 4 => rfl

private lemma h3c_opPhase_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  simp only [opCompPhaseMap, h3c_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)) c (q.2 0),
    h3c_c2p_smul]

private lemma h3c_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
   else Or.inr ⟨he, h1 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
   else Or.inr ⟨he, h2 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩⟩

private lemma h3c_alg_phase_comm {u1 u2 c1 c2 q : ℂ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (h : u2 * c1 = c2 * u1) : u2 * (c2⁻¹ * q) = c1⁻¹ * (u1 * q) := by
  apply mul_left_cancel₀ hc1; apply mul_left_cancel₀ hc2
  calc c2 * (c1 * (u2 * (c2⁻¹ * q))) = (c2 * c2⁻¹) * (u2 * c1) * q := by ring
    _ = c2 * u1 * q := by rw [mul_inv_cancel₀ hc2, one_mul, h]
    _ = c2 * (c1 * (c1⁻¹ * (u1 * q))) := by rw [← mul_assoc c1, mul_inv_cancel₀ hc1, one_mul]; ring

private lemma h3c_compAff_unit_eval {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hM23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 →
      AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q))
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
      AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y =
        C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y)
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
      AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
      AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w =
        C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w)
    {i : ι₁} {j : ι₂} {k : ι₃} {y : P9Pt} (hy1 : y ∈ h12.Vsrc i) (hV1 : y ∈ C1.U i)
    (hj : AtlasInChart C2.O (h12.f (i, y)) j)
    (hw : atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j)
    (hk : AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k) :
    let w := atlasCoord C2.phi (h12.f (i, y)) j
    let h13 := h4CompAffHom C2 h12 h23
    y ∈ h13.Vsrc i ∧ AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, w)) ∧
    h13.unit i k y = h23.unit j k w * h12.unit i j y := by
  intro w h13
  have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧
      atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' := ⟨j, hj, hw⟩
  set j' := hex.choose; set w' := atlasCoord C2.phi (h12.f (i, y)) j'
  have hSW := h3c_same_trans hC2.1.1 (h3c_same_symm hC2.1.1 (h3c_in_same_coord hj))
    (h3c_in_same_coord hex.choose_spec.1)
  have hSF := hM23 (j', w') (j, w) hex.choose_spec.2 hw (h3c_same_symm hC2.1.1 hSW)
  have hk' : AtlasInChart C3.O (h23.f (j', w')) k :=
    (h3c_same_trans hC3.1.1 hSF (h3c_in_same_coord hk)).1
  have h1 := hCoc12 i i j j' y y hy1 hy1 (h3c_same_refl hC1.1.1 hV1) hj hex.choose_spec.1
  rw [hC1.1.2.1.1.2.1 i y hV1, mul_one] at h1
  have h2 := hCoc23 j j' k k w w' hw hex.choose_spec.2 hSW hk hk'
  have hwkU := (h3c_in_mem hC3.1.1 hk).2
  rw [hC3.1.2.1.1.2.1 k _ hwkU, one_mul] at h2
  refine ⟨⟨hy1, hex⟩, by dsimp only [h13, h4CompAffHom]; rw [dite_eq_left hex]; exact hSF, ?_⟩
  simp only [h13, h4CompAffHom, dite_eq_left hex]
  change h23.unit j' k w' * h12.unit i j' y = _; rw [h1, ← mul_assoc, h2]

private lemma h3c_comp_phase_comm {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt} (hq : q ∈ O2.OOp j1 j2)
    (hy1 : f1PhaseToContact q ∈ h.Vtgt j1)
    (hy2 : O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2)
    (hi1 : AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1)
    (hi2 : AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hV1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hV2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2) :
    opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
      f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) := by
  have hAt1 := h3c_at hO1; have hAt2 := h3c_at hO2
  have hLB1 := h3c_lb hO1; have hLB2 := h3c_lb hO2
  let y1' := f1PhaseToContact q
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 y1')) i2
  have hO12 := (h3c_oop hO2 j1 j2).1 hq
  have hq0 : q.2 0 ≠ 0 := (h3c_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq)
  have hS12 := h3c_same_trans hAt1 (h3c_same_symm hAt1 (h3c_in_same_coord hi1))
    (h3c_same_trans hAt1
      (hArr.2.2.2.2.2.2.2.1.1 (j1, y1') (j2, O2.phiY j1 j2 y1') hy1 hy2 ⟨hO12, rfl⟩)
      (h3c_in_same_coord hi2))
  have hF1 := h3c_mapsTo_eval hAt2 hArr.2.2.2.2.2.2.1.1 hV1
    (hArr.2.2.2.2.2.2.2.2.2.1 _ _
      ⟨(j1, y1'), h3c_same_refl hAt2 ((hAt2.2.1 j1 j2).2 hO12), hy1, h3c_in_same_coord hi1⟩)
  have hF2 := h3c_mapsTo_eval hAt2 hArr.2.2.2.2.2.2.1.1 hV2
    (hArr.2.2.2.2.2.2.2.2.2.1 _ _
      ⟨(j2, O2.phiY j1 j2 y1'), h3c_same_refl hAt2 ((hAt2.2.1 j2 j1).2 (hAt2.2.2.2.2.1 j1 j2 hO12)),
        hy2, h3c_in_same_coord hi2⟩)
  have hCoc := (hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hV1 hV2 hS12 hF1.1 hF2.1).1
  dsimp only [opToCalibratedAffine] at hCoc hF1
  rw [show atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' from hF1.2] at hCoc
  have hRec1 := h3c_recovers (O2.phiY j1 j2 y1')
    (mul_ne_zero (inv_ne_zero (h3c_c_ne hAt2 hLB2 hO12)) hq0)
  have hRec2 := h3c_recovers y1
    (mul_ne_zero (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 hV1 hF1.1).1 hq0)
  dsimp only [opCompPhaseMap, f1ContactSymplect]; rw [hRec1, hRec2]
  change f1ContactToPhase y2 (h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0)) =
    f1ContactToPhase (O1.phiY i1 i2 y1) ((O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0))
  rw [hS12.2]; congr 1
  exact h3c_alg_phase_comm (h3c_c_ne hAt1 hLB1 hS12.1) (h3c_c_ne hAt2 hLB2 hO12) hCoc

private lemma h3c_dtgt_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    {q : F1PhasePt} (hq : q ∈ opCompDtgt O1 O2 h i j) {c : ℂ} (hc : c ≠ 0) :
    (q.1, c • q.2) ∈ opCompDtgt O1 O2 h i j :=
  ⟨(hO2.1.1 j).2 q hq.1 c hc, by rw [h3c_p2c_smul hc]; exact hq.2.1,
   by rw [h3c_p2c_smul hc]; exact hq.2.2.1,
   by rw [h3c_opPhase_smul _ _ _ _ hc]; exact (hO1.1.1 i).2 _ hq.2.2.2 c hc⟩

private lemma h3c_dov_mapsTo_dtgt {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (h : CalibratedAffineHom ι κ)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt} (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2) :
    f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ opCompDtgt O1 O2 h i2 j2 := by
  have hRec : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
      O2.phiY j1 j2 (f1PhaseToContact q) :=
    h3c_recovers _ (mul_ne_zero (inv_ne_zero (h3c_c_ne (h3c_at hO2) (h3c_lb hO2)
      ((h3c_oop hO2 j1 j2).1 hq.1))) ((h3c_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1)))
  exact ⟨(hO2.1.2.1 j2 j1).2.2 ((h3c_oop hO2 j1 j2).2 hq.1),
    by rw [hRec]; exact hq.2.2.1, by rw [hRec]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩

private lemma h3c_d3_sub_dov {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i1 i2 i3 : ι} {j1 j2 j3 : κ} {q : F1PhasePt}
    (hq : q ∈ opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3)
    (hV1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hV2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hV3 : atlasCoord O1.phiY (h.fInv (j3, O2.phiY j1 j3 (f1PhaseToContact q))) i3 ∈ h.Vsrc i3) :
    q ∈ opCompDov O1 O2 h i1 i2 j1 j2 ∧ q ∈ opCompDov O1 O2 h i1 i3 j1 j3 :=
  ⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
    (hO1.1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2,
    by rw [h3c_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1)
         hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hV1 hV2]
       exact (hO1.1.2.1 i2 i3).2.2 (hO1.2.2.2.2.2.2.1 i1 i2 i3 hq.2.2.2.2.2.2.2)⟩,
   ⟨(hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.1,
    (hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2,
    by rw [h3c_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1)
         hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1 hV1 hV3]
       exact (hO1.1.2.1 i3 i1).2.2 ((h3c_oop hO1 i1 i3).2
         ((hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2))⟩⟩

private lemma h3c_comp_sky_surj {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {rho2 rho3 : ℝ} {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2_pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 h1.base))
    (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hLoc3 : h4HasLocalSkyModuleDataV1 O3 (h2.base 0))
    (h1Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1)
    (h1Src0 : ∀ ab1 ab2 z i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h1.Vsrc i)
    (h1SkySurj : ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo O1.OY O1.phiY (h4ReindexPointV1 O2 h1.base).OY (h4ReindexPointV1 O2 h1.base).phiY
        h1.Vsrc h1.f (O1.Q 0 a1 b1 z1) ((h4ReindexPointV1 O2 h1.base).Q 0 ab1 ab2 z))
    (h2Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) (opToCalibratedAffine O3)
      rho3 E3 phi3 psi3 h2 s2)
    (h2SrcCov : h4c2c_chartsCoverSky (h4ReindexPointV1 O2 h1.base) 0 id h2.Vsrc)
    (h2SkySurj : ∀ ab1 ab2 z, ∃ a2 b2 z2,
      AtlasMapsTo (h4ReindexPointV1 O2 h1.base).OY (h4ReindexPointV1 O2 h1.base).phiY
        O3.OY O3.phiY h2.Vsrc h2.f
        ((h4ReindexPointV1 O2 h1.base).Q 0 a2 b2 z2) (O3.Q (h2.base 0) ab1 ab2 z)) :
    let O2_pb := h4ReindexPointV1 O2 h1.base
    let h1_pb : CalibratedAffineHom ι₁ ι₂ := { h1 with base := id }
    let h_comp := h4CompAffHom (opToCalibratedAffine O2_pb) h1_pb h2
    ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h_comp.Vsrc h_comp.f
        (O1.Q 0 a1 b1 z1) (O3.Q (h2.base 0) ab1 ab2 z) := by
  intro O2_pb h1_pb h_comp ab1 ab2 z
  have hC1 := h3c_cal hO1; have hC2 := h3c_cal hO2_pb
  have hAt1 := h3c_at hO1; have hAt2 := h3c_at hO2_pb; have hAt3 := h3c_at hO3
  have hMod1 := h3c_mod0 hO1
  rcases hLoc3 with ⟨Wloc, hWlocN, _, _, hLocAt⟩
  have hSky3 := (hLocAt (h2.base 0) (mem_of_mem_nhds hWlocN)).1
  have hMod3 := (hLocAt (h2.base 0) (mem_of_mem_nhds hWlocN)).2.2
  rcases h2SkySurj ab1 ab2 z with ⟨a2, b2, z2, hM2'⟩
  rcases h2SrcCov a2 b2 z2 with ⟨j, h2n1, h2n2, hj, hjV⟩
  dsimp only [id] at h2n1 h2n2 hj hjV
  rcases h1SkySurj (O2_pb.modPatch j).1 (O2_pb.modPatch j).2
      (p1p1Coord (a2, b2) (O2_pb.modPatch j) z2) with ⟨a1, b1, z1, hM1'⟩
  rcases hMod1.2.2.2.1 a1 b1 z1 with ⟨i, h1n1, h1n2, hi⟩
  rcases hMod3.2.2.2.1 ab1 ab2 z with ⟨k, h3n1, h3n2, hk⟩
  have hQ1 := hC1.1.2.2.2.self_of_nhds.1 _ _ z1 _ _ _
    (h3c_p1p1Same_coord (σ := (a1, b1)) (τ := O1.modPatch i) h1n1 h1n2)
  have hQ2 := hC2.1.2.2.2.self_of_nhds.1 _ _ z2 _ _ _
    (h3c_p1p1Same_coord (σ := (a2, b2)) (τ := O2_pb.modPatch j) h2n1 h2n2)
  have hQ3 := hSky3.1 _ _ z _ _ _
    (h3c_p1p1Same_coord (σ := (ab1, ab2)) (τ := O3.modPatch k) h3n1 h3n2)
  have hEv1 := h3c_mapsTo_eval hAt2 h1Arr.2.2.2.2.2.2.1.1 (h1Src0 _ _ _ i hi)
    (h3c_mapsTo_congr hAt1 hAt2 (h3c_same_trans hAt1 hQ1 (h3c_in_same_coord hi))
      (h3c_in_same_coord hj) hM1')
  have hEv2 := h3c_mapsTo_eval hAt3 h2Arr.2.2.2.2.2.2.1.1 hjV
    (h3c_mapsTo_congr hAt2 hAt3 (h3c_same_trans hAt2 hQ2 (h3c_in_same_coord hj))
      (h3c_same_trans hAt3 hQ3 (h3c_in_same_coord hk)) hM2')
  have hEv1c : atlasCoord (opToCalibratedAffine O2_pb).phi
      (h1_pb.f (i, atlasCoord O1.phiY
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (p1p1Coord (a1, b1) (O1.modPatch i) z1)) i)) j =
      atlasCoord O2_pb.phiY
        (O2_pb.Q 0 (O2_pb.modPatch j).1 (O2_pb.modPatch j).2 (p1p1Coord (a2, b2) (O2_pb.modPatch j) z2)) j :=
    hEv1.2
  have hCe := h3c_compAff_unit_eval (C2 := opToCalibratedAffine O2_pb) (h12 := h1_pb) (h23 := h2)
    hC1 hC2 (h3c_cal hO3) h2Arr.2.2.2.2.2.2.1.1
    (fun i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1 hj2 =>
      (h1Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1 hj2).1)
    (fun j1 j2 k1 k2 w1 w2 hw1 hw2 hS hk1 hk2 =>
      (h2Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 k1 k2 w1 w2 hw1 hw2 hS hk1 hk2).1)
    (h1Src0 _ _ _ i hi) ((h1Arr.2.2.2.2.1.1 i).2 (h1Src0 _ _ _ i hi)) (j := j) hEv1.1
    (by rw [hEv1c]; exact hjV) (by rw [hEv1c]; exact hEv2.1)
  exact ⟨a1, b1, z1, ⟨(i, _), h3c_same_trans hAt1 hQ1 (h3c_in_same_coord hi), hCe.1,
    h3c_same_trans hAt3 hCe.2.1 (by
      rw [hEv1c]
      exact h3c_same_trans hAt3 hEv2 (h3c_same_symm hAt3 (h3c_same_trans hAt3 hQ3 (h3c_in_same_coord hk))))⟩⟩

private lemma h3c_star_domains {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n n_tgt : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {U3 : Fin n → Set P9Pt} {Vp2 : ι₂ → Set P9Pt}
    {rho2 rho3 : ℝ} {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {g : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2_pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 h1.base))
    (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h3U : O3'.UY = U3) (h3Phi : ∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b))
    (h1Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) (opToCalibratedAffine O3)
      rho3 E3 phi3 psi3 h2 s2)
    (hgArr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s2)
    (hgV1 : ∀ a, g.Vsrc a ⊆
      (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).Vsrc (p1 a))
    (hgV3 : ∀ b, g.Vtgt b ⊆ U3 b)
    (hgZero : ∀ b, ¬ b.val < n_tgt → g.Vtgt b = ∅)
    (hgU : ∀ a b y, g.unit a b y =
      (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).unit
        (p1 a) (p3 b) y)
    (hgDown : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q →
      AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY
        (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).Vsrc
        (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).f
        (p1 p.1, p.2) (p3 q.1, q.2))
    (hgInvV : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
      atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a)
    (hU3prop : ∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
      w ∈ O3.UY (p3 b) ∧ w ∈ h2.Vtgt (p3 b) ∧
      w ∈ (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).Vtgt (p3 b) ∧
      AtlasInChart (h4ReindexPointV1 O2 h1.base).OY (h2.fInv (p3 b, w)) (mid b) ∧
      atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b) ∈
        h2.Vsrc (mid b) ∩ h1.Vtgt (mid b) ∧
      atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
      f1ContactToPhase (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b)) 1 ∈
        (h4ReindexPointV1 O2 h1.base).UOp (mid b))
    (hStar23 : ∀ b1 b2 b3, b1.val < n_tgt → b2.val < n_tgt → b3.val < n_tgt →
      (O3'.OY b1 b2).Nonempty → (O3'.OY b1 b3).Nonempty → ∀ w ∈ U3 b1,
      f1ContactToPhase (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b1, w)) (mid b1)) 1 ∈
        (h4ReindexPointV1 O2 h1.base).OOp (mid b1) (mid b2) ∧
      f1ContactToPhase (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b1, w)) (mid b1)) 1 ∈
        (h4ReindexPointV1 O2 h1.base).O3Op (mid b1) (mid b2) (mid b3))
    (hU2ne_b : ∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
      h2.unit (mid b) (p3 b) (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b)) ≠ 0) :
    let O2_pb := h4ReindexPointV1 O2 h1.base
    (∀ a b,
      opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b))
        (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        atlasCoord O1.phiY
          (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)))
          (p1 a) ∈ h1.Vsrc (p1 a))) ∧
    (∀ a1 a2 b1 b2,
      opCompDov O1' O3' g a1 a2 b1 b2 ⊆
        opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
        (opCompDov O1' O3' g a1 a2 b1 b2)
        (opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
        atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2_pb.phiY
          (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
          h2.Vsrc (mid b2))) ∧
    (∀ a1 a2 a3 b1 b2 b3,
      opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆
        opCompD3 O2_pb O3 h2 (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
        (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
        (opCompD3 O1 O2 h1 (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) := by
  intro O2_pb; subst h3U
  set h1_pb : CalibratedAffineHom ι₁ ι₂ := { h1 with base := id }
  have hC1 := h3c_cal hO1; have hC2 := h3c_cal hO2_pb; have hC3 := h3c_cal hO3
  have hAt1 := h3c_at hO1; have hAt2 := h3c_at hO2_pb; have hAt3 := h3c_at hO3
  have hlt_of_vtgt : ∀ {b y}, y ∈ g.Vtgt b → b.val < n_tgt := fun {b y} hy => by
    by_contra hn; rw [hgZero b hn] at hy; exact hy
  have hDtgt : ∀ a b,
      opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b))
        (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        atlasCoord O1.phiY
          (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)))
          (p1 a) ∈ h1.Vsrc (p1 a)) := fun a b => by
    have hFact : ∀ q ∈ opCompDtgt O1' O3' g a b,
        q ∈ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
        f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q) =
          atlasCoord O2_pb.phiY (h2.fInv (p3 b, f1PhaseToContact q)) (mid b) ∧
        AtlasInChart O1.OY
          (h1.fInv (mid b, atlasCoord O2_pb.phiY (h2.fInv (p3 b, f1PhaseToContact q)) (mid b)))
          (p1 a) ∧
        atlasCoord O1.phiY
          (h1.fInv (mid b, atlasCoord O2_pb.phiY (h2.fInv (p3 b, f1PhaseToContact q)) (mid b)))
          (p1 a) = atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a ∧
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q) :=
      fun q hq => by
        have hblt := hlt_of_vtgt hq.2.1; have hwU := hgV3 b hq.2.1
        have hw0 := hU3prop b hblt _ hwU; have hq0 := (h3c_uop hO3' b).1 hq.1
        have hu2 := hU2ne_b b hblt _ hwU
        have hIn2 : opCompPhaseMap O2_pb h2 (mid b) (p3 b) q ∈ O2_pb.UOp (mid b) := by
          dsimp only [opCompPhaseMap]
          rw [← mul_one (h2.unit (mid b) (p3 b) _ * q.2 0), h3c_c2p_smul]
          exact (hO2_pb.1.1 (mid b)).2 _ hw0.2.2.2.2.2.2 _ (mul_ne_zero hu2 hq0)
        have hY2 : f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q) =
            atlasCoord O2_pb.phiY (h2.fInv (p3 b, f1PhaseToContact q)) (mid b) :=
          h3c_recovers _ (mul_ne_zero hu2 hq0)
        have hy1U := hgV1 a (hgInvV a b _ hq.2.1 hq.2.2.1)
        have hM3 := hgDown (a, _) (b, f1PhaseToContact q)
          (hgArr.2.2.2.2.2.2.2.2.2.1 _ _
            ⟨(b, _), h3c_same_refl (h3c_at hO3') hwU, hq.2.1, h3c_in_same_coord hq.2.2.1⟩)
        have hF2 := h3c_mapsTo_eval hAt3 h2Arr.2.2.2.2.2.2.1.1 hw0.2.2.2.2.1.1
          (h2Arr.2.2.2.2.2.2.2.2.2.1 _ _
            ⟨(p3 b, _), h3c_same_refl hAt3 hw0.1, hw0.2.1, h3c_in_same_coord hw0.2.2.2.1⟩)
        have hF1 := h3c_mapsTo_eval hAt2 h1Arr.2.2.2.2.2.2.1.1 hy1U.1 (by
          rcases hM3 with ⟨p0, hpS, hp0V, hf0⟩
          have hf0' : AtlasSame O3.OY O3.phiY
              (h2.f (hp0V.2.choose, atlasCoord O2_pb.phiY (h1.f p0) hp0V.2.choose))
              (p3 b, f1PhaseToContact q) := by
            dsimp only [h4CompAffHom, h1_pb] at hf0; rwa [dite_eq_left hp0V.2] at hf0
          exact ⟨p0, hpS, hp0V.1, h3c_same_trans hAt2 (h3c_in_same_coord hp0V.2.choose_spec.1)
            (h3c_same_trans hAt2 (h3c_same_symm hAt2
              (h3c_mapsTo_eval hAt2 h2Arr.2.2.2.2.2.2.2.1.1 hw0.2.1
                (h2Arr.2.2.2.2.2.2.2.2.1 _ (p3 b, f1PhaseToContact q)
                  ⟨(_, _), h3c_same_refl hAt2 ((h2Arr.2.2.2.2.1.1 _).2 hp0V.2.choose_spec.2),
                    hp0V.2.choose_spec.2, hf0'⟩)))
              (h3c_in_same_coord hw0.2.2.2.1))⟩)
        have hF1c : atlasCoord (opToCalibratedAffine O2_pb).phi
            (h1_pb.f (p1 a, atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a)) (mid b) =
            atlasCoord O2_pb.phiY (h2.fInv (p3 b, f1PhaseToContact q)) (mid b) := hF1.2
        have hInv1 := h3c_mapsTo_eval hAt1 h1Arr.2.2.2.2.2.2.2.1.1 hw0.2.2.2.2.1.2
          (h1Arr.2.2.2.2.2.2.2.2.1 _ _
            ⟨(p1 a, _), h3c_same_refl hAt1 ((h1Arr.2.2.2.2.1.1 _).2 hy1U.1), hy1U.1, hF1⟩)
        have hCe := h3c_compAff_unit_eval (C2 := opToCalibratedAffine O2_pb) (h12 := h1_pb) (h23 := h2)
          hC1 hC2 hC3 h2Arr.2.2.2.2.2.2.1.1
          (fun i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1 hj2 =>
            (h1Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1 hj2).1)
          (fun j1 j2 k1 k2 w1 w2 hw1 hw2 hS hk1 hk2 =>
            (h2Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 k1 k2 w1 w2 hw1 hw2 hS hk1 hk2).1)
          hy1U.1 ((h1Arr.2.2.2.2.1.1 _).2 hy1U.1) hF1.1
          (by rw [hF1c]; exact hw0.2.2.2.2.1.1) (by rw [hF1c]; exact hF2.1)
        refine ⟨⟨(hRef3.1 b).2.2 hq.1, hw0.2.1, hw0.2.2.2.1, hIn2⟩, hY2, hInv1.1, hInv1.2, ?_⟩
        have hInv1c : atlasCoord O1.phiY
            (h1.fInv (mid b, atlasCoord O2_pb.phiY (h2.fInv (p3 b, f1PhaseToContact q)) (mid b)))
            (p1 a) = atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a := hInv1.2
        dsimp only [opCompPhaseMap]
        rw [h3c_recovers _ (mul_ne_zero hu2 hq0), hInv1c, hgU, hCe.2.2, hF1c]; congr 1
        change h2.unit _ _ _ * h1.unit _ _ _ * q.2 0 = h1.unit _ _ _ * (h2.unit _ _ _ * q.2 0)
        rw [mul_assoc, mul_left_comm]
    exact ⟨fun q hq => (hFact q hq).1,
      fun q hq => let h := hFact q hq
        ⟨h.1.2.2.2, by rw [h.2.1]; exact (hU3prop b (hlt_of_vtgt hq.2.1) _ (hgV3 b hq.2.1)).2.2.2.2.1.2,
          by rw [h.2.1]; exact h.2.2.1, by rw [← h.2.2.2.2]; exact (hRef1.1 a).2.2 hq.2.2.2⟩,
      fun q hq => (hFact q hq).2.2.2.2,
      fun q hq => by rw [(hFact q hq).2.1, (hFact q hq).2.2.2.1]
                     exact (hgV1 a (hgInvV a b _ hq.2.1 hq.2.2.1)).1⟩
  have hDov : ∀ a1 a2 b1 b2,
      opCompDov O1' O3' g a1 a2 b1 b2 ⊆
        opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
        (opCompDov O1' O3' g a1 a2 b1 b2)
        (opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
        atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2_pb.phiY
          (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
          h2.Vsrc (mid b2)) := fun a1 a2 b1 b2 => by
    have hSub : ∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
        q ∈ opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
        opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q ∈
          opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2) ∧
        atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2_pb.phiY
          (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
          h2.Vsrc (mid b2) := fun q hq => by
      have hlt1 := hlt_of_vtgt hq.2.1; have hlt2 := hlt_of_vtgt hq.2.2.1
      have hw1 := hgV3 b1 hq.2.1
      have hw2 : O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q) ∈ O3'.UY b2 := by
        rw [← h3Phi b1 b2]; exact hgV3 b2 hq.2.2.1
      have h01 := hU3prop b1 hlt1 _ hw1; have h02 := hU3prop b2 hlt2 _ hw2
      have hq0 := (h3c_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq.1)
      have hu2 := hU2ne_b b1 hlt1 _ hw1
      have hO2op : opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q ∈ O2_pb.OOp (mid b1) (mid b2) := by
        dsimp only [opCompPhaseMap]
        rw [← mul_one (h2.unit (mid b1) (p3 b1) _ * q.2 0), h3c_c2p_smul]
        exact (hO2_pb.1.2.1 _ _).2.1 _
          (hStar23 b1 b2 b2 hlt1 hlt2 hlt2 ⟨_, (h3c_oop hO3' b1 b2).1 hq.1⟩
            ⟨_, (h3c_oop hO3' b1 b2).1 hq.1⟩ _ hw1).1 _ (mul_ne_zero hu2 hq0)
      have hqD1 : q ∈ opCompDtgt O1' O3' g a1 b1 :=
        ⟨(hO3'.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
      have hqD2 : f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q ∈ opCompDtgt O1' O3' g a2 b2 :=
        h3c_dov_mapsTo_dtgt hO3' g hq
      have hSymEq : f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q =
          f1ContactSymplect (O3.phiY (p3 b1) (p3 b2)) (O3.cY (p3 b1) (p3 b2)) q := by
        have hEq := hRef3.2.2.2.2.2.2.1 b1 b2 (f1PhaseToContact q) ((h3c_oop hO3' b1 b2).1 hq.1)
        simp only [f1ContactSymplect, hEq.1, hEq.2.1]
      have hComm2 := h3c_comp_phase_comm hO2_pb hO3 h2Arr ((hRef3.2.1 b1 b2).2 hq.1)
        h01.2.1 h02.2.1 h01.2.2.2.1 h02.2.2.2.1 h01.2.2.2.2.1.1 h02.2.2.2.2.1.1
      rw [← hSymEq] at hComm2
      have hComm2' : opCompPhaseMap O2_pb h2 (mid b2) (p3 b2)
            (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q) =
          f1ContactSymplect (O2.phiY (mid b1) (mid b2)) (O2.cY (mid b1) (mid b2))
            (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q) := hComm2
      have h21 := (hDtgt a1 b1).2.1 hqD1; have h22 := (hDtgt a2 b2).2.1 hqD2
      have hY22 : O2.phiY (mid b1) (mid b2)
            (f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q)) =
          f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b2) (p3 b2)
            (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) := by
        rw [hComm2']
        exact (h3c_recovers (O2.phiY (mid b1) (mid b2)
          (f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q)))
          (mul_ne_zero (inv_ne_zero (h3c_c_ne hAt2 (h3c_lb hO2_pb)
            ((h3c_oop hO2_pb _ _).1 hO2op))) (mul_ne_zero hu2 hq0))).symm
      refine ⟨⟨(hRef3.2.1 b1 b2).2 hq.1, h01.2.1, h02.2.1, h01.2.2.2.1, h02.2.2.2.1, hO2op,
          by rw [← hSymEq]; exact ((hDtgt a2 b2).1 hqD2).2.2.2⟩,
        ⟨hO2op, h21.2.1, by rw [hY22]; exact h22.2.1, h21.2.2.1, by rw [hY22]; exact h22.2.2.1,
          by rw [← (hDtgt a1 b1).2.2.1 q hqD1]; exact (hRef1.2.1 a1 a2).2 hq.2.2.2.2.2.1,
          by rw [← hComm2', ← (hDtgt a2 b2).2.2.1 _ hqD2]; exact (hRef1.1 a2).2.2 hq.2.2.2.2.2.2⟩,
        h01.2.2.2.2.1.1, h02.2.2.2.2.1.1⟩
    exact ⟨fun q hq => (hSub q hq).1, fun q hq => (hSub q hq).2.1, fun q hq => (hSub q hq).2.2⟩
  refine ⟨hDtgt, hDov, fun a1 a2 a3 b1 b2 b3 => ?_⟩
  have hSub : ∀ q ∈ opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3,
      q ∈ opCompD3 O2_pb O3 h2 (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q ∈
        opCompD3 O1 O2 h1 (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3) := fun q hq => by
    have hlt1 := hlt_of_vtgt hq.2.1; have hlt2 := hlt_of_vtgt hq.2.2.1
    have hlt3 := hlt_of_vtgt hq.2.2.2.1
    have hq1213 := h3c_d3_sub_dov hO1' hO3' hgArr hq
      (hgInvV a1 b1 _ hq.2.1 hq.2.2.2.2.1) (hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1)
      (hgInvV a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1)
    have hq12 := hq1213.1; have hq13 := hq1213.2
    have hD12 := hDov a1 a2 b1 b2; have hD13 := hDov a1 a3 b1 b3
    have hw1 := hgV3 b1 hq.2.1
    have hq0 := (h3c_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq12.1)
    have hu2 := hU2ne_b b1 hlt1 _ hw1
    have hO2_3 : opCompPhaseMap O2_pb h2 (mid b1) (p3 b1) q ∈
        O2_pb.O3Op (mid b1) (mid b2) (mid b3) := by
      dsimp only [opCompPhaseMap]
      rw [← mul_one (h2.unit (mid b1) (p3 b1) _ * q.2 0), h3c_c2p_smul]
      exact (hO2_pb.1.2.2.1 _ _ _).2.1 _
        (hStar23 b1 b2 b3 hlt1 hlt2 hlt3 ⟨_, (h3c_oop hO3' b1 b2).1 hq12.1⟩
          ⟨_, (h3c_oop hO3' b1 b3).1 hq13.1⟩ _ hw1).2 _ (mul_ne_zero hu2 hq0)
    have hqD1 : q ∈ opCompDtgt O1' O3' g a1 b1 :=
      ⟨(hO3'.1.2.1 b1 b2).2.2 hq12.1, hq.2.1, hq.2.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hq12.2.2.2.2.2.1⟩
    exact ⟨⟨hRef3.2.2.1 b1 b2 b3 hq.1, (hD12.1 hq12).2.1, (hD12.1 hq12).2.2.1,
        (hD13.1 hq13).2.2.1, (hD12.1 hq12).2.2.2.1, (hD12.1 hq12).2.2.2.2.1,
        (hD13.1 hq13).2.2.2.2.1, hO2_3⟩,
      ⟨hO2_3, (hD12.2.1 hq12).2.1, (hD12.2.1 hq12).2.2.1, (hD13.2.1 hq13).2.2.1,
        (hD12.2.1 hq12).2.2.2.1, (hD12.2.1 hq12).2.2.2.2.1, (hD13.2.1 hq13).2.2.2.2.1,
        by rw [← (hDtgt a1 b1).2.2.1 q hqD1]; exact hRef1.2.2.1 a1 a2 a3 hq.2.2.2.2.2.2.2⟩⟩
  exact ⟨fun q hq => (hSub q hq).1, fun q hq => (hSub q hq).2⟩

private lemma h3c_mod_step {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n n_tgt : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {U3 : Fin n → Set P9Pt} {Vp2 : ι₂ → Set P9Pt}
    {rho2 rho3 : ℝ} {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {g : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO2_pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 h1.base))
    (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hLoc3 : h4HasLocalSkyModuleDataV1 O3 (h2.base 0))
    (hLoc3' : h4HasLocalSkyModuleDataV1 O3' (h2.base 0))
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (hRef3Near : h4IsOpRefinementNear O3 O3' p3 (h2.base 0))
    (h3U : O3'.UY = U3) (hgB : g.base = h2.base)
    (h1Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) (opToCalibratedAffine O3)
      rho3 E3 phi3 psi3 h2 s2)
    (hCompArr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3
      (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2) s2)
    (hgV1 : ∀ a, g.Vsrc a ⊆
      (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).Vsrc (p1 a))
    (hgZero : ∀ b, ¬ b.val < n_tgt → g.Vtgt b = ∅)
    (hgDown : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q →
      AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY
        (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).Vsrc
        (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).f
        (p1 p.1, p.2) (p3 q.1, q.2))
    (hgArr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s2)
    (hVp2iff : ∀ j s t z,
      AtlasInChart (h4ReindexPointV1 O2 h1.base).OY ((h4ReindexPointV1 O2 h1.base).Q 0 s t z) j →
      (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY ((h4ReindexPointV1 O2 h1.base).Q 0 s t z) j ∈ Vp2 j ↔
        ((s ≠ ((h4ReindexPointV1 O2 h1.base).modPatch j).1 → z.1 ≠ 0) ∧
          (t ≠ ((h4ReindexPointV1 O2 h1.base).modPatch j).2 → z.2 ≠ 0))))
    (hU3prop : ∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
      w ∈ O3.UY (p3 b) ∧ w ∈ h2.Vtgt (p3 b) ∧
      w ∈ (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).Vtgt (p3 b) ∧
      AtlasInChart (h4ReindexPointV1 O2 h1.base).OY (h2.fInv (p3 b, w)) (mid b) ∧
      atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b) ∈
        h2.Vsrc (mid b) ∩ h1.Vtgt (mid b) ∧
      atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
      f1ContactToPhase (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b)) 1 ∈
        (h4ReindexPointV1 O2 h1.base).UOp (mid b))
    (h1SkySurj : ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo O1.OY O1.phiY (h4ReindexPointV1 O2 h1.base).OY (h4ReindexPointV1 O2 h1.base).phiY
        h1.Vsrc h1.f (O1.Q 0 a1 b1 z1) ((h4ReindexPointV1 O2 h1.base).Q 0 ab1 ab2 z))
    (h2SkySurj : ∀ ab1 ab2 z, ∃ a2 b2 z2,
      AtlasMapsTo (h4ReindexPointV1 O2 h1.base).OY (h4ReindexPointV1 O2 h1.base).phiY
        O3.OY O3.phiY h2.Vsrc h2.f
        ((h4ReindexPointV1 O2 h1.base).Q 0 a2 b2 z2) (O3.Q (h2.base 0) ab1 ab2 z))
    (hU2ne_b : ∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
      h2.unit (mid b) (p3 b) (atlasCoord (h4ReindexPointV1 O2 h1.base).phiY (h2.fInv (p3 b, w)) (mid b)) ≠ 0)
    (hDtgt : ∀ a b,
      opCompDtgt O1' O3' g a b ⊆
        opCompDtgt (h4ReindexPointV1 O2 h1.base) O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap (h4ReindexPointV1 O2 h1.base) h2 (mid b) (p3 b))
        (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 h1 (p1 a) (mid b)
            (opCompPhaseMap (h4ReindexPointV1 O2 h1.base) h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        atlasCoord O1.phiY
          (h1.fInv (mid b, f1PhaseToContact
            (opCompPhaseMap (h4ReindexPointV1 O2 h1.base) h2 (mid b) (p3 b) q)))
          (p1 a) ∈ h1.Vsrc (p1 a))) :
    let O2_pb := h4ReindexPointV1 O2 h1.base
    let x3 := h2.base 0
    ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b →
      ∃ q2 : ℂ × ℂ,
        (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 h1 (p1 a) (mid b) ∩
          opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
        AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
          (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
        ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
            (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
            (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
          AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
            (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) := by
  intro O2_pb x3; subst h3U; intro a b pt3 hpt3
  have hC2 := h3c_cal hO2_pb
  have hAt1 := h3c_at hO1; have hAt2 := h3c_at hO2_pb; have hAt3 := h3c_at hO3
  have hMod2 := h3c_mod0 hO2_pb; have hMod3 := h3c_loc_mod hLoc3; have hMod3' := h3c_loc_mod hLoc3'
  set h1_pb : CalibratedAffineHom ι₁ ι₂ := { h1 with base := id }
  set h3 := h4CompAffHom (opToCalibratedAffine O2_pb) h1_pb h2
  have hg0 : g.base 0 = x3 := by rw [hgB]
  have hpt3_1 := hpt3.1; dsimp only [opCompModDtgt] at hpt3_1; rw [hg0] at hpt3_1
  have htne := ((hMod3'.1 b).2 pt3 hpt3_1.1).1
  have hIn3' := hpt3_1.2.1; have hPh3 := hpt3_1.2.2
  have hblt : b.val < n_tgt := by
    by_contra hn; have hv := hPh3.2.1; rw [hgZero b hn] at hv; exact hv
  have hS3 := (hRef3Near.self_of_nhds.1 _ _ _).2 b hIn3'
  have hIn3 : AtlasInChart O3.OY (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b) := by
    rw [← (hRef3.1 b).1]; exact (h3c_same_symm hAt3 hS3.1).1
  have hEq3 : atlasCoord O3.phiY (O3.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) (p3 b) =
      atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b :=
    (h3c_same_symm hAt3 hS3.1).2
  have hw3U : atlasCoord O3.phiY (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b) ∈
      O3'.UY b := by rw [← (hRef3.1 b).1, hEq3]; exact (h3c_in_mem (h3c_at hO3') hIn3').2
  have hw0 := hU3prop b hblt _ hw3U
  rcases h2SkySurj (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1 with ⟨a2, b2', z2, hM2'⟩
  have hInv2 := h3c_mapsTo_eval hAt2 h2Arr.2.2.2.2.2.2.2.1.1 hw0.2.1
    (h2Arr.2.2.2.2.2.2.2.2.1 _ _ (h3c_mapsTo_congr hAt2 hAt3
      (h3c_same_refl hAt2 (by
        rcases hMod2.2.2.2.1 a2 b2' z2 with ⟨j', h1', h2', hj'⟩
        exact (h3c_in_mem hAt2 (h3c_same_trans hAt2
          (hC2.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h3c_p1p1Same_coord h1' h2'))
          (h3c_in_same_coord hj')).1).1))
      (h3c_in_same_coord hIn3) hM2'))
  have hQ2in : AtlasInChart O2_pb.OY (O2_pb.Q 0 a2 b2' z2) (mid b) :=
    (h3c_same_trans hAt2 (h3c_same_symm hAt2 hInv2) (h3c_in_same_coord hw0.2.2.2.1)).1
  have hOk := (hVp2iff (mid b) a2 b2' z2 hQ2in).mp (by
    dsimp only [atlasCoord]
    rw [(h3c_same_trans hAt2 (h3c_same_symm hAt2 hInv2) (h3c_in_same_coord hw0.2.2.2.1)).2]
    exact hw0.2.2.2.2.2.1)
  let q2 := p1p1Coord (a2, b2') (O2_pb.modPatch (mid b)) z2
  have hQ2s := hC2.1.2.2.2.self_of_nhds.1 a2 b2' z2
    (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2
    (h3c_p1p1Same_coord (σ := (a2, b2')) (τ := O2_pb.modPatch (mid b)) hOk.1 hOk.2)
  have hM2q := h3c_mapsTo_congr hAt2 hAt3 hQ2s (h3c_same_refl hAt3 (h3c_in_mem hAt3 hIn3).1) hM2'
  have hIn2 : AtlasInChart O2_pb.OY
      (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) :=
    (h3c_same_trans hAt2 (h3c_same_symm hAt2 hQ2s) (h3c_in_same_coord hQ2in)).1
  have hY2eq : atlasCoord O2_pb.phiY
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) =
      atlasCoord O2_pb.phiY
        (h2.fInv (p3 b, atlasCoord O3.phiY
          (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b))) (mid b) :=
    (h3c_same_trans hAt2 (h3c_same_symm hAt2 hQ2s)
      (h3c_same_trans hAt2 (h3c_same_symm hAt2 hInv2) (h3c_in_same_coord hw0.2.2.2.1))).2
  have hF1 : ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
        (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
        (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
      AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
        (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) :=
    fun q1 ⟨p0, hpS, hp0V, hfp0⟩ => by
      rcases h1SkySurj (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2 with
        ⟨a1, b1, z1, hM1'⟩
      have h3eq : AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f
          (O1.Q 0 a1 b1 z1) (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) := by
        rcases hM1' with ⟨p1', h1s, h1v, h1f⟩; rcases hM2q with ⟨p2', h2s, h2v, h2f⟩
        have hS2' := h3c_same_trans hAt2 h1f h2s
        have hex : ∃ j, AtlasInChart O2_pb.OY (h1.f p1') j ∧
            atlasCoord O2_pb.phiY (h1.f p1') j ∈ h2.Vsrc j :=
          ⟨p2'.1, hS2'.1, by dsimp only [atlasCoord]; rw [hS2'.2]; exact h2v⟩
        exact ⟨p1', h1s, ⟨h1v, hex⟩, by
          dsimp only [h3, h4CompAffHom, opToCalibratedAffine, h1_pb]; rw [dite_eq_left hex]
          exact h3c_same_trans hAt3 (h2Arr.2.2.2.2.2.2.1.1 _ p2' hex.choose_spec.2 h2v
            (h3c_same_trans hAt2 (h3c_same_symm hAt2 (h3c_in_same_coord hex.choose_spec.1)) hS2')) h2f⟩
      have hM3q := hgDown p0 (b, atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b)
        ⟨p0, h3c_same_refl (h3c_at hO1') ((hgArr.2.2.2.2.1.1 p0.1).2 hp0V), hp0V,
          h3c_same_trans (h3c_at hO3') hfp0 (h3c_in_same_coord hIn3')⟩
      have hSameQ1 : AtlasSame O1.OY O1.phiY
          (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O1.Q 0 a1 b1 z1) := by
        have hP0 := ((hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a).1 (O1'.modPatch a).2 q1).2 p0.1 hpS.1).1
        dsimp only [atlasCoord] at hP0; rw [hpS.2, (hRef1.1 a).1] at hP0
        have hP3 : AtlasSame O3.OY O3.phiY
            (p3 b, atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b)
            (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) := by
          rw [← (hRef3.1 b).1]; exact hS3.1
        rcases hCompArr.2.2.2.2.2.2.2.2.1 _ _ (h3c_mapsTo_congr hAt1 hAt3 hP0 hP3 hM3q) with
          ⟨q3a, h3aS, h3aV, hI3a⟩
        rcases hCompArr.2.2.2.2.2.2.2.2.1 _ _ h3eq with ⟨q3b, h3bS, h3bV, hI3b⟩
        exact h3c_same_trans hAt1 (h3c_same_symm hAt1 hI3a)
          (h3c_same_trans hAt1 (hCompArr.2.2.2.2.2.2.2.1.1 q3a q3b h3aV h3bV
            (h3c_same_trans hAt3 (h3c_same_symm hAt3 h3aS) h3bS)) hI3b)
      exact h3c_mapsTo_congr hAt1 hAt2 (h3c_same_symm hAt1 hSameQ1)
        (h3c_same_refl hAt2 (h3c_in_mem hAt2 hIn2).1) hM1'
  rcases hpt3.2 with ⟨q1, hq1D, hMg⟩; rw [hg0] at hMg; have hF1q := hF1 q1 hMg
  have hPh2 : f1ContactToPhase
        (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b))
        pt3.2 ∈ opCompDtgt O1 O2 h1 (p1 a) (mid b) := by
    have hP := (hDtgt a b).2.1 hPh3; have hU2 := hU2ne_b b hblt _ hw3U
    have hEq : f1ContactToPhase
          (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b))
          pt3.2 =
        ((opCompPhaseMap O2_pb h2 (mid b) (p3 b)
            (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b) pt3.2)).1,
          (pt3.2 / (h2.unit (mid b) (p3 b)
              (atlasCoord O2_pb.phiY (h2.fInv (p3 b, atlasCoord O3.phiY
                (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b))) (mid b)) * pt3.2)) •
            (opCompPhaseMap O2_pb h2 (mid b) (p3 b)
              (f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) b) pt3.2)).2) := by
      dsimp only [opCompPhaseMap]
      rw [h3c_recovers _ htne, ← hEq3, (hRef3.1 b).1, ← h3c_c2p_smul,
        show (f1ContactToPhase (atlasCoord O3.phiY
          (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) (p3 b)) pt3.2).2 0 = pt3.2 from rfl,
        div_mul_cancel₀ _ (mul_ne_zero hU2 htne), ← hY2eq]
    rw [hEq]; exact h3c_dtgt_conic hO1 hO2 h1 (p1 a) (mid b) hP (div_ne_zero htne (mul_ne_zero hU2 htne))
  have hS1 := (hRef1.2.2.2.2.1.self_of_nhds _ _ _).2 a hq1D.2.1
  have hIn1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) := by
    rw [← (hRef1.1 a).1]; exact (h3c_same_symm hAt1 hS1.1).1
  have hEq1 : atlasCoord O1.phiY (O1.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (p1 a) =
      atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a :=
    (h3c_same_symm hAt1 hS1.1).2
  have hy1V : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) ∈
      h1.Vsrc (p1 a) := by rw [← (hRef1.1 a).1, hEq1]; exact (hgV1 a hq1D.2.2.1).1
  have hEv1 := h3c_mapsTo_eval hAt2 h1Arr.2.2.2.2.2.2.1.1 hy1V
    (h3c_mapsTo_congr hAt1 hAt2 (h3c_in_same_coord hIn1) (h3c_in_same_coord hIn2) hF1q)
  have hU1ne := (h1Arr.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hy1V hEv1.1).1
  have hD2t_5 : f1ContactToPhase
        (atlasCoord O2.phiY (h1.f (p1 a, atlasCoord O1.phiY
          (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) (mid b))
        ((h1.unit (p1 a) (mid b) (atlasCoord O1.phiY
          (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a)))⁻¹ * pt3.2) ∈
      opCompDtgt O1 O2 h1 (p1 a) (mid b) := by
    rw [show atlasCoord O2.phiY _ (mid b) = _ from hEv1.2, h3c_c2p_smul]
    exact h3c_dtgt_conic hO1 hO2 h1 (p1 a) (mid b) hPh2 (inv_ne_zero hU1ne)
  have hD2t : (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 h1 (p1 a) (mid b) :=
    ⟨⟨(hMod2.2.1 (mid b) q2 pt3.2).mpr ⟨htne, hIn2⟩, hIn2, hPh2⟩, q1,
     ⟨hRef1.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1 a hq1D.1, hIn1, hy1V, hEv1.1, hD2t_5⟩, hF1q⟩
  have hEv2 := h3c_mapsTo_eval hAt3 h2Arr.2.2.2.2.2.2.1.1 (by rw [hY2eq]; exact hw0.2.2.2.2.1.1)
    (h3c_mapsTo_congr hAt2 hAt3 (h3c_in_same_coord hIn2) (h3c_in_same_coord hIn3) hM2q)
  have hD2s_5 : f1ContactToPhase
        (atlasCoord O3.phiY (h2.f (mid b, atlasCoord O2_pb.phiY
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b))) (p3 b))
        ((h2.unit (mid b) (p3 b) (atlasCoord O2_pb.phiY
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b)))⁻¹ * pt3.2) ∈
      opCompDtgt O2_pb O3 h2 (mid b) (p3 b) := by
    rw [show atlasCoord O3.phiY _ (p3 b) = _ from hEv2.2, h3c_c2p_smul]
    exact h3c_dtgt_conic hO2_pb hO3 h2 (mid b) (p3 b)
      ((hDtgt a b).1 (by rw [← (hRef3.1 b).1, hEq3]; exact hPh3))
      (inv_ne_zero (by rw [hY2eq]; exact hU2ne_b b hblt _ hw3U))
  have hD2s : (q2, pt3.2) ∈ opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) :=
    ⟨⟨(hMod2.2.1 (mid b) q2 pt3.2).mpr ⟨htne, hIn2⟩, hIn2,
      by rw [hY2eq]; exact hw0.2.2.2.2.1.1, hEv2.1, hD2s_5⟩,
     pt3.1,
     ⟨(hMod3.2.1 (p3 b) pt3.1 pt3.2).mpr ⟨htne, hIn3⟩, hIn3,
      by rw [← (hRef3.1 b).1, hEq3]; exact (hDtgt a b).1 hPh3⟩, hM2q⟩
  exact ⟨q2, ⟨hD2t, hD2s⟩, hM2q, hF1⟩

private lemma h3c_unit_comp {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho2 rho3 : ℝ} {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {g : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2_pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 h1.base))
    (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (hRef3Near : h4IsOpRefinementNear O3 O3' p3 (h2.base 0))
    (h1Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) (opToCalibratedAffine O3)
      rho3 E3 phi3 psi3 h2 s2)
    (h1Src0 : ∀ ab1 ab2 z i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h1.Vsrc i)
    (hgU : ∀ a b y, g.unit a b y =
      (h4CompAffHom (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) { h1 with base := id } h2).unit
        (p1 a) (p3 b) y) :
    let O2_pb := h4ReindexPointV1 O2 h1.base
    let x3 := h2.base 0
    ∀ a b (q1 q2 q3 : ℂ × ℂ),
      AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a →
      atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a ∈ g.Vsrc a →
      AtlasInChart O2_pb.OY
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) →
      atlasCoord O2_pb.phiY
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) ∈
        h2.Vsrc (mid b) →
      AtlasInChart O3'.OY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
      atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b ∈ g.Vtgt b →
      AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
        (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) →
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
        (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
      g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) =
        h2.unit (mid b) (p3 b)
          (atlasCoord O2_pb.phiY
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b)) *
        h1.unit (p1 a) (mid b)
          (atlasCoord O1.phiY
            (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a)) := by
  intro O2_pb x3 a b q1 q2 q3 h1' _ h2' hy2 h3' _ hM1' hM2'
  set h1_pb : CalibratedAffineHom ι₁ ι₂ := { h1 with base := id }
  have hC1 := h3c_cal hO1; have hC2 := h3c_cal hO2_pb; have hC3 := h3c_cal hO3
  have hAt1 := h3c_at hO1; have hAt2 := h3c_at hO2_pb; have hAt3 := h3c_at hO3
  have hS1 := (hRef1.2.2.2.2.1.self_of_nhds _ _ _).2 a h1'
  have hS3 := (hRef3Near.self_of_nhds.1 _ _ _).2 b h3'
  have hIn1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) := by
    rw [← (hRef1.1 a).1]; exact (h3c_same_symm hAt1 hS1.1).1
  have hIn3 : AtlasInChart O3.OY (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) (p3 b) := by
    rw [← (hRef3.1 b).1]; exact (h3c_same_symm hAt3 hS3.1).1
  have hEq1 : atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a =
      atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a) := by
    rw [← (hRef1.1 a).1]; exact (h3c_same_symm hAt1 hS1.1).2.symm
  have hy1 := h1Src0 _ _ _ (p1 a) hIn1
  have hF1 := h3c_mapsTo_eval hAt2 h1Arr.2.2.2.2.2.2.1.1 hy1
    (h3c_mapsTo_congr hAt1 hAt2 (h3c_in_same_coord hIn1) (h3c_in_same_coord h2') hM1')
  have hF2 := h3c_mapsTo_eval hAt3 h2Arr.2.2.2.2.2.2.1.1 hy2
    (h3c_mapsTo_congr hAt2 hAt3 (h3c_in_same_coord h2') (h3c_in_same_coord hIn3) hM2')
  have hF1c : atlasCoord (opToCalibratedAffine O2_pb).phi
      (h1_pb.f (p1 a, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) (mid b) =
      atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) := hF1.2
  have hCe := h3c_compAff_unit_eval (C2 := opToCalibratedAffine O2_pb) (h12 := h1_pb) (h23 := h2)
    hC1 hC2 hC3 h2Arr.2.2.2.2.2.2.1.1
    (fun i1 i2 j1 j2 y1 y2 hy1' hy2' hS hj1 hj2 =>
      (h1Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hy1' hy2' hS hj1 hj2).1)
    (fun j1 j2 k1 k2 w1 w2 hw1 hw2 hS hk1 hk2 =>
      (h2Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 k1 k2 w1 w2 hw1 hw2 hS hk1 hk2).1)
    hy1 ((h1Arr.2.2.2.2.1.1 _).2 hy1) hF1.1 (by rw [hF1c]; exact hy2) (by rw [hF1c]; exact hF2.1)
  rw [hgU, hEq1, hCe.2.2, hF1c]

/-- Proof of S2 Helper H3c (`T_h_4c2c_moving_comp_two_part_refinement_v1`). -/
theorem S_h_4c2c_moving_comp_two_part_refinement_v1_v1
    (hCover : T_h_4c2c_moving_comp_two_part_cover_v1)
    (hArrow : T_h_4c2c_moving_comp_two_part_arrow_v1) :
    T_h_4c2c_moving_comp_two_part_refinement_v1 := by
  refine ⟨hCover.1, ?_⟩
  intro Lam ι₁ ι₂ ι₃ _ _ _ O1 O2 O3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3 h1 s1 h2 s2
    O2_pb h1_pb h_comp x3
    hO1 hO2 hO2_pb hO3 hLoc3 hClockX3 h1Arr h1Src0 h1Tgt h1SkySurj h2Arr h2SrcCov h2TgtCov
    h2SkySurj h0Sat hCompArr
  rcases hCover.2 hO1 hO2_pb hO3 hLoc3 hClockX3 h1Arr h1Src0 h1Tgt h2Arr h2SrcCov h2TgtCov
      h2SkySurj h0Sat hCompArr with
    ⟨m, n, n_tgt, p1, U1, p3, mid, U3, Vp2, Q1, Q3, _, hClock3, hCovX3, hU1sub, hU3tgtSub,
      hVp2iff, hU3prop, hStar23, hU2ne, hZeroDisj, hWTgt⟩
  rcases hArrow.1 hO1 (fun a => (hU1sub a).trans (hCompArr.2.2.2.2.1.1 (p1 a)).2) Q1 with
    ⟨h_to1, h_from1, h1OY, hTo1B, hFrom1B, hFrom1V, hFrom1f, hFrom1US, _, _, _, _, hTo1C, hFrom1C, hG1⟩
  rcases hArrow.1 hO3 (fun b w hw => by
      have hw' : w ∈ Q3.object.UY b := by rw [Q3.chart]; exact hw
      exact (Q3.finite.1 b).2.1 hw') Q3 with
    ⟨h_to3, h_from3, h3OY, hTo3B, hFrom3B, _, _, _, hTo3SrcEq, hTo3Tgt, hTo3Inv, hTo3US,
      hTo3C, hFrom3C, hG3⟩
  have hMovX3 := hClock3.2 x3 hLoc3 hClockX3 hCovX3
  have hLoc3' : h4HasLocalSkyModuleDataV1 Q3.object x3 := hMovX3.1
  have hRef3Near : h4IsOpRefinementNear O3 Q3.object p3 x3 := hMovX3.2.1
  have hTo3SrcX3 : ∀ a b z j, AtlasInChart O3.OY (O3.Q x3 a b z) j →
      atlasCoord O3.phiY (O3.Q x3 a b z) j ∈ h_to3.Vsrc j := fun a b z j hj => by
    rw [hTo3SrcEq j]; exact hMovX3.2.2.2.1 a b z j hj
  have hCompSurj := h3c_comp_sky_surj hO1 hO2_pb hO3 hLoc3 h1Arr h1Src0 h1SkySurj h2Arr
    h2SrcCov h2SkySurj
  rcases hArrow.2 hO1 hO3 Q1.independent Q3.independent Q1.finite Q3.finite hRef3Near
      Q1.chart Q3.chart h1OY h3OY Q1.phi Q3.phi
      hFrom1B hFrom1V hFrom1f hFrom1US hFrom1C
      hTo3B (fun k => by rw [hTo3SrcEq k, Q3.toSrc]) hTo3Tgt hTo3Inv hTo3US hTo3C
      hU1sub hU3tgtSub hZeroDisj hWTgt hCompSurj hCompArr with
    ⟨g, hgB, hgV1, hgV3, hgZero, hgU, _, hgDown, hgInvV, hgArr, hgSrc0, hgTgt0, hgGerm⟩
  rcases h3c_star_domains hO1 hO2_pb hO3 Q1.independent Q3.independent Q1.finite Q3.finite
      Q3.chart Q3.phi h1Arr h2Arr hgArr (fun a y hy => hU1sub a (hgV1 a hy)) hgV3 hgZero hgU
      hgDown hgInvV hU3prop hStar23 hU2ne with ⟨hDtgt, hDov, hD3⟩
  have hModStep := h3c_mod_step hO1 hO2 hO2_pb hO3 Q1.independent Q3.independent hLoc3 hLoc3'
    Q1.finite Q3.finite hRef3Near Q3.chart hgB h1Arr h2Arr hCompArr
    (fun a y hy => hU1sub a (hgV1 a hy)) hgZero hgDown hgArr hVp2iff hU3prop h1SkySurj h2SkySurj
    hU2ne hDtgt
  have hUnitComp := h3c_unit_comp (mid := mid) hO1 hO2_pb hO3 Q1.finite Q3.finite hRef3Near
    h1Arr h2Arr h1Src0 hgU
  exact ⟨m, n, Q1.object, Q3.object, p1, p3, mid, h_from1, h_to1, h_to3, h_from3, g,
    Q1.independent, Q3.independent, Q1.finite, Q3.finite, hLoc3', hRef3Near,
    hFrom1B, by rw [Q1.chart]; exact hFrom1V, hFrom1f, hFrom1C,
    hTo1B, hTo1C, hG1,
    hTo3B, by rw [Q3.chart]; exact hTo3Tgt, hTo3Inv, hTo3C, hTo3SrcX3,
    hFrom3B, hFrom3C, hG3,
    hgB, hgArr, hgGerm, hgSrc0, hgTgt0, hgInvV,
    hDtgt, hDov, hD3, hModStep, hUnitComp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
