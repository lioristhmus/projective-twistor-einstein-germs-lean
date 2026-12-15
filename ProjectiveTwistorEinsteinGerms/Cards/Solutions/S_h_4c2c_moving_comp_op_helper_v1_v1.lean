module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_op_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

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

private lemma h2_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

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

private lemma h2_sym_comp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j k : ι} {q : F1PhasePt}
    (hq : q ∈ f1ConicSector) (hij : f1PhaseToContact q ∈ O.OY i j)
    (hjk : O.phiY i j (f1PhaseToContact q) ∈ O.OY j k) :
    f1ContactSymplect (O.phiY j k) (O.cY j k) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
    f1ContactSymplect (O.phiY i k) (O.cY i k) q := by
  have hAt := h2_at hO; have hLB := h2_lb hO; dsimp only [f1ContactSymplect]
  rw [h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt hLB hij)) hq), (hAt.2.2.2.2.2.2.1 i j k _ hij hjk).2]
  congr 1; rw [← hLB.2.2 i j k _ hij hjk, mul_inv, mul_assoc]; rfl

private lemma h2_sym_id {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i : ι} {q : F1PhasePt} (hq : q ∈ O.UOp i) :
    f1ContactSymplect (O.phiY i i) (O.cY i i) q = q := by
  dsimp only [f1ContactSymplect]
  rw [((h2_at hO).2.2.1 i).2 _ ((h2_uop hO i).2 hq), (h2_lb hO).2.1 i _ ((h2_uop hO i).2 hq), inv_one, one_mul]
  exact Prod.ext (funext fun k => by fin_cases k <;> rfl)
    (funext fun k => by fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ ((h2_uop hO i).1 hq)])

private lemma h2_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h2_unit_mono {U V : Set F1PhasePt} {T : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hT : g5IsNormalizedUnitary U T) :
    g5IsNormalizedUnitary V T :=
  ⟨h2_zAn_mono hVo hVc hSub hT.1, ⟨fun d hd q hq => hT.2.1.1 d hd q (hSub hq), fun q hq => hT.2.1.2 q (hSub hq)⟩,
   fun d q hq => hT.2.2.1 d q (hSub hq), fun d q hq => hT.2.2.2 d q (hSub hq)⟩

private lemma h2_sheaf_mono {A A' B B' : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : f1IsSheafLocalOpMap A B φ Φ) : f1IsSheafLocalOpMap A' B' φ Φ :=
  fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => h V1 V2 h1 h2 (h3.trans hA) h4 h5 (h6.trans hB) h7

private lemma h2_empty_unit : g5IsNormalizedUnitary ∅ f1ZZero :=
  ⟨⟨fun _ _ _ h => h.elim, isOpen_empty, fun _ h => h.elim,
    fun _ => ⟨analyticOnNhd_const, fun _ h => h.elim⟩,
    fun _ _ hK => ⟨0, 1, le_rfl, one_pos, fun _ _ h => (hK h).elim⟩⟩,
   ⟨fun _ _ _ h => h.elim, fun _ h => h.elim⟩, fun _ _ h => h.elim, fun _ _ h => h.elim⟩

private lemma h2_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (v : F1PhasePt) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (fun h : F1PhasePt → ℂ => fun z => fderiv ℂ h z v)^[k] f q =
        (fun h : F1PhasePt → ℂ => fun z => fderiv ℂ h z v)^[k] g q
  | 0, _, _, hEq, q, hq => hEq q hq
  | k + 1, f, g, hEq, q, hq => by
    simp only [Function.iterate_succ_apply']
    have hprev := h2_iter_congr hUo v k hEq
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hUo.mem_nhds hq) hprev))

private lemma h2_zProd_congr {U : Set F1PhasePt} (hUo : IsOpen U) {m n : ℤ} {P1 P2 Q1 Q2 : F1ZSym}
    (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  dsimp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · dsimp only [f1DropProd]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [f1MultiSum]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hIp : f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop m P1) r) (q.1, q.2) =
        f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop m P2) r) (q.1, q.2) :=
      h2_iter_congr hUo _ _ (h2_iter_congr hUo _ _ (h2_iter_congr hUo _ _ (fun z hz => hP (m - r) z hz))) q hq
    have hIy : f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop n Q1) s) (q.1, q.2) =
        f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop n Q2) s) (q.1, q.2) :=
      h2_iter_congr hUo _ _ (h2_iter_congr hUo _ _ (h2_iter_congr hUo _ _ (fun z hz => hQ (n - s) z hz))) q hq
    rw [hIp, hIy]
  · rfl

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
    let D3 := fun i1 i2 i3 j1 j2 j3 => {q ∈ opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3 |
      atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1 ∧
      atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2 ∧
      atlasCoord O1.phiY (h.fInv (j3, O2.phiY j1 j3 (f1PhaseToContact q))) i3 ∈ h.Vsrc i3}
    (∀ i j, IsOpen (U i j) ∧ f1IsConic (U i j) ∧ ContinuousOn (opCompPhaseMap O1 h i j) (U i j)) ∧
    (∀ i1 i2 j1 j2, IsOpen (Dov i1 i2 j1 j2) ∧ f1IsConic (Dov i1 i2 j1 j2) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2)) ∧
    (∀ i1 i2 i3 j1 j2 j3, IsOpen (D3 i1 i2 i3 j1 j2 j3) ∧ f1IsConic (D3 i1 i2 i3 j1 j2 j3) ∧
      D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i2 j1 j2 ∧ D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i3 j1 j3 ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (D3 i1 i2 i3 j1 j2 j3) (Dov i2 i3 j2 j3)) := by
  intro U Dov D3; have hAt1 := h2_at hO1; have hAt2 := h2_at hO2; have hLB2 := h2_lb hO2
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
  have hDov : ∀ i1 i2 j1 j2, IsOpen (Dov i1 i2 j1 j2) ∧ f1IsConic (Dov i1 i2 j1 j2) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2) := fun i1 i2 j1 j2 => by
    have hMap : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (Dov i1 i2 j1 j2) (U i2 j2) := fun q hq => by
      have hRec : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
        h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 hLB2 ((h2_oop hO2 j1 j2).1 hq.1.1))) ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)))
      exact ⟨⟨(hO2.1.2.1 j2 j1).2.2 ((h2_oop hO2 j1 j2).2 hq.1.1), by rw [hRec]; exact hq.1.2.2.1,
        by rw [hRec]; exact hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.2⟩, by rw [hRec]; exact hq.2.2⟩
    have hEq : Dov i1 i2 j1 j2 = {q ∈ O2.OOp j1 j2 ∩ U i1 j1 | opCompPhaseMap O1 h i1 j1 q ∈ O1.OOp i1 i2} ∩
        {q ∈ O2.OOp j1 j2 | f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ U i2 j2} := Set.ext fun q =>
      ⟨fun hq => ⟨⟨⟨hq.1.1, ⟨⟨(hO2.1.2.1 j1 j2).2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 hq.1.2.2.2.2.2.1⟩, hq.2.1⟩⟩,
          hq.1.2.2.2.2.2.1⟩, hq.1.1, hMap hq⟩,
       fun ⟨⟨⟨hO, hU1⟩, hOp1⟩, _, hU2⟩ => by
         have hY2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
           h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 hLB2 ((h2_oop hO2 j1 j2).1 hO))) ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO)))
         exact ⟨⟨hO, hU1.1.2.1, by rw [← hY2]; exact hU2.1.2.1, hU1.1.2.2.1, by rw [← hY2]; exact hU2.1.2.2.1,
           hOp1, hU2.1.2.2.2⟩, hU1.2, by rw [← hY2]; exact hU2.2⟩⟩
    exact ⟨hEq ▸ (((hU i1 j1).2.2.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2.1.2.1 j1 j2).1.inter (hU i1 j1).1) (hO1.1.2.1 i1 i2).1).inter
        ((hSymC j1 j2).isOpen_inter_preimage (hO2.1.2.1 j1 j2).1 (hU i2 j2).1),
      fun q hq c hc => by rw [hEq] at hq ⊢; exact ⟨⟨⟨(hO2.1.2.1 j1 j2).2.1 q hq.1.1.1 c hc, (hU i1 j1).2.1 q hq.1.1.2 c hc⟩,
        by rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.1.2 c hc⟩,
        (hO2.1.2.1 j1 j2).2.1 q hq.2.1 c hc, by rw [h2_sym_smul _ _ hc]; exact (hU i2 j2).2.1 _ hq.2.2 c hc⟩, hMap⟩
  refine ⟨hU, hDov, fun i1 i2 i3 j1 j2 j3 => ?_⟩
  have hSub12 : D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i2 j1 j2 := fun q hq =>
    ⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.1,
      (hO1.1.2.2.1 i1 i2 i3).2.2.1 hq.1.2.2.2.2.2.2.2,
      by rw [h2_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1.1) hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.1 hq.2.1 hq.2.2.1]
         exact (hO1.1.2.1 i2 i3).2.2 (hO1.2.2.2.2.2.2.1 i1 i2 i3 hq.1.2.2.2.2.2.2.2)⟩, hq.2.1, hq.2.2.1⟩
  have hSub13 : D3 i1 i2 i3 j1 j2 j3 ⊆ Dov i1 i3 j1 j3 := fun q hq =>
    ⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.2.1,
      (hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.1.2.2.2.2.2.2.2,
      by rw [h2_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1.1) hq.1.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.2.1 hq.2.1 hq.2.2.2]
         exact (hO1.1.2.1 i3 i1).2.2 ((h2_oop hO1 i1 i3).2 ((hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.1.2.2.2.2.2.2.2))⟩, hq.2.1, hq.2.2.2⟩
  have hMap23 : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (D3 i1 i2 i3 j1 j2 j3) (Dov i2 i3 j2 j3) := fun q hq => by
    have hO12 := (hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1.1; have hO23 := hO2.2.2.2.2.2.2.1 j1 j2 j3 hq.1.1
    have hY12 := (h2_oop hO2 j1 j2).1 hO12
    have hY2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 hLB2 hY12)) ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO12)))
    have hY23m : O2.phiY j1 j2 (f1PhaseToContact q) ∈ O2.OY j2 j3 := hY2 ▸ (h2_oop hO2 j2 j3).1 hO23
    have hY23 := (hAt2.2.2.2.2.2.2.1 j1 j2 j3 _ hY12 hY23m).2
    exact ⟨⟨hO23, by rw [hY2]; exact hq.1.2.2.1, by rw [hY2, hY23]; exact hq.1.2.2.2.1,
      by rw [hY2]; exact hq.1.2.2.2.2.2.1, by rw [hY2, hY23]; exact hq.1.2.2.2.2.2.2.1,
      by rw [h2_comp_phase_comm hO1 hO2 hArr hO12 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.1 hq.2.1 hq.2.2.1]
         exact hO1.2.2.2.2.2.2.1 i1 i2 i3 hq.1.2.2.2.2.2.2.2,
      by rw [h2_sym_comp hO2 ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO12)) hY12 hY23m,
             h2_comp_phase_comm hO1 hO2 hArr ((hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1.1) hq.1.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1 hq.1.2.2.2.2.2.2.1 hq.2.1 hq.2.2.2]
         exact (hO1.1.2.1 i3 i1).2.2 ((h2_oop hO1 i1 i3).2 ((hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.1.2.2.2.2.2.2.2))⟩,
      by rw [hY2]; exact hq.2.2.1, by rw [hY2, hY23]; exact hq.2.2.2⟩
  have hEq3 : D3 i1 i2 i3 j1 j2 j3 =
      {q ∈ O2.O3Op j1 j2 j3 ∩ Dov i1 i2 j1 j2 ∩ Dov i1 i3 j1 j3 | opCompPhaseMap O1 h i1 j1 q ∈ O1.O3Op i1 i2 i3} :=
    Set.ext fun q => ⟨fun hq => ⟨⟨⟨hq.1.1, hSub12 hq⟩, hSub13 hq⟩, hq.1.2.2.2.2.2.2.2⟩,
      fun ⟨⟨⟨h3, h12⟩, h13⟩, hOp3⟩ => ⟨⟨h3, h12.1.2.1, h12.1.2.2.1, h13.1.2.2.1, h12.1.2.2.2.1, h12.1.2.2.2.2.1, h13.1.2.2.2.2.1, hOp3⟩, h12.2.1, h12.2.2, h13.2.2⟩⟩
  exact ⟨hEq3 ▸ ((hU i1 j1).2.2.mono fun _ h =>
      ⟨⟨(hO2.1.2.1 j1 j2).2.2 h.1.2.1.1, h.1.2.1.2.1, h.1.2.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 h.1.2.1.2.2.2.2.2.1⟩, h.1.2.2.1⟩).isOpen_inter_preimage
      (((hO2.1.2.2.1 j1 j2 j3).1.inter (hDov i1 i2 j1 j2).1).inter (hDov i1 i3 j1 j3).1) (hO1.1.2.2.1 i1 i2 i3).1,
    fun q hq c hc => by rw [hEq3] at hq ⊢; exact ⟨⟨⟨(hO2.1.2.2.1 j1 j2 j3).2.1 q hq.1.1.1 c hc,
      (hDov i1 i2 j1 j2).2.1 q hq.1.1.2 c hc⟩, (hDov i1 i3 j1 j3).2.1 q hq.1.2 c hc⟩,
      by rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1.1.2.2.1 i1 i2 i3).2.1 _ hq.2 c hc⟩, hSub12, hSub13, hMap23⟩

private lemma h2_sheaf_comp {U1 U2 U3 : Set F1PhasePt} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    {ka kb : F1ZSym → F1ZSym} (h2o : IsOpen U2) (h2c : f1IsConic U2) (hM2 : Set.MapsTo Φ2 U3 U2)
    (hC1 : ContinuousOn Φ1 U2) (hH1 : ∀ q ∈ U2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hka : f1IsSheafLocalOpMap U1 U2 ka Φ1) (hkb : f1IsSheafLocalOpMap U2 U3 kb Φ2) :
    f1IsSheafLocalOpMap U1 U3 (kb ∘ ka) (Φ1 ∘ Φ2) :=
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

private lemma h2_ref_sym_eq {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hR : IsIndependentOperatorObjectV2 Lam R) (hRef : IsOpFiniteRefinementV2 O R ref)
    {a b : κ} {q : F1PhasePt} (hq : q ∈ R.OOp a b) :
    f1ContactSymplect (R.phiY a b) (R.cY a b) q =
    f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b)) q := by
  have h := hRef.2.2.2.2.2.2.1 a b (f1PhaseToContact q) ((h2_oop hR a b).1 hq)
  dsimp only [f1ContactSymplect]; rw [h.1, h.2.1]

private lemma h2_part1_op_all (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {k1 : ι₁ → ι₂ → F1ZSym → F1ZSym} {T1 : ι₁ → ι₁ → ι₂ → ι₂ → F1ZSym}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {T2 : ι₂ → ι₂ → ι₃ → ι₃ → F1ZSym}
    {g : CalibratedAffineHom (Fin m) (Fin n)} {s3 : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho1 E1 phi1 psi1 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 h2 s2)
    (hgArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s3)
    (hk1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h1 i j) (k1 i j) (opCompPhaseMap O1 h1 i j))
    (hT1 : ∀ i1 i2 j1 j2, let Dov := opCompDov O1 O2 h1 i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (T1 i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (T1 i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T1 i1 i2 j1 j2)) (T1 i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T1 i1 i2 j1 j2) (f1ZAdjoint 0 (T1 i1 i2 j1 j2))) f1ZOne ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h1 i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k1 i1 j1 (O1.phiOp i1 i2 P))
          (f1ZProd m 0 (f1ZProd 0 m (T1 i1 i2 j1 j2) (O2.phiOp j1 j2 (k1 i2 j2 P))) (f1ZAdjoint 0 (T1 i1 i2 j1 j2))))
    (hC1 : ∀ i1 i2 i3 j1 j2 j3, f1ZEqOn (opCompD3 O1 O2 h1 i1 i2 i3 j1 j2 j3)
      (f1ZProd 0 0 (f1ZProd 0 0 (T1 i1 i2 j1 j2) (O2.phiOp j1 j2 (T1 i2 i3 j2 j3))) (O2.COp j1 j2 j3))
      (f1ZProd 0 0 (k1 i1 j1 (O1.COp i1 i2 i3)) (T1 i1 i3 j1 j3)))
    (hk2 : ∀ j k, f1IsSheafLocalOpMap (O2.UOp j) (opCompDtgt O2 O3 h2 j k) (k2 j k) (opCompPhaseMap O2 h2 j k))
    (hT2 : ∀ j1 j2 k1 k2', let Dov := opCompDov O2 O3 h2 j1 j2 k1 k2'
      f1ZIsAnalytic 0 Dov (T2 j1 j2 k1 k2') ∧ f1FirstUnitClass Dov (T2 j1 j2 k1 k2') ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T2 j1 j2 k1 k2')) (T2 j1 j2 k1 k2')) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T2 j1 j2 k1 k2') (f1ZAdjoint 0 (T2 j1 j2 k1 k2'))) f1ZOne ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O2.UOp j2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O2 h2 j2 k2' (f1ContactSymplect (O3.phiY k1 k2') (O3.cY k1 k2') q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k2 j1 k1 (O2.phiOp j1 j2 P))
          (f1ZProd m 0 (f1ZProd 0 m (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (k2 j2 k2' P))) (f1ZAdjoint 0 (T2 j1 j2 k1 k2'))))
    (hC2 : ∀ j1 j2 j3 k1 k2' k3'', f1ZEqOn (opCompD3 O2 O3 h2 j1 j2 j3 k1 k2' k3'')
      (f1ZProd 0 0 (f1ZProd 0 0 (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (T2 j2 j3 k2' k3''))) (O3.COp k1 k2' k3''))
      (f1ZProd 0 0 (k2 j1 k1 (O2.COp j1 j2 j3)) (T2 j1 j3 k1 k3'')))
    (hgInvV : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a → atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a)
    (hDtgt : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2 h2 (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2 h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 h2 (mid b) (p3 b) q))) (p1 a) ∈ h1.Vsrc (p1 a)))
    (hDov : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 h2 (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2.phiY (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ h2.Vsrc (mid b2)))
    (hD3 : ∀ a1 a2 a3 b1 b2 b3, opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆ opCompD3 O2 O3 h2 (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2 h2 (mid b1) (p3 b1)) (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3) (opCompD3 O1 O2 h1 (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) :
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => k2 (mid b) (p3 b) ∘ k1 (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      f1ZProd 0 0 (k2 (mid b1) (p3 b1) (T1 (p1 a1) (p1 a2) (mid b1) (mid b2))) (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))
    (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b) (k3 a b) (opCompPhaseMap O1' g a b)) ∧
    (∀ a1 a2 b1 b2, let Dov := opCompDov O1' O3' g a1 a2 b1 b2
      f1ZIsAnalytic 0 Dov (T3 a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (T3 a1 a2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T3 a1 a2 b1 b2)) (T3 a1 a2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T3 a1 a2 b1 b2) (f1ZAdjoint 0 (T3 a1 a2 b1 b2))) f1ZOne ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1'.UOp a2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1' g a2 b2 (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k3 a1 b1 (O1'.phiOp a1 a2 P))
          (f1ZProd m 0 (f1ZProd 0 m (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (k3 a2 b2 P))) (f1ZAdjoint 0 (T3 a1 a2 b1 b2)))) ∧
    (∀ a1 a2 a3 b1 b2 b3, f1ZEqOn (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
      (f1ZProd 0 0 (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3))) (O3'.COp b1 b2 b3))
      (f1ZProd 0 0 (k3 a1 b1 (O1'.COp a1 a2 a3)) (T3 a1 a3 b1 b3))) := by
  intro k3 T3
  have hAt2 := h2_at hO2
  have hOcG := h2_comp_open_conic hO1' hO3' hgArr; have hOc1 := h2_comp_open_conic hO1 hO2 h1Arr; have hOc2 := h2_comp_open_conic hO2 hO3 h2Arr
  have hDtgtO : ∀ a b, opCompDtgt O1' O3' g a b = {q ∈ opCompDtgt O1' O3' g a b | atlasCoord O1'.phiY (g.fInv (b, f1PhaseToContact q)) a ∈ g.Vsrc a} :=
    fun a b => Set.ext fun q => ⟨fun h => ⟨h, hgInvV a b _ h.2.1 h.2.2.1⟩, fun h => h.1⟩
  have hDovO : ∀ a1' a2' b1' b2', opCompDov O1' O3' g a1' a2' b1' b2' = {q ∈ opCompDov O1' O3' g a1' a2' b1' b2' |
      atlasCoord O1'.phiY (g.fInv (b1', f1PhaseToContact q)) a1' ∈ g.Vsrc a1' ∧
      atlasCoord O1'.phiY (g.fInv (b2', O3'.phiY b1' b2' (f1PhaseToContact q))) a2' ∈ g.Vsrc a2'} :=
    fun a1' a2' b1' b2' => Set.ext fun q => ⟨fun h => ⟨h, hgInvV a1' b1' _ h.2.1 h.2.2.2.1, hgInvV a2' b2' _ h.2.2.1 h.2.2.2.2.1⟩, fun h => h.1⟩
  have hD3O : ∀ a1' a2' a3' b1' b2' b3', opCompD3 O1' O3' g a1' a2' a3' b1' b2' b3' = {q ∈ opCompD3 O1' O3' g a1' a2' a3' b1' b2' b3' |
      atlasCoord O1'.phiY (g.fInv (b1', f1PhaseToContact q)) a1' ∈ g.Vsrc a1' ∧
      atlasCoord O1'.phiY (g.fInv (b2', O3'.phiY b1' b2' (f1PhaseToContact q))) a2' ∈ g.Vsrc a2' ∧
      atlasCoord O1'.phiY (g.fInv (b3', O3'.phiY b1' b3' (f1PhaseToContact q))) a3' ∈ g.Vsrc a3'} :=
    fun a1' a2' a3' b1' b2' b3' => Set.ext fun q => ⟨fun h => ⟨h, hgInvV a1' b1' _ h.2.1 h.2.2.2.2.1, hgInvV a2' b2' _ h.2.2.1 h.2.2.2.2.2.1, hgInvV a3' b3' _ h.2.2.2.1 h.2.2.2.2.2.2.1⟩, fun h => h.1⟩
  have hc1U : ∀ i1 i2 j1 j2, g5IsNormalizedUnitary (opCompDov O1 O2 h1 i1 i2 j1 j2) (T1 i1 i2 j1 j2) :=
    fun i1 i2 j1 j2 => ⟨(hT1 i1 i2 j1 j2).1, (hT1 i1 i2 j1 j2).2.1, (hT1 i1 i2 j1 j2).2.2.1, (hT1 i1 i2 j1 j2).2.2.2.1⟩
  have hc2U : ∀ j1 j2 k1 k2', g5IsNormalizedUnitary (opCompDov O2 O3 h2 j1 j2 k1 k2') (T2 j1 j2 k1 k2') :=
    fun j1 j2 k1 k2' => ⟨(hT2 j1 j2 k1 k2').1, (hT2 j1 j2 k1 k2').2.1, (hT2 j1 j2 k1 k2').2.2.1, (hT2 j1 j2 k1 k2').2.2.2.1⟩
  have hDov21 : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O3' g a1 a2 b1 b2 →
      opCompPhaseMap O2 h2 (mid b1) (p3 b1) q ∈ {q ∈ opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2) |
        atlasCoord O1.phiY (h1.fInv (mid b1, f1PhaseToContact q)) (p1 a1) ∈ h1.Vsrc (p1 a1) ∧
        atlasCoord O1.phiY (h1.fInv (mid b2, O2.phiY (mid b1) (mid b2) (f1PhaseToContact q))) (p1 a2) ∈ h1.Vsrc (p1 a2)} := fun a1 a2 b1 b2 q hq => by
    have hD := hDov a1 a2 b1 b2; have hO2op := (hD.2.1 hq).1
    have hq20 : (opCompPhaseMap O2 h2 (mid b1) (p3 b1) q).2 0 ≠ 0 := (h2_uop hO2 (mid b1)).1 ((hO2.1.2.1 (mid b1) (mid b2)).2.2 hO2op)
    have hC2' := h2_comp_phase_comm hO2 hO3 h2Arr (hD.1 hq).1 (hD.1 hq).2.1 (hD.1 hq).2.2.1 (hD.1 hq).2.2.2.1 (hD.1 hq).2.2.2.2.1 (hD.2.2 q hq).1 (hD.2.2 q hq).2
    have hY22 : O2.phiY (mid b1) (mid b2) (f1PhaseToContact (opCompPhaseMap O2 h2 (mid b1) (p3 b1) q)) =
        f1PhaseToContact (opCompPhaseMap O2 h2 (mid b2) (p3 b2) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) := by
      rw [h2_ref_sym_eq hO3' hRef3 hq.1, hC2']
      exact (h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 (h2_lb hO2) ((h2_oop hO2 _ _).1 hO2op))) hq20)).symm
    exact ⟨hD.2.1 hq, (hDtgt a1 b1).2.2.2 q ⟨(hO3'.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩,
      by rw [hY22]; exact (hDtgt a2 b2).2.2.2 _ ((hOcG.2.1 a1 a2 b1 b2).2.2 ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.1⟩).1⟩
  have hk3Sh : ∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b) (k3 a b) (opCompPhaseMap O1' g a b) := fun a b => by
    let Um := {q ∈ opCompDtgt O1 O2 h1 (p1 a) (mid b) | atlasCoord O1.phiY (h1.fInv (mid b, f1PhaseToContact q)) (p1 a) ∈ h1.Vsrc (p1 a) ∧
      opCompPhaseMap O1 h1 (p1 a) (mid b) q ∈ O1'.UOp a}
    have hUmo : IsOpen Um := h2_isOpen_iff ((hOc1.1 (p1 a) (mid b)).2.2.isOpen_inter_preimage (hOc1.1 (p1 a) (mid b)).1 (hO1'.1.1 a).1)
      fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    have hUmc : f1IsConic Um := fun q hq c hc => ⟨((hOc1.1 (p1 a) (mid b)).2.1 q ⟨hq.1, hq.2.1⟩ c hc).1,
      ((hOc1.1 (p1 a) (mid b)).2.1 q ⟨hq.1, hq.2.1⟩ c hc).2, by rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1'.1.1 a).2 _ hq.2.2 c hc⟩
    have hC := h2_sheaf_comp hUmo hUmc (fun q hq => ⟨(hDtgt a b).2.1 hq, (hDtgt a b).2.2.2 q hq, by rw [← (hDtgt a b).2.2.1 q hq]; exact hq.2.2.2⟩)
      ((hOc1.1 (p1 a) (mid b)).2.2.mono fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      (h2_sheaf_mono (hRef1.1 a).2.2 (fun _ h => h.1) (hk1 (p1 a) (mid b))) (h2_sheaf_mono (fun _ h => h.1.1) (hDtgt a b).1 (hk2 (mid b) (p3 b)))
    exact fun V1 V2 h1o h1c h1s h2o h2c h2s hM => by
      have hEq := hC V1 V2 h1o h1c h1s h2o h2c h2s (fun q hq => by
        change opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2 h2 (mid b) (p3 b) q) ∈ V1; rw [← (hDtgt a b).2.2.1 q (h2s hq)]; exact hM hq)
      exact ⟨hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, fun m P hP => ⟨(hEq.2.2.2.2.1 m P hP).1, fun q hq => by
        rw [(hEq.2.2.2.2.1 m P hP).2 q hq]; change f1Principal m P (opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2 h2 (mid b) (p3 b) q)) = _
        rw [← (hDtgt a b).2.2.1 q (h2s hq)]⟩, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2⟩
  refine ⟨hk3Sh, fun a1 a2 b1 b2 => ?_, fun a1 a2 a3 b1 b2 b3 => ?_⟩
  · set i1 := p1 a1; set i2 := p1 a2; set j1 := mid b1; set j2 := mid b2; set k1' := p3 b1; set k2' := p3 b2
    let Um1 := {q ∈ opCompDtgt O1 O2 h1 i1 j1 | atlasCoord O1.phiY (h1.fInv (j1, f1PhaseToContact q)) i1 ∈ h1.Vsrc i1}
    let Um2 := {q ∈ opCompDov O1 O2 h1 i2 i1 j2 j1 | atlasCoord O1.phiY (h1.fInv (j2, f1PhaseToContact q)) i2 ∈ h1.Vsrc i2 ∧
      atlasCoord O1.phiY (h1.fInv (j1, O2.phiY j2 j1 (f1PhaseToContact q))) i1 ∈ h1.Vsrc i1}
    let Dm := {q ∈ opCompDov O1 O2 h1 i1 i2 j1 j2 | atlasCoord O1.phiY (h1.fInv (j1, f1PhaseToContact q)) i1 ∈ h1.Vsrc i1 ∧
      atlasCoord O1.phiY (h1.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h1.Vsrc i2}
    let Dt := opCompDov O1' O3' g a1 a2 b1 b2; let Ut2 := opCompDov O1' O3' g a2 a1 b2 b1
    have hDtO : IsOpen Dt := by rw [show Dt = _ from hDovO a1 a2 b1 b2]; exact (hOcG.2.1 a1 a2 b1 b2).1
    have hDtC : f1IsConic Dt := by rw [show Dt = _ from hDovO a1 a2 b1 b2]; exact (hOcG.2.1 a1 a2 b1 b2).2.1
    have hUt2O : IsOpen Ut2 := by rw [show Ut2 = _ from hDovO a2 a1 b2 b1]; exact (hOcG.2.1 a2 a1 b2 b1).1
    have hUt2C : f1IsConic Ut2 := by rw [show Ut2 = _ from hDovO a2 a1 b2 b1]; exact (hOcG.2.1 a2 a1 b2 b1).2.1
    have hSymMap : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) Dm Um2 := fun q hq => by
      have hY12 := (h2_oop hO2 j1 j2).1 hq.1.1
      have hRec : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
        h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne hAt2 (h2_lb hO2) hY12)) ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)))
      have hInv := hAt2.2.2.2.2.2.1 j1 j2 _ hY12; have hC12 := h2_comp_phase_comm hO1 hO2 h1Arr hq.1.1 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1 hq.2.1 hq.2.2
      exact ⟨⟨(h2_oop hO2 j1 j2).2 hq.1.1, by rw [hRec]; exact hq.1.2.2.1, by rw [hRec, hInv]; exact hq.1.2.1,
        by rw [hRec]; exact hq.1.2.2.2.2.1, by rw [hRec, hInv]; exact hq.1.2.2.2.1, by rw [hC12]; exact (h2_oop hO1 i1 i2).2 hq.1.2.2.2.2.2.1,
        by rw [h2_sym_comp hO2 ((h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)) hY12 (hAt2.2.2.2.2.1 j1 j2 hY12),
               h2_sym_id hO2 ((hO2.1.2.1 j1 j2).2.2 hq.1.1)]; exact (hO1.1.2.1 i1 i2).2.2 hq.1.2.2.2.2.2.1⟩,
        by rw [hRec]; exact hq.2.2, by rw [hRec, hInv]; exact hq.2.1⟩
    have hSymMapT : Set.MapsTo (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2)) Dt Ut2 := fun q hq => by
      have hY12 := (h2_oop hO3' b1 b2).1 hq.1
      have hRec : f1PhaseToContact (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q) = O3'.phiY b1 b2 (f1PhaseToContact q) :=
        h2_recovers _ (mul_ne_zero (inv_ne_zero (h2_c_ne (h2_at hO3') (h2_lb hO3') hY12)) ((h2_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq.1)))
      have hInv := (h2_at hO3').2.2.2.2.2.1 b1 b2 _ hY12
      have hC12 := h2_comp_phase_comm hO1' hO3' hgArr hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 (hgInvV a1 b1 _ hq.2.1 hq.2.2.2.1) (hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.1)
      exact ⟨(h2_oop hO3' b1 b2).2 hq.1, by rw [hRec]; exact hq.2.2.1, by rw [hRec, hInv]; exact hq.2.1,
        by rw [hRec]; exact hq.2.2.2.2.1, by rw [hRec, hInv]; exact hq.2.2.2.1, by rw [hC12]; exact (h2_oop hO1' a1 a2).2 hq.2.2.2.2.2.1,
        by rw [h2_sym_comp hO3' ((h2_uop hO3' b1).1 ((hO3'.1.2.1 b1 b2).2.2 hq.1)) hY12 ((h2_at hO3').2.2.2.2.1 b1 b2 hY12),
               h2_sym_id hO3' ((hO3'.1.2.1 b1 b2).2.2 hq.1)]; exact (hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
    have hKb2Conj : ∀ Vm Vt, IsOpen Vm → f1IsConic Vm → Vm ⊆ Um2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dt →
        Set.MapsTo (fun q => opCompPhaseMap O2 h2 j2 k2' (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) Vt Vm →
        ∀ m P, f1ZIsAnalytic m Vm P → f1ZEqOn Vt (k2 j1 k1' (O2.phiOp j1 j2 P))
          (g5Ad (T2 j1 j2 k1' k2') m (O3'.phiOp b1 b2 (k2 j2 k2' P))) := fun Vm Vt hmo hmc hms hto htc hts hM m P hP => by
      have hE1 := (hT2 j1 j2 k1' k2').2.2.2.2 Vm Vt hmo hmc (hms.trans fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1)
        hto htc (hts.trans (hDov a1 a2 b1 b2).1) (fun q hq => by
          change opCompPhaseMap O2 h2 j2 k2' (f1ContactSymplect (O3.phiY (p3 b1) (p3 b2)) (O3.cY (p3 b1) (p3 b2)) q) ∈ Vm
          rw [← h2_ref_sym_eq hO3' hRef3 (hts hq).1]; exact hM hq) m P hP
      let V2 := Ut2 ∩ (opCompPhaseMap O2 h2 j2 k2') ⁻¹' Vm
      have hC2c : ContinuousOn (opCompPhaseMap O2 h2 j2 k2') Ut2 :=
        (hOc2.1 j2 k2').2.2.mono fun q hq => ⟨(hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b1).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq.2.2.2.2.2.1⟩, ((hDov a2 a1 b2 b1).2.2 q hq).1⟩
      have hV2o : IsOpen V2 := hC2c.isOpen_inter_preimage hUt2O hmo
      have hV2c : f1IsConic V2 := fun q hq c hc => ⟨hUt2C q hq.1 c hc, by change opCompPhaseMap O2 h2 j2 k2' (q.1, c • q.2) ∈ Vm; rw [h2_opPhase_smul _ _ _ _ hc]; exact hmc _ hq.2 c hc⟩
      have hk2P : f1ZIsAnalytic m V2 (k2 j2 k2' P) :=
        ((hk2 j2 k2' Vm V2 hmo hmc (hms.trans fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1) hV2o hV2c
          (fun q hq => (hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b1).2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq.1.2.2.2.2.2.1⟩)
          fun _ hq => hq.2).2.2.2.2.1 m P hP).1
      have hPhiEq := hRef3.2.2.2.2.2.2.2.2.2.1 b1 b2 V2 Vt m (k2 j2 k2' P) hV2o hV2c (fun _ h => (hO3'.1.2.1 b2 b1).2.2 h.1.1)
        hto htc (fun _ h => (hts h).1) (fun q hq => ⟨hSymMapT (hts hq), hM hq⟩) hk2P
      have hAdEq : f1ZEqOn Vt
          (f1ZProd m 0 (f1ZProd 0 m (T2 j1 j2 k1' k2') (O3.phiOp k1' k2' (k2 j2 k2' P))) (f1ZAdjoint 0 (T2 j1 j2 k1' k2')))
          (g5Ad (T2 j1 j2 k1' k2') m (O3'.phiOp b1 b2 (k2 j2 k2' P))) :=
        h2_zProd_congr hto (h2_zProd_congr hto (fun _ _ _ => rfl) (fun d q hq => (hPhiEq d q hq).symm)) (fun _ _ _ => rfl)
      exact fun d q hq => (hE1 d q hq).trans (hAdEq d q hq)
    have hRes := hOpComp.1 (O1.UOp i1) (O1.OOp i2 i1) Um1 Um2 (opCompDtgt O1' O3' g a1 b1) Ut2 (O1.OOp i1 i2) Dm Dt ∅ ∅ ∅
      (opCompPhaseMap O1 h1 i1 j1) (opCompPhaseMap O1 h1 i2 j2) (opCompPhaseMap O2 h2 j1 k1') (opCompPhaseMap O2 h2 j2 k2')
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2))
      (k1 i1 j1) (k1 i2 j2) (k2 j1 k1') (k2 j2 k2') (O1.phiOp i1 i2) (O2.phiOp j1 j2) (O3'.phiOp b1 b2)
      (T1 i1 i2 j1 j2) (T1 i2 i1 j2 j1) f1ZZero (T2 j1 j2 k1' k2') (T2 j2 j1 k2' k1') f1ZZero f1ZZero f1ZZero f1ZZero
      (hO1.1.1 i1).1 (hO1.1.1 i1).2 (hO1.1.2.1 i2 i1).1 (hO1.1.2.1 i2 i1).2.1 (hOc1.1 i1 j1).1 (hOc1.1 i1 j1).2.1 (hOc1.2.1 i2 i1 j2 j1).1 (hOc1.2.1 i2 i1 j2 j1).2.1
      (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).1) (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).2.1) hUt2O hUt2C
      (hO1.1.2.1 i1 i2).1 (hO1.1.2.1 i1 i2).2.1 (hO1.1.2.1 i1 i2).2.2
      (hOc1.2.1 i1 i2 j1 j2).1 (hOc1.2.1 i1 i2 j1 j2).2.1 (fun _ h => ⟨⟨(hO2.1.2.1 j1 j2).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩)
      hDtO hDtC (fun _ h => ⟨(hO3'.1.2.1 b1 b2).2.2 h.1, h.2.1, h.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 h.2.2.2.2.2.1⟩)
      isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) isOpen_empty (fun _ h => h.elim) (Set.empty_subset _)
      (fun _ h => h.1.2.2.2) (fun _ h => h.1.2.2.2.2.2.1) (fun q hq => ⟨(hDtgt a1 b1).2.1 hq, (hDtgt a1 b1).2.2.2 q hq⟩) (hDov21 a2 a1 b2 b1)
      (fun _ h => (h2_oop hO1 i1 i2).2 h) hSymMap hSymMapT (fun _ h => h.1.2.2.2.2.2.1) (hDov21 a1 a2 b1 b2) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
      (hOc1.1 i1 j1).2.2 (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      ((hOc1.1 i2 j2).2.2.mono fun _ h => ⟨⟨(hO2.1.2.1 j2 j1).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i1).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩) (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      ((hOc2.1 j2 k2').2.2.mono fun q hq => ⟨(hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b1).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq.2.2.2.2.2.1⟩, ((hDov a2 a1 b2 b1).2.2 q hq).1⟩) (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      ((h2_sym_cont (hAt2.2.2.2.1 j1 j2).continuousOn ((h2_lb hO2).1 j1 j2).continuousOn fun _ hy => h2_c_ne hAt2 (h2_lb hO2) hy).mono fun _ h => ⟨(h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 h.1.1), (h2_oop hO2 j1 j2).1 h.1.1⟩) (fun _ _ _ hc => h2_sym_smul _ _ hc)
      (h2_sheaf_mono Subset.rfl (fun _ h => h.1) (hk1 i1 j1))
      (h2_sheaf_mono (hO1.1.2.1 i2 i1).2.2 (fun _ (h : _ ∈ Um2) => (⟨(hO2.1.2.1 j2 j1).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i1).2.2 h.1.2.2.2.2.2.1⟩ : _ ∈ opCompDtgt O1 O2 h1 i2 j2)) (hk1 i2 j2))
      (h2_sheaf_mono (fun _ h => h.1.1) (hDtgt a1 b1).1 (hk2 j1 k1'))
      (h2_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1) (fun q hq => (hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b1).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq.2.2.2.2.2.1⟩) (hk2 j2 k2'))
      (h2_sheaf_mono (hO1.1.2.1 i2 i1).2.2 Subset.rfl (hO1.2.1 i1 i2)) (h2_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j1).2.2 h.1.1) (fun _ h => h.1.1) (hO2.2.1 j1 j2))
      (h2_sheaf_mono (fun _ h => (hO3'.1.2.1 b2 b1).2.2 h.1) (fun _ h => h.1) (hO3'.2.1 b1 b2))
      (h2_unit_mono (hOc1.2.1 i1 i2 j1 j2).1 (hOc1.2.1 i1 i2 j1 j2).2.1 (fun _ h => h.1) (hc1U i1 i2 j1 j2))
      (h2_unit_mono (hOc1.2.1 i2 i1 j2 j1).1 (hOc1.2.1 i2 i1 j2 j1).2.1 (fun _ h => h.1) (hc1U i2 i1 j2 j1)) h2_empty_unit
      (h2_unit_mono hDtO hDtC (hDov a1 a2 b1 b2).1 (hc2U j1 j2 k1' k2')) (h2_unit_mono hUt2O hUt2C (hDov a2 a1 b2 b1).1 (hc2U j2 j1 k2' k1')) h2_empty_unit
      h2_empty_unit.1 h2_empty_unit.1 h2_empty_unit.1
      (fun Vs Vm hso hsc hss hmo hmc hms hM m P hP => (hT1 i1 i2 j1 j2).2.2.2.2 Vs Vm hso hsc (hss.trans (hO1.1.2.1 i2 i1).2.2) hmo hmc (hms.trans fun _ h => h.1) hM m P hP)
      hKb2Conj (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    refine ⟨hRes.2.1.1, hRes.2.1.2.1, hRes.2.1.2.2.1, hRes.2.1.2.2.2, fun Vs Vt hso hsc hss hto htc hts hM m P hP => ?_⟩
    have hResE := hRes.2.2.1 (Vs ∩ O1.OOp i2 i1) Vt (hso.inter (hO1.1.2.1 i2 i1).1)
      (fun q hq c hc => ⟨hsc q hq.1 c hc, (hO1.1.2.1 i2 i1).2.1 q hq.2 c hc⟩) Set.inter_subset_right hto htc hts
      (fun q hq => by
        have hq2 := hSymMapT (hts hq)
        change opCompPhaseMap O1 h1 i2 j2 (opCompPhaseMap O2 h2 j2 k2' (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) ∈ Vs ∩ O1.OOp i2 i1
        rw [← (hDtgt a2 b2).2.2.1 _ ⟨(hO3'.1.2.1 b2 b1).2.2 hq2.1, hq2.2.1, hq2.2.2.2.1, (hO1'.1.2.1 a2 a1).2.2 hq2.2.2.2.2.2.1⟩]
        exact ⟨hM hq, (hRef1.2.1 a2 a1).2 hq2.2.2.2.2.2.1⟩)
      (fun q hq => by
        have hD := hDov a1 a2 b1 b2
        have hC := h2_comp_phase_comm hO2 hO3 h2Arr (hD.1 (hts hq)).1 (hD.1 (hts hq)).2.1 (hD.1 (hts hq)).2.2.1 (hD.1 (hts hq)).2.2.2.1 (hD.1 (hts hq)).2.2.2.2.1 (hD.2.2 q (hts hq)).1 (hD.2.2 q (hts hq)).2
        rw [← h2_ref_sym_eq hO3' hRef3 (hts hq).1] at hC
        change opCompPhaseMap O2 h2 j2 k2' _ ∈ Um2; rw [hC]; exact hSymMap (hDov21 a1 a2 b1 b2 q (hts hq)))
      (fun q hq => by
        have hD := hDov a1 a2 b1 b2
        have hC := h2_comp_phase_comm hO2 hO3 h2Arr (hD.1 (hts hq)).1 (hD.1 (hts hq)).2.1 (hD.1 (hts hq)).2.2.1 (hD.1 (hts hq)).2.2.2.1 (hD.1 (hts hq)).2.2.2.2.1 (hD.2.2 q (hts hq)).1 (hD.2.2 q (hts hq)).2
        rwa [← h2_ref_sym_eq hO3' hRef3 (hts hq).1] at hC)
      m P (h2_zAn_mono (hso.inter (hO1.1.2.1 i2 i1).1) (fun q hq c hc => ⟨hsc q hq.1 c hc, (hO1.1.2.1 i2 i1).2.1 q hq.2 c hc⟩) Set.inter_subset_left hP)
    let V1ov := O1'.OOp a1 a2 ∩ (f1ContactSymplect (O1'.phiY a1 a2) (O1'.cY a1 a2)) ⁻¹' Vs
    have hSymC1' : ContinuousOn (f1ContactSymplect (O1'.phiY a1 a2) (O1'.cY a1 a2)) (O1'.OOp a1 a2) :=
      (h2_sym_cont ((h2_at hO1').2.2.2.1 a1 a2).continuousOn ((h2_lb hO1').1 a1 a2).continuousOn fun _ hy => h2_c_ne (h2_at hO1') (h2_lb hO1') hy).mono
        fun _ hq => ⟨(h2_uop hO1' a1).1 ((hO1'.1.2.1 a1 a2).2.2 hq), (h2_oop hO1' a1 a2).1 hq⟩
    have hV1o : IsOpen V1ov := hSymC1'.isOpen_inter_preimage (hO1'.1.2.1 a1 a2).1 hso
    have hV1c : f1IsConic V1ov := fun q hq c hc => ⟨(hO1'.1.2.1 a1 a2).2.1 q hq.1 c hc, by change f1ContactSymplect _ _ (q.1, c • q.2) ∈ Vs; rw [h2_sym_smul _ _ hc]; exact hsc _ hq.2 c hc⟩
    have hMap1 : Set.MapsTo (opCompPhaseMap O1' g a1 b1) Vt V1ov := fun q hq => by
      have hqt := hts hq
      have hC1 := h2_comp_phase_comm hO1' hO3' hgArr hqt.1 hqt.2.1 hqt.2.2.1 hqt.2.2.2.1 hqt.2.2.2.2.1 (hgInvV a1 b1 _ hqt.2.1 hqt.2.2.2.1) (hgInvV a2 b2 _ hqt.2.2.1 hqt.2.2.2.2.1)
      exact ⟨hqt.2.2.2.2.2.1, by change f1ContactSymplect (O1'.phiY a1 a2) (O1'.cY a1 a2) (opCompPhaseMap O1' g a1 b1 q) ∈ Vs; rw [← hC1]; exact hM hq⟩
    have hPhi1 := hRef1.2.2.2.2.2.2.2.2.2.1 a1 a2 Vs V1ov m P hso hsc hss hV1o hV1c Set.inter_subset_left (fun _ h => h.2) hP
    have hk3Phi := (hk3Sh a1 b1 V1ov Vt hV1o hV1c (Set.inter_subset_left.trans (hO1'.1.2.1 a1 a2).2.2) hto htc
      (fun _ h => ⟨(hO3'.1.2.1 b1 b2).2.2 (hts h).1, (hts h).2.1, (hts h).2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 (hts h).2.2.2.2.2.1⟩) hMap1).1 _ _ hPhi1
    exact fun d q hq => (hk3Phi d q hq).trans (hResE d q hq)
  · set i1 := p1 a1; set i2 := p1 a2; set i3 := p1 a3; set j1 := mid b1; set j2 := mid b2; set j3 := mid b3
    set k1' := p3 b1; set k2' := p3 b2; set k3' := p3 b3
    let Um1 := {q ∈ opCompDtgt O1 O2 h1 i1 j1 | atlasCoord O1.phiY (h1.fInv (j1, f1PhaseToContact q)) i1 ∈ h1.Vsrc i1}
    let Um2 := {q ∈ opCompDov O1 O2 h1 i2 i3 j2 j3 | atlasCoord O1.phiY (h1.fInv (j2, f1PhaseToContact q)) i2 ∈ h1.Vsrc i2 ∧
      atlasCoord O1.phiY (h1.fInv (j3, O2.phiY j2 j3 (f1PhaseToContact q))) i3 ∈ h1.Vsrc i3}
    let D3m := {q ∈ opCompD3 O1 O2 h1 i1 i2 i3 j1 j2 j3 | atlasCoord O1.phiY (h1.fInv (j1, f1PhaseToContact q)) i1 ∈ h1.Vsrc i1 ∧
      atlasCoord O1.phiY (h1.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h1.Vsrc i2 ∧
      atlasCoord O1.phiY (h1.fInv (j3, O2.phiY j1 j3 (f1PhaseToContact q))) i3 ∈ h1.Vsrc i3}
    let D3t := opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3; let Ut2 := opCompDov O1' O3' g a2 a3 b2 b3
    have hD3tO : IsOpen D3t := by rw [show D3t = _ from hD3O a1 a2 a3 b1 b2 b3]; exact (hOcG.2.2 a1 a2 a3 b1 b2 b3).1
    have hD3tC : f1IsConic D3t := by rw [show D3t = _ from hD3O a1 a2 a3 b1 b2 b3]; exact (hOcG.2.2 a1 a2 a3 b1 b2 b3).2.1
    have hUt2O : IsOpen Ut2 := by rw [show Ut2 = _ from hDovO a2 a3 b2 b3]; exact (hOcG.2.1 a2 a3 b2 b3).1
    have hUt2C : f1IsConic Ut2 := by rw [show Ut2 = _ from hDovO a2 a3 b2 b3]; exact (hOcG.2.1 a2 a3 b2 b3).2.1
    have h3in : ∀ q ∈ D3t, q ∈ opCompDov O1' O3' g a1 a2 b1 b2 ∧ q ∈ opCompDov O1' O3' g a1 a3 b1 b3 ∧
        f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q ∈ Ut2 := fun q hq =>
      let h := ⟨hq, hgInvV a1 b1 _ hq.2.1 hq.2.2.2.2.1, hgInvV a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1, hgInvV a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1⟩
      ⟨((hOcG.2.2 a1 a2 a3 b1 b2 b3).2.2.1 h).1, ((hOcG.2.2 a1 a2 a3 b1 b2 b3).2.2.2.1 h).1, ((hOcG.2.2 a1 a2 a3 b1 b2 b3).2.2.2.2 h).1⟩
    have hM3 : Set.MapsTo (opCompPhaseMap O2 h2 j1 k1') D3t D3m := fun q hq =>
      ⟨(hD3 a1 a2 a3 b1 b2 b3).2 hq, (hDov21 a1 a2 b1 b2 q (h3in q hq).1).2.1, (hDov21 a1 a2 b1 b2 q (h3in q hq).1).2.2, (hDov21 a1 a3 b1 b3 q (h3in q hq).2.1).2.2⟩
    have hPhiT2 := hRef3.2.2.2.2.2.2.2.2.2.1 b1 b2 Ut2 D3t 0 (T2 j2 j3 k2' k3') hUt2O hUt2C (fun _ h => (hO3'.1.2.1 b2 b3).2.2 h.1)
      hD3tO hD3tC (fun _ h => (hO3'.1.2.2.1 b1 b2 b3).2.2.1 h.1) (fun q hq => (h3in q hq).2.2) (h2_zAn_mono hUt2O hUt2C (hDov a2 a3 b2 b3).1 (hc2U j2 j3 k2' k3').1)
    have hC2' : f1ZEqOn D3t (f1ZProd 0 0 (f1ZProd 0 0 (T2 j1 j2 k1' k2') (O3'.phiOp b1 b2 (T2 j2 j3 k2' k3'))) (O3.COp k1' k2' k3'))
        (f1ZProd 0 0 (k2 j1 k1' (O2.COp j1 j2 j3)) (T2 j1 j3 k1' k3')) :=
      fun d q hq => (h2_zProd_congr hD3tO (h2_zProd_congr hD3tO (fun _ _ _ => rfl) hPhiT2) (fun _ _ _ => rfl) d q hq).trans (hC2 j1 j2 j3 k1' k2' k3' d q ((hD3 a1 a2 a3 b1 b2 b3).1 hq))
    have hKb2Conj3 : ∀ Vm Vt, IsOpen Vm → f1IsConic Vm → Vm ⊆ Um2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ D3t →
        Set.MapsTo (fun q => opCompPhaseMap O2 h2 j2 k2' (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) Vt Vm →
        ∀ m P, f1ZIsAnalytic m Vm P → f1ZEqOn Vt (k2 j1 k1' (O2.phiOp j1 j2 P))
          (g5Ad (T2 j1 j2 k1' k2') m (O3'.phiOp b1 b2 (k2 j2 k2' P))) := fun Vm Vt hmo hmc hms hto htc hts hM m P hP => by
      have hE1 := (hT2 j1 j2 k1' k2').2.2.2.2 Vm Vt hmo hmc (hms.trans fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1)
        hto htc (hts.trans fun q hq => (hDov a1 a2 b1 b2).1 (h3in q hq).1)
        (fun q hq => by
          change opCompPhaseMap O2 h2 j2 k2' (f1ContactSymplect (O3.phiY (p3 b1) (p3 b2)) (O3.cY (p3 b1) (p3 b2)) q) ∈ Vm
          rw [← h2_ref_sym_eq hO3' hRef3 (h3in q (hts hq)).1.1]; exact hM hq) m P hP
      let V2 := Ut2 ∩ (opCompPhaseMap O2 h2 j2 k2') ⁻¹' Vm
      have hC2c : ContinuousOn (opCompPhaseMap O2 h2 j2 k2') Ut2 :=
        (hOc2.1 j2 k2').2.2.mono fun q hq => ⟨(hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a3).2.2 hq.2.2.2.2.2.1⟩, ((hDov a2 a3 b2 b3).2.2 q hq).1⟩
      have hV2o : IsOpen V2 := hC2c.isOpen_inter_preimage hUt2O hmo
      have hV2c : f1IsConic V2 := fun q hq c hc => ⟨hUt2C q hq.1 c hc, by change opCompPhaseMap O2 h2 j2 k2' (q.1, c • q.2) ∈ Vm; rw [h2_opPhase_smul _ _ _ _ hc]; exact hmc _ hq.2 c hc⟩
      have hk2P : f1ZIsAnalytic m V2 (k2 j2 k2' P) :=
        ((hk2 j2 k2' Vm V2 hmo hmc (hms.trans fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1) hV2o hV2c
          (fun q hq => (hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b3).2.2 hq.1.1, hq.1.2.1, hq.1.2.2.2.1, (hO1'.1.2.1 a2 a3).2.2 hq.1.2.2.2.2.2.1⟩)
          fun _ hq => hq.2).2.2.2.2.1 m P hP).1
      have hPhiEq := hRef3.2.2.2.2.2.2.2.2.2.1 b1 b2 V2 Vt m (k2 j2 k2' P) hV2o hV2c (fun _ h => (hO3'.1.2.1 b2 b3).2.2 h.1.1)
        hto htc (fun _ h => (h3in _ (hts h)).1.1) (fun q hq => ⟨(h3in q (hts hq)).2.2, hM hq⟩) hk2P
      have hAdEq : f1ZEqOn Vt
          (f1ZProd m 0 (f1ZProd 0 m (T2 j1 j2 k1' k2') (O3.phiOp k1' k2' (k2 j2 k2' P))) (f1ZAdjoint 0 (T2 j1 j2 k1' k2')))
          (g5Ad (T2 j1 j2 k1' k2') m (O3'.phiOp b1 b2 (k2 j2 k2' P))) :=
        h2_zProd_congr hto (h2_zProd_congr hto (fun _ _ _ => rfl) (fun d q hq => (hPhiEq d q hq).symm)) (fun _ _ _ => rfl)
      exact fun d q hq => (hE1 d q hq).trans (hAdEq d q hq)
    have hRes := (hOpComp.1 (O1.UOp i1) (O1.OOp i2 i3) Um1 Um2 (opCompDtgt O1' O3' g a1 b1) Ut2 (O1.O3Op i1 i2 i3) D3m D3t (O1.O3Op i1 i2 i3) D3m D3t
      (opCompPhaseMap O1 h1 i1 j1) (opCompPhaseMap O1 h1 i2 j2) (opCompPhaseMap O2 h2 j1 k1') (opCompPhaseMap O2 h2 j2 k2')
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2))
      (k1 i1 j1) (k1 i2 j2) (k2 j1 k1') (k2 j2 k2') (O1.phiOp i1 i2) (O2.phiOp j1 j2) (O3'.phiOp b1 b2)
      (T1 i1 i2 j1 j2) (T1 i2 i3 j2 j3) (T1 i1 i3 j1 j3) (T2 j1 j2 k1' k2') (T2 j2 j3 k2' k3') (T2 j1 j3 k1' k3')
      (O1.COp i1 i2 i3) (O2.COp j1 j2 j3) (O3.COp k1' k2' k3')
      (hO1.1.1 i1).1 (hO1.1.1 i1).2 (hO1.1.2.1 i2 i3).1 (hO1.1.2.1 i2 i3).2.1 (hOc1.1 i1 j1).1 (hOc1.1 i1 j1).2.1 (hOc1.2.1 i2 i3 j2 j3).1 (hOc1.2.1 i2 i3 j2 j3).2.1
      (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).1) (by rw [hDtgtO a1 b1]; exact (hOcG.1 a1 b1).2.1) hUt2O hUt2C
      (hO1.1.2.2.1 i1 i2 i3).1 (hO1.1.2.2.1 i1 i2 i3).2.1 ((hO1.1.2.2.1 i1 i2 i3).2.2.1.trans (hO1.1.2.1 i1 i2).2.2)
      (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => let h1' := (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.1 h; ⟨⟨(hO2.1.2.1 j1 j2).2.2 h1'.1.1, h1'.1.2.1, h1'.1.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 h1'.1.2.2.2.2.2.1⟩, h1'.2.1⟩)
      hD3tO hD3tC (fun q hq => let h1' := (h3in q hq).1; ⟨(hO3'.1.2.1 b1 b2).2.2 h1'.1, h1'.2.1, h1'.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 h1'.2.2.2.2.2.1⟩)
      (hO1.1.2.2.1 i1 i2 i3).1 (hO1.1.2.2.1 i1 i2 i3).2.1 Subset.rfl (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 Subset.rfl
      hD3tO hD3tC Subset.rfl
      (fun _ h => h.1.2.2.2) (fun _ h => h.1.2.2.2.2.2.1) (fun q hq => ⟨(hDtgt a1 b1).2.1 hq, (hDtgt a1 b1).2.2.2 q hq⟩) (hDov21 a2 a3 b2 b3)
      (hO1.2.2.2.2.2.2.1 i1 i2 i3) (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.2.2 (fun q hq => (h3in q hq).2.2) (fun _ h => h.1.2.2.2.2.2.2.2) hM3 (fun _ h => h.1.2.2.2.2.2.2.2) hM3
      (fun q hq => (h3in q hq).2.2) (fun q hq => hDov21 a2 a3 b2 b3 _ (h3in q hq).2.2)
      (hOc1.1 i1 j1).2.2 (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      ((hOc1.1 i2 j2).2.2.mono fun _ h => ⟨⟨(hO2.1.2.1 j2 j3).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i3).2.2 h.1.2.2.2.2.2.1⟩, h.2.1⟩) (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      ((hOc2.1 j2 k2').2.2.mono fun q hq => ⟨(hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a3).2.2 hq.2.2.2.2.2.1⟩, ((hDov a2 a3 b2 b3).2.2 q hq).1⟩) (fun _ _ _ hc => h2_opPhase_smul _ _ _ _ hc)
      ((h2_sym_cont (hAt2.2.2.2.1 j1 j2).continuousOn ((h2_lb hO2).1 j1 j2).continuousOn fun _ hy => h2_c_ne hAt2 (h2_lb hO2) hy).mono fun _ h => ⟨(h2_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 ((hO2.1.2.2.1 j1 j2 j3).2.2.1 h.1.1)), (h2_oop hO2 j1 j2).1 ((hO2.1.2.2.1 j1 j2 j3).2.2.1 h.1.1)⟩) (fun _ _ _ hc => h2_sym_smul _ _ hc)
      (h2_sheaf_mono Subset.rfl (fun _ h => h.1) (hk1 i1 j1))
      (h2_sheaf_mono (hO1.1.2.1 i2 i3).2.2 (fun _ (h : _ ∈ Um2) => (⟨(hO2.1.2.1 j2 j3).2.2 h.1.1, h.1.2.1, h.1.2.2.2.1, (hO1.1.2.1 i2 i3).2.2 h.1.2.2.2.2.2.1⟩ : _ ∈ opCompDtgt O1 O2 h1 i2 j2)) (hk1 i2 j2))
      (h2_sheaf_mono (fun _ h => h.1.1) (hDtgt a1 b1).1 (hk2 j1 k1'))
      (h2_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1) (fun q hq => (hDtgt a2 b2).1 ⟨(hO3'.1.2.1 b2 b3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1'.1.2.1 a2 a3).2.2 hq.2.2.2.2.2.1⟩) (hk2 j2 k2'))
      (h2_sheaf_mono (hO1.1.2.1 i2 i3).2.2 (hO1.1.2.2.1 i1 i2 i3).2.2.1 (hO1.2.1 i1 i2))
      (h2_sheaf_mono (fun _ h => (hO2.1.2.1 j2 j3).2.2 h.1.1) (fun _ h => (hO2.1.2.2.1 j1 j2 j3).2.2.1 h.1.1) (hO2.2.1 j1 j2))
      (h2_sheaf_mono (fun _ h => (hO3'.1.2.1 b2 b3).2.2 h.1) (fun _ h => (hO3'.1.2.2.1 b1 b2 b3).2.2.1 h.1) (hO3'.2.1 b1 b2))
      (h2_unit_mono (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => ((hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.1 h).1) (hc1U i1 i2 j1 j2))
      (h2_unit_mono (hOc1.2.1 i2 i3 j2 j3).1 (hOc1.2.1 i2 i3 j2 j3).2.1 (fun _ h => h.1) (hc1U i2 i3 j2 j3))
      (h2_unit_mono (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => ((hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.2.1 h).1) (hc1U i1 i3 j1 j3))
      (h2_unit_mono hD3tO hD3tC (fun q hq => (hDov a1 a2 b1 b2).1 (h3in q hq).1) (hc2U j1 j2 k1' k2'))
      (h2_unit_mono hUt2O hUt2C (hDov a2 a3 b2 b3).1 (hc2U j2 j3 k2' k3'))
      (h2_unit_mono hD3tO hD3tC (fun q hq => (hDov a1 a3 b1 b3).1 (h3in q hq).2.1) (hc2U j1 j3 k1' k3'))
      (hO1.1.2.2.2.2.2.2.2.1 i1 i2 i3).1 (h2_zAn_mono (hOc1.2.2 i1 i2 i3 j1 j2 j3).1 (hOc1.2.2 i1 i2 i3 j1 j2 j3).2.1 (fun _ h => h.1.1) (hO2.1.2.2.2.2.2.2.2.1 j1 j2 j3).1)
      (h2_zAn_mono hD3tO hD3tC (fun q hq => hRef3.2.2.1 b1 b2 b3 hq.1) (hO3.1.2.2.2.2.2.2.2.1 k1' k2' k3').1)
      (fun Vs Vm hso hsc hss hmo hmc hms hM m P hP => (hT1 i1 i2 j1 j2).2.2.2.2 Vs Vm hso hsc (hss.trans (hO1.1.2.1 i2 i3).2.2) hmo hmc (hms.trans fun _ h => ((hOc1.2.2 i1 i2 i3 j1 j2 j3).2.2.1 h).1) hM m P hP)
      hKb2Conj3 (fun d q hq => hC1 i1 i2 i3 j1 j2 j3 d q hq.1) hC2').2.2.2
    have hCOp3Eq : f1ZEqOn D3t (O3'.COp b1 b2 b3) (O3.COp k1' k2' k3') := fun d q hq => hRef3.2.2.2.2.2.2.2.2.2.2.1 b1 b2 b3 d q hq.1
    have hCOp1Eq := (hk3Sh a1 b1 (O1'.O3Op a1 a2 a3) D3t (hO1'.1.2.2.1 a1 a2 a3).1 (hO1'.1.2.2.1 a1 a2 a3).2.1
      ((hO1'.1.2.2.1 a1 a2 a3).2.2.1.trans (hO1'.1.2.1 a1 a2).2.2) hD3tO hD3tC
      (fun q hq => let h1' := (h3in q hq).1; ⟨(hO3'.1.2.1 b1 b2).2.2 h1'.1, h1'.2.1, h1'.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 h1'.2.2.2.2.2.1⟩)
      (fun _ hq => hq.2.2.2.2.2.2.2)).1 _ _ (hRef1.2.2.2.2.2.2.2.2.2.2.1 a1 a2 a3)
    have hL : f1ZEqOn D3t
        (f1ZProd 0 0 (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3))) (O3'.COp b1 b2 b3))
        (f1ZProd 0 0 (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3))) (O3.COp k1' k2' k3')) :=
      h2_zProd_congr hD3tO (fun _ _ _ => rfl) hCOp3Eq
    have hR : f1ZEqOn D3t
        (f1ZProd 0 0 (k3 a1 b1 (O1.COp i1 i2 i3)) (T3 a1 a3 b1 b3))
        (f1ZProd 0 0 (k3 a1 b1 (O1'.COp a1 a2 a3)) (T3 a1 a3 b1 b3)) :=
      h2_zProd_congr hD3tO (fun d q hq => (hCOp1Eq d q hq).symm) (fun _ _ _ => rfl)
    exact fun d q hq => ((hL d q hq).trans (hRes d q hq)).trans (hR d q hq)

/-- Proof of S2 Helper H2a (`T_h_4c2c_moving_comp_op_helper_v1`). -/
theorem S_h_4c2c_moving_comp_op_helper_v1_v1
    (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1) :
    T_h_4c2c_moving_comp_op_helper_v1 := by
  intro Lam ι₁ ι₂ ι₃ m n O1 O2 O3 O1' O3' p1 p3 mid rho1 rho2 rho3 E1 E2 E3
    phi1 psi1 phi2 psi2 phi3 psi3 h1 s1 k1 T1 h2 s2 k2 T2 g s3
    hO1 hO2 hO3 hO1' hO3' hRef1 hRef3 h1Arr h2Arr hgArr
    hk1 hT1 hC1 hk2 hT2 hC2 hgInvV hDtgt hDov hD3
  exact h2_part1_op_all hOpComp hO1 hO2 hO3 hO1' hO3' hRef1 hRef3 h1Arr h2Arr hgArr
    hk1 hT1 hC1 hk2 hT2 hC2 hgInvV hDtgt hDov hD3

end ProjectiveTwistorEinsteinGerms.Cards

end
