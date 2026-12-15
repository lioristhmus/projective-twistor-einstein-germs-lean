module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Atlas, Phase-Space, and Conjugation Helpers -/

private lemma s33a1_conjQuad_dist (y z : F1QuadricPt) :
    dist (conjQuadricPt y) (conjQuadricPt z) = dist y z := by
  rcases y with ⟨a1, b1, c1, d1⟩; rcases z with ⟨a2, b2, c2, d2⟩
  simp [conjQuadricPt, Prod.dist_eq, Complex.dist_eq, ← map_sub, max_left_comm]

private lemma s33a1_conjQuadric_slit {I : F1ConeCoverIdx} {z : F1QuadricPt} :
    conjQuadricPt z ∈ f1SkyConeSlitDom (conjConeCoverIdx I) ↔ z ∈ f1SkyConeSlitDom I := by
  rcases I with ⟨⟨a, b⟩, s⟩; rcases z with ⟨z0, z1, z2, z3⟩
  have hCone : conjQuadricPt (z0, z1, z2, z3) ∈ f1SkyConeSet ↔ (z0, z1, z2, z3) ∈ f1SkyConeSet := by
    constructor <;> rintro ⟨hNe, hEq⟩ <;> refine ⟨fun h => hNe ?_, ?_⟩
    · have h0 : z0 = 0 := congrArg Prod.fst h
      have h1 : z1 = 0 := congrArg (fun p : F1QuadricPt => p.2.1) h
      have h2 : z2 = 0 := congrArg (fun p : F1QuadricPt => p.2.2.1) h
      have h3 : z3 = 0 := congrArg (fun p : F1QuadricPt => p.2.2.2) h
      exact Prod.ext (by simp [conjQuadricPt, h0]) (Prod.ext (by simp [conjQuadricPt, h2])
        (Prod.ext (by simp [conjQuadricPt, h1]) (by simp [conjQuadricPt, h3])))
    · have h' := congrArg star hEq; simpa [conjQuadricPt, map_mul, mul_comm] using h'
    · have h0 := congrArg (fun p : F1QuadricPt => star p.1) h
      have h1 := congrArg (fun p : F1QuadricPt => star p.2.1) h
      have h2 := congrArg (fun p : F1QuadricPt => star p.2.2.1) h
      have h3 := congrArg (fun p : F1QuadricPt => star p.2.2.2) h
      exact Prod.ext (by simpa [conjQuadricPt] using h0) (Prod.ext (by simpa [conjQuadricPt] using h2)
        (Prod.ext (by simpa [conjQuadricPt] using h1) (by simpa [conjQuadricPt] using h3)))
    · have h' := congrArg star hEq; simpa [conjQuadricPt, map_mul, mul_comm] using h'
  have hSlot : f1SkyConeSlot (b, a) (conjQuadricPt (z0, z1, z2, z3)) =
      star (f1SkyConeSlot (a, b) (z0, z1, z2, z3)) := by
    cases a <;> cases b <;> rfl
  have hSlit : ∀ w : ℂ, star w ∈ f1SlitPlane s ↔ w ∈ f1SlitPlane s := fun w => by
    cases s <;> simp [f1SlitPlane]
  exact and_congr hCone (by change f1SkyConeSlot (b, a) (conjQuadricPt (z0, z1, z2, z3)) ∈ f1SlitPlane s ↔ _; rw [hSlot]; exact hSlit _)

private lemma s33a1_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext k; simp [LorentzWavePair.sigma]

private lemma s33a1_cont_sigma : Continuous LorentzWavePair.sigma :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k.swap)

private lemma s33a1_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma s33a1_localSkyData {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  have hCal := s33a1_calObj hO
  obtain ⟨W0, hW0n, hW0hol⟩ := hCal.1.2.2.1
  obtain ⟨W0', hW0's, hW0'o, h0W0'⟩ := _root_.mem_nhds_iff.mp hW0n
  obtain ⟨Ws, hWss, hWso, h0Ws⟩ := _root_.mem_nhds_iff.mp hCal.1.2.2.2
  obtain ⟨W1, hW1n, hW1o, hW1p⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨W2, hW2n, hW2o, hW2m, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let W := W0' ∩ Ws ∩ W1 ∩ W2
  refine ⟨W, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW0'o.mem_nhds h0W0') (hWso.mem_nhds h0Ws)) hW1n) hW2n,
    ((hW0'o.inter hWso).inter hW1o).inter hW2o,
    fun ab1 ab2 p hp => hW0hol ab1 ab2 p ⟨hW0's hp.1.1.1.1, trivial⟩,
    fun x hx => ⟨hWss hx.1.1.2, hW1p x hx.1.2, hW2m x hx.2⟩⟩

private lemma s33a1_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma s33a1_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) :
    AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33a1_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)}
    (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s33a1_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩

private lemma s33a1_atlasCoord_mem_U {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} {i : ι}
    (h : AtlasInChart O p i) : atlasCoord phiA p i ∈ U i :=
  (hA.2.1 i p.1).2 (hA.2.2.2.2.1 p.1 i h)

private lemma s33a1_cY_ne_zero {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) {i j : ι} {y : P9Pt} (hy : y ∈ C.O i j) : C.c i j y ≠ 0 := by
  intro h0
  have h1 := hC.1.2.1.1.2.2 i j i y hy (hC.1.1.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hC.1.2.1.1.2.1 i y ((hC.1.1.2.1 i j).2 hy)] at h1
  exact one_ne_zero h1.symm

private lemma s33a1_comp_to_physArrow {ι κ : Type} {C1 : CalibratedAffineTuple ι}
    {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hMat : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) *
      (1 : Matrix Index Index ℂ)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ MPt := by
    have hJ : ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) = 1 := by
      unfold ActualNonlinearMetricPullback.jacobian; rw [fderiv_id]; exact LinearMap.toMatrix'_id
    rw [hJ, mul_one, FullSpinGroup.vectorMatrix_one, mul_one, Matrix.toLin'_one]; rfl
  exact ⟨hc.1, by simp [hc.2.1], rfl, hMat.symm ▸ hc.2.2.1, hc.2.2.2.1, hc.2.1.symm ▸ hc.2.2.2.2.1,
    hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma s33a1_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma s33a1_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun k => ?_)
  fin_cases k <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma s33a1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s33a1_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact]
  · fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]

private lemma s33a1_phaseHom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (a : ι) (b : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h a b (q.1, c • q.2) = ((opCompPhaseMap O1 h a b q).1, c • (opCompPhaseMap O1 h a b q).2) := by
  simp only [opCompPhaseMap, s33a1_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← s33a1_contactToPhase_smul]

private lemma s33a1_symplect_hom (φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect φ cF (q.1, c • q.2) =
      ((f1ContactSymplect φ cF q).1, c • (f1ContactSymplect φ cF q).2) := by
  simp only [f1ContactSymplect, s33a1_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← s33a1_contactToPhase_smul]

private lemma s33a1_cont_f1PhaseToContact : ContinuousOn f1PhaseToContact f1ConicSector := by
  refine continuousOn_pi.mpr fun k => ?_
  fin_cases k
  · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn
  · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn
  · exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn

private lemma s33a1_cont_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) :=
  (continuous_pi fun k => by fin_cases k <;> (dsimp [f1ContactToPhase]; fun_prop)).prodMk
    (continuous_pi fun k => by fin_cases k <;> (dsimp [f1ContactToPhase]; fun_prop))

private lemma s33a1_p9ToH2_norm_sub (y1 y2 : P9Pt) :
    ‖p9ToH2Pt y1 - p9ToH2Pt y2‖ = dist y1 y2 := by
  rw [dist_eq_norm]
  have hSub : p9ToH2Pt y1 - p9ToH2Pt y2 = p9ToH2Pt (y1 - y2) := by
    refine Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> rfl))
  rw [hSub]
  apply le_antisymm
  · rw [Prod.norm_def, Prod.norm_def]
    refine max_le (norm_le_pi_norm (y1 - y2) 0) (max_le ?_ ?_)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k; fin_cases k
      · exact norm_le_pi_norm (y1 - y2) 1
      · exact norm_le_pi_norm (y1 - y2) 4
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k; fin_cases k
      · exact norm_le_pi_norm (y1 - y2) 2
      · exact norm_le_pi_norm (y1 - y2) 3
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k; rw [Prod.norm_def, Prod.norm_def]; fin_cases k
    · exact le_max_left _ _
    · exact (norm_le_pi_norm (p9ToH2Pt (y1 - y2)).2.1 0).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (norm_le_pi_norm (p9ToH2Pt (y1 - y2)).2.2 0).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (norm_le_pi_norm (p9ToH2Pt (y1 - y2)).2.2 1).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (norm_le_pi_norm (p9ToH2Pt (y1 - y2)).2.1 1).trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma s33a1_tube_subset_of_open_conic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    (hUsec : U ⊆ f1ConicSector) {q0 : F1PhasePt} (hq0 : q0 ∈ U) :
    ∃ r > 0, h2ConicTube (p9ToH2Pt (f1PhaseToContact q0)) r ⊆ U := by
  have hp0 : q0.2 0 ≠ 0 := hUsec hq0
  have h1 : f1ContactToPhase (f1PhaseToContact q0) 1 ∈ U := by
    have hEq : f1ContactToPhase (f1PhaseToContact q0) 1 = (q0.1, (q0.2 0)⁻¹ • q0.2) := by
      have := s33a1_contactToPhase_smul (f1PhaseToContact q0) (q0.2 0) (q0.2 0)⁻¹
      rw [inv_mul_cancel₀ hp0, s33a1_contactToPhase_phaseToContact (hUsec hq0)] at this
      exact this
    rw [hEq]; exact hUc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hp0)
  have hCont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    s33a1_cont_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hUo.preimage hCont) (f1PhaseToContact q0) h1
  refine ⟨r, hr, fun q hq => ?_⟩
  have hDist : dist (f1PhaseToContact q) (f1PhaseToContact q0) < r := by
    rw [← s33a1_p9ToH2_norm_sub]; exact hq.2
  have hMem1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ U := hBall hDist
  have hEq : q = ((f1ContactToPhase (f1PhaseToContact q) 1).1,
      (q.2 0) • (f1ContactToPhase (f1PhaseToContact q) 1).2) := by
    rw [← s33a1_contactToPhase_smul, mul_one, s33a1_contactToPhase_phaseToContact hq.1]
  rw [hEq]; exact hUc _ hMem1 (q.2 0) hq.1

/-! ### Section 2: Openness, Cocycle Commutation, and Local Darboux Charts on `opCompDtgt` / `opCompDov` -/

private lemma s33a1_dtgt_open {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hVsrc : ∀ i, h.Vsrc i = O1.UY i) {a : ι} {b : κ} :
    IsOpen (opCompDtgt O1 O2 h a b) ∧ f1IsConic (opCompDtgt O1 O2 h a b) ∧
    ContinuousOn (opCompPhaseMap O1 h a b) (opCompDtgt O1 O2 h a b) := by
  have hA1 := (s33a1_calObj hO1).1.1; have hA2 := (s33a1_calObj hO2).1.1
  have hConic : f1IsConic (opCompDtgt O1 O2 h a b) := fun q hq c hc =>
    ⟨(hO2.1.1 b).2 q hq.1 c hc, by simpa [s33a1_phaseToContact_smul q hc] using hq.2.1,
     by simpa [s33a1_phaseToContact_smul q hc] using hq.2.2.1,
     by rw [s33a1_phaseHom O1 h a b q hc]; exact (hO1.1.1 a).2 _ hq.2.2.2 c hc⟩
  have hContAt : ∀ q ∈ opCompDtgt O1 O2 h a b, ContinuousAt (opCompPhaseMap O1 h a b) q := fun q hq => by
    obtain ⟨k0, hk0⟩ := hh.2.2.2.2.2.2.1.2 (b, f1PhaseToContact q) hq.2.1
    have hSame := s33a1_atlasSame_trans hA1
      (s33a1_atlasSame_symm hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hk0.1.self_of_nhds))
      (s33a1_atlasSame_chart hq.2.2.1)
    have hPhiC : ContinuousAt (O1.phiY k0 a) (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) k0) :=
      (hA1.2.2.2.1 k0 a _ hSame.1).continuousWithinAt.continuousAt ((hA1.2.1 k0 a).1.mem_nhds hSame.1)
    have hk0C : ContinuousAt (fun y : P9Pt => atlasCoord O1.phiY (h.fInv (b, y)) k0) (f1PhaseToContact q) :=
      hk0.2.continuousAt
    have hContF : ContinuousAt (fun y : P9Pt => atlasCoord O1.phiY (h.fInv (b, y)) a) (f1PhaseToContact q) :=
      (ContinuousAt.comp (g := O1.phiY k0 a) (f := fun y : P9Pt => atlasCoord O1.phiY (h.fInv (b, y)) k0) hPhiC hk0C).congr (by
        filter_upwards [hk0.1, hk0C.eventually ((hA1.2.1 k0 a).1.mem_nhds hSame.1)] with y hy1 hy2
        exact (s33a1_atlasSame_trans hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hy1)
          (s33a1_atlasSame_chart (phiA := O1.phiY) hy2)).2.symm)
    have hSrc : atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a ∈ h.Vsrc a :=
      hVsrc a ▸ s33a1_atlasCoord_mem_U hA1 hq.2.2.1
    have hInB : AtlasInChart O2.OY (h.f (a, atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a)) b := by
      obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hh.2.2.2.2.2.2.2.2.1 _ _
        ⟨(b, f1PhaseToContact q), s33a1_atlasSame_refl hA2 ((hh.2.2.2.2.1.1 b).2 hq.2.1), hq.2.1,
          s33a1_atlasSame_chart hq.2.2.1⟩
      exact (s33a1_atlasSame_trans hA2 (hh.2.2.2.2.2.1.1 _ _ hSrc hp0V hp0S) hp0I).1
    have hUnitOpen : IsOpen {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b} :=
      isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
        obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.1.2 (a, y) hy1
        have hS1 := s33a1_atlasSame_trans hA2
          (s33a1_atlasSame_symm hA2 (s33a1_atlasSame_chart (phiA := O2.phiY) hk1.1.self_of_nhds))
          (s33a1_atlasSame_chart hy2)
        have hk1C : ContinuousAt (fun z : P9Pt => atlasCoord O2.phiY (h.f (a, z)) k1) y := hk1.2.continuousAt
        filter_upwards [(hh.2.2.2.1.1 a).1.mem_nhds hy1, hk1.1,
          hk1C.eventually ((hA2.2.1 k1 b).1.mem_nhds hS1.1)] with z hz1 hz2 hz3
        exact ⟨hz1, (s33a1_atlasSame_trans hA2 (s33a1_atlasSame_chart (phiA := O2.phiY) hz2)
          (s33a1_atlasSame_chart (phiA := O2.phiY) hz3)).1⟩
    have hContU : ContinuousAt (h.unit a b) (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a) :=
      ((hh.2.2.2.2.2.2.2.2.2.1 a b).1 _ ⟨hSrc, hInB⟩).continuousWithinAt.continuousAt (hUnitOpen.mem_nhds ⟨hSrc, hInB⟩)
    have hPC : ContinuousAt f1PhaseToContact q := s33a1_cont_f1PhaseToContact.continuousAt
      ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds ((hO2.2.2.2.2.1 b).1 hq.1))
    have h1 : ContinuousAt (fun z : F1PhasePt => atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) q :=
      ContinuousAt.comp (g := fun y : P9Pt => atlasCoord O1.phiY (h.fInv (b, y)) a) hContF hPC
    have hUcomp : ContinuousAt (fun z : F1PhasePt => h.unit a b (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a)) q :=
      ContinuousAt.comp (g := h.unit a b) hContU h1
    have hEq : opCompPhaseMap O1 h a b = fun z =>
        f1ContactToPhase (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a)
          (h.unit a b (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) * z.2 0) := rfl
    rw [hEq]
    exact s33a1_cont_f1ContactToPhase.continuousAt.comp (h1.prodMk
      (hUcomp.mul ((continuous_apply 0).comp continuous_snd).continuousAt))
  have hOpen : IsOpen (opCompDtgt O1 O2 h a b) := isOpen_iff_mem_nhds.mpr fun q hq => by
    have hInOpen : IsOpen {y | y ∈ h.Vtgt b ∧ AtlasInChart O1.OY (h.fInv (b, y)) a} :=
      isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
        obtain ⟨k0, hk0⟩ := hh.2.2.2.2.2.2.1.2 (b, y) hy1
        have hSame := s33a1_atlasSame_trans hA1
          (s33a1_atlasSame_symm hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hk0.1.self_of_nhds))
          (s33a1_atlasSame_chart hy2)
        have hk0C : ContinuousAt (fun z : P9Pt => atlasCoord O1.phiY (h.fInv (b, z)) k0) y := hk0.2.continuousAt
        filter_upwards [(hh.2.2.2.2.1.1 b).1.mem_nhds hy1, hk0.1,
          hk0C.eventually ((hA1.2.1 k0 a).1.mem_nhds hSame.1)] with z hz1 hz2 hz3
        exact ⟨hz1, (s33a1_atlasSame_trans hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hz2)
          (s33a1_atlasSame_chart (phiA := O1.phiY) hz3)).1⟩
    have hPC := s33a1_cont_f1PhaseToContact.continuousAt
      ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds ((hO2.2.2.2.2.1 b).1 hq.1))
    filter_upwards [(hO2.1.1 b).1.mem_nhds hq.1, hPC.eventually (hInOpen.mem_nhds ⟨hq.2.1, hq.2.2.1⟩),
      (hContAt q hq).eventually ((hO1.1.1 a).1.mem_nhds hq.2.2.2)] with z hz1 hz2 hz3
    exact ⟨hz1, hz2.1, hz2.2, hz3⟩
  exact ⟨hOpen, hConic, fun q hq => (hContAt q hq).continuousWithinAt⟩

private lemma s33a1_symplect_cont {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (j1 j2 : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2)) (O.OOp j1 j2) := by
  have hA := (s33a1_calObj hO).1.1
  intro q hq
  have hy : f1PhaseToContact q ∈ O.OY j1 j2 := (hO.2.2.2.2.2.1 j1 j2).1 hq
  have hPC := s33a1_cont_f1PhaseToContact.continuousAt
    ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds
      ((hO.2.2.2.2.1 j1).1 ((hO.1.2.1 j1 j2).2.2 hq)))
  have hPhi := (hA.2.2.2.1 j1 j2 _ hy).continuousWithinAt.continuousAt ((hA.2.1 j1 j2).1.mem_nhds hy)
  have hC := ((s33a1_calObj hO).1.2.1.1.1 j1 j2 _ hy).continuousWithinAt.continuousAt ((hA.2.1 j1 j2).1.mem_nhds hy)
  exact (s33a1_cont_f1ContactToPhase.continuousAt.comp
    ((ContinuousAt.comp (g := O.phiY j1 j2) hPhi hPC).prodMk
      (((ContinuousAt.comp (g := O.cY j1 j2) hC hPC).inv₀ (s33a1_cY_ne_zero (s33a1_calObj hO) hy)).mul
        ((continuous_apply 0).comp continuous_snd).continuousAt))).continuousWithinAt

private lemma s33a1_phase_symplect_comm {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hVsrc : ∀ i, h.Vsrc i = O1.UY i) {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hqO : q ∈ O2.OOp j1 j2)
    (hy1 : f1PhaseToContact q ∈ h.Vtgt j1)
    (hy2 : O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2)
    (hi1 : AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1)
    (hi2 : AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2) :
    opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
      f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) := by
  have hA1 := (s33a1_calObj hO1).1.1; have hA2 := (s33a1_calObj hO2).1.1
  let y1 := f1PhaseToContact q; let y2 := O2.phiY j1 j2 y1
  have hyOY : y1 ∈ O2.OY j1 j2 := (hO2.2.2.2.2.2.1 j1 j2).1 hqO
  have hC2ne : O2.cY j1 j2 y1 ≠ 0 := s33a1_cY_ne_zero (s33a1_calObj hO2) hyOY
  have hp0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j1).1 ((hO2.1.2.1 j1 j2).2.2 hqO)
  have hSameInv : AtlasSame O1.OY O1.phiY (h.fInv (j1, y1)) (h.fInv (j2, y2)) :=
    hh.2.2.2.2.2.2.1.1 (j1, y1) (j2, y2) hy1 hy2 ⟨hyOY, rfl⟩
  let z1 := atlasCoord O1.phiY (h.fInv (j1, y1)) i1
  let z2 := atlasCoord O1.phiY (h.fInv (j2, y2)) i2
  have hSameZ : AtlasSame O1.OY O1.phiY (i1, z1) (i2, z2) :=
    s33a1_atlasSame_trans hA1 (s33a1_atlasSame_symm hA1 (s33a1_atlasSame_chart hi1))
      (s33a1_atlasSame_trans hA1 hSameInv (s33a1_atlasSame_chart hi2))
  have hz1_src : z1 ∈ h.Vsrc i1 := hVsrc i1 ▸ s33a1_atlasCoord_mem_U hA1 hi1
  have hz2_src : z2 ∈ h.Vsrc i2 := hVsrc i2 ▸ s33a1_atlasCoord_mem_U hA1 hi2
  have hFwd1 : AtlasSame O2.OY O2.phiY (h.f (i1, z1)) (j1, y1) := by
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hh.2.2.2.2.2.2.2.2.1 _ _
      ⟨(j1, y1), s33a1_atlasSame_refl hA2 ((hh.2.2.2.2.1.1 j1).2 hy1), hy1, s33a1_atlasSame_chart hi1⟩
    exact s33a1_atlasSame_trans hA2 (hh.2.2.2.2.2.1.1 _ _ hz1_src hp0V hp0S) hp0I
  have hFwd2 : AtlasSame O2.OY O2.phiY (h.f (i2, z2)) (j2, y2) :=
    s33a1_atlasSame_trans hA2 (hh.2.2.2.2.2.1.1 _ _ hz2_src hz1_src (s33a1_atlasSame_symm hA1 hSameZ))
      (s33a1_atlasSame_trans hA2 hFwd1 ⟨hyOY, rfl⟩)
  have hCoc := (hh.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 z1 z2 hz1_src hz2_src hSameZ hFwd1.1 hFwd2.1).1
  have hU1ne : h.unit i1 j1 z1 ≠ 0 := (hh.2.2.2.2.2.2.2.2.2.2.1 i1 z1 j1 hz1_src hFwd1.1).1
  have hC1ne : O1.cY i1 i2 z1 ≠ 0 := s33a1_cY_ne_zero (s33a1_calObj hO1) hSameZ.1
  change h.unit i2 j2 z2 * O1.cY i1 i2 z1 =
    O2.cY j1 j2 (atlasCoord O2.phiY (h.f (i1, z1)) j1) * h.unit i1 j1 z1 at hCoc
  have hFy1 : atlasCoord O2.phiY (h.f (i1, z1)) j1 = y1 := hFwd1.2
  rw [hFy1] at hCoc
  have hPC1 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2 :=
    s33a1_phaseToContact_contactToPhase y2 (mul_ne_zero (inv_ne_zero hC2ne) hp0)
  have hPC2 : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = z1 :=
    s33a1_phaseToContact_contactToPhase z1 (mul_ne_zero hU1ne hp0)
  change f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2 (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        ((O2.cY j1 j2 y1)⁻¹ * q.2 0)) =
    f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ * (h.unit i1 j1 z1 * q.2 0))
  rw [hPC1, hPC2]
  change f1ContactToPhase z2 (h.unit i2 j2 z2 * ((O2.cY j1 j2 y1)⁻¹ * q.2 0)) =
    f1ContactToPhase (O1.phiY i1 i2 z1) ((O1.cY i1 i2 z1)⁻¹ * (h.unit i1 j1 z1 * q.2 0))
  rw [hSameZ.2]
  congr 1
  have hS : h.unit i2 j2 z2 * (O2.cY j1 j2 y1)⁻¹ = (O1.cY i1 i2 z1)⁻¹ * h.unit i1 j1 z1 := by
    field_simp [hC2ne, hC1ne]; exact hCoc
  calc h.unit i2 j2 z2 * ((O2.cY j1 j2 y1)⁻¹ * q.2 0)
      = (h.unit i2 j2 z2 * (O2.cY j1 j2 y1)⁻¹) * q.2 0 := by ring
    _ = ((O1.cY i1 i2 z1)⁻¹ * h.unit i1 j1 z1) * q.2 0 := by rw [hS]
    _ = (O1.cY i1 i2 z1)⁻¹ * (h.unit i1 j1 z1 * q.2 0) := by ring

private lemma s33a1_dov_iff {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) {h : CalibratedAffineHom ι κ}
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt} :
    q ∈ opCompDov O1 O2 h i1 i2 j1 j2 ↔
      q ∈ opCompDtgt O1 O2 h i1 j1 ∧ q ∈ O2.OOp j1 j2 ∧
      f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ opCompDtgt O1 O2 h i2 j2 ∧
      opCompPhaseMap O1 h i1 j1 q ∈ O1.OOp i1 i2 := by
  constructor
  · rintro ⟨hqO, hy1, hy2, hi1, hi2, hph1, hph2⟩
    have hyOY : f1PhaseToContact q ∈ O2.OY j1 j2 := (hO2.2.2.2.2.2.1 j1 j2).1 hqO
    have hCne : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := s33a1_cY_ne_zero (s33a1_calObj hO2) hyOY
    have hp0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j1).1 ((hO2.1.2.1 j1 j2).2.2 hqO)
    have hPC : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      s33a1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hCne) hp0)
    exact ⟨⟨(hO2.1.2.1 j1 j2).2.2 hqO, hy1, hi1, (hO1.1.2.1 i1 i2).2.2 hph1⟩, hqO,
      ⟨(hO2.1.2.1 j2 j1).2.2 ((hO2.2.2.2.2.2.1 j1 j2).2 hqO), hPC ▸ hy2, hPC ▸ hi2, hph2⟩, hph1⟩
  · rintro ⟨h1, hqO, h2, hph1⟩
    have hyOY : f1PhaseToContact q ∈ O2.OY j1 j2 := (hO2.2.2.2.2.2.1 j1 j2).1 hqO
    have hCne : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := s33a1_cY_ne_zero (s33a1_calObj hO2) hyOY
    have hp0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j1).1 ((hO2.1.2.1 j1 j2).2.2 hqO)
    have hPC : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      s33a1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hCne) hp0)
    exact ⟨hqO, h1.2.1, hPC ▸ h2.2.1, h1.2.2.1, hPC ▸ h2.2.2.1, hph1, h2.2.2.2⟩

private lemma s33a1_dov_darboux_local {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hVsrc : ∀ i, h.Vsrc i = O1.UY i) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (i1 i2 : ι) (j1 j2 : κ) :
    let Dov := opCompDov O1 O2 h i1 i2 j1 j2
    let Φ : F1PhasePt → F1PhasePt := fun q =>
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)
    IsOpen Dov ∧ f1IsConic Dov ∧ Dov ⊆ f1ConicSector ∧
    ∀ q0 ∈ Dov,
      let y0' := f1PhaseToContact q0
      ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
        0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
        AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
        AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧ c_c y0' ≠ 0 ∧
        (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
          p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
        (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y0') r0 ⊆ Dov ∧
        h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ O1.UOp i2 ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q := by
  intro Dov Φ
  have hA1 := (s33a1_calObj hO1).1.1; have hA2 := (s33a1_calObj hO2).1.1
  have hDt1 := s33a1_dtgt_open hO1 hO2 hh hVsrc (a := i1) (b := j1)
  have hDt2 := s33a1_dtgt_open hO1 hO2 hh hVsrc (a := i2) (b := j2)
  have hDovOpen : IsOpen Dov := by
    have hEq : Dov = ((opCompDtgt O1 O2 h i1 j1 ∩ O2.OOp j1 j2) ∩
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) ⁻¹' opCompDtgt O1 O2 h i2 j2)) ∩
        (opCompPhaseMap O1 h i1 j1 ⁻¹' O1.OOp i1 i2) := by
      ext q; exact (s33a1_dov_iff hO1 hO2).trans (by simp [Set.mem_inter_iff, Set.mem_preimage]; tauto)
    rw [hEq]
    have h1 := ((s33a1_symplect_cont hO2 j1 j2).mono Set.inter_subset_right).isOpen_inter_preimage
      (hDt1.1.inter (hO2.1.2.1 j1 j2).1) hDt2.1
    exact (hDt1.2.2.mono (fun _ h => h.1.1)).isOpen_inter_preimage h1 (hO1.1.2.1 i1 i2).1
  have hDovConic : f1IsConic Dov := fun q hq c hc => by
    rw [s33a1_dov_iff hO1 hO2] at hq ⊢
    exact ⟨hDt1.2.1 q hq.1 c hc, (hO2.1.2.1 j1 j2).2.1 q hq.2.1 c hc,
      by rw [s33a1_symplect_hom _ _ q hc]; exact hDt2.2.1 _ hq.2.2.1 c hc,
      by rw [s33a1_phaseHom _ _ _ _ q hc]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.2.2.2 c hc⟩
  have hDovSec : Dov ⊆ f1ConicSector := fun _ hq => (hO2.2.2.2.2.1 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1)
  refine ⟨hDovOpen, hDovConic, hDovSec, fun q0 hq0 => ?_⟩
  let y0 := f1PhaseToContact q0
  let y1 := O2.phiY j1 j2 y0
  have hy0 : y0 ∈ O2.OY j1 j2 := (hO2.2.2.2.2.2.1 j1 j2).1 hq0.1
  have hy1_tgt : y1 ∈ h.Vtgt j2 := hq0.2.2.1
  have hy1_in : AtlasInChart O1.OY (h.fInv (j2, y1)) i2 := hq0.2.2.2.2.1
  let Φ_c : P9Pt → P9Pt := fun y => atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 y)) i2
  let c_c : P9Pt → ℂ := fun y => (h.unit i2 j2 (Φ_c y))⁻¹ * O2.cY j1 j2 y
  let U_y : Set P9Pt := {y | y ∈ O2.OY j1 j2 ∧ O2.phiY j1 j2 y ∈ h.Vtgt j2 ∧
    AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 y)) i2}
  have hInOpen : IsOpen U_y := isOpen_iff_mem_nhds.mpr fun y ⟨ha, hb, hc⟩ => by
    obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.2.1.2 (j2, O2.phiY j1 j2 y) hb
    have hS1 := s33a1_atlasSame_trans hA1
      (s33a1_atlasSame_symm hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hk1.1.self_of_nhds))
      (s33a1_atlasSame_chart hc)
    have hPhi : ContinuousAt (O2.phiY j1 j2) y :=
      (hA2.2.2.2.1 j1 j2 y ha).continuousWithinAt.continuousAt ((hA2.2.1 j1 j2).1.mem_nhds ha)
    have hk1C : ContinuousAt (fun w : P9Pt => atlasCoord O1.phiY (h.fInv (j2, w)) k1) (O2.phiY j1 j2 y) :=
      hk1.2.continuousAt
    filter_upwards [(hA2.2.1 j1 j2).1.mem_nhds ha, hPhi.eventually ((hh.2.2.2.2.1.1 j2).1.mem_nhds hb),
      hPhi.eventually hk1.1, (ContinuousAt.comp (g := fun w : P9Pt => atlasCoord O1.phiY (h.fInv (j2, w)) k1) hk1C hPhi).eventually
        ((hA1.2.1 k1 i2).1.mem_nhds hS1.1)] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, (s33a1_atlasSame_trans hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hz3)
      (s33a1_atlasSame_chart (phiA := O1.phiY) hz4)).1⟩
  have hDiff_Φ : DifferentiableOn ℂ Φ_c U_y := fun y hy => by
    obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.2.1.2 (j2, O2.phiY j1 j2 y) hy.2.1
    have hS1 := s33a1_atlasSame_trans hA1
      (s33a1_atlasSame_symm hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hk1.1.self_of_nhds))
      (s33a1_atlasSame_chart hy.2.2)
    have hD1 : DifferentiableAt ℂ (O2.phiY j1 j2) y :=
      (hA2.2.2.2.1 j1 j2 y hy.1).differentiableAt ((hA2.2.1 j1 j2).1.mem_nhds hy.1)
    have hDk1 : DifferentiableAt ℂ (fun w : P9Pt => atlasCoord O1.phiY (h.fInv (j2, w)) k1) (O2.phiY j1 j2 y) := hk1.2
    have hD1k : DifferentiableAt ℂ (fun w : P9Pt => atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 w)) k1) y :=
      DifferentiableAt.comp y hDk1 hD1
    have hD2 : DifferentiableAt ℂ (O1.phiY k1 i2) (atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 y)) k1) :=
      (hA1.2.2.2.1 k1 i2 _ hS1.1).differentiableAt ((hA1.2.1 k1 i2).1.mem_nhds hS1.1)
    refine ((DifferentiableAt.comp y hD2 hD1k).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hD1.continuousAt.eventually hk1.1,
      hD1k.continuousAt.eventually ((hA1.2.1 k1 i2).1.mem_nhds hS1.1)] with z hz1 hz2
    exact (s33a1_atlasSame_trans hA1 (s33a1_atlasSame_chart (phiA := O1.phiY) hz1)
      (s33a1_atlasSame_chart (phiA := O1.phiY) hz2)).2
  have hFwd : ∀ y ∈ U_y, Φ_c y ∈ h.Vsrc i2 ∧ AtlasInChart O2.OY (h.f (i2, Φ_c y)) j2 ∧
      atlasCoord O2.phiY (h.f (i2, Φ_c y)) j2 = O2.phiY j1 j2 y := fun y hy => by
    have hSrc : Φ_c y ∈ h.Vsrc i2 := hVsrc i2 ▸ s33a1_atlasCoord_mem_U hA1 hy.2.2
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hh.2.2.2.2.2.2.2.2.1 _ _
      ⟨(j2, O2.phiY j1 j2 y), s33a1_atlasSame_refl hA2 ((hh.2.2.2.2.1.1 j2).2 hy.2.1), hy.2.1,
        s33a1_atlasSame_chart hy.2.2⟩
    have hS := s33a1_atlasSame_trans hA2 (hh.2.2.2.2.2.1.1 _ _ hSrc hp0V hp0S) hp0I
    exact ⟨hSrc, hS.1, hS.2⟩
  have hDiff_c : DifferentiableOn ℂ c_c U_y := fun y hy => by
    have hUnitOpen : IsOpen {z | z ∈ h.Vsrc i2 ∧ AtlasInChart O2.OY (h.f (i2, z)) j2} :=
      isOpen_iff_mem_nhds.mpr fun z ⟨hz1, hz2⟩ => by
        obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.1.2 (i2, z) hz1
        have hS1 := s33a1_atlasSame_trans hA2
          (s33a1_atlasSame_symm hA2 (s33a1_atlasSame_chart (phiA := O2.phiY) hk1.1.self_of_nhds))
          (s33a1_atlasSame_chart hz2)
        have hk1C : ContinuousAt (fun w : P9Pt => atlasCoord O2.phiY (h.f (i2, w)) k1) z := hk1.2.continuousAt
        filter_upwards [(hh.2.2.2.1.1 i2).1.mem_nhds hz1, hk1.1,
          hk1C.eventually ((hA2.2.1 k1 j2).1.mem_nhds hS1.1)] with w hw1 hw2 hw3
        exact ⟨hw1, (s33a1_atlasSame_trans hA2 (s33a1_atlasSame_chart (phiA := O2.phiY) hw2)
          (s33a1_atlasSame_chart (phiA := O2.phiY) hw3)).1⟩
    have hF := hFwd y hy
    have hUat : DifferentiableAt ℂ (h.unit i2 j2) (Φ_c y) :=
      ((hh.2.2.2.2.2.2.2.2.2.1 i2 j2).1 _ ⟨hF.1, hF.2.1⟩).differentiableAt (hUnitOpen.mem_nhds ⟨hF.1, hF.2.1⟩)
    have hUne : h.unit i2 j2 (Φ_c y) ≠ 0 := (hh.2.2.2.2.2.2.2.2.2.2.1 i2 (Φ_c y) j2 hF.1 hF.2.1).1
    have hΦat := (hDiff_Φ y hy).differentiableAt (hInOpen.mem_nhds hy)
    have hCat := ((s33a1_calObj hO2).1.2.1.1.1 j1 j2 y hy.1).differentiableAt ((hA2.2.1 j1 j2).1.mem_nhds hy.1)
    exact (((hUat.comp y hΦat).inv hUne).mul hCat).differentiableWithinAt
  have hDarb : ∀ y ∈ U_y, c_c y ≠ 0 ∧ ∀ v : P9Pt,
      p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v := by
    intro y hy
    have hF := hFwd y hy
    have hUne := (hh.2.2.2.2.2.2.2.2.2.2.1 i2 (Φ_c y) j2 hF.1 hF.2.1).1
    have hCne := s33a1_cY_ne_zero (s33a1_calObj hO2) hy.1
    refine ⟨mul_ne_zero (inv_ne_zero hUne) hCne, fun v => ?_⟩
    have hPull1 := (s33a1_calObj hO2).1.2.1.2.2.2.2 j1 j2 y hy.1 v
    change O2.alphaY j2 (O2.phiY j1 j2 y) (fderiv ℂ (O2.phiY j1 j2) y v) =
      O2.cY j1 j2 y * O2.alphaY j1 y v at hPull1
    have hy2U : O2.phiY j1 j2 y ∈ O2.UY j2 := (hA2.2.1 j2 j1).2 (hA2.2.2.2.2.1 j1 j2 hy.1)
    rw [hO2.2.2.2.1 j2 (O2.phiY j1 j2 y) hy2U,
        hO2.2.2.2.1 j1 y ((hA2.2.1 j1 j2).2 hy.1)] at hPull1
    have hPull2 := (hh.2.2.2.2.2.2.2.2.2.2.1 i2 (Φ_c y) j2 hF.1 hF.2.1).2 (fderiv ℂ Φ_c y v)
    change O2.alphaY j2 (atlasCoord O2.phiY (h.f (i2, Φ_c y)) j2) _ =
      h.unit i2 j2 (Φ_c y) * O1.alphaY i2 (Φ_c y) (fderiv ℂ Φ_c y v) at hPull2
    have hCoordU2 : atlasCoord O2.phiY (h.f (i2, Φ_c y)) j2 ∈ O2.UY j2 := s33a1_atlasCoord_mem_U hA2 hF.2.1
    have hCoordU1 : Φ_c y ∈ O1.UY i2 := s33a1_atlasCoord_mem_U hA1 hy.2.2
    rw [hO2.2.2.2.1 j2 (atlasCoord O2.phiY (h.f (i2, Φ_c y)) j2) hCoordU2,
        hO1.2.2.2.1 i2 (Φ_c y) hCoordU1, hF.2.2] at hPull2
    have hCompF : fderiv ℂ (fun z => atlasCoord O2.phiY (h.f (i2, z)) j2) (Φ_c y) (fderiv ℂ Φ_c y v) =
        fderiv ℂ (O2.phiY j1 j2) y v := by
      have hΦat := (hDiff_Φ y hy).differentiableAt (hInOpen.mem_nhds hy)
      obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.1.2 (i2, Φ_c y) hF.1
      have hS1 := s33a1_atlasSame_trans hA2
        (s33a1_atlasSame_symm hA2 (s33a1_atlasSame_chart (phiA := O2.phiY) hk1.1.self_of_nhds))
        (s33a1_atlasSame_chart hF.2.1)
      have hk1D : DifferentiableAt ℂ (fun z : P9Pt => atlasCoord O2.phiY (h.f (i2, z)) k1) (Φ_c y) := hk1.2
      have hDat : DifferentiableAt ℂ (fun z : P9Pt => atlasCoord O2.phiY (h.f (i2, z)) j2) (Φ_c y) := by
        have hD := DifferentiableAt.comp (Φ_c y)
          ((hA2.2.2.2.1 k1 j2 _ hS1.1).differentiableAt ((hA2.2.1 k1 j2).1.mem_nhds hS1.1)) hk1D
        refine hD.congr_of_eventuallyEq ?_
        filter_upwards [hk1.1, hk1D.continuousAt.eventually ((hA2.2.1 k1 j2).1.mem_nhds hS1.1)] with z hz1 hz2
        exact (s33a1_atlasSame_trans hA2 (s33a1_atlasSame_chart (phiA := O2.phiY) hz1)
          (s33a1_atlasSame_chart (phiA := O2.phiY) hz2)).2
      have hEvEq : (fun z => atlasCoord O2.phiY (h.f (i2, Φ_c z)) j2) =ᶠ[𝓝 y] O2.phiY j1 j2 := by
        filter_upwards [hInOpen.mem_nhds hy] with z hz; exact (hFwd z hz).2.2
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y hDat hΦat]
      change (fderiv ℂ (fun z => atlasCoord O2.phiY (h.f (i2, Φ_c z)) j2) y) v = _
      rw [hEvEq.fderiv_eq]
    change p81ContactForm (O2.phiY j1 j2 y)
        ((fderiv ℂ (fun z => atlasCoord O2.phiY (h.f (i2, z)) j2) (Φ_c y)) ((fderiv ℂ Φ_c y) v)) =
      h.unit i2 j2 (Φ_c y) * p81ContactForm (Φ_c y) ((fderiv ℂ Φ_c y) v) at hPull2
    rw [hCompF, hPull1] at hPull2
    calc p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v)
        = (h.unit i2 j2 (Φ_c y))⁻¹ * (h.unit i2 j2 (Φ_c y) * p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hUne, one_mul]
      _ = c_c y * p81ContactForm y v := by rw [← hPull2]; dsimp [c_c]; ring
  have hAnΦ : AnalyticOnNhd ℂ Φ_c U_y := hC2a.1.2.1 P9Pt 5 U_y Φ_c hInOpen hDiff_Φ
  have hAnc : AnalyticOnNhd ℂ c_c U_y := hC2a.1.1 P9Pt U_y c_c hInOpen hDiff_c
  obtain ⟨r1, ΦInv_c, hr1_pos, hB1, hAnInv, hLI, hRI⟩ :=
    hC2a.2.2.1 U_y y0 Φ_c c_c hInOpen ⟨hy0, hy1_tgt, hy1_in⟩ hAnΦ hAnc (hDarb y0 ⟨hy0, hy1_tgt, hy1_in⟩).1
      (fun y hy v => (hDarb y hy).2 v)
  obtain ⟨r2, hr2, hTube2⟩ := s33a1_tube_subset_of_open_conic hDovOpen hDovConic hDovSec hq0
  have hΦq0_pt : f1PhaseToContact (Φ q0) = Φ_c y0 := by
    have hUne := (hh.2.2.2.2.2.2.2.2.2.2.1 i2 (Φ_c y0) j2 (hFwd y0 ⟨hy0, hy1_tgt, hy1_in⟩).1
      (hFwd y0 ⟨hy0, hy1_tgt, hy1_in⟩).2.1).1
    have hCne := s33a1_cY_ne_zero (s33a1_calObj hO2) hy0
    have hy1_eq : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q0) = y1 :=
      s33a1_phaseToContact_contactToPhase y1 (mul_ne_zero (inv_ne_zero hCne) (hDovSec hq0))
    change f1PhaseToContact (f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q0))) i2)
      (h.unit i2 j2 (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q0))) i2) *
        ((O2.cY j1 j2 y0)⁻¹ * q0.2 0))) = Φ_c y0
    rw [hy1_eq]
    exact s33a1_phaseToContact_contactToPhase (Φ_c y0) (mul_ne_zero hUne (mul_ne_zero (inv_ne_zero hCne) (hDovSec hq0)))
  obtain ⟨r3, hr3, hTube3⟩ := s33a1_tube_subset_of_open_conic (hO1.1.1 i2).1 (hO1.1.1 i2).2
    (hO1.2.2.2.2.1 i2).1 hq0.2.2.2.2.2.2
  rw [hΦq0_pt] at hTube3
  let r0 := min r1 (min r2 r3)
  have hr0 : 0 < r0 := lt_min hr1_pos (lt_min hr2 hr3)
  have hr0_1 : r0 ≤ r1 := min_le_left _ _
  have hr0_2 : r0 ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr0_3 : r0 ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r0, Φ_c, ΦInv_c, c_c, hr0, hAnΦ.mono ((Metric.ball_subset_ball hr0_1).trans hB1),
    hAnInv.mono (Metric.ball_subset_ball hr0_1), hAnc.mono ((Metric.ball_subset_ball hr0_1).trans hB1),
    (hDarb y0 ⟨hy0, hy1_tgt, hy1_in⟩).1,
    fun y hy v => (hDarb y (hB1 (Metric.ball_subset_ball hr0_1 hy))).2 v, hLI, hRI,
    fun q hq => hTube2 ⟨hq.1, lt_of_lt_of_le hq.2 hr0_2⟩,
    fun q hq => hTube3 ⟨hq.1, lt_of_lt_of_le hq.2 hr0_3⟩, fun q hq => ?_⟩
  have hy_in : f1PhaseToContact q ∈ U_y :=
    hB1 (Metric.ball_subset_ball hr0_1 (by rw [Metric.mem_ball, ← s33a1_p9ToH2_norm_sub]; exact hq.2))
  have hCne := s33a1_cY_ne_zero (s33a1_calObj hO2) hy_in.1
  have hUne := (hh.2.2.2.2.2.2.2.2.2.2.1 i2 (Φ_c (f1PhaseToContact q)) j2 (hFwd _ hy_in).1 (hFwd _ hy_in).2.1).1
  have hPCq : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
      O2.phiY j1 j2 (f1PhaseToContact q) :=
    s33a1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hCne) hq.1)
  change f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2 (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        ((O2.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0)) =
    f1ContactToPhase (Φ_c (f1PhaseToContact q)) ((c_c (f1PhaseToContact q))⁻¹ * q.2 0)
  rw [hPCq]
  change f1ContactToPhase (Φ_c (f1PhaseToContact q))
      (h.unit i2 j2 (Φ_c (f1PhaseToContact q)) * ((O2.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0)) =
    f1ContactToPhase (Φ_c (f1PhaseToContact q))
      (((h.unit i2 j2 (Φ_c (f1PhaseToContact q)))⁻¹ * O2.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0)
  congr 1; field_simp [hUne, hCne]

private lemma s33a1_d3_props {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hVsrc : ∀ i, h.Vsrc i = O1.UY i) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (i1 i2 i3 : ι) (j1 j2 j3 : κ) :
    let D3 := opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3
    IsOpen D3 ∧ f1IsConic D3 ∧
    D3 ⊆ opCompDov O1 O2 h i1 i2 j1 j2 ∧
    D3 ⊆ opCompDov O1 O2 h i1 i3 j1 j3 ∧
    Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) D3 (opCompDov O1 O2 h i2 i3 j2 j3) := by
  intro D3
  have hA2 := (s33a1_calObj hO2).1.1
  have hSub12 : D3 ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := fun q hq => by
    have hO12 : q ∈ O2.OOp j1 j2 := (hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1
    have hComm := s33a1_phase_symplect_comm hO1 hO2 hh hVsrc hO12 hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1
    exact ⟨hO12, hq.2.1, hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
      (hO1.1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2,
      hComm.symm ▸ (hO1.1.2.1 i2 i1).2.2 ((hO1.2.2.2.2.2.1 i1 i2).2 ((hO1.1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2))⟩
  have hSub13 : D3 ⊆ opCompDov O1 O2 h i1 i3 j1 j3 := fun q hq => by
    have hO13 : q ∈ O2.OOp j1 j3 := (hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1
    have hComm := s33a1_phase_symplect_comm hO1 hO2 hh hVsrc hO13 hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1
    exact ⟨hO13, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.1,
      (hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2,
      hComm.symm ▸ (hO1.1.2.1 i3 i1).2.2 ((hO1.2.2.2.2.2.1 i1 i3).2 ((hO1.1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2))⟩
  have hMap23 : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) D3 (opCompDov O1 O2 h i2 i3 j2 j3) := fun q hq => by
    have hO12 : q ∈ O2.OOp j1 j2 := (hO2.1.2.2.1 j1 j2 j3).2.2.1 hq.1
    have hO13 : q ∈ O2.OOp j1 j3 := (hO2.1.2.2.1 j1 j2 j3).2.2.2 hq.1
    have hO23 : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ O2.OOp j2 j3 := hO2.2.2.2.2.2.2.1 j1 j2 j3 hq.1
    have hy12 : f1PhaseToContact q ∈ O2.OY j1 j2 := (hO2.2.2.2.2.2.1 j1 j2).1 hO12
    have hy13 : f1PhaseToContact q ∈ O2.OY j1 j3 := (hO2.2.2.2.2.2.1 j1 j3).1 hO13
    have hC12 : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := s33a1_cY_ne_zero (s33a1_calObj hO2) hy12
    have hp0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j1).1 ((hO2.1.2.1 j1 j2).2.2 hO12)
    have hPC : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      s33a1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hC12) hp0)
    have hy23 : O2.phiY j1 j2 (f1PhaseToContact q) ∈ O2.OY j2 j3 := by
      rw [← hPC]; exact (hO2.2.2.2.2.2.1 j2 j3).1 hO23
    have hPhi23 : O2.phiY j2 j3 (O2.phiY j1 j2 (f1PhaseToContact q)) = O2.phiY j1 j3 (f1PhaseToContact q) :=
      (hA2.2.2.2.2.2.2.1 j1 j2 j3 (f1PhaseToContact q) hy12 hy23).2
    have hComm12 := s33a1_phase_symplect_comm hO1 hO2 hh hVsrc hO12 hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1
    have hComm23 := s33a1_phase_symplect_comm hO1 hO2 hh hVsrc hO23
      (hPC ▸ hq.2.2.1) (hPC ▸ hPhi23.symm ▸ hq.2.2.2.1) (hPC ▸ hq.2.2.2.2.2.1) (hPC ▸ hPhi23.symm ▸ hq.2.2.2.2.2.2.1)
    have hO1_23 : f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) ∈ O1.OOp i2 i3 :=
      hO1.2.2.2.2.2.2.1 i1 i2 i3 hq.2.2.2.2.2.2.2
    exact ⟨hO23, hPC ▸ hq.2.2.1, hPC ▸ hPhi23.symm ▸ hq.2.2.2.1, hPC ▸ hq.2.2.2.2.2.1, hPC ▸ hPhi23.symm ▸ hq.2.2.2.2.2.2.1,
      hComm12.symm ▸ hO1_23,
      hComm23.symm ▸ (hO1.1.2.1 i3 i2).2.2 ((hO1.2.2.2.2.2.1 i2 i3).2 (hComm12.symm ▸ hO1_23))⟩
  have hEq : D3 = (opCompDov O1 O2 h i1 i2 j1 j2 ∩ opCompDov O1 O2 h i1 i3 j1 j3) ∩ O2.O3Op j1 j2 j3 ∩
      (opCompPhaseMap O1 h i1 j1 ⁻¹' O1.O3Op i1 i2 i3) := by
    ext q; constructor
    · intro hq; exact ⟨⟨⟨hSub12 hq, hSub13 hq⟩, hq.1⟩, hq.2.2.2.2.2.2.2⟩
    · rintro ⟨⟨⟨h12, h13⟩, hO3⟩, hph3⟩
      exact ⟨hO3, h12.2.1, h12.2.2.1, h13.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h13.2.2.2.2.1, hph3⟩
  obtain ⟨hO12, hC12, _, _⟩ := s33a1_dov_darboux_local hO1 hO2 hh hVsrc hC2a i1 i2 j1 j2
  obtain ⟨hO13, hC13, _, _⟩ := s33a1_dov_darboux_local hO1 hO2 hh hVsrc hC2a i1 i3 j1 j3
  have hDt1 := s33a1_dtgt_open hO1 hO2 hh hVsrc (a := i1) (b := j1)
  have hD3o : IsOpen D3 := by
    rw [hEq]
    exact (hDt1.2.2.mono (fun _ h => (s33a1_dov_iff hO1 hO2).mp h.1.1 |>.1)).isOpen_inter_preimage
      ((hO12.inter hO13).inter (hO2.1.2.2.1 j1 j2 j3).1) (hO1.1.2.2.1 i1 i2 i3).1
  have hD3c : f1IsConic D3 := fun q hq c hc => by
    rw [hEq] at hq ⊢
    exact ⟨⟨⟨hC12 q hq.1.1.1 c hc, hC13 q hq.1.1.2 c hc⟩, (hO2.1.2.2.1 j1 j2 j3).2.1 q hq.1.2 c hc⟩,
      by show opCompPhaseMap O1 h i1 j1 (q.1, c • q.2) ∈ O1.O3Op i1 i2 i3
         rw [s33a1_phaseHom _ _ _ _ q hc]; exact (hO1.1.2.2.1 i1 i2 i3).2.1 _ hq.2 c hc⟩
  exact ⟨hD3o, hD3c, hSub12, hSub13, hMap23⟩

private lemma s33a1_cast_cbar {n : ℕ} {γBar : Type} [Fintype γBar]
    {R_bar : IndependentOperatorTuple (Fin n)}
    {C_pbar0 : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => R_bar)
      (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_bar.modDom 0 c)}
    {r1 r2 : MPt → Fin n → H3ModQ → Prop} (hr : r1 = r2)
    (Cbar_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple R_bar)
      (fun _ : MPt => (0 : MPt)) r1)
    (hStdBar : h4RootSliceStandardAtV1 Cbar_raw)
    (hBarIdx : ∀ c : γBar, Cbar_raw.index c = C_pbar0.index c ∧ Cbar_raw.X c = Set.univ ∧
      Cbar_raw.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_pbar0.V c})
    (hBarFlat : ∀ I z, Cbar_raw.flat 0 I z = star (C_pbar0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hBarRef : Cbar_raw.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple R_bar).coneFrame 0)
    (hBarLine : ∀ c q, (Cbar_raw.line c).frame.line (0, q) 1 =
      star ((C_pbar0.line c).frame.line (0, ![star (q 1), star (q 0)]) 1))
    (hBarStd : ∀ c s v, Cbar_raw.standard c s v = opModSecConj (C_pbar0.standard c 0 (opModSecConj v)))
    (hBarRead : ∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_raw.X c) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar_raw.V c)) (v : H1RootGermRepV1 (conjOpTuple R_bar) 0 (Cbar_raw.index c) pt),
      v.W ⊆ h1SymbolCone (Cbar_raw.V c) →
      h1GermAngularReadV1 (Cbar_raw.line c) s hs pt hp (Quot.mk _ v) =
        star ((C_pbar0.line c).frame.line
          (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (C_pbar0.standard c 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) :
    let Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple R_bar)
        (fun _ : MPt => (0 : MPt)) r2 := hr ▸ Cbar_raw
    h4RootSliceStandardAtV1 Cbar_p ∧
    (∀ c : γBar, Cbar_p.index c = C_pbar0.index c ∧ Cbar_p.X c = Set.univ ∧
      Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_pbar0.V c}) ∧
    (∀ I z, Cbar_p.flat 0 I z = star (C_pbar0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
    Cbar_p.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple R_bar).coneFrame 0 ∧
    (∀ c q, (Cbar_p.line c).frame.line (0, q) 1 =
      star ((C_pbar0.line c).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
    (∀ c s v, Cbar_p.standard c s v = opModSecConj (C_pbar0.standard c 0 (opModSecConj v))) ∧
    (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar_p.V c)) (v : H1RootGermRepV1 (conjOpTuple R_bar) 0 (Cbar_p.index c) pt),
      v.W ⊆ h1SymbolCone (Cbar_p.V c) →
      h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
        star ((C_pbar0.line c).frame.line
          (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (C_pbar0.standard c 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) := by
  subst hr; exact ⟨hStdBar, hBarIdx, hBarFlat, hBarRef, hBarLine, hBarStd, hBarRead⟩

private lemma s33a1_cast_cp {n : ℕ} {γ : Type} [Fintype γ]
    {R : IndependentOperatorTuple (Fin n)} {keepP : MPt → Fin n → H3ModQ → Prop}
    {x0 : MPt} (hx : x0 = 0)
    (C_p0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ : MPt => (0 : MPt)) keepP)
    (hStd : h4RootSliceStandardAtV1 C_p0)
    (hRef : C_p0.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0) :
    let C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ : MPt => x0) keepP :=
      hx.symm ▸ C_p0
    h4RootSliceStandardAtV1 C_p ∧
      C_p.flat x0 ((false, false), false) f1CalibratedConePt = R.coneFrame x0 := by
  subst hx; exact ⟨hStd, hRef⟩

/-! ### Section 3: Main Paired Fiberwise `Cbar_p`, Full `(k_full, T_full)`, Glued `comp`, and `jMod` -/

/-- Final solution theorem for S3 Helper S3.3a1. -/
theorem S_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1_v1
    (hConj : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hOv : T_h_4c2c_independent_actual_overlap_units_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hAssm : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1) :
    T_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1 := by
  intro k ι V E U C α β γ γBar _ _ _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ p n ref refBar
    chartSwap chartSwapBar R R_bar J_aff J_aff_bar JOp TOp K_ep K_epBar C_p0 C_pbar0 oldBar_p
    pbar Rbar J_rev keepP keepPBar _hSwap hR hRbar hR_bar _hFin _hFinBar _hJaff hJrev hJrev0
    hVsrc hVtgt hDtgtEq hDtgtOOp hJOp hTOp _hKep _hKepBar hStdCp hStdCpbar hCpbarX hSameBar
    hLineBar _hFlatP hFlatPbar hRefP hRefPbar
  -- 1. Conjugate `C_pbar0` to `Cbar_p` via `T_h_4c2d_conj_op_and_root_atlas_v1.2`
  obtain ⟨Cbar_raw, hStdBar, hBarIdx, hBarFlat, hBarRef, hBarLine, hBarStd, hBarRead⟩ :=
    hConj.2 C_pbar0 hStdCpbar (fun c => by rw [(hCpbarX c).1]; trivial)
  have hrbar_eq : (fun (_ : MPt) (i : Fin n) (q : H3ModQ) =>
      ((![star (q 1), star (q 0)] 0, ![star (q 1), star (q 0)] 1), (1 : ℂ)) ∈ R_bar.modDom 0 i) =
      keepPBar := by
    funext _ i q; apply propext
    simp [keepPBar, Rbar, conjOpTuple, opConjModDom, conjAngular, s33a1_sigma_zero]
  let Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => Rbar)
      (fun _ : MPt => (0 : MPt)) keepPBar := hrbar_eq ▸ Cbar_raw
  have hCbar_props := s33a1_cast_cbar hrbar_eq Cbar_raw hStdBar hBarIdx hBarFlat (hBarRef hRefPbar) hBarLine hBarStd hBarRead
  -- 2. Extend diagonal `JOp` to full `k_full : Fin n → Fin n → F1ZSym → F1ZSym`
  let k_full : Fin n → Fin n → F1ZSym → F1ZSym := fun i j P =>
    if j = chartSwap i then JOp i P else R.phiOp j (chartSwap i) (JOp i P)
  have hAR := (s33a1_calObj hR).1.1; have hARbar := (s33a1_calObj hRbar).1.1
  have hk_sheaf : ∀ i j : Fin n,
      f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar R J_rev i j) (k_full i j) (opCompPhaseMap Rbar J_rev i j) := by
    intro i j
    by_cases hji : j = chartSwap i
    · subst hji; simpa [k_full] using hJOp i
    · have hk_eq : k_full i j = fun P => R.phiOp j (chartSwap i) (JOp i P) := by
        funext P; simp [k_full, hji]
      rw [hk_eq]
      have hDt := s33a1_dtgt_open hRbar hR hJrev hVsrc (a := i) (b := chartSwap i)
      have hPhaseEq : ∀ q ∈ opCompDtgt Rbar R J_rev i j,
          opCompPhaseMap Rbar J_rev i (chartSwap i)
            (f1ContactSymplect (R.phiY j (chartSwap i)) (R.cY j (chartSwap i)) q) =
          opCompPhaseMap Rbar J_rev i j q := by
        intro q hq
        have hOOp : q ∈ R.OOp j (chartSwap i) := hDtgtOOp i j hq
        have hy_OY : f1PhaseToContact q ∈ R.OY j (chartSwap i) := (hR.2.2.2.2.2.1 j (chartSwap i)).1 hOOp
        have hCne : R.cY j (chartSwap i) (f1PhaseToContact q) ≠ 0 := s33a1_cY_ne_zero (s33a1_calObj hR) hy_OY
        have hp0 : q.2 0 ≠ 0 := (hR.2.2.2.2.1 j).1 hq.1
        let y := f1PhaseToContact q; let y1 := R.phiY j (chartSwap i) y
        let z := atlasCoord Rbar.phiY (J_rev.fInv (j, y)) i
        have hPC1 : f1PhaseToContact (f1ContactSymplect (R.phiY j (chartSwap i)) (R.cY j (chartSwap i)) q) = y1 :=
          s33a1_phaseToContact_contactToPhase y1 (mul_ne_zero (inv_ne_zero hCne) hp0)
        have hy_tgt : y ∈ J_rev.Vtgt j := hq.2.1
        have hy1_tgt : y1 ∈ J_rev.Vtgt (chartSwap i) :=
          hVtgt (chartSwap i) ▸ (hAR.2.1 (chartSwap i) j).2 (hAR.2.2.2.2.1 j (chartSwap i) hy_OY)
        have hSameInv : AtlasSame Rbar.OY Rbar.phiY (J_rev.fInv (j, y)) (J_rev.fInv (chartSwap i, y1)) :=
          hJrev.2.2.2.2.2.2.1.1 (j, y) (chartSwap i, y1) hy_tgt hy1_tgt ⟨hy_OY, rfl⟩
        have hz_eq : atlasCoord Rbar.phiY (J_rev.fInv (chartSwap i, y1)) i = z :=
          (s33a1_atlasSame_trans hARbar (s33a1_atlasSame_symm hARbar hSameInv) (s33a1_atlasSame_chart hq.2.2.1)).2
        have hz_src : z ∈ J_rev.Vsrc i := hVsrc i ▸ s33a1_atlasCoord_mem_U hARbar hq.2.2.1
        have hFwd_j : AtlasSame R.OY R.phiY (J_rev.f (i, z)) (j, y) := by
          obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJrev.2.2.2.2.2.2.2.2.1 _ _
            ⟨(j, y), s33a1_atlasSame_refl hAR ((hJrev.2.2.2.2.1.1 j).2 hy_tgt), hy_tgt, s33a1_atlasSame_chart hq.2.2.1⟩
          exact s33a1_atlasSame_trans hAR (hJrev.2.2.2.2.2.1.1 _ _ hz_src hp0V hp0S) hp0I
        have hFwd_ci : AtlasSame R.OY R.phiY (J_rev.f (i, z)) (chartSwap i, y1) :=
          s33a1_atlasSame_trans hAR hFwd_j ⟨hy_OY, rfl⟩
        have hCoc := (hJrev.2.2.2.2.2.2.2.2.2.2.2.1 i i j (chartSwap i) z z hz_src hz_src
          (s33a1_atlasSame_refl hARbar (s33a1_atlasCoord_mem_U hARbar hq.2.2.1)) hFwd_j.1 hFwd_ci.1).1
        have hCbar1 : Rbar.cY i i z = 1 := (s33a1_calObj hRbar).1.2.1.1.2.1 i z (s33a1_atlasCoord_mem_U hARbar hq.2.2.1)
        have hFy : atlasCoord R.phiY (J_rev.f (i, z)) j = y := hFwd_j.2
        change J_rev.unit i (chartSwap i) z * Rbar.cY i i z =
          R.cY j (chartSwap i) (atlasCoord R.phiY (J_rev.f (i, z)) j) * J_rev.unit i j z at hCoc
        rw [hCbar1, mul_one, hFy] at hCoc
        change f1ContactToPhase (atlasCoord Rbar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact (f1ContactSymplect (R.phiY j (chartSwap i)) (R.cY j (chartSwap i)) q))) i)
            (J_rev.unit i (chartSwap i) (atlasCoord Rbar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact (f1ContactSymplect (R.phiY j (chartSwap i)) (R.cY j (chartSwap i)) q))) i) *
              ((R.cY j (chartSwap i) y)⁻¹ * q.2 0)) =
          f1ContactToPhase z (J_rev.unit i j z * q.2 0)
        rw [hPC1, hz_eq]
        congr 1; rw [hCoc]; field_simp [hCne]; rw [mul_div_cancel_left₀ _ hCne]
      have hComp := hB2a.2.2.2.2.1 (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i))
        (opCompDtgt Rbar R J_rev i j) (JOp i) (R.phiOp j (chartSwap i))
        (opCompPhaseMap Rbar J_rev i (chartSwap i))
        (f1ContactSymplect (R.phiY j (chartSwap i)) (R.cY j (chartSwap i)))
        hDt.1 hDt.2.1 hDt.2.2 (fun q _ c hc => s33a1_phaseHom Rbar J_rev i (chartSwap i) q hc)
        (fun q hq => by
          rw [hDtgtEq i]
          exact (hR.1.2.1 (chartSwap i) j).2.2 ((hR.2.2.2.2.2.1 j (chartSwap i)).2 (hDtgtOOp i j hq)))
        (hJOp i) (fun Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps =>
          hR.2.1 j (chartSwap i) Vs Vt hVso hVsc (hVss.trans (hDtgtEq i ▸ subset_rfl))
            hVto hVtc (hVts.trans (hDtgtOOp i j)) hMaps)
      intro Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps
      have hMaps' : Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i (chartSwap i)
          (f1ContactSymplect (R.phiY j (chartSwap i)) (R.cY j (chartSwap i)) q)) Vt Vs :=
        fun q hq => by show opCompPhaseMap Rbar J_rev i (chartSwap i) _ ∈ Vs; rw [hPhaseEq q (hVts hq)]; exact hMaps hq
      have hLoc := hComp Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps'
      refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, fun m P hP =>
        ⟨(hLoc.2.2.2.2.1 m P hP).1, fun q hq => by
          simpa [hPhaseEq q (hVts hq)] using (hLoc.2.2.2.2.1 m P hP).2 q hq⟩, hLoc.2.2.2.2.2⟩
  -- 3. Build `h4c2cIsQuantizedOperatorArrow`, `T_gen`, and pin diagonal to `TOp` via `T_h_4c2a` Part (5)
  have hQuant : h4c2cIsQuantizedOperatorArrow Rbar R 1 (fun _ => 1) id id J_rev 1 k_full :=
    ⟨s33a1_comp_to_physArrow hJrev,
     fun a b z i hIn => hVsrc i ▸ s33a1_atlasCoord_mem_U hARbar hIn,
     fun a b z j hIn => hVtgt j ▸ s33a1_atlasCoord_mem_U hAR hIn,
     fun i1 i2 y y' _ hS => by
       have hy' : Rbar.phiY i1 i2 y = y' := hS.2
       rw [hVsrc i2, ← hy']
       exact (hARbar.2.1 i2 i1).2 (hARbar.2.2.2.2.1 i1 i2 hS.1),
     fun i j q hq => hVsrc i ▸ s33a1_atlasCoord_mem_U hARbar hq.2.2.1,
     hk_sheaf⟩
  obtain ⟨T_gen, hTgen⟩ := hOv (L p.1 p.2) (Fin n) (Fin n) Rbar R 1 (fun _ => 1) id id J_rev 1 k_full hRbar hR hQuant
  have hT_diag_eq : ∀ i₁ i₂ : Fin n,
      f1ZEqOn (opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂))
        (T_gen i₁ i₂ (chartSwap i₁) (chartSwap i₂)) (TOp i₁ i₂) := by
    intro i₁ i₂
    let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
    let Dov := opCompDov Rbar R J_rev i₁ i₂ j₁ j₂
    obtain ⟨hDovo, hDovc, hDovsec, hLocD⟩ := s33a1_dov_darboux_local hRbar hR hJrev hVsrc hC2a i₁ i₂ j₁ j₂
    have hDt2 := s33a1_dtgt_open hRbar hR hJrev hVsrc (a := i₂) (b := j₂)
    have hPsi1 : f1IsSheafLocalOpMap (Rbar.UOp i₂) Dov (fun P => R.phiOp j₁ j₂ (JOp i₂ P))
        (fun q => opCompPhaseMap Rbar J_rev i₂ j₂ (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q)) :=
      hB2a.2.2.2.2.1 (Rbar.UOp i₂) (opCompDtgt Rbar R J_rev i₂ j₂) Dov (JOp i₂) (R.phiOp j₁ j₂)
        (opCompPhaseMap Rbar J_rev i₂ j₂) (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂))
        hDt2.1 hDt2.2.1 hDt2.2.2 (fun q _ c hc => s33a1_phaseHom Rbar J_rev i₂ j₂ q hc)
        (fun q hq => ((s33a1_dov_iff hRbar hR).mp hq).2.2.1) (hJOp i₂)
        (fun Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps =>
          hR.2.1 j₁ j₂ Vs Vt hVso hVsc (hVss.trans (hDtgtEq i₂ ▸ subset_rfl))
            hVto hVtc (hVts.trans (fun _ h => h.1)) hMaps)
    have hG := hTgen.1 i₁ i₂ j₁ j₂; have hT := hTOp i₁ i₂
    exact hC2a.2.2.2.2.1 (Rbar.UOp i₂) Dov _ (fun P => R.phiOp j₁ j₂ (JOp i₂ P))
      (T_gen i₁ i₂ j₁ j₂) (TOp i₁ i₂)
      (hRbar.1.1 i₂).1 (hRbar.1.1 i₂).2 (hRbar.2.2.2.2.1 i₂).1 hDovo hDovc hDovsec hLocD hPsi1
      hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hT.1.1 hT.1.2.1 hT.1.2.2.1
      (fun Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps m A hA => by
        have h1 : f1ZEqOn Vt (JOp i₁ (Rbar.phiOp i₁ i₂ A))
            (g5Ad (T_gen i₁ i₂ j₁ j₂) m (R.phiOp j₁ j₂ (JOp i₂ A))) := by
          simpa [k_full, j₁, j₂, g5Ad] using hG.2.2.2.2 Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps m A hA
        have h2 := hT.2 Vs Vt hVso hVsc hVss hVto hVtc hVts hMaps m A hA
        exact fun d q hq => (h1 d q hq).symm.trans (h2 d q hq))
  let T_full : Fin n → Fin n → Fin n → Fin n → F1ZSym := fun i₁ i₂ j₁ j₂ =>
    if j₁ = chartSwap i₁ ∧ j₂ = chartSwap i₂ then TOp i₁ i₂ else T_gen i₁ i₂ j₁ j₂
  have hTfull_eq : ∀ i₁ i₂ j₁ j₂,
      f1ZEqOn (opCompDov Rbar R J_rev i₁ i₂ j₁ j₂) (T_full i₁ i₂ j₁ j₂) (T_gen i₁ i₂ j₁ j₂) := by
    intro i₁ i₂ j₁ j₂; by_cases h : j₁ = chartSwap i₁ ∧ j₂ = chartSwap i₂
    · rcases h with ⟨rfl, rfl⟩
      simp only [T_full, and_self, ↓reduceIte]
      exact fun d q hq => (hT_diag_eq i₁ i₂ d q hq).symm
    · simp only [T_full, h, ↓reduceIte]; exact fun _ _ _ => rfl
  have hTfull_units : h4c2cHasOperatorOverlapUnits Rbar R J_rev k_full T_full := by
    refine ⟨fun i₁ i₂ j₁ j₂ => ?_, fun i₁ i₂ i₃ j₁ j₂ j₃ => ?_⟩
    · by_cases h : j₁ = chartSwap i₁ ∧ j₂ = chartSwap i₂
      · rcases h with ⟨rfl, rfl⟩
        have hT := hTOp i₁ i₂
        simp only [T_full, k_full, and_self, ↓reduceIte]
        exact ⟨hT.1.1, hT.1.2.1, hT.1.2.2.1, hT.1.2.2.2, hT.2⟩
      · simp only [T_full, h, ↓reduceIte]; exact hTgen.1 i₁ i₂ j₁ j₂
    · have h3 := hTgen.2 i₁ i₂ i₃ j₁ j₂ j₃
      let D3 := opCompD3 Rbar R J_rev i₁ i₂ i₃ j₁ j₂ j₃
      obtain ⟨hD3o, hD3c, hD12, hD13, hD23⟩ := s33a1_d3_props hRbar hR hJrev hVsrc hC2a i₁ i₂ i₃ j₁ j₂ j₃
      obtain ⟨hO23, hC23, _, _⟩ := s33a1_dov_darboux_local hRbar hR hJrev hVsrc hC2a i₂ i₃ j₂ j₃
      have hPhiEq : f1ZEqOn D3 (R.phiOp j₁ j₂ (T_full i₂ i₃ j₂ j₃)) (R.phiOp j₁ j₂ (T_gen i₂ i₃ j₂ j₃)) := by
        have hLoc := hR.2.1 j₁ j₂ (opCompDov Rbar R J_rev i₂ i₃ j₂ j₃) D3
          hO23 hC23 (fun _ h => (hR.1.2.1 j₂ j₃).2.2 h.1) hD3o hD3c (fun _ h => (hR.1.2.2.1 j₁ j₂ j₃).2.2.1 h.1) hD23
        exact hLoc.1 _ _ (hTfull_eq i₂ i₃ j₂ j₃)
      have hProdCong := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hL : f1ZEqOn D3
          (f1ZProd 0 0 (f1ZProd 0 0 (T_full i₁ i₂ j₁ j₂) (R.phiOp j₁ j₂ (T_full i₂ i₃ j₂ j₃))) (R.COp j₁ j₂ j₃))
          (f1ZProd 0 0 (f1ZProd 0 0 (T_gen i₁ i₂ j₁ j₂) (R.phiOp j₁ j₂ (T_gen i₂ i₃ j₂ j₃))) (R.COp j₁ j₂ j₃)) :=
        hProdCong D3 0 0 _ _ _ _ hD3o
          (hProdCong D3 0 0 _ _ _ _ hD3o (fun d q hq => hTfull_eq i₁ i₂ j₁ j₂ d q (hD12 hq)) hPhiEq)
          (fun _ _ _ => rfl)
      have hR_eq : f1ZEqOn D3
          (f1ZProd 0 0 (k_full i₁ j₁ (Rbar.COp i₁ i₂ i₃)) (T_full i₁ i₃ j₁ j₃))
          (f1ZProd 0 0 (k_full i₁ j₁ (Rbar.COp i₁ i₂ i₃)) (T_gen i₁ i₃ j₁ j₃)) :=
        hProdCong D3 0 0 _ _ _ _ hD3o (fun _ _ _ => rfl) (fun d q hq => hTfull_eq i₁ i₃ j₁ j₃ d q (hD13 hq))
      exact fun d q hq => (hL d q hq).trans ((h3 d q hq).trans (hR_eq d q hq).symm)
  -- 4. Glue module maps `M` via `T_h_4c2c_fixed_slice_designated_root_gluing_v1` & assemble `comp`
  let C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ : MPt => J_rev.base 0) keepP :=
    hJrev0.symm ▸ C_p0
  obtain ⟨hStdCp', hRefP'⟩ := s33a1_cast_cp hJrev0 C_p0 hStdCp hRefP
  have hStdRbar := hRbar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
    (mem_of_mem_nhds hRbar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hStdR := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
    (mem_of_mem_nhds hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hCovSrc : h4c2c_chartsCoverSky Rbar 0 id J_rev.Vsrc := fun a b z => by
    obtain ⟨i, h1, h2, hIn⟩ := hStdRbar.2.2.2.1 a b z
    exact ⟨i, h1, h2, hIn, hVsrc i ▸ s33a1_atlasCoord_mem_U hARbar hIn⟩
  have hCovTgt : h4c2c_chartsCoverSky R (J_rev.base 0) id J_rev.Vtgt := fun a b z => by
    rw [hJrev0]; obtain ⟨j, h1, h2, hIn⟩ := hStdR.2.2.2.1 a b z
    exact ⟨j, h1, h2, hIn, hVtgt j ▸ s33a1_atlasCoord_mem_U hAR hIn⟩
  have hLocalR : h4HasLocalSkyModuleDataV1 R (J_rev.base 0) := hJrev0.symm ▸ s33a1_localSkyData hR
  have hM : h4HasSliceGluedModuleMapsV1 Rbar R J_rev k_full T_full Cbar_p C_p :=
    hGlue Rbar R J_rev 1 k_full hRbar hR (s33a1_comp_to_physArrow hJrev) hk_sheaf hJrev.1.continuousAt
      hJrev.2.2.2.2.2.2.2.2.2.2.2.2 (s33a1_localSkyData hRbar) hLocalR hCovSrc hCovTgt T_full hTfull_units.1
      Cbar_p C_p hCbar_props.1 hStdCp'
      (fun _ _ _ h => h.1.1) (fun _ _ _ h => by simpa [keepP, hJrev0] using h.1.1)
      hCbar_props.2.2.2.1 hRefP'
  -- Whole-parameter cone local-system isomorphism `hF` near 0
  have hF_ex : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), Rbar.coneFrame x ≠ 0 ∧ R.coneFrame (J_rev.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (R.coneLocSys (J_rev.base x)) (Rbar.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * Rbar.coneFrame x = R.coneFrame (J_rev.base x) := by
    obtain ⟨W1, hW1n, _, _, _, _, _, _, _, _, _, _, _, _, _, hCF1, hT1, hT1Iso, _, hT1Cal⟩ :=
      hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨W2, hW2n, _, _, _, _, _, _, _, _, _, _, _, _, _, hCF2, hT2, hT2Iso, _, hT2Cal⟩ :=
      hR_bar.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let hBar : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ := fun x I z =>
      star (hT2 (LorentzWavePair.sigma x) (conjConeCoverIdx I) (conjQuadricPt z))
    refine ⟨fun x I z => hT1 (J_rev.base x) I z / hBar x I z, ?_⟩
    filter_upwards [s33a1_cont_sigma.continuousAt.preimage_mem_nhds (by simpa [s33a1_sigma_zero] using hW2n),
      hJrev.1.continuousAt.preimage_mem_nhds (by simpa [hJrev0] using hW1n)] with x hxS hxJ
    have hBarIso : f1IsConeLocalSystemIso (Rbar.coneLocSys x) f1TrivialConeLocalSystem (hBar x) := by
      have hTI := hT2Iso _ hxS
      exact ⟨fun I z hz => let ⟨r, hr, hLoc⟩ := hTI.1 (conjConeCoverIdx I) (conjQuadricPt z) (s33a1_conjQuadric_slit.mpr hz)
          ⟨r, hr, fun y hy hd => congrArg star (hLoc _ (s33a1_conjQuadric_slit.mpr hy) (by rwa [s33a1_conjQuad_dist]))⟩,
        fun _ _ hz => star_ne_zero.mpr (hTI.2.1 _ _ (s33a1_conjQuadric_slit.mpr hz)),
        fun _ _ _ hz => by
          simpa [hBar, Rbar, conjOpTuple, f1TrivialConeLocalSystem, star_mul', mul_comm] using
            congrArg star (hTI.2.2 _ _ _ ⟨s33a1_conjQuadric_slit.mpr hz.1, s33a1_conjQuadric_slit.mpr hz.2⟩)⟩
    have hIsoJ := hT1Iso (J_rev.base x) hxJ
    have hCalBar : hBar x ((false, false), false) f1CalibratedConePt = Rbar.coneFrame x := by
      have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
      simpa [hBar, Rbar, conjOpTuple, conjConeCoverIdx, hCal] using congrArg star (hT2Cal _ hxS)
    refine ⟨star_ne_zero.mpr (hCF2 _ hxS), hCF1 _ hxJ, ⟨fun I z hz => ?_,
        fun I z hz => div_ne_zero (hIsoJ.2.1 I z hz) (hBarIso.2.1 I z hz), fun I J z hz => ?_⟩, ?_⟩
    · obtain ⟨r1, hr1, hL1⟩ := hIsoJ.1 I z hz; obtain ⟨r2, hr2, hL2⟩ := hBarIso.1 I z hz
      exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hd => by
        simp only [hL1 y hy (lt_of_lt_of_le hd (min_le_left _ _)), hL2 y hy (lt_of_lt_of_le hd (min_le_right _ _))]⟩
    · have h1 := hIsoJ.2.2 I J z hz; have h2 := hBarIso.2.2 I J z hz
      simp only [f1TrivialConeLocalSystem, mul_one] at h1 h2
      have hNe1 := hBarIso.2.1 I z hz.1; have hNe2 := hBarIso.2.1 J z hz.2
      change (hT1 (J_rev.base x) I z / hBar x I z) * Rbar.coneLocSys x I J z =
        R.coneLocSys (J_rev.base x) I J z * (hT1 (J_rev.base x) J z / hBar x J z)
      rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff hNe1 hNe2, mul_assoc, h2, ← mul_assoc, h1]; ring
    · have hNeBar : Rbar.coneFrame x ≠ 0 := star_ne_zero.mpr (hCF2 _ hxS)
      rw [hT1Cal _ hxJ, hCalBar, div_mul_cancel₀ _ hNeBar]
  let FMod := Classical.choose (Classical.choose_spec hM)
  obtain ⟨_, hM_body⟩ := Classical.choose_spec (Classical.choose_spec hM)
  have hProdWin := hM_body.2.1
  let comp : OpPhysicalComparison (Fin n) (Fin n) := ⟨J_rev, 1, k_full, T_full, FMod⟩
  have hComp : IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp Cbar_p C_p :=
    hAssm.1 hRbar hR hQuant hTfull_units (s33a1_localSkyData hRbar) hLocalR hF_ex hM
  have hSlitAll := (hProp hRbar hR hLocalR hComp).1
  let jMod : Fin n → OpModSec → OpModSec := fun i => FMod i (chartSwap i)
  refine ⟨Cbar_p, jMod, comp, hCbar_props.1, fun c => ?_, hCbar_props.2.2.1, fun I z hz => ?_,
    hCbar_props.2.2.2.1, fun c q => ?_, fun c s v => ?_, fun c s hs pt hp v hv => ?_,
    rfl, rfl, fun i => ⟨by simp [comp, k_full], rfl⟩, fun i₁ i₂ => by simp [comp, T_full],
    hQuant, hTfull_units, hF_ex,
    fun h_eq => ?_, fun i => ?_, fun i₁ i₂ W_src W_ov hWs1 hWs2 hWo1 hWo2 hMap d v hv => ?_⟩
  · have hI := hCbar_props.2.1 c
    exact ⟨hI.1, hI.2.1, hI.2.2, by rw [hI.1]; exact (hCpbarX c).2.1, (hCpbarX c).2.2,
      by rw [hI.2.1]; trivial, fun q hq => (hSameBar.1 c).2 (by rw [hI.2.2] at hq; exact hq)⟩
  · rw [hCbar_props.2.2.1 I z, hFlatPbar 0 (conjConeCoverIdx I) (conjQuadricPt z) (s33a1_conjQuadric_slit.mpr hz)]
  · exact ⟨hCbar_props.2.2.2.2.1 c q, by rw [hCbar_props.2.2.2.2.1 c q, hLineBar c 0 _]⟩
  · exact ⟨hCbar_props.2.2.2.2.2.1 c s v, by rw [hCbar_props.2.2.2.2.2.1 c s v, hSameBar.2.1 c 0]⟩
  · have h1 := hCbar_props.2.2.2.2.2.2 c s hs pt hp v hv
    exact ⟨h1, by rw [h1, hLineBar c 0 _, hSameBar.2.1 c 0]⟩
  · exact ⟨hComp, hSlitAll, hProdWin⟩
  · have h4 := hComp.2.2.2.2.2.2.2.1 i (chartSwap i)
    refine ⟨h4.1, fun U_src U_tgt W_src W_tgt hP hLs hLt hSub hMaps m d P v hPm hvd => ?_⟩
    simpa [comp, k_full, jMod, hJrev0] using h4.2.2 U_src U_tgt W_src W_tgt hP hLs
      (by simpa [comp, hJrev0] using hLt) hSub hMaps m d P v hPm hvd
  · have h5 := hComp.2.2.2.2.2.2.2.2.1 i₁ i₂ (chartSwap i₁) (chartSwap i₂) W_src W_ov
      hWs1 hWs2 hWo1 hWo2 (by simpa [comp, hJrev0] using hMap) d v hv
    simpa [comp, T_full, jMod, hJrev0] using h5

end ProjectiveTwistorEinsteinGerms.Cards

end
