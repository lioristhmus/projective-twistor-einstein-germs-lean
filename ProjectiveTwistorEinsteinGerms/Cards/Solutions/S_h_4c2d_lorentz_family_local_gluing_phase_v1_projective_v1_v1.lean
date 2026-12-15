module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix
/-! ### Section 1: Local Phase, Conic-Tube, and Family Helpers -/
private lemma s34p_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)
private lemma s34p_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s34p_conjVec_invol p.1) (star_star p.2)
private lemma s34p_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)
private lemma s34p_conjPhase_cont :
    Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_snd))
private lemma s34p_f1ConjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) := hU.preimage s34p_conjPhase_cont
private lemma s34p_f1ConjPhaseSet_conic {U : Set F1PhasePt} (hUc : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have h1 := hUc (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
  have h2 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => by simp [conjVec]
  change (conjVec q.1, conjVec (c • q.2)) ∈ U; rwa [h2]
private lemma s34p_f1ConjPhaseSet_sector {U : Set F1PhasePt} (hUs : U ⊆ f1ConicSector) :
    f1ConjPhaseSet U ⊆ f1ConicSector := fun _ hq => star_ne_zero.mp (hUs hq)

private lemma s34p_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34p_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34p_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
        simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
        simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s34p_h2ConicTube_eq_lift (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s34p_p9ToH2_dist]

private lemma s34p_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34p_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, mul_assoc])

private lemma s34p_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34p_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s34p_contactSymplect_hom (φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect φ cF (q.1, c • q.2) = ((f1ContactSymplect φ cF q).1, c • (f1ContactSymplect φ cF q).2) := by
  dsimp only [f1ContactSymplect]
  rw [s34p_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34p_contactToPhase_scale]

private lemma s34p_opCompPhaseMap_hom {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  dsimp only [opCompPhaseMap]
  rw [s34p_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34p_contactToPhase_scale]

private lemma s34p_conjPhaseMap_hom {Φ : F1PhasePt → F1PhasePt}
    (hHom : ∀ q, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (r : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    let s := Φ (conjVec r.1, conjVec (c • r.2))
    (conjVec s.1, conjVec s.2) =
      ((conjVec (Φ (conjVec r.1, conjVec r.2)).1), c • conjVec (Φ (conjVec r.1, conjVec r.2)).2) := by
  have h1 : conjVec (c • r.2) = star c • conjVec r.2 := funext fun i => by simp [conjVec]
  have h2 := hHom (conjVec r.1, conjVec r.2) (star c) (star_ne_zero.mpr hc)
  dsimp only at h2 ⊢; rw [h1, h2]
  exact Prod.ext rfl (funext fun i => by simp [conjVec])

private lemma s34p_contactSymplect_conj {ι : Type} (O_s : IndependentOperatorTuple ι) (a₁ a₂ : ι) (q : F1PhasePt) :
    f1ContactSymplect ((conjOpTuple O_s).phiY a₁ a₂) ((conjOpTuple O_s).cY a₁ a₂) q =
      (conjVec (f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2)).1,
       conjVec (f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2)).2) := by
  have hPC : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
    funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]
  dsimp only [f1ContactSymplect, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
  rw [hPC]
  refine Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, conjVec])
    (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactToPhase, conjVec, star_mul']

private lemma s34p_phaseToContact_contOn :
    ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
  continuousWithinAt_pi.mpr fun i => by
    fin_cases i
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.1 0) f1ConicSector q from
        ((continuous_apply 0).comp continuous_fst).continuousWithinAt
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.1 1) f1ConicSector q from
        ((continuous_apply 1).comp continuous_fst).continuousWithinAt
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.2 1 / z.2 0) f1ConicSector q from
        (((continuous_apply 1).comp continuous_snd).continuousWithinAt).div
          (((continuous_apply 0).comp continuous_snd).continuousWithinAt) hq
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.2 2 / z.2 0) f1ConicSector q from
        (((continuous_apply 2).comp continuous_snd).continuousWithinAt).div
          (((continuous_apply 0).comp continuous_snd).continuousWithinAt) hq
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.1 2) f1ConicSector q from
        ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private lemma s34p_h2ConicTube_open (y0 : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34p_h2ConicTube_eq_lift, isOpen_iff_mem_nhds]
  intro q ⟨hqS, hqB⟩
  have hOpenS : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  exact Filter.inter_mem (hOpenS.mem_nhds hqS)
    (((s34p_phaseToContact_contOn q hqS).continuousAt (hOpenS.mem_nhds hqS)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hqB))

private lemma s34p_h2ConicTube_conic (y0 : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34p_h2ConicTube_eq_lift]; intro q ⟨hqS, hqB⟩ c hc
  exact ⟨mul_ne_zero hc hqS, by rwa [s34p_phaseToContact_smul q hc]⟩

private lemma s34p_h2ConicTube_sub_sector (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r ⊆ f1ConicSector := by
  rw [s34p_h2ConicTube_eq_lift]; exact fun _ h => h.1

private lemma s34p_h2ConicTube_mem {y0 : P9Pt} {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ≠ 0) :
    f1ContactToPhase y0 t ∈ h2ConicTube (p9ToH2Pt y0) r := by
  rw [s34p_h2ConicTube_eq_lift]
  exact ⟨ht, by rw [s34p_phaseToContact_contactToPhase y0 ht]; exact Metric.mem_ball_self hr⟩

private lemma s34p_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private lemma s34p_eq_smul_of_phaseToContact_eq {r₁ r₂ : F1PhasePt}
    (hr₁ : r₁ ∈ f1ConicSector) (hr₂ : r₂ ∈ f1ConicSector)
    (hEq : f1PhaseToContact r₁ = f1PhaseToContact r₂) :
    ∃ c : ℂ, c ≠ 0 ∧ r₁ = (r₂.1, c • r₂.2) := by
  refine ⟨r₁.2 0 / r₂.2 0, div_ne_zero hr₁ hr₂, ?_⟩
  have h1 := s34p_tube_eq hr₁; have h2 := s34p_tube_eq hr₂; rw [hEq] at h1
  have h1' := congrArg Prod.fst h1; dsimp only at h1'
  have h2' := congrArg Prod.fst h2; dsimp only at h2'
  have hFst : r₁.1 = r₂.1 := h1'.symm.trans h2'
  refine Prod.ext hFst (funext fun i => ?_)
  have hi1 := congrFun (congrArg Prod.snd h1) i; have hi2 := congrFun (congrArg Prod.snd h2) i
  dsimp only [Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
  rw [← hi1, ← hi2, ← mul_assoc, div_mul_cancel₀ _ hr₂]

private lemma s34p_sheafLocal_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (h1 : D_src' ⊆ D_src) (h2 : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hVs hTo hTc hVt hMap => hS Vs Vt hSo hSc (hVs.trans h1) hTo hTc (hVt.trans h2) hMap

private lemma s34p_conjSymplect_mem {ι : Type} (O_s : IndependentOperatorTuple ι) (a₁ a₂ : ι)
    (q : F1PhasePt) {S : Set F1PhasePt}
    (h : f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2) ∈ S) :
    f1ContactSymplect ((conjOpTuple O_s).phiY a₁ a₂) ((conjOpTuple O_s).cY a₁ a₂) q ∈
      f1ConjPhaseSet S := by
  change (conjVec (f1ContactSymplect ((conjOpTuple O_s).phiY a₁ a₂) ((conjOpTuple O_s).cY a₁ a₂) q).1,
    conjVec (f1ContactSymplect ((conjOpTuple O_s).phiY a₁ a₂) ((conjOpTuple O_s).cY a₁ a₂) q).2) ∈ S
  rw [s34p_contactSymplect_conj O_s a₁ a₂ q]
  change (conjVec (conjVec (f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2)).1),
    conjVec (conjVec (f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2)).2)) ∈ S
  rw [s34p_conjVec_invol, s34p_conjVec_invol]
  exact h

private lemma s34p_conj_preimage_sub {k : ℕ} {A B : Set (H1PassiveParameterV1 k)}
    (h : A ⊆ h4ConjParamV1 ⁻¹' B) : h4ConjParamV1 ⁻¹' A ⊆ B := fun x hx => by
  have h2 : h4ConjParamV1 (h4ConjParamV1 x) ∈ B := h hx
  rw [s34p_h4ConjParam_invol] at h2
  exact h2

/-! ### Section 2: Basepoint Scaling and Fiber Packaging Helpers -/

private lemma s34p_base_points {ι : Type} {n₁ n₂ : ℕ} {Lam : ℂ}
    {O0 O0_bar : IndependentOperatorTuple ι}
    {R1_0 Rbar1_0 : IndependentOperatorTuple (Fin n₁)}
    {R2_0 Rbar2_0 : IndependentOperatorTuple (Fin n₂)}
    {J_rev1_0 : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_rev2_0 : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {a₁ a₂ b₁ b₂ : ι} {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {ab1 ab2 : Bool} {z₀ : ℂ × ℂ}
    {U_sq1b_i1 U_sq2b_i2 U_src_b2 : Set F1PhasePt}
    (hOp0 : IsIndependentOperatorObjectV2 Lam O0)
    (hS1 : AtlasSame O0.OY O0.phiY (b₁, atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁) (O0.Q 0 ab1 ab2 z₀))
    (hS2 : AtlasSame O0.OY O0.phiY (b₂, atlasCoord R2_0.phiY (R2_0.Q 0 ab1 ab2 z₀) j₂) (O0.Q 0 ab1 ab2 z₀))
    (hDt1 : f1ContactToPhase (atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁) 1 ∈ opCompDtgt Rbar1_0 R1_0 J_rev1_0 i₁ j₁)
    (hDt2 : f1ContactToPhase (atlasCoord R2_0.phiY (R2_0.Q 0 ab1 ab2 z₀) j₂) 1 ∈ opCompDtgt Rbar2_0 R2_0 J_rev2_0 i₂ j₂)
    (hΦb_sec : f1ContactSymplect (O0.phiY b₁ b₂) (O0.cY b₁ b₂)
      (f1ContactToPhase (atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁) 1) ∈ f1ConicSector)
    (hUsq1b_sec : U_sq1b_i1 ⊆ f1ConicSector) (hUsq2b_sec : U_sq2b_i2 ⊆ f1ConicSector)
    (hUsb2_sec : U_src_b2 ⊆ f1ConicSector)
    (hqb1_in : opCompPhaseMap Rbar1_0 J_rev1_0 i₁ j₁ (f1ContactToPhase (atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁) 1) ∈ f1ConjPhaseSet U_sq1b_i1)
    (hqb2_in : opCompPhaseMap Rbar2_0 J_rev2_0 i₂ j₂ (f1ContactToPhase (atlasCoord R2_0.phiY (R2_0.Q 0 ab1 ab2 z₀) j₂) 1) ∈ f1ConjPhaseSet U_sq2b_i2)
    (hΦa_in : f1ContactSymplect (O0_bar.phiY a₁ a₂) (O0_bar.cY a₁ a₂)
      (opCompPhaseMap Rbar1_0 J_rev1_0 i₁ j₁ (f1ContactToPhase (atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁) 1)) ∈ f1ConjPhaseSet U_src_b2)
    (hCoc0 :
      let y₁₀ := atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁
      y₁₀ ∈ O0.OY b₁ b₂ →
      y₁₀ ∈ J_rev1_0.Vtgt j₁ → O0.phiY b₁ b₂ y₁₀ ∈ J_rev2_0.Vtgt j₂ →
      AtlasInChart Rbar1_0.OY (J_rev1_0.fInv (j₁, y₁₀)) i₁ →
      AtlasInChart Rbar2_0.OY (J_rev2_0.fInv (j₂, O0.phiY b₁ b₂ y₁₀)) i₂ →
      O0_bar.phiY a₁ a₂ (atlasCoord Rbar1_0.phiY (J_rev1_0.fInv (j₁, y₁₀)) i₁) =
        atlasCoord Rbar2_0.phiY (J_rev2_0.fInv (j₂, O0.phiY b₁ b₂ y₁₀)) i₂) :
    let y₁₀ := atlasCoord R1_0.phiY (R1_0.Q 0 ab1 ab2 z₀) j₁
    let y₂₀ := atlasCoord R2_0.phiY (R2_0.Q 0 ab1 ab2 z₀) j₂
    let q₁ := f1ContactToPhase y₁₀ 1
    let q₂ := f1ContactToPhase y₂₀ 1
    let qbar₁ := opCompPhaseMap Rbar1_0 J_rev1_0 i₁ j₁ q₁
    let qbar₂ := opCompPhaseMap Rbar2_0 J_rev2_0 i₂ j₂ q₂
    (∃ c : ℂ, c ≠ 0 ∧ f1ContactSymplect (O0.phiY b₁ b₂) (O0.cY b₁ b₂) q₁ = (q₂.1, c • q₂.2)) ∧
    (∃ c : ℂ, c ≠ 0 ∧ f1ContactSymplect (O0_bar.phiY a₁ a₂) (O0_bar.cY a₁ a₂) qbar₁ = (qbar₂.1, c • qbar₂.2)) := by
  intro y₁₀ y₂₀ q₁ q₂ qbar₁ qbar₂
  have hS12 := s34p_atlas_trans hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS1
    (s34p_atlas_symm hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS2)
  dsimp only [opToCalibratedAffine] at hS12
  have hBase_b : ∃ c : ℂ, c ≠ 0 ∧ f1ContactSymplect (O0.phiY b₁ b₂) (O0.cY b₁ b₂) q₁ = (q₂.1, c • q₂.2) := by
    have hPC : f1PhaseToContact (f1ContactSymplect (O0.phiY b₁ b₂) (O0.cY b₁ b₂) q₁) = f1PhaseToContact q₂ := by
      have h1 : f1PhaseToContact (f1ContactSymplect (O0.phiY b₁ b₂) (O0.cY b₁ b₂) q₁) = O0.phiY b₁ b₂ y₁₀ := by
        have h0 : f1PhaseToContact (f1ContactSymplect (O0.phiY b₁ b₂) (O0.cY b₁ b₂) q₁) =
            O0.phiY b₁ b₂ (f1PhaseToContact q₁) := s34p_phaseToContact_contactToPhase _ hΦb_sec
        rw [h0, s34p_phaseToContact_contactToPhase y₁₀ one_ne_zero]
      rw [h1, hS12.2]; exact (s34p_phaseToContact_contactToPhase y₂₀ one_ne_zero).symm
    exact s34p_eq_smul_of_phaseToContact_eq hΦb_sec one_ne_zero hPC
  have hBase_a : ∃ c : ℂ, c ≠ 0 ∧ f1ContactSymplect (O0_bar.phiY a₁ a₂) (O0_bar.cY a₁ a₂) qbar₁ = (qbar₂.1, c • qbar₂.2) := by
    have hy1_pc : f1PhaseToContact q₁ = y₁₀ := s34p_phaseToContact_contactToPhase y₁₀ one_ne_zero
    have hy2_pc : f1PhaseToContact q₂ = y₂₀ := s34p_phaseToContact_contactToPhase y₂₀ one_ne_zero
    have hDt1_v : y₁₀ ∈ J_rev1_0.Vtgt j₁ := by
      have h := hDt1.2.1; change f1PhaseToContact q₁ ∈ J_rev1_0.Vtgt j₁ at h; rwa [hy1_pc] at h
    have hDt2_v : O0.phiY b₁ b₂ y₁₀ ∈ J_rev2_0.Vtgt j₂ := by
      rw [hS12.2]; have h := hDt2.2.1; change f1PhaseToContact q₂ ∈ J_rev2_0.Vtgt j₂ at h; rwa [hy2_pc] at h
    have hDt1_a : AtlasInChart Rbar1_0.OY (J_rev1_0.fInv (j₁, y₁₀)) i₁ := by
      have h := hDt1.2.2.1; change AtlasInChart Rbar1_0.OY (J_rev1_0.fInv (j₁, f1PhaseToContact q₁)) i₁ at h; rwa [hy1_pc] at h
    have hDt2_a : AtlasInChart Rbar2_0.OY (J_rev2_0.fInv (j₂, O0.phiY b₁ b₂ y₁₀)) i₂ := by
      rw [hS12.2]; have h := hDt2.2.2.1; change AtlasInChart Rbar2_0.OY (J_rev2_0.fInv (j₂, f1PhaseToContact q₂)) i₂ at h; rwa [hy2_pc] at h
    have hEqY : O0_bar.phiY a₁ a₂ (atlasCoord Rbar1_0.phiY (J_rev1_0.fInv (j₁, y₁₀)) i₁) =
        atlasCoord Rbar2_0.phiY (J_rev2_0.fInv (j₂, y₂₀)) i₂ := by
      have hC := hCoc0 hS12.1 hDt1_v hDt2_v hDt1_a hDt2_a
      simpa only [hS12.2] using hC
    have hΦa_sec : f1ContactSymplect (O0_bar.phiY a₁ a₂) (O0_bar.cY a₁ a₂) qbar₁ ∈ f1ConicSector :=
      s34p_f1ConjPhaseSet_sector hUsb2_sec hΦa_in
    have hqb1_sec : qbar₁ ∈ f1ConicSector := s34p_f1ConjPhaseSet_sector hUsq1b_sec hqb1_in
    have hqb2_sec : qbar₂ ∈ f1ConicSector := s34p_f1ConjPhaseSet_sector hUsq2b_sec hqb2_in
    have hPC1 : f1PhaseToContact qbar₁ = atlasCoord Rbar1_0.phiY (J_rev1_0.fInv (j₁, y₁₀)) i₁ := by
      have h0 : f1PhaseToContact qbar₁ = atlasCoord Rbar1_0.phiY (J_rev1_0.fInv (j₁, f1PhaseToContact q₁)) i₁ :=
        s34p_phaseToContact_contactToPhase _ hqb1_sec
      rw [h0, hy1_pc]
    have hPC2 : f1PhaseToContact qbar₂ = atlasCoord Rbar2_0.phiY (J_rev2_0.fInv (j₂, y₂₀)) i₂ := by
      have h0 : f1PhaseToContact qbar₂ = atlasCoord Rbar2_0.phiY (J_rev2_0.fInv (j₂, f1PhaseToContact q₂)) i₂ :=
        s34p_phaseToContact_contactToPhase _ hqb2_sec
      rw [h0, hy2_pc]
    have hPCa : f1PhaseToContact (f1ContactSymplect (O0_bar.phiY a₁ a₂) (O0_bar.cY a₁ a₂) qbar₁) = f1PhaseToContact qbar₂ := by
      have h0 : f1PhaseToContact (f1ContactSymplect (O0_bar.phiY a₁ a₂) (O0_bar.cY a₁ a₂) qbar₁) =
          O0_bar.phiY a₁ a₂ (f1PhaseToContact qbar₁) := s34p_phaseToContact_contactToPhase _ hΦa_sec
      rw [h0, hPC1, hEqY, ← hPC2]
    exact s34p_eq_smul_of_phaseToContact_eq hΦa_sec hqb2_sec hPCa
  exact ⟨hBase_b, hBase_a⟩

private lemma s34p_fiber_package
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    (hHelpers : T_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1)
    {ι : Type} {n₁ n₂ : ℕ} {Lam : ℂ}
    {O_p Obar_p : IndependentOperatorTuple ι}
    {R1_p Rbar1_p : IndependentOperatorTuple (Fin n₁)}
    {R2_p Rbar2_p : IndependentOperatorTuple (Fin n₂)}
    {J_rev1_p : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_rev2_p : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp1_p JOp2_p phiInv_b1_p : F1ZSym → F1ZSym}
    {a₁ a₂ b₁ b₂ : ι} {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {y₁₀ yp : P9Pt} {r : ℝ}
    {V_1 V_2 V_3 V2_src U_tgt_b1 U_rev_b1 U_src_b1 : Set F1PhasePt}
    {W₁ W₂ : Set P9Pt}
    {Φ_J2inv_p : F1PhasePt → F1PhasePt}
    (hOp1 : IsIndependentOperatorObjectV2 Lam O_p)
    (hOpBar : IsIndependentOperatorObjectV2 Lam Obar_p)
    (hV1_o : IsOpen V_1) (hV1_c : f1IsConic V_1) (hV1_sec : V_1 ⊆ f1ConicSector)
    (hV2_o : IsOpen V_2) (hV2_c : f1IsConic V_2) (hV2_sec : V_2 ⊆ f1ConicSector)
    (hV3_o : IsOpen V_3) (hV3_c : f1IsConic V_3) (hV3_sec : V_3 ⊆ f1ConicSector)
    (hV2s_o : IsOpen V2_src) (hV2s_c : f1IsConic V2_src) (hV2s_sec : V2_src ⊆ f1ConicSector)
    (hUtb1_o : IsOpen U_tgt_b1) (hUtb1_c : f1IsConic U_tgt_b1)
    (hUrb1_o : IsOpen U_rev_b1) (hUrb1_c : f1IsConic U_rev_b1)
    (hUloc_Utb1 : h2ConicTube (p9ToH2Pt y₁₀) r ⊆ U_tgt_b1)
    (hV3_Urb1 : V_3 ⊆ U_rev_b1)
    (hUtb1_OOp : U_tgt_b1 ⊆ O_p.OOp b₁ b₂)
    (hUrb1_Usb1 : U_rev_b1 ⊆ U_src_b1)
    (hUsb1_Ub2 : U_src_b1 ⊆ O_p.UOp b₂)
    (hDt1_sub : h2ConicTube (p9ToH2Pt y₁₀) r ⊆ opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁)
    (hOOp1_sub : h2ConicTube (p9ToH2Pt y₁₀) r ⊆ O_p.OOp b₁ b₂)
    (hV1_U1 : V_1 ⊆ Rbar1_p.UOp i₁) (hV1_Oa : V_1 ⊆ Obar_p.OOp a₁ a₂)
    (hV2_Ua : V_2 ⊆ Obar_p.UOp a₂) (hV2s_U2 : V2_src ⊆ Rbar2_p.UOp i₂)
    (hV3_Dt2 : V_3 ⊆ opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂)
    (hMap_b : Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (h2ConicTube (p9ToH2Pt y₁₀) r) V_3)
    (hMap_J1 : Set.MapsTo (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁) (h2ConicTube (p9ToH2Pt y₁₀) r) V_1)
    (hMap_a : Set.MapsTo (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) V_1 V_2)
    (hMap_J2i : Set.MapsTo Φ_J2inv_p V_2 V_3)
    (hMap_J2 : Set.MapsTo (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) V_3 V2_src)
    (hΦa_cont : ContinuousOn (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) V_1)
    (hΦJ2_cont : ContinuousOn (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) V_3)
    (hΦb_cont : ContinuousOn (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (h2ConicTube (p9ToH2Pt y₁₀) r))
    (hSL_J1 : f1IsSheafLocalOpMap (Rbar1_p.UOp i₁) (opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁)
      JOp1_p (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁))
    (hSL_J2 : f1IsSheafLocalOpMap (Rbar2_p.UOp i₂) (opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂)
      JOp2_p (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂))
    (hMap_invb : Set.MapsTo (f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁)) U_rev_b1 U_tgt_b1)
    (hSL_invb : f1IsSheafLocalOpMap U_tgt_b1 U_rev_b1 phiInv_b1_p (f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁)))
    (hLeft_b : ∀ q ∈ U_tgt_b1, f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁) (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q) = q)
    (hRight_b : ∀ z ∈ U_rev_b1, f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) (f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁) z) = z)
    (hLeft_J2 : ∀ z ∈ V_3, Φ_J2inv_p (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂ z) = z)
    (hRight_J2 : ∀ r' ∈ V_2, opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂ (Φ_J2inv_p r') = r')
    (hInv_b_raw : ∀ (W_3 V_tgt W_3' : Set F1PhasePt),
      IsOpen W_3 → f1IsConic W_3 → W_3 ⊆ U_src_b1 →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_b1 →
      IsOpen W_3' → f1IsConic W_3' → W_3' ⊆ U_rev_b1 → W_3' ⊆ W_3 →
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) V_tgt W_3 →
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁)) W_3' V_tgt →
      ∀ m B, f1ZIsAnalytic m W_3 B → f1ZEqOn W_3' (phiInv_b1_p (O_p.phiOp b₁ b₂ B)) B)
    (hW1_o : IsOpen W₁) (hW2_o : IsOpen W₂)
    (hyp_ball : yp ∈ Metric.ball y₁₀ r) (hyp_W1 : yp ∈ W₁) (hyp_W2 : O_p.phiY b₁ b₂ yp ∈ W₂)
    (hCoc_p : ∀ y₁' : P9Pt, y₁' ∈ W₁ → y₁' ∈ O_p.OY b₁ b₂ → O_p.phiY b₁ b₂ y₁' ∈ W₂ →
      y₁' ∈ J_rev1_p.Vtgt j₁ → O_p.phiY b₁ b₂ y₁' ∈ J_rev2_p.Vtgt j₂ →
      AtlasInChart Rbar1_p.OY (J_rev1_p.fInv (j₁, y₁')) i₁ →
      AtlasInChart Rbar2_p.OY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y₁')) i₂ →
      Obar_p.phiY a₁ a₂ (atlasCoord Rbar1_p.phiY (J_rev1_p.fInv (j₁, y₁')) i₁) =
        atlasCoord Rbar2_p.phiY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y₁')) i₂) :
    let U_loc := h2ConicTube (p9ToH2Pt y₁₀) r
    let Φ_b := f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)
    let ΦInv_b := f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁)
    let Φ_a := f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)
    let Φ_J1 := opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁
    let Φ_J2 := opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂
    IsIndependentOperatorObjectV2 Lam O_p ∧
    IsIndependentOperatorObjectV2 Lam Obar_p ∧
    U_loc ⊆ opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁ ∧
    U_loc ⊆ O_p.OOp b₁ b₂ ∧
    V_1 ⊆ Rbar1_p.UOp i₁ ∧ V_1 ⊆ Obar_p.OOp a₁ a₂ ∧
    V_2 ⊆ Obar_p.UOp a₂ ∧
    V_3 ⊆ O_p.UOp b₂ ∧ V_3 ⊆ opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂ ∧
    Set.MapsTo Φ_b U_loc V_3 ∧ Set.MapsTo Φ_J1 U_loc V_1 ∧
    Set.MapsTo Φ_a V_1 V_2 ∧ Set.MapsTo Φ_J2inv_p V_2 V_3 ∧
    ContinuousOn ΦInv_b V_3 ∧
    f1IsSheafLocalOpMap U_loc V_3 phiInv_b1_p ΦInv_b ∧
    (∀ q ∈ U_loc, ΦInv_b (Φ_b q) = q) ∧
    (∀ z ∈ V_3, Φ_b (ΦInv_b z) = z) ∧
    (∀ z ∈ V_3, Φ_J2inv_p (Φ_J2 z) = z) ∧
    (∀ r' ∈ V_2, Φ_J2 (Φ_J2inv_p r') = r') ∧
    (∀ (W_3 V_tgt : Set F1PhasePt),
      IsOpen W_3 → f1IsConic W_3 → W_3 ⊆ V_3 →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_loc →
      Set.MapsTo Φ_b V_tgt W_3 → Set.MapsTo ΦInv_b W_3 V_tgt →
      ∀ m B, f1ZIsAnalytic m W_3 B → f1ZEqOn W_3 (phiInv_b1_p (O_p.phiOp b₁ b₂ B)) B) ∧
    ∀ q ∈ U_loc, Φ_a (Φ_J1 q) = Φ_J2 (Φ_b q) := by
  have hV3_Ub2 : V_3 ⊆ O_p.UOp b₂ := fun _ hq => hUsb1_Ub2 (hUrb1_Usb1 (hV3_Urb1 hq))
  have hΦInv_b_cont : ContinuousOn (f1ContactSymplect (O_p.phiY b₂ b₁) (O_p.cY b₂ b₁)) V_3 :=
    (hDarb.1 hUtb1_o hUtb1_c
      (fun _ h => (hOp1.2.2.2.2.1 b₁).1 ((hOp1.1.2.1 b₁ b₂).2.2 (hUtb1_OOp h)))
      hUrb1_o hUrb1_c (fun _ h => (hOp1.2.2.2.2.1 b₂).1 (hUsb1_Ub2 (hUrb1_Usb1 h)))
      hMap_invb (fun q _ c hc => s34p_contactSymplect_hom _ _ q hc)
      hSL_invb).1.continuousOn.mono hV3_Urb1
  have hPhaseEq := hHelpers.1 hOp1 hOpBar hV1_o hV1_c hV1_sec hV2_o hV2_c hV2_sec
    hV3_o hV3_c hV3_sec hV2s_o hV2s_c hV2s_sec hDt1_sub hOOp1_sub hV1_U1 hV1_Oa hV2_Ua hV2s_U2
    hV3_Ub2 hV3_Dt2 hMap_b hMap_J1 hMap_a hMap_J2 hΦa_cont hΦJ2_cont hΦb_cont hSL_J1 hSL_J2
    hW1_o hW2_o hyp_ball hyp_W1 hyp_W2 hCoc_p
  exact ⟨hOp1, hOpBar, hDt1_sub, hOOp1_sub, hV1_U1, hV1_Oa, hV2_Ua, hV3_Ub2, hV3_Dt2,
    hMap_b, hMap_J1, hMap_a, hMap_J2i, hΦInv_b_cont,
    s34p_sheafLocal_mono hSL_invb hUloc_Utb1 hV3_Urb1,
    fun q hq => hLeft_b q (hUloc_Utb1 hq),
    fun z hz => hRight_b z (hV3_Urb1 hz),
    hLeft_J2, hRight_J2,
    fun W_3 V_tgt hW3_o hW3_c hW3_sub hVto hVtc hVt_sub hMap_bw hMap_inv m B hB =>
      hInv_b_raw W_3 V_tgt W_3 hW3_o hW3_c (fun _ h => hUrb1_Usb1 (hV3_Urb1 (hW3_sub h)))
        hVto hVtc (hVt_sub.trans hUloc_Utb1) hW3_o hW3_c (fun _ h => hV3_Urb1 (hW3_sub h))
        subset_rfl hMap_bw hMap_inv m B hB,
    hPhaseEq⟩

private lemma s34p_coc_at
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    {k n₁ n₂ : ℕ} {ι : Type} [Fintype ι]
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
    {chartSwap₁ : Fin n₁ → Fin n₁} {chartSwap₂ : Fin n₂ → Fin n₂}
    {R₁ R₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁)}
    {R₂ R₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂)}
    {h_from₁ h_from₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) ι}
    {h_from₂ h_from₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) ι}
    {J_aff_orig₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι}
    {J_aff₁ J_aff₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_aff₂ J_aff₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂)}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (p : H1PassiveParameterV1 k)
    (hO1 : IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2))
    (hO2 : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
    (hR1 : IsIndependentOperatorObjectV2 (L p.1 p.2) (R₁ p))
    (hR1b_raw : IsIndependentOperatorObjectV2 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (R₁_bar (h4ConjParamV1 p)))
    (hR2 : IsIndependentOperatorObjectV2 (L p.1 p.2) (R₂ p))
    (hR2b_raw : IsIndependentOperatorObjectV2 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (R₂_bar (h4ConjParamV1 p)))
    (hR2b_conj : IsIndependentOperatorObjectV2 (L p.1 p.2) (conjOpTuple (R₂_bar (h4ConjParamV1 p))))
    (hRef1 : IsOpFiniteRefinementV2 (O p.1 p.2) (R₁ p) ref₁)
    (hRef1b : IsOpFiniteRefinementV2 (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (R₁_bar (h4ConjParamV1 p)) ref₁_bar)
    (hRef2 : IsOpFiniteRefinementV2 (O p.1 p.2) (R₂ p) ref₂)
    (hRef2b : IsOpFiniteRefinementV2 (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (R₂_bar (h4ConjParamV1 p)) ref₂_bar)
    (hFr1 : IsCalibratedAffineComparison (opToCalibratedAffine (R₁ p)) (opToCalibratedAffine (O p.1 p.2)) (h_from₁ p))
    (hFr1b : IsCalibratedAffineComparison (opToCalibratedAffine (R₁_bar (h4ConjParamV1 p)))
      (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)) (h_from₁_bar (h4ConjParamV1 p)))
    (hFr2 : IsCalibratedAffineComparison (opToCalibratedAffine (R₂ p)) (opToCalibratedAffine (O p.1 p.2)) (h_from₂ p))
    (hFr2b : IsCalibratedAffineComparison (opToCalibratedAffine (R₂_bar (h4ConjParamV1 p)))
      (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)) (h_from₂_bar (h4ConjParamV1 p)))
    (hJorig_raw : IsCalibratedAffineComparison
      (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 (h4ConjParamV1 p)).1 (h4ConjParamV1 (h4ConjParamV1 p)).2)))
      (J_aff_orig₁_bar (h4ConjParamV1 p)))
    (hJ1 : IsCalibratedAffineComparison (opToCalibratedAffine (R₁ p))
      (opToCalibratedAffine (conjOpTuple (R₁_bar (h4ConjParamV1 p)))) (J_aff₁ p))
    (hJ1b_raw : IsCalibratedAffineComparison (opToCalibratedAffine (R₁_bar (h4ConjParamV1 p)))
      (opToCalibratedAffine (conjOpTuple (R₁ (h4ConjParamV1 (h4ConjParamV1 p))))) (J_aff₁_bar (h4ConjParamV1 p)))
    (hJ2 : IsCalibratedAffineComparison (opToCalibratedAffine (R₂ p))
      (opToCalibratedAffine (conjOpTuple (R₂_bar (h4ConjParamV1 p)))) (J_aff₂ p))
    (hJ2b_raw : IsCalibratedAffineComparison (opToCalibratedAffine (R₂_bar (h4ConjParamV1 p)))
      (opToCalibratedAffine (conjOpTuple (R₂ (h4ConjParamV1 (h4ConjParamV1 p))))) (J_aff₂_bar (h4ConjParamV1 p))) :
    let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
    let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
    let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
    let Rbar₁_p := conjOpTuple (R₁_bar (h4ConjParamV1 p))
    let Rbar₂_p := conjOpTuple (R₂_bar (h4ConjParamV1 p))
    let J_rev₁_p := conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
    let J_rev₂_p := conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
    ∃ (W₁ : Fin n₁ → Set P9Pt) (W₂ : Fin n₂ → Set P9Pt),
      (∀ j₁', IsOpen (W₁ j₁') ∧ W₁ j₁' ⊆ (R₁ p).UY j₁') ∧
      (∀ j₂', IsOpen (W₂ j₂') ∧ W₂ j₂' ⊆ (R₂ p).UY j₂') ∧
      (∀ ab1' ab2' z' j₁', AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1' ab2' z') j₁' →
        atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1' ab2' z') j₁' ∈ W₁ j₁') ∧
      (∀ ab1' ab2' z' j₂', AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1' ab2' z') j₂' →
        atlasCoord (R₂ p).phiY ((R₂ p).Q 0 ab1' ab2' z') j₂' ∈ W₂ j₂') ∧
      (∀ (y₁' : P9Pt),
        y₁' ∈ W₁ j₁ → y₁' ∈ (O p.1 p.2).OY b₁ b₂ →
        (O p.1 p.2).phiY b₁ b₂ y₁' ∈ W₂ j₂ →
        y₁' ∈ J_rev₁_p.Vtgt j₁ → (O p.1 p.2).phiY b₁ b₂ y₁' ∈ J_rev₂_p.Vtgt j₂ →
        AtlasInChart Rbar₁_p.OY (J_rev₁_p.fInv (j₁, y₁')) i₁ →
        AtlasInChart Rbar₂_p.OY (J_rev₂_p.fInv (j₂, (O p.1 p.2).phiY b₁ b₂ y₁')) i₂ →
        let y₁ := atlasCoord Rbar₁_p.phiY (J_rev₁_p.fInv (j₁, y₁')) i₁
        let y₂ := atlasCoord Rbar₂_p.phiY (J_rev₂_p.fInv (j₂, (O p.1 p.2).phiY b₁ b₂ y₁')) i₂
        y₁ ∈ (h4ConjParamOpV1 O p).OY a₁ a₂ ∧ (h4ConjParamOpV1 O p).phiY a₁ a₂ y₁ = y₂) := by
  have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
    hRefRig.1 hR2b_raw hR2b_conj
  have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₁_bar (h4ConjParamV1 p)) := by
    rwa [hLam] at hR1b_raw
  have hR2b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₂_bar (h4ConjParamV1 p)) := by
    rwa [hLam] at hR2b_raw
  have hJorig : IsCalibratedAffineComparison (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
      (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2))) (J_aff_orig₁_bar (h4ConjParamV1 p)) := by
    simpa only [s34p_h4ConjParam_invol] using hJorig_raw
  have hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine (R₁_bar (h4ConjParamV1 p)))
      (conjCalibratedAffineTuple (opToCalibratedAffine (R₁ p))) (J_aff₁_bar (h4ConjParamV1 p)) := by
    rw [s34p_h4ConjParam_invol, s34p_opToCal_conj] at hJ1b_raw; exact hJ1b_raw
  have hJ2b : IsCalibratedAffineComparison (opToCalibratedAffine (R₂_bar (h4ConjParamV1 p)))
      (conjCalibratedAffineTuple (opToCalibratedAffine (R₂ p))) (J_aff₂_bar (h4ConjParamV1 p)) := by
    rw [s34p_h4ConjParam_invol, s34p_opToCal_conj] at hJ2b_raw; exact hJ2b_raw
  obtain ⟨W₁, W₂, hCc⟩ :=
    hJrevCoc.2 hO1 hO2 hR1 hR1b hR2 hR2b hRef1 hRef1b hRef2 hRef2b hFr1 hFr1b hFr2 hFr2b hJorig hJ1 hJ1b hJ2 hJ2b
  exact ⟨W₁, W₂, hCc.1, hCc.2.1, hCc.2.2.1, hCc.2.2.2.1, fun y₁' hy1 hyO hy2 hv1 hv2 ha1 ha2 =>
    let h := hCc.2.2.2.2 i₁ (chartSwap₁ i₁) i₂ (chartSwap₂ i₂) y₁' hy1 hyO hy2 hv1 hv2 ha1 ha2; ⟨h.2.1, h.2.2.1⟩⟩

/-! ### Section 3: Main Proof (`S_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1_v1`) -/

set_option maxHeartbeats 1600000 in
theorem S_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1_v1
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hS32a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    (hJOpFac : T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1)
    (hHelpers : T_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1) :
    T_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar
    n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
    R₁ R₁_bar R₂ R₂_bar h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
    J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
    U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
    JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
    JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
    V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
    phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
    V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
    phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
    p₀ i₁ i₂ ab1 ab2 z₀ β₁ β₂
    Ωbar₁ Ωbar₂ Rbar₁ Rbar₂ Rbar₂_bar J_rev₁ J_rev₂ J_rev₂_bar j₁ j₂ a₁ a₂ b₁ b₂
    p₀bar y₁₀ y₂₀ q₁ q₂ Φ_J1 Φ_J2 Φ_J2_bar Φ_J2inv Φ_b ΦInv_b Φ_a qbar₁ qbar₂
    hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hp₀ hIn1_0 hIn2_0 hq1_sq hq2_sq hqb1_sq hqb2_sq
    hβ1_i hβ1_j hβ1_p hβ1_q hβ2_i hβ2_j hβ2_p hβ2_q
  have hSw1 := hCh1.2.2.2.1; have hSw2 := hCh2.2.2.2.1
  have hCh1_0 := hCh1.2.2.2.2.2.2.2.1; have hCh1b_0 := hCh1b.2.2.2.2.2.2.2.1
  have hCh2_0 := hCh2.2.2.2.2.2.2.2.1; have hCh2b_0 := hCh2b.2.2.2.2.2.2.2.1
  have hUtgt1 := hCh1.2.2.2.2.2.2.2.2.1 i₁; have hUsq1 := hCh1.2.2.2.2.2.2.2.2.2.1 j₁
  have hUtgt1b := hCh1b.2.2.2.2.2.2.2.2.1 j₁; have hUsq1b := hCh1b.2.2.2.2.2.2.2.2.2.1 i₁
  have hUtgt2 := hCh2.2.2.2.2.2.2.2.2.1 i₂; have hUsq2 := hCh2.2.2.2.2.2.2.2.2.2.1 j₂
  have hUtgt2b := hCh2b.2.2.2.2.2.2.2.2.1 j₂; have hUsq2b := hCh2b.2.2.2.2.2.2.2.2.2.1 i₂
  have hCh1_3 := hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCh2_3 := hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSw1i : chartSwap₁_bar j₁ = i₁ := (hSw1 i₁).2
  have hSw2i : chartSwap₂_bar j₂ = i₂ := (hSw2 i₂).2
  have hOp_mem : ∀ p ∈ Ω₁ ∩ Ω₂,
      IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
      IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) ∧
      IsIndependentOperatorObjectV2 (L p.1 p.2) (h4ConjParamOpV1 O p) := fun p hp => by
    have hO1 := F.base.fibre p (F.param_subset (hCh1.2.1 hp.1))
    have hO2_raw := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p hp.1))
    have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34p_h4ConjParam_invol]; exact hp.2
    have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
      hRefRig.1 (hCh2b_0 _ hpb2).1 (hCh2_0 p hp.2).2.1
    rw [hLam] at hO2_raw
    have hObar := hConjOp.1 hO2_raw; rw [star_star] at hObar
    exact ⟨hO1, hO2_raw, hObar⟩
  -- Step 1: Invoke `S3.4a2a1 (2)` on `JOp₁`, `JOp₂`, `JOp₂_bar` and `S3.2a (1e)` on `β₁`, `β₂`.
  have hJ1_ex :=
    hJOpFac.2 F f₁ Ω₁ ρ₁ ρ₁_bar n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
      h_to₁ h_to₁_bar h_from₁ h_from₁_bar J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar
      jMod₁ jMod₁_bar comp₁ comp₁_bar V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar
      q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar phi_st₁ phi_st₁_bar straight₁ straight₁_bar
      iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar p₀ i₁ q₁ hCh1 hCh1b hp₀.1 hq1_sq hqb1_sq
  cases hJ1_ex with | intro Ω_j1 h => cases h with | intro _ h => cases h with | intro V1_src h => cases h with | intro V1_tgt hJ1 =>
  have hΩj1_o := hJ1.1; have hp₀_j1 := hJ1.2.1; have hΩj1_sub := hJ1.2.2.1; have hr_j1 := hJ1.2.2.2.1
  have hJ1s := hJ1.2.2.2.2; have hV1s_o := hJ1s.1; have hV1s_c := hJ1s.2.1; have hV1s_in := hJ1s.2.2.1
  have hV1t_o := hJ1s.2.2.2.1; have hV1t_c := hJ1s.2.2.2.2.1; have hV1t_tube := hJ1s.2.2.2.2.2.1
  have hJ1f := hJ1s.2.2.2.2.2.2.2; have hΦJ1_an := hJ1f.1; have hΦJ1_map := hJ1f.2.1; have hJOp1_fam := hJ1f.2.2.2.2
  have hJ2_ex :=
    hJOpFac.2 F f₁ Ω₂ ρ₂ ρ₂_bar n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar R₂ R₂_bar
      h_to₂ h_to₂_bar h_from₂ h_from₂_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
      U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar
      jMod₂ jMod₂_bar comp₂ comp₂_bar V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar
      q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar phi_st₂ phi_st₂_bar straight₂ straight₂_bar
      iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar p₀ i₂ q₂ hCh2 hCh2b hp₀.2 hq2_sq hqb2_sq
  cases hJ2_ex with | intro Ω_j2 h => cases h with | intro _ h => cases h with | intro V2_src h => cases h with | intro V2_tgt hJ2 =>
  have hΩj2_o := hJ2.1; have hp₀_j2 := hJ2.2.1; have hΩj2_sub := hJ2.2.2.1; have hr_j2 := hJ2.2.2.2.1
  have hJ2s := hJ2.2.2.2.2; have hV2s_o := hJ2s.1; have hV2s_c := hJ2s.2.1; have hV2s_in := hJ2s.2.2.1
  have hV2t_o := hJ2s.2.2.2.1; have hV2t_c := hJ2s.2.2.2.2.1; have hV2t_tube := hJ2s.2.2.2.2.2.1; have hV2t_in := hJ2s.2.2.2.2.2.2.1
  have hJ2f := hJ2s.2.2.2.2.2.2.2; have hΦJ2_an := hJ2f.1; have hΦJ2_map := hJ2f.2.1; have hΦJ2_left := hJ2f.2.2.1; have hΦJ2_right := hJ2f.2.2.2.1
  have hq1_V1t : q₁ ∈ V1_tgt := hV1t_tube (by rw [s34p_phaseToContact_contactToPhase _ one_ne_zero]; exact s34p_h2ConicTube_mem hr_j1 one_ne_zero)
  have hq2_V2t : q₂ ∈ V2_tgt := hV2t_tube (by rw [s34p_phaseToContact_contactToPhase _ one_ne_zero]; exact s34p_h2ConicTube_mem hr_j2 one_ne_zero)
  have hqb2_inv : Φ_J2inv p₀ qbar₂ = q₂ := hΦJ2_left p₀ hp₀_j2 q₂ hq2_V2t
  have hqb2_bar_at : Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2) ∈ f1ConjPhaseSet (U_sq₂ j₂ ∩ U_tgt₂ i₂) := by
    have hEq : (conjVec (Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2)).1,
        conjVec (Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2)).2) = q₂ := hqb2_inv
    have hTgt2 : q₂ ∈ U_tgt₂ i₂ := by have h := hUsq2.2.2.2.1 hq2_sq; rwa [hSw2i] at h
    change (conjVec (Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2)).1,
      conjVec (Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2)).2) ∈ U_sq₂ j₂ ∩ U_tgt₂ i₂
    rw [hEq]; exact ⟨hq2_sq, hTgt2⟩
  have hpb0_2 : p₀bar ∈ Ωbar₂ := by change h4ConjParamV1 p₀bar ∈ Ω₂; rw [s34p_h4ConjParam_invol]; exact hp₀.2
  have hCh2_rew : IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ωbar₂) ρ₂ n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar
      R₂ R₂_bar h_to₂ h_to₂_bar h_from₂ J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
      U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ JOp₂ JOp₂_bar TOp₂ ZOp₂ ZOp₂_bar
      jMod₂ jMod₂_bar comp₂ V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ q0₂ rZ₂ rTh₂
      phi_st₂ straight₂ iso₂ isoInv₂ isoInv₂_bar τ_J₂ τ_J₂_bar := by
    have hEq : h4ConjParamV1 ⁻¹' Ωbar₂ = Ω₂ := by ext p; simp [Ωbar₂, s34p_h4ConjParam_invol]
    rw [hEq]; exact hCh2
  have hJ2b_ex :=
    hJOpFac.2 F f₁ Ωbar₂ ρ₂_bar ρ₂ n₂ ref₂_bar ref₂ chartSwap₂_bar chartSwap₂ R₂_bar R₂
      h_to₂_bar h_to₂ h_from₂_bar h_from₂ J_aff_orig₂_bar J_aff_orig₂ J_aff₂_bar J_aff₂
      U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar U_ov₂ JOp₂_bar JOp₂ TOp₂_bar TOp₂ ZOp₂_bar ZOp₂
      jMod₂_bar jMod₂ comp₂_bar comp₂ V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar V_sq₂
      q0₂_bar q0₂ rZ₂_bar rTh₂_bar rZ₂ rTh₂ phi_st₂_bar phi_st₂ straight₂_bar straight₂
      iso₂_bar isoInv₂_bar iso₂ isoInv₂ τ_J₂_bar τ_J₂ p₀bar j₂ (conjVec qbar₂.1, conjVec qbar₂.2)
      hCh2b hCh2_rew hpb0_2 (by simpa only [hSw2i] using hqb2_sq.1) (by simpa only [hSw2i] using hqb2_bar_at)
  cases hJ2b_ex with | intro Ω_j2b h => cases h with | intro _ h => cases h with | intro V2b_src h => cases h with | intro V2b_tgt hJ2b =>
  have hΩj2b_o := hJ2b.1; have hp₀b_j2b := hJ2b.2.1; have hr_j2b := hJ2b.2.2.2.1
  have hJ2bs := hJ2b.2.2.2.2; have hV2bs_o := hJ2bs.1; have hV2bs_c := hJ2bs.2.1
  have hV2bt_o := hJ2bs.2.2.2.1; have hV2bt_c := hJ2bs.2.2.2.2.1; have hV2bt_tube := hJ2bs.2.2.2.2.2.1
  have hJ2bf := hJ2bs.2.2.2.2.2.2.2; have hΦJ2b_an := hJ2bf.1; have hΦJ2b_map := hJ2bf.2.1; have hJOp2b_fam := hJ2bf.2.2.2.2
  have hB1_ex :=
    hS32a.2.2.2.2 F β₁ p₀ q₁ hβ1_p (hCh1.2.1 hp₀.1) hβ1_q
  cases hB1_ex with | intro Ω_b1 h => cases h with | intro U_src_b1 h => cases h with | intro U_tgt_b1 h => cases h with | intro U_rev_b1 h => cases h with | intro _ h => cases h with | intro phiInv_b1 hB1 =>
  have hΩb1_o := hB1.1; have hp₀_b1 := hB1.2.1; have hΩb1_op := hB1.2.2.1
  have hB1t := hB1.2.2.2.2.2.2.2; have hUtb1_o := hB1t.1; have hUtb1_c := hB1t.2.1; have hUtb1_op := hB1t.2.2.2.1
  have hB1r := hB1t.2.2.2.2; have hUrb1_o := hB1r.1; have hUrb1_c := hB1r.2.1; have hUrb1_sub := hB1r.2.2.1
  have hB1i := hB1r.2.2.2.2.2; have hUib1_sub := hB1i.1; have hq1_ib1 := hB1i.2.1
  have hB1_pt := hB1i.2.2.1; have hB1_invAn := hB1i.2.2.2.2
  have hB2_ex :=
    hS32a.2.2.2.2 F β₂ p₀bar (conjVec qbar₁.1, conjVec qbar₁.2) hβ2_p (hCh1.2.2.1 p₀ hp₀.1) hβ2_q
  cases hB2_ex with | intro Ω_b2 h => cases h with | intro U_src_b2 h => cases h with | intro U_tgt_b2 h => cases h with | intro _ h => cases h with | intro _ h => cases h with | intro _ hB2 =>
  have hΩb2_o := hB2.1; have hp₀b_b2 := hB2.2.1; have hΩb2_op := hB2.2.2.1
  have hB2s := hB2.2.2.2.2; have hUsb2_o := hB2s.1; have hUsb2_c := hB2s.2.1; have hUsb2_sec := hB2s.2.2.1
  have hB2t := hB2s.2.2.2; have hUtb2_o := hB2t.1; have hUtb2_c := hB2t.2.1; have hUtb2_op := hB2t.2.2.2.1
  have hB2i := hB2t.2.2.2.2.2.2.2.2.2; have hUib2_sub := hB2i.1; have hqb1_ib2 := hB2i.2.1
  have hB2_pt := hB2i.2.2.1; have hB2_an := hB2i.2.2.2.1
  rw [hβ1_i, hβ1_j] at hB1_pt hB1_invAn
  rw [hβ2_i, hβ2_j] at hB2_pt hB2_an
  have hΦb_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_b x.1 x.2) (Ω_b1 ×ˢ U_tgt_b1) := by
    have hRaw := (F.base.opParent β₁).forward_phase_an.mono (Set.prod_mono hΩb1_op hUtb1_op)
    rwa [hβ1_i, hβ1_j] at hRaw
  have hΦb2_an : AnalyticOnNhd ℂ
      (fun x : H1PassiveParameterV1 k × F1PhasePt =>
        f1ContactSymplect ((O x.1.1 x.1.2).phiY a₁ a₂) ((O x.1.1 x.1.2).cY a₁ a₂) x.2) (Ω_b2 ×ˢ U_tgt_b2) := by
    have hRaw := (F.base.opParent β₂).forward_phase_an.mono (Set.prod_mono hΩb2_op hUtb2_op)
    rwa [hβ2_i, hβ2_j] at hRaw
  have hΦa_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_a x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω_b2) ×ˢ f1ConjPhaseSet U_tgt_b2) :=
    (s34p_conjPhase_cont.comp_continuousOn
      (hΦb2_an.continuousOn.comp
        ((s34p_h4ConjParam_cont.comp continuous_fst).prodMk (s34p_conjPhase_cont.comp continuous_snd)).continuousOn
        (fun _ hx => ⟨hx.1, hx.2⟩))).congr fun x _ =>
      s34p_contactSymplect_conj (O (h4ConjParamV1 x.1).1 (h4ConjParamV1 x.1).2) a₁ a₂ x.2
  have hΦJ2b_an' : AnalyticOnNhd ℂ
      (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J2_bar x.1 x.2) (Ω_j2b ×ˢ V2b_tgt) := by
    have h := hΦJ2b_an
    rw [hSw2i] at h
    exact h
  have hΦJ2b_map' : ∀ pb ∈ Ω_j2b, Set.MapsTo (Φ_J2_bar pb) V2b_tgt V2b_src := by
    have h := hΦJ2b_map
    rw [hSw2i] at h
    exact h
  have hJOp2b_fam' := hJOp2b_fam
  rw [hSw2i] at hJOp2b_fam'
  have hΦa_in0 : Φ_a p₀ qbar₁ ∈ f1ConjPhaseSet U_src_b2 :=
    s34p_conjSymplect_mem (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2) a₁ a₂ qbar₁
      ((hB2_pt p₀bar hp₀b_b2).2.1 (hUib2_sub hqb1_ib2))
  have hΦJ2inv_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J2inv x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω_j2b) ×ˢ f1ConjPhaseSet V2b_tgt) := by
    have hInner : ContinuousOn
        (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          ((h4ConjParamV1 x.1, (conjVec x.2.1, conjVec x.2.2)) : H1PassiveParameterV1 k × F1PhasePt))
        ((h4ConjParamV1 ⁻¹' Ω_j2b) ×ˢ f1ConjPhaseSet V2b_tgt) :=
      ((s34p_h4ConjParam_cont.comp continuous_fst).prodMk (s34p_conjPhase_cont.comp continuous_snd)).continuousOn
    have hMid : ContinuousOn
        (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          Φ_J2_bar (h4ConjParamV1 x.1) (conjVec x.2.1, conjVec x.2.2))
        ((h4ConjParamV1 ⁻¹' Ω_j2b) ×ˢ f1ConjPhaseSet V2b_tgt) :=
      ContinuousOn.comp (g := fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J2_bar x.1 x.2)
        (f := fun x : H1PassiveParameterV1 k × F1PhasePt =>
          ((h4ConjParamV1 x.1, (conjVec x.2.1, conjVec x.2.2)) : H1PassiveParameterV1 k × F1PhasePt))
        (s := (h4ConjParamV1 ⁻¹' Ω_j2b) ×ˢ f1ConjPhaseSet V2b_tgt) (t := Ω_j2b ×ˢ V2b_tgt)
        hΦJ2b_an'.continuousOn hInner (fun _ hx => ⟨hx.1, hx.2⟩)
    have hOut : ContinuousOn
        (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          ((conjVec (Φ_J2_bar (h4ConjParamV1 x.1) (conjVec x.2.1, conjVec x.2.2)).1,
            conjVec (Φ_J2_bar (h4ConjParamV1 x.1) (conjVec x.2.1, conjVec x.2.2)).2) : F1PhasePt))
        ((h4ConjParamV1 ⁻¹' Ω_j2b) ×ˢ f1ConjPhaseSet V2b_tgt) :=
      Continuous.comp_continuousOn (g := fun q : F1PhasePt => ((conjVec q.1, conjVec q.2) : F1PhasePt))
        (f := fun x : H1PassiveParameterV1 k × F1PhasePt =>
          Φ_J2_bar (h4ConjParamV1 x.1) (conjVec x.2.1, conjVec x.2.2))
        s34p_conjPhase_cont hMid
    exact hOut
  -- Step 2: Fiberwise `hJrevCoc.2` via `s34p_coc_at` and basepoint conic-scaling relations at `p₀`.
  have hCoc_at := fun p (hp : p ∈ Ω₁ ∩ Ω₂) => by
    have hpb1 : h4ConjParamV1 p ∈ Ωbar₁ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₁; rw [s34p_h4ConjParam_invol]; exact hp.1
    have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34p_h4ConjParam_invol]; exact hp.2
    exact s34p_coc_at (L := L) (O := O) (chartSwap₁ := chartSwap₁) (chartSwap₂ := chartSwap₂)
      hRefRig hJrevCoc i₁ i₂ p (hOp_mem p hp).1 (hOp_mem p hp).2.1
      (hCh1_0 p hp.1).1 (hCh1b_0 _ hpb1).1 (hCh2_0 p hp.2).1 (hCh2b_0 _ hpb2).1 (hCh2_0 p hp.2).2.1
      (hCh1_0 p hp.1).2.2.1 (hCh1_0 p hp.1).2.2.2.1 (hCh2_0 p hp.2).2.2.1 (hCh2_0 p hp.2).2.2.2.1
      (hCh1_0 p hp.1).2.2.2.2.2.2.2.1 (hCh1b_0 _ hpb1).2.2.2.2.2.2.2.1
      (hCh2_0 p hp.2).2.2.2.2.2.2.2.1 (hCh2b_0 _ hpb2).2.2.2.2.2.2.2.1
      (hCh1b.2.2.2.2.1.2.2.2.1 _ hpb1).1 (hCh1_0 p hp.1).2.2.2.2.2.2.2.2.2.2.1
      (hCh1b_0 _ hpb1).2.2.2.2.2.2.2.2.2.2.1 (hCh2_0 p hp.2).2.2.2.2.2.2.2.2.2.2.1
      (hCh2b_0 _ hpb2).2.2.2.2.2.2.2.2.2.2.1
  have hBase_ab : (∃ c : ℂ, c ≠ 0 ∧ Φ_b p₀ q₁ = (q₂.1, c • q₂.2)) ∧
      (∃ c : ℂ, c ≠ 0 ∧ Φ_a p₀ qbar₁ = (qbar₂.1, c • qbar₂.2)) := by
    obtain ⟨W₁, W₂, hCc0⟩ := hCoc_at p₀ hp₀
    have hOp0 := (hOp_mem p₀ hp₀).1
    have hS1 := (((hCh1_0 p₀ hp₀.1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z₀).2 j₁ hIn1_0).1
    have hS2 := (((hCh2_0 p₀ hp₀.2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z₀).2 j₂ hIn2_0).1
    have hS12 := s34p_atlas_trans hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS1
      (s34p_atlas_symm hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS2)
    have hE12 : (O p₀.1 p₀.2).phiY b₁ b₂ y₁₀ = y₂₀ := hS12.2
    have hy2_0 : (O p₀.1 p₀.2).phiY b₁ b₂ y₁₀ ∈ W₂ j₂ := by
      rw [hE12]; exact hCc0.2.2.2.1 ab1 ab2 z₀ j₂ hIn2_0
    have hDt1_0 : q₁ ∈ opCompDtgt (Rbar₁ p₀) (R₁ p₀) (J_rev₁ p₀) i₁ j₁ := by
      have h := hUsq1.2.2.2.1 hq1_sq
      rw [hSw1i] at h
      exact hUtgt1.2.2.2 p₀ hp₀.1 h
    have hDt2_0 : q₂ ∈ opCompDtgt (Rbar₂ p₀) (R₂ p₀) (J_rev₂ p₀) i₂ j₂ := by
      have h := hUsq2.2.2.2.1 hq2_sq
      rw [hSw2i] at h
      exact hUtgt2.2.2.2 p₀ hp₀.2 h
    exact s34p_base_points (O0 := O p₀.1 p₀.2) (O0_bar := h4ConjParamOpV1 O p₀)
      (R1_0 := R₁ p₀) (Rbar1_0 := Rbar₁ p₀) (R2_0 := R₂ p₀) (Rbar2_0 := Rbar₂ p₀)
      (J_rev1_0 := J_rev₁ p₀) (J_rev2_0 := J_rev₂ p₀)
      (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂)
      (ab1 := ab1) (ab2 := ab2) (z₀ := z₀)
      (U_sq1b_i1 := U_sq₁_bar i₁) (U_sq2b_i2 := U_sq₂_bar i₂) (U_src_b2 := U_src_b2)
      hOp0 hS1 hS2 hDt1_0 hDt2_0
      ((hOp0.2.2.2.2.1 b₂).1 ((hB1_pt p₀ hp₀_b1).1 ((hB1_pt p₀ hp₀_b1).2.1 (hUib1_sub hq1_ib1))))
      hUsq1b.2.2.1 hUsq2b.2.2.1 hUsb2_sec hqb1_sq.1 hqb2_sq.1 hΦa_in0
      (fun hyO hv1 hv2 ha1 ha2 =>
        (hCc0.2.2.2.2 y₁₀ (hCc0.2.2.1 ab1 ab2 z₀ j₁ hIn1_0) hyO hy2_0 hv1 hv2 ha1 ha2).2)
  -- Step 3: Build nested conic tubes `(V_3, V_2, V_1, U_loc)` and `Ω_loc ∋ p₀`.
  let V_3 : Set F1PhasePt := U_rev_b1 ∩ V2_tgt ∩ f1ConjPhaseSet V2b_src
  have hV3_o : IsOpen V_3 := (hUrb1_o.inter hV2t_o).inter (s34p_f1ConjPhaseSet_open hV2bs_o)
  have hV3_c : f1IsConic V_3 := fun q ⟨⟨h1, h2⟩, h3⟩ c hc =>
    ⟨⟨hUrb1_c q h1 c hc, hV2t_c q h2 c hc⟩, s34p_f1ConjPhaseSet_conic hV2bs_c q h3 c hc⟩
  have hq2_V2bs : q₂ ∈ f1ConjPhaseSet V2b_src := by
    have hq2b_mem : (conjVec qbar₂.1, conjVec qbar₂.2) ∈ V2b_tgt :=
      hV2bt_tube (by rw [s34p_h2ConicTube_eq_lift]; exact ⟨hUsq2b.2.2.1 hqb2_sq.1, Metric.mem_ball_self hr_j2b⟩)
    have hMap : Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2) ∈ V2b_src :=
      hΦJ2b_map' p₀bar hp₀b_j2b hq2b_mem
    change (conjVec q₂.1, conjVec q₂.2) ∈ V2b_src
    have hEq : (conjVec q₂.1, conjVec q₂.2) = Φ_J2_bar p₀bar (conjVec qbar₂.1, conjVec qbar₂.2) := by
      rw [← hqb2_inv]; exact Prod.ext (s34p_conjVec_invol _) (s34p_conjVec_invol _)
    rw [hEq]; exact hMap
  have hq1b_V3 : Φ_b p₀ q₁ ∈ V_3 := by
    rcases hBase_ab.1 with ⟨c, hc, hEq⟩
    exact ⟨⟨(hB1_pt p₀ hp₀_b1).2.2.2.1 hq1_ib1, by rw [hEq]; exact hV2t_c q₂ hq2_V2t c hc⟩,
      by rw [hEq]; exact s34p_f1ConjPhaseSet_conic hV2bs_c q₂ hq2_V2bs c hc⟩
  have hq2_V3 : q₂ ∈ V_3 := by
    rcases hBase_ab.1 with ⟨c, hc, hEq⟩
    have hInv : q₂ = ((Φ_b p₀ q₁).1, c⁻¹ • (Φ_b p₀ q₁).2) := by
      rw [hEq]; exact Prod.ext rfl (by simp [smul_smul, inv_mul_cancel₀ hc])
    rw [hInv]; exact hV3_c _ hq1b_V3 c⁻¹ (inv_ne_zero hc)
  let V_2_init : Set F1PhasePt :=
    V2_src ∩ f1ConjPhaseSet V2b_tgt ∩ f1ConjPhaseSet U_src_b2 ∩ f1ConjPhaseSet (U_sq₂_bar i₂)
  have hV2i_o : IsOpen V_2_init :=
    ((hV2s_o.inter (s34p_f1ConjPhaseSet_open hV2bt_o)).inter (s34p_f1ConjPhaseSet_open hUsb2_o)).inter
      (s34p_f1ConjPhaseSet_open hUsq2b.1)
  have hV2i_c : f1IsConic V_2_init := fun q ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ c hc =>
    ⟨⟨⟨hV2s_c q h1 c hc, s34p_f1ConjPhaseSet_conic hV2bt_c q h2 c hc⟩,
      s34p_f1ConjPhaseSet_conic hUsb2_c q h3 c hc⟩, s34p_f1ConjPhaseSet_conic hUsq2b.2.1 q h4 c hc⟩
  have hqb2_V2i : qbar₂ ∈ V_2_init := by
    have hqb2_V2bt : qbar₂ ∈ f1ConjPhaseSet V2b_tgt :=
      hV2bt_tube (by rw [s34p_h2ConicTube_eq_lift]; exact ⟨hUsq2b.2.2.1 hqb2_sq.1, Metric.mem_ball_self hr_j2b⟩)
    have hqb2_Usb2 : qbar₂ ∈ f1ConjPhaseSet U_src_b2 := by
      rcases hBase_ab.2 with ⟨c, hc, hEq⟩
      have hIn : Φ_a p₀ qbar₁ ∈ f1ConjPhaseSet U_src_b2 := hΦa_in0
      have hInv : qbar₂ = ((Φ_a p₀ qbar₁).1, c⁻¹ • (Φ_a p₀ qbar₁).2) := by
        rw [hEq]; exact Prod.ext rfl (by simp [smul_smul, inv_mul_cancel₀ hc])
      rw [hInv]; exact s34p_f1ConjPhaseSet_conic hUsb2_c _ hIn c⁻¹ (inv_ne_zero hc)
    exact ⟨⟨⟨hΦJ2_map p₀ hp₀_j2 hq2_V2t, hqb2_V2bt⟩, hqb2_Usb2⟩, hqb2_sq.1⟩
  let Ω_0 : Set (H1PassiveParameterV1 k) :=
    Ω_j1 ∩ Ω_j2 ∩ h4ConjParamV1 ⁻¹' Ω_j2b ∩ Ω_b1 ∩ h4ConjParamV1 ⁻¹' Ω_b2
  have hΩ0_o : IsOpen Ω_0 :=
    (((hΩj1_o.inter hΩj2_o).inter (hΩj2b_o.preimage s34p_h4ConjParam_cont)).inter hΩb1_o).inter
      (hΩb2_o.preimage s34p_h4ConjParam_cont)
  have hp₀_Ω0 : p₀ ∈ Ω_0 := ⟨⟨⟨⟨hp₀_j1, hp₀_j2⟩, hp₀b_j2b⟩, hp₀_b1⟩, hp₀b_b2⟩
  let V_1_init : Set F1PhasePt := V1_src ∩ f1ConjPhaseSet U_tgt_b2
  have hV1i_o : IsOpen V_1_init := hV1s_o.inter (s34p_f1ConjPhaseSet_open hUtb2_o)
  have hV1i_c : f1IsConic V_1_init := fun q ⟨h1, h2⟩ c hc =>
    ⟨hV1s_c q h1 c hc, s34p_f1ConjPhaseSet_conic hUtb2_c q h2 c hc⟩
  let U_0_init : Set F1PhasePt := V1_tgt ∩ U_tgt_b1 ∩ U_sq₁ j₁
  have hU0i_o : IsOpen U_0_init := (hV1t_o.inter hUtb1_o).inter hUsq1.1
  have hU0i_c : f1IsConic U_0_init := fun q ⟨⟨h1, h2⟩, h3⟩ c hc =>
    ⟨⟨hV1t_c q h1 c hc, hUtb1_c q h2 c hc⟩, hUsq1.2.1 q h3 c hc⟩
  have hTubes_ex :=
    hHelpers.2.1 (E := H1PassiveParameterV1 k) (Ω_0 := Ω_0) (p₀ := p₀) (V_3 := V_3)
      (V_2_init := V_2_init) (V_1_init := V_1_init) (U_0_init := U_0_init) (y₁₀ := y₁₀)
      (q₂ := q₂) (qbar₁ := qbar₁) (qbar₂ := qbar₂)
      (Φ_J2inv := Φ_J2inv) (Φ_a := Φ_a) (Φ_J1 := Φ_J1) (Φ_b := Φ_b)
      hΩ0_o hp₀_Ω0 hV3_o hV3_c hV2i_o hV2i_c hV1i_o hV1i_c hU0i_o hU0i_c
      hq2_V3 hq1b_V3 hqb2_V2i (s34p_f1ConjPhaseSet_sector hUsq2b.2.2.1 hqb2_sq.1)
      ⟨hΦJ1_map p₀ hp₀_j1 hq1_V1t, hUib2_sub hqb1_ib2⟩
      (s34p_f1ConjPhaseSet_sector hUsq1b.2.2.1 hqb1_sq.1)
      ⟨⟨hq1_V1t, hUib1_sub hq1_ib1⟩, hq1_sq⟩ hqb2_inv hBase_ab.2 rfl
      (hΦJ2inv_cont.mono (Set.prod_mono (fun _ hx => hx.1.1.2) (fun _ hx => hx.1.1.2)))
      (fun _ _ q _ _ hc => s34p_conjPhaseMap_hom (fun r _ hc' => s34p_opCompPhaseMap_hom _ _ _ _ r hc') q hc)
      (hΦa_cont.mono (Set.prod_mono (fun _ hx => hx.2) (fun _ hq => hq.2)))
      (fun _ _ q _ _ hc => s34p_contactSymplect_hom _ _ q hc)
      (hΦJ1_an.continuousOn.mono (Set.prod_mono (fun _ hx => hx.1.1.1.1) (fun _ hq => hq.1.1)))
      (fun _ _ q _ _ hc => s34p_opCompPhaseMap_hom _ _ _ _ q hc)
      (hΦb_an.continuousOn.mono (Set.prod_mono (fun _ hx => hx.1.2) (fun _ hq => hq.1.2)))
      (fun _ _ q _ _ hc => s34p_contactSymplect_hom _ _ q hc)
  cases hTubes_ex with | intro Ω_D h => cases h with | intro r h => cases h with | intro V_1 h => cases h with | intro V_2 hTubes =>
  have hΩD_o := hTubes.1; have hp₀_ΩD := hTubes.2.1; have hΩD_sub0 := hTubes.2.2.1; have hr := hTubes.2.2.2.1
  have hTb1 := hTubes.2.2.2.2; have hV1_o := hTb1.1; have hV1_c := hTb1.2.1; have hV1_sub := hTb1.2.2.1
  have hTb2 := hTb1.2.2.2; have hV2_o := hTb2.1; have hV2_c := hTb2.2.1; have hV2_sub := hTb2.2.2.1
  have hTb3 := hTb2.2.2.2; have hUloc_U0i := hTb3.1; have hΦb_map_loc := hTb3.2.1
  have hΦJ1_map_loc := hTb3.2.2.1; have hΦa_map := hTb3.2.2.2.1; have hΦJ2inv_map := hTb3.2.2.2.2
  let U_loc : Set F1PhasePt := h2ConicTube (p9ToH2Pt y₁₀) r
  have hUloc_o : IsOpen U_loc := s34p_h2ConicTube_open y₁₀ r
  have hUloc_c : f1IsConic U_loc := s34p_h2ConicTube_conic y₁₀ r
  have hUloc_sq1 : U_loc ⊆ U_sq₁ j₁ := fun _ h => (hUloc_U0i h).2
  have hUloc_tgt1 : U_loc ⊆ U_tgt₁ (chartSwap₁_bar j₁) := fun _ h => hUsq1.2.2.2.1 (hUloc_sq1 h)
  have hS1_ex :=
    hJOpFac.1 F f₁ Ω₁ ρ₁ n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
      h_to₁ h_to₁_bar h_from₁ J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ JOp₁ JOp₁_bar TOp₁ ZOp₁ ZOp₁_bar
      jMod₁ jMod₁_bar comp₁ V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ q0₁ rZ₁ rTh₁
      phi_st₁ straight₁ iso₁ isoInv₁ isoInv₁_bar τ_J₁ τ_J₁_bar
      p₀ ab1 ab2 z₀ j₁ U_loc hCh1 hB8_1 hp₀.1 hIn1_0 hUloc_o hUloc_c hUloc_tgt1
      (s34p_h2ConicTube_mem hr one_ne_zero)
  cases hS1_ex with | intro Ω_sky1 h => cases h with | intro _ hS1 =>
  have hΩs1_o := hS1.1; have hp₀_s1 := hS1.2.1; have hz₀_1 := hS1.2.2.2.2.1; have hSky1 := hS1.2.2.2.2.2
  have hS2_ex :=
    hJOpFac.1 F f₁ Ω₂ ρ₂ n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar R₂ R₂_bar
      h_to₂ h_to₂_bar h_from₂ J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
      U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ JOp₂ JOp₂_bar TOp₂ ZOp₂ ZOp₂_bar
      jMod₂ jMod₂_bar comp₂ V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ q0₂ rZ₂ rTh₂
      phi_st₂ straight₂ iso₂ isoInv₂ isoInv₂_bar τ_J₂ τ_J₂_bar
      p₀ ab1 ab2 z₀ j₂ (U_sq₂ j₂) hCh2 hB8_2 hp₀.2 hIn2_0 hUsq2.1 hUsq2.2.1 hUsq2.2.2.2.1 hq2_sq
  cases hS2_ex with | intro Ω_sky2 h => cases h with | intro _ hS2 =>
  have hΩs2_o := hS2.1; have hp₀_s2 := hS2.2.1; have hz₀_2 := hS2.2.2.2.2.1; have hSky2 := hS2.2.2.2.2.2
  let Ω_loc : Set (H1PassiveParameterV1 k) := Ω_D ∩ Ω_sky1 ∩ Ω_sky2
  have hΩloc_o : IsOpen Ω_loc := (hΩD_o.inter hΩs1_o).inter hΩs2_o
  have hp₀_Ωloc : p₀ ∈ Ω_loc := ⟨⟨hp₀_ΩD, hp₀_s1⟩, hp₀_s2⟩
  have hΩloc_0 : Ω_loc ⊆ Ω_0 := fun _ hp => hΩD_sub0 hp.1.1
  have hΩloc_sub12 : Ω_loc ⊆ Ω₁ ∩ Ω₂ := fun _ hp =>
    ⟨hΩj1_sub (hΩloc_0 hp).1.1.1.1, hΩj2_sub (hΩloc_0 hp).1.1.1.2⟩
  -- Step 4: Output analytic families via `S3.4a2a2a (3)` and fiber packaging via `s34p_fiber_package`.
  have hOut := hHelpers.2.2 (O := O) (JOp₁ := JOp₁) (JOp₂_bar := JOp₂_bar) (phiInv_b1 := phiInv_b1)
    (a₁ := a₁) (a₂ := a₂) (i₁ := i₁) (j₂ := j₂)
    (Φ_J1 := Φ_J1) (ΦInv_b := ΦInv_b) (Φ_a := Φ_a) (Φ_J2_bar := Φ_J2_bar) (Φ_J2inv := Φ_J2inv)
    (Ω_loc := Ω_loc) (Ω_j1 := Ω_j1) (Ω_j2b := Ω_j2b) (Ω_b1 := Ω_b1) (Ω_b2 := Ω_b2)
    (U_loc := U_loc) (V_1 := V_1) (V_2 := V_2) (V_3 := V_3) (V1_src := V1_src) (V1_tgt := V1_tgt)
    (U_tgt_b1 := U_tgt_b1) (U_rev_b1 := U_rev_b1) (V2b_src := V2b_src) (V2b_tgt := V2b_tgt)
    (U_src_b2 := U_src_b2) (U_tgt_b2 := U_tgt_b2)
    hΩloc_o (fun _ h => (hΩloc_0 h).1.1.1.1)
    (s34p_conj_preimage_sub (A := Ω_loc) (B := Ω_j2b) (fun _ h => (hΩloc_0 h).1.1.2))
    (fun _ h => (hΩloc_0 h).1.2)
    (s34p_conj_preimage_sub (A := Ω_loc) (B := Ω_b2) (fun _ h => (hΩloc_0 h).2))
    hUloc_o hUloc_c (fun _ h => (hUloc_U0i h).1.1)
    hV1_o hV1_c (fun _ h => (hV1_sub h).1) (fun _ h => (hV1_sub h).2)
    hV2_o hV2_c (fun _ h => (hV2_sub h).1.1.2) (fun _ h => (hV2_sub h).1.2)
    hV3_o hV3_c (fun _ h => h.1.1) (fun _ h => h.2) hUtb1_o hUtb1_c
    (fun p hp _ hq => (hB1_pt p (hΩloc_0 hp).1.2).2.2.1 hq.1.1)
    (fun p hp => hΦJ1_map_loc p hp.1.1) (fun p hp => hΦa_map p hp.1.1)
    (fun p hp => hΦJ2inv_map p hp.1.1) (fun _ _ => rfl) (fun _ _ => rfl)
    hB1_invAn hJOp2b_fam' hB2_an hJOp1_fam
  have hΦJ1_c : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J1 x.1 x.2) (Ω_loc ×ˢ U_loc) :=
    hΦJ1_an.continuousOn.mono (Set.prod_mono (fun _ hp => (hΩloc_0 hp).1.1.1.1) (fun _ hq => (hUloc_U0i hq).1.1))
  have hΦb_c : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_b x.1 x.2) (Ω_loc ×ˢ U_loc) :=
    hΦb_an.continuousOn.mono (Set.prod_mono (fun _ hp => (hΩloc_0 hp).1.2) (fun _ hq => (hUloc_U0i hq).1.2))
  have hΦa_c : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_a x.1 x.2) (Ω_loc ×ˢ V_1) :=
    hΦa_cont.mono (Set.prod_mono (fun _ hp => (hΩloc_0 hp).2) (fun _ hq => (hV1_sub hq).2))
  have hΦJ2i_c : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J2inv x.1 x.2) (Ω_loc ×ˢ V_2) :=
    hΦJ2inv_cont.mono (Set.prod_mono (fun _ hp => (hΩloc_0 hp).1.1.2) (fun _ hq => (hV2_sub hq).1.1.2))
  have hFib := fun p (hp : p ∈ Ω_loc) => by
    have h0 := hΩloc_0 hp; have h12 := hΩloc_sub12 hp; have hOp := hOp_mem p h12
    have hpb1 : h4ConjParamV1 p ∈ Ωbar₁ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₁; rw [s34p_h4ConjParam_invol]; exact h12.1
    have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34p_h4ConjParam_invol]; exact h12.2
    have hAct1 := (F.base.opParent β₁).actual p (hΩb1_op h0.1.2); rw [hβ1_i, hβ1_j] at hAct1
    have hAct2 := (F.base.opParent β₂).actual (h4ConjParamV1 p) (hΩb2_op h0.2); rw [hβ2_i, hβ2_j] at hAct2
    have hCc_ex := hCoc_at p h12
    cases hCc_ex with | intro W₁ h => cases h with | intro W₂ hCc =>
    have hS1_p := hSky1 p hp.1.2 z₀ hz₀_1; have hS2_p := hSky2 p hp.2 z₀ hz₀_2
    let yp : P9Pt := atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z₀) j₁
    have hyp_ball : yp ∈ Metric.ball y₁₀ r := by
      have hM : f1ContactToPhase yp 1 ∈ h2ConicTube (p9ToH2Pt y₁₀) r := hS1_p.2 1 one_ne_zero
      rw [s34p_h2ConicTube_eq_lift] at hM
      have hM2 : f1PhaseToContact (f1ContactToPhase yp 1) ∈ Metric.ball y₁₀ r := hM.2
      rw [s34p_phaseToContact_contactToPhase yp one_ne_zero] at hM2
      exact hM2
    have hyp_W2 : (O p.1 p.2).phiY b₁ b₂ yp ∈ W₂ j₂ := by
      have hA1 := (((hCh1_0 p h12.1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z₀).2 j₁ hS1_p.1).1
      have hA2 := (((hCh2_0 p h12.2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z₀).2 j₂ hS2_p.1).1
      have hA12 := s34p_atlas_trans hOp.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hA1
        (s34p_atlas_symm hOp.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hA2)
      have hEA : (O p.1 p.2).phiY b₁ b₂ yp =
          atlasCoord (R₂ p).phiY ((R₂ p).Q 0 ab1 ab2 z₀) j₂ := hA12.2
      rw [hEA]; exact hCc.2.2.2.1 ab1 ab2 z₀ j₂ hS2_p.1
    have hV1_U1 : V_1 ⊆ (Rbar₁ p).UOp i₁ := fun _ hq => by
      have h := (hUtgt1b.2.2.2 _ hpb1 (hV1s_in (hV1_sub hq).1).2).1
      rw [hSw1i] at h
      exact h
    have hV2s_U2 : V2_src ⊆ (Rbar₂ p).UOp i₂ := fun _ hq => by
      have h := (hUtgt2b.2.2.2 _ hpb2 (hV2s_in hq).2).1
      rw [hSw2i] at h
      exact h
    have hDt1_sub : U_loc ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ := fun _ hq => by
      have h := hUloc_tgt1 hq
      rw [hSw1i] at h
      exact hUtgt1.2.2.2 p h12.1 h
    have hV3_Dt2 : V_3 ⊆ opCompDtgt (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ j₂ := fun _ hq => by
      have h := hUsq2.2.2.2.1 (hV2t_in hq.1.2)
      rw [hSw2i] at h
      exact hUtgt2.2.2.2 p h12.2 h
    exact s34p_fiber_package (Lam := L p.1 p.2) (O_p := O p.1 p.2) (Obar_p := h4ConjParamOpV1 O p)
      (R1_p := R₁ p) (Rbar1_p := Rbar₁ p) (R2_p := R₂ p) (Rbar2_p := Rbar₂ p)
      (J_rev1_p := J_rev₁ p) (J_rev2_p := J_rev₂ p)
      (JOp1_p := JOp₁ p i₁) (JOp2_p := JOp₂ p i₂) (phiInv_b1_p := phiInv_b1 p)
      (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂)
      (y₁₀ := y₁₀) (yp := yp) (r := r) (V_1 := V_1) (V_2 := V_2) (V_3 := V_3) (V2_src := V2_src)
      (U_tgt_b1 := U_tgt_b1) (U_rev_b1 := U_rev_b1) (U_src_b1 := U_src_b1)
      (W₁ := W₁ j₁) (W₂ := W₂ j₂) (Φ_J2inv_p := Φ_J2inv p)
      hDarb hHelpers hOp.1 hOp.2.2
      hV1_o hV1_c (fun _ hq => s34p_f1ConjPhaseSet_sector hUsq1b.2.2.1 (hV1s_in (hV1_sub hq).1).1)
      hV2_o hV2_c (fun _ hq => s34p_f1ConjPhaseSet_sector hUsq2b.2.2.1 (hV2_sub hq).2)
      hV3_o hV3_c (fun _ hq => hUsq2.2.2.1 (hV2t_in hq.1.2))
      hV2s_o hV2s_c (fun _ hq => s34p_f1ConjPhaseSet_sector hUsq2b.2.2.1 (hV2s_in hq).1)
      hUtb1_o hUtb1_c hUrb1_o hUrb1_c
      (fun _ h => (hUloc_U0i h).1.2) (fun _ h => h.1.1)
      (fun _ h => hAct1.1 (hUtb1_op h)) hUrb1_sub (hB1_pt p h0.1.2).1
      hDt1_sub
      (fun _ hq => hAct1.1 (hUtb1_op (hUloc_U0i hq).1.2))
      hV1_U1
      (fun _ hq => hAct2.1 (hUtb2_op (hV1_sub hq).2))
      (fun _ hq => (hB2_pt _ h0.2).1 (hV2_sub hq).1.2)
      hV2s_U2
      hV3_Dt2
      (hΦb_map_loc p hp.1.1) (hΦJ1_map_loc p hp.1.1) (hΦa_map p hp.1.1) (hΦJ2inv_map p hp.1.1)
      (fun _ hq => hΦJ2_map p h0.1.1.1.2 hq.1.2)
      (hΦa_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨h0.2, (hV1_sub hq).2⟩))
      (hΦJ2_an.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨h0.1.1.1.2, hq.1.2⟩))
      (hΦb_an.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨h0.1.2, (hUloc_U0i hq).1.2⟩))
      ((hCh1_3 p h12.1).1 i₁).1 ((hCh2_3 p h12.2).1 i₂).1
      (hB1_pt p h0.1.2).2.2.1 (hB1_pt p h0.1.2).2.2.2.2.2.2.1
      (hB1_pt p h0.1.2).2.2.2.2.1 (hB1_pt p h0.1.2).2.2.2.2.2.1
      (fun z hz => hΦJ2_left p h0.1.1.1.2 z hz.1.2) (fun r' hr' => hΦJ2_right p h0.1.1.1.2 r' (hV2_sub hr').1.1.1)
      (hB1_pt p h0.1.2).2.2.2.2.2.2.2.1
      (hCc.1 j₁).1 (hCc.2.1 j₂).1 hyp_ball (hCc.2.2.1 ab1 ab2 z₀ j₁ hS1_p.1) hyp_W2
      (fun y₁' hy1 hyO hy2 hv1 hv2 ha1 ha2 => (hCc.2.2.2.2 y₁' hy1 hyO hy2 hv1 hv2 ha1 ha2).2)
  exact ⟨Ω_loc, r, V_1, V_2, V_3, phiInv_b1,
    hΩloc_o, hp₀_Ωloc, hΩloc_sub12, hr, hUloc_sq1,
    hV1_o, hV1_c, hV2_o, hV2_c,
    fun _ hq => (hV2_sub hq).2, fun _ hq => s34p_f1ConjPhaseSet_sector hUsq2b.2.2.1 (hV2_sub hq).2,
    hV3_o, hV3_c, fun _ hq => hV2t_in hq.1.2,
    hΦJ1_c, hΦb_c, hΦa_c, hΦJ2i_c,
    hOut.1, hOut.2.1, hOut.2.2.1, hOut.2.2.2, hFib⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
