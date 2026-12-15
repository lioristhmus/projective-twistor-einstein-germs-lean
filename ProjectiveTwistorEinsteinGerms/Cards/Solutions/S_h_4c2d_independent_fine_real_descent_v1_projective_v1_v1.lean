module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_independent_fine_real_descent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_two_fine_real_choices_v1_projective_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/- Local facts about conjugation, the two projective lines, analytic restriction
and the conjugate triple domain are as in the one-cover gluing argument. -/

private lemma h4desc_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma h4desc_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (h4desc_conjVec_invol p.1) (star_star p.2)

private lemma h4desc_h4ConjParam_dist {k : ℕ} (p q : H1PassiveParameterV1 k) :
    dist (h4ConjParamV1 p) (h4ConjParamV1 q) = dist p q := by
  simp only [h4ConjParamV1, Prod.dist_eq, dist_pi_def, conjVec, Complex.star_def,
    Complex.dist_conj_conj, Complex.nndist_conj_conj]

private lemma h4desc_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  Isometry.continuous (isometry_iff_dist_eq.mpr h4desc_h4ConjParam_dist)

private lemma h4desc_h4ConjParam_ball {k : ℕ} (c : H1PassiveParameterV1 k) (r : ℝ) :
    h4ConjParamV1 ⁻¹' Metric.ball c r = Metric.ball (h4ConjParamV1 c) r := by
  ext p; simp only [Set.mem_preimage, Metric.mem_ball]
  rw [← h4desc_h4ConjParam_dist p (h4ConjParamV1 c), h4desc_h4ConjParam_invol]

private lemma h4desc_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4desc_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma h4desc_p1p1_to_unit_disk (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (z' : ℂ × ℂ), ‖z'.1‖ ≤ 1 ∧ ‖z'.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' z' := by
  have h1 : ∀ (b : Bool) (u : ℂ), ∃ (b' : Bool) (u' : ℂ), ‖u'‖ ≤ 1 ∧ P1Same b u b' u' := by
    intro b u
    by_cases hle : ‖u‖ ≤ 1
    · exact ⟨b, u, hle, Or.inl ⟨rfl, rfl⟩⟩
    · have hgt : 1 < ‖u‖ := lt_of_not_ge hle
      have hu : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hgt)
      exact ⟨!b, u⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt hgt),
        Or.inr ⟨by cases b <;> decide, hu, rfl⟩⟩
  obtain ⟨a', z1', hz1', hP1⟩ := h1 ab1 z.1
  obtain ⟨b', z2', hz2', hP2⟩ := h1 ab2 z.2
  exact ⟨a', b', (z1', z2'), hz1', hz2', ⟨hP1, hP2⟩⟩

private lemma h4desc_q0_atlasSame_inChart {ι : Type} {Lam : ℂ} (R : IndependentOperatorTuple ι)
    (hR : IsIndependentOperatorObjectV2 Lam R) {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ}
    (hP : P1P1Same ab1 ab2 z ab1' ab2' z') {j : ι}
    (hIn : AtlasInChart R.OY (R.Q 0 ab1' ab2' z') j) :
    AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j ∧
      atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j = atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j := by
  have hA := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hS := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z ab1' ab2' z' hP
  have hT := h4desc_atlas_trans hA hS
    (show AtlasSame R.OY R.phiY (R.Q 0 ab1' ab2' z') (j, atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j) from ⟨hIn, rfl⟩)
  exact ⟨hT.1, hT.2⟩

private lemma h4desc_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4desc_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private lemma h4desc_family_mono {k : ℕ} {m : ℤ} {U : Set F1PhasePt}
    {X₁ X₂ : Set (H1PassiveParameterV1 k)} {P : H1PassiveParameterV1 k → F1ZSym}
    (hX₂ : IsOpen X₂) (hSub : X₂ ⊆ X₁) (hP : f4FamilyIsAnalytic m X₁ U P) :
    f4FamilyIsAnalytic m X₂ U P :=
  ⟨⟨hX₂, hP.1.2.1, hP.1.2.2.1, fun p hp => hP.1.2.2.2.1 p (hSub hp),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono_left hSub), fun p hp => (hP.1.2.2.2.2 r).2 p (hSub hp)⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hSub) hKc hKs⟩

private lemma h4desc_family_empty {k : ℕ} (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym) :
    f4FamilyIsAnalytic m (∅ : Set (H1PassiveParameterV1 k)) (∅ : Set F1PhasePt) P :=
  ⟨⟨isOpen_empty, isOpen_empty, fun _ h => h.elim, fun _ h => h.elim,
    fun _ => ⟨fun _ hx => hx.1.elim, fun _ h => h.elim⟩⟩,
   fun _ _ _ hSs _ _ => ⟨1, 1, by norm_num, by norm_num, fun _ hμ => (hSs hμ).elim⟩⟩

private lemma h4desc_ovGlue_mono {k : ℕ} {ι : Type}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω_big Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} {n₁ n₂ : ℕ}
    {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
    {chartSwap₁ chartSwap₁_bar : Fin n₁ → Fin n₁} {chartSwap₂ chartSwap₂_bar : Fin n₂ → Fin n₂}
    {R₁ R₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁)}
    {R₂ R₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂)}
    {J_aff₁ J_aff₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_aff₂ J_aff₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym}
    {JOp₂ : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym}
    {ZOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym}
    {ZOp₂ : H1PassiveParameterV1 k → Fin n₂ → F1ZSym}
    {jMod₁ : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec}
    {jMod₂ : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec}
    {W_gl W_gl_bar : Fin n₁ → Fin n₂ → Set F1PhasePt}
    {P P_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym}
    (hO1 : IsOpen Ω₁) (hO2 : IsOpen Ω₂) (hSub : Ω₁ ∩ Ω₂ ⊆ Ω_big)
    (hG : IsRootedOpRealFamilyOverlapGluingV1 O Ω_big Ω_big n₁ n₂
      ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
      R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl_bar P P_bar) :
    IsRootedOpRealFamilyOverlapGluingV1 O Ω₁ Ω₂ n₁ n₂
      ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
      R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl_bar P P_bar := by
  have hSub' : Ω₁ ∩ Ω₂ ⊆ Ω_big ∩ Ω_big := fun _ hp => ⟨hSub hp, hSub hp⟩
  refine ⟨fun i₁ i₂ => ?_, fun p hp => hG.2.1 p (hSub' hp), fun p hp => hG.2.2.1 p (hSub' hp), ?_⟩
  · have h := hG.1 i₁ i₂
    exact ⟨h.1, h.2.1, h.2.2.1,
      h4desc_family_mono (hO1.inter hO2) hSub' h.2.2.2.1,
      h4desc_family_mono (hO1.inter hO2) hSub' h.2.2.2.2.1,
      fun p hp => h.2.2.2.2.2 p (hSub' hp)⟩
  · rcases hG.2.2.2 with ⟨W_sq_gl, h1, h2⟩
    exact ⟨W_sq_gl, fun j₁ j₂ => let h := h1 j₁ j₂; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => h.2.2.2.2 p (hSub' hp)⟩,
      fun p hp => h2 p (hSub' hp)⟩

private lemma h4desc_ovGlue_empty {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} (hEmp : Ω₁ ∩ Ω₂ = ∅)
    (n₁ n₂ : ℕ)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ chartSwap₁_bar : Fin n₁ → Fin n₁) (chartSwap₂ chartSwap₂_bar : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂))
    (J_aff₁ J_aff₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂ J_aff₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂))
    (JOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym)
    (JOp₂ : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (ZOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym)
    (ZOp₂ : H1PassiveParameterV1 k → Fin n₂ → F1ZSym)
    (jMod₁ : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (jMod₂ : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (W_gl_bar : Fin n₁ → Fin n₂ → Set F1PhasePt)
    (P_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym) :
    IsRootedOpRealFamilyOverlapGluingV1 O Ω₁ Ω₂ n₁ n₂
      ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
      R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ (fun _ _ => ∅) W_gl_bar (fun _ _ _ => f1ZOne) P_bar := by
  unfold IsRootedOpRealFamilyOverlapGluingV1; dsimp only; rw [hEmp]
  refine ⟨fun _ _ => ⟨isOpen_empty, fun _ h => h.elim, Set.empty_subset _,
      h4desc_family_empty 0 _, h4desc_family_empty 0 _, fun _ h => h.elim⟩,
    fun _ h => h.elim, fun _ h => h.elim,
    ⟨fun _ _ => ∅, fun _ _ => ⟨isOpen_empty, fun _ h => h.elim, Set.empty_subset _, Set.empty_subset _, fun _ h => h.elim⟩,
     fun _ h => h.elim⟩⟩

/-! ### Section 2: Finite Paired Ball Cover & B5 `Obar_p.O3Op` Helper -/

private lemma h4desc_paired_ball_cover {k : ℕ}
    {K_sym : Set (H1PassiveParameterV1 k)} (hK : IsCompact K_sym)
    (radOf : H1PassiveParameterV1 k → ℝ) (hrad_pos : ∀ p ∈ K_sym, 0 < radOf p) :
    ∃ (N_real N_pair : ℕ)
      (cR : Fin N_real → H1PassiveParameterV1 k) (rR : Fin N_real → ℝ)
      (cP : Fin N_pair → H1PassiveParameterV1 k) (rP : Fin N_pair → ℝ),
      (∀ l, cR l ∈ K_sym ∧ h4ConjParamV1 (cR l) = cR l ∧ 0 < rR l ∧ rR l ≤ radOf (cR l)) ∧
      (∀ s, cP s ∈ K_sym ∧ h4ConjParamV1 (cP s) ≠ cP s ∧ 0 < rP s ∧
        rP s ≤ radOf (cP s) ∧ rP s ≤ dist (cP s) (h4ConjParamV1 (cP s)) / 2) ∧
      K_sym ⊆ (⋃ l : Fin N_real, Metric.ball (cR l) (rR l)) ∪
        (⋃ s : Fin N_pair, Metric.ball (cP s) (rP s) ∪
          Metric.ball (h4ConjParamV1 (cP s)) (rP s)) := by
  have hFix_cl : IsClosed {p : H1PassiveParameterV1 k | h4ConjParamV1 p = p} :=
    isClosed_eq h4desc_h4ConjParam_cont continuous_id
  have hKreal : IsCompact (K_sym ∩ {p | h4ConjParamV1 p = p}) := hK.inter_right hFix_cl
  obtain ⟨sR, hsR_sub, hsR_cov⟩ := hKreal.elim_nhds_subcover (fun p => Metric.ball p (radOf p))
    (fun p hp => Metric.ball_mem_nhds p (hrad_pos p hp.1))
  let eR := sR.equivFin
  let cR : Fin sR.card → H1PassiveParameterV1 k := fun l => (eR.symm l).1
  let rR : Fin sR.card → ℝ := fun l => radOf (cR l)
  have hcR : ∀ l, cR l ∈ K_sym ∧ h4ConjParamV1 (cR l) = cR l ∧ 0 < rR l ∧ rR l ≤ radOf (cR l) := by
    intro l; have hm := hsR_sub _ (eR.symm l).2; exact ⟨hm.1, hm.2, hrad_pos _ hm.1, le_rfl⟩
  let U_real : Set (H1PassiveParameterV1 k) := ⋃ l : Fin sR.card, Metric.ball (cR l) (rR l)
  have hKoff : IsCompact (K_sym \ U_real) := hK.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hoff_ne : ∀ p ∈ K_sym \ U_real, h4ConjParamV1 p ≠ p := by
    intro p ⟨hpK, hpU⟩ heq
    rcases Set.mem_iUnion₂.mp (hsR_cov ⟨hpK, heq⟩) with ⟨q, hq, hpB⟩
    exact hpU (Set.mem_iUnion.mpr ⟨eR ⟨q, hq⟩, by simpa only [cR, rR, Equiv.symm_apply_apply] using hpB⟩)
  let rOff : H1PassiveParameterV1 k → ℝ := fun p => min (radOf p) (dist p (h4ConjParamV1 p) / 2)
  have hrOff_pos : ∀ p ∈ K_sym \ U_real, 0 < rOff p := fun p hp =>
    lt_min (hrad_pos p hp.1) (half_pos (dist_pos.mpr (hoff_ne p hp).symm))
  obtain ⟨sP, hsP_sub, hsP_cov⟩ := hKoff.elim_nhds_subcover (fun p => Metric.ball p (rOff p))
    (fun p hp => Metric.ball_mem_nhds p (hrOff_pos p hp))
  let eP := sP.equivFin
  let cP : Fin sP.card → H1PassiveParameterV1 k := fun s => (eP.symm s).1
  let rP : Fin sP.card → ℝ := fun s => rOff (cP s)
  refine ⟨sR.card, sP.card, cR, rR, cP, rP, hcR, ?_, ?_⟩
  · intro s; have hm := hsP_sub _ (eP.symm s).2
    exact ⟨hm.1, hoff_ne _ hm, hrOff_pos _ hm, min_le_left _ _, min_le_right _ _⟩
  · intro p hpK
    by_cases hpU : p ∈ U_real
    · exact Or.inl hpU
    · rcases Set.mem_iUnion₂.mp (hsP_cov ⟨hpK, hpU⟩) with ⟨q, hq, hpB⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨eP ⟨q, hq⟩, Or.inl (by simpa only [cP, rP, Equiv.symm_apply_apply] using hpB)⟩)

private lemma h4desc_obar_sky_O3Op {Lam : ℂ} {ι : Type} {n : ℕ}
    (hCal : T_5_7_calibrated_affine_equivalence_v1) (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    {O_p O_pbar : IndependentOperatorTuple ι}
    {R₁ R₁_bar : IndependentOperatorTuple (Fin n)}
    {ref₁ ref₁_bar : Fin n → ι}
    {h_from₁ h_from₁_bar : CalibratedAffineHom (Fin n) ι}
    {J_aff_orig₁ J_aff_orig₁_bar : CalibratedAffineHom ι ι}
    {J_aff₁ J_aff₁_bar : CalibratedAffineHom (Fin n) (Fin n)}
    (hOp : IsIndependentOperatorObjectV2 Lam O_p)
    (hOpBar_src : IsIndependentOperatorObjectV2 (star Lam) O_pbar)
    (hR1 : IsIndependentOperatorObjectV2 Lam R₁)
    (hR1b : IsIndependentOperatorObjectV2 (star Lam) R₁_bar)
    (hRef1 : IsOpFiniteRefinementV2 O_p R₁ ref₁)
    (hRef1b : IsOpFiniteRefinementV2 O_pbar R₁_bar ref₁_bar)
    (hFrom1 : IsCalibratedAffineComparison (opToCalibratedAffine R₁) (opToCalibratedAffine O_p) h_from₁)
    (hFrom1b : IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar) (opToCalibratedAffine O_pbar) h_from₁_bar)
    (hJorig : IsCalibratedAffineComparison (opToCalibratedAffine O_p)
      (conjCalibratedAffineTuple (opToCalibratedAffine O_pbar)) J_aff_orig₁)
    (hJorig_b : IsCalibratedAffineComparison (opToCalibratedAffine O_pbar)
      (conjCalibratedAffineTuple (opToCalibratedAffine O_p)) J_aff_orig₁_bar)
    (hJorig_inv : CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_pbar))
        J_aff_orig₁ (conjCalibratedAffineHom J_aff_orig₁_bar))
      (idCalibratedAffineHom (opToCalibratedAffine O_p)))
    (hJ1 : IsCalibratedAffineComparison (opToCalibratedAffine R₁)
      (opToCalibratedAffine (conjOpTuple R₁_bar)) J_aff₁)
    (hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar)
    {i₁ j₁ : Fin n} {a₂ a₃ : ι} {ab1 ab2 : Bool} {z : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hIn1 : AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) j₁)
    (hq1_dtgt : f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t ∈
      opCompDtgt (conjOpTuple R₁_bar) R₁ (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁)
    (hOOp12 : opCompPhaseMap (conjOpTuple R₁_bar) (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁
      (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t) ∈ (conjOpTuple O_pbar).OOp (ref₁_bar i₁) a₂)
    (hOOp13 : opCompPhaseMap (conjOpTuple R₁_bar) (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁
      (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t) ∈ (conjOpTuple O_pbar).OOp (ref₁_bar i₁) a₃) :
    opCompPhaseMap (conjOpTuple R₁_bar) (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁
      (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t) ∈
      (conjOpTuple O_pbar).O3Op (ref₁_bar i₁) a₂ a₃ := by
  let Obar := conjOpTuple O_pbar
  let Rbar₁ := conjOpTuple R₁_bar
  let J_rev_orig := conjCalibratedAffineHom J_aff_orig₁_bar
  let J_rev₁ := conjCalibratedAffineHom J_aff₁_bar
  have hObar : IsIndependentOperatorObjectV2 Lam Obar := by have h := hConjOp.1 hOpBar_src; rwa [star_star] at h
  have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAObar := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let y₁ := atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁
  let q₁ := f1ContactToPhase y₁ t
  let qbar₁ := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ q₁
  let ybar₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, y₁)) i₁
  have hPC1 : f1PhaseToContact q₁ = y₁ := h4desc_phaseToContact_contactToPhase y₁ ht
  have hqb_sec : qbar₁ ∈ f1ConicSector := (hObar.2.2.2.2.1 (ref₁_bar i₁)).1 ((hObar.1.2.1 (ref₁_bar i₁) a₂).2.2 hOOp12)
  have hPC_qb : f1PhaseToContact qbar₁ = ybar₁ :=
    (h4desc_phaseToContact_contactToPhase (atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, f1PhaseToContact q₁)) i₁)
      hqb_sec).trans (by rw [hPC1])
  have hqb_eq : qbar₁ = f1ContactToPhase ybar₁ (qbar₁.2 0) := by
    have h1 : f1ContactToPhase (f1PhaseToContact qbar₁) (qbar₁.2 0) = qbar₁ :=
      Prod.ext (funext fun l => by fin_cases l <;> rfl)
        (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hqb_sec])
    rw [hPC_qb] at h1; exact h1.symm
  -- Step A: `AtlasMapsTo Obar ... J_rev_orig.f (ref₁_bar i₁, ybar₁) (ref₁ j₁, y₁)` from `hJrevCoc.1`
  obtain ⟨W_tgt, _, hW_cov, hW_eq⟩ := hJrevCoc.1 hOp hOpBar_src hR1 hR1b hRef1 hRef1b hFrom1 hFrom1b hJorig_b hJ1 hJ1b
  have hMap_orig : AtlasMapsTo Obar.OY Obar.phiY O_p.OY O_p.phiY J_rev_orig.Vsrc J_rev_orig.f
      (ref₁_bar i₁, ybar₁) (ref₁ j₁, y₁) :=
    (hW_eq i₁ j₁ y₁ (hW_cov ab1 ab2 z j₁ hIn1) (hPC1 ▸ hq1_dtgt.2.1) (hPC1 ▸ hq1_dtgt.2.2.1)).1
  -- Step B: `J_aff_orig₁` maps `O_p.Q 0 ab1 ab2 z` to some `Obar.Q 0 a' b' z'`, and `J_rev_orig` sends it back!
  obtain ⟨r1, r2, hr_sky⟩ := hJorig.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
  have hAff_map := (hr_sky ab1 ab2 z).1
  rw [hJorig.2.1] at hAff_map
  obtain ⟨W_id, hWid_nbhd, _, hWid_maps, _⟩ := hJorig_inv.2
  have hWid_in := hWid_nbhd.2 (O_p.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩
  have hId_map : AtlasMapsTo O_p.OY O_p.phiY O_p.OY O_p.phiY
      (idCalibratedAffineHom (opToCalibratedAffine O_p)).Vsrc
      (idCalibratedAffineHom (opToCalibratedAffine O_p)).f (O_p.Q 0 ab1 ab2 z) (O_p.Q 0 ab1 ab2 z) := by
    rcases hWid_in with ⟨r, hrSame, hrW⟩
    exact ⟨r, hrSame, (hWid_nbhd.1 r.1).2 hrW, h4desc_atlas_symm hAO hrSame⟩
  rcases (hWid_maps (O_p.Q 0 ab1 ab2 z) (O_p.Q 0 ab1 ab2 z) hWid_in).mpr hId_map with
    ⟨p1, hp1_same, ⟨hp1_aff, hp1_ex⟩, hp1_f⟩
  have hp1_ex' : ∃ c : ι, AtlasInChart (opToCalibratedAffine Obar).O (J_aff_orig₁.f p1) c ∧
      atlasCoord (opToCalibratedAffine Obar).phi (J_aff_orig₁.f p1) c ∈ J_rev_orig.Vsrc c := hp1_ex
  have hComp_eq : (h4CompAffHom (opToCalibratedAffine Obar) J_aff_orig₁ J_rev_orig).f p1 =
      J_rev_orig.f (hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose) := by
    simp only [h4CompAffHom, hp1_ex', ↓reduceDIte]; rfl
  change AtlasSame (opToCalibratedAffine O_p).O (opToCalibratedAffine O_p).phi
    ((h4CompAffHom (opToCalibratedAffine Obar) J_aff_orig₁ J_rev_orig).f p1) (O_p.Q 0 ab1 ab2 z) at hp1_f
  rw [hComp_eq] at hp1_f
  rcases hAff_map with ⟨p2, hp2_same, hp2_aff, hp2_f⟩
  have h12 : AtlasSame Obar.OY Obar.phiY (J_aff_orig₁.f p2) (J_aff_orig₁.f p1) :=
    hJorig.2.2.2.2.2.1.1 p2 p1 hp2_aff hp1_aff (h4desc_atlas_trans hAO (h4desc_atlas_symm hAO hp2_same) hp1_same)
  have hSame_q0 : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 a' b' z')
      (hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose) :=
    h4desc_atlas_trans hAObar (h4desc_atlas_symm hAObar hp2_f) (h4desc_atlas_trans hAObar h12 ⟨hp1_ex'.choose_spec.1, rfl⟩)
  have hRev_fwd : AtlasMapsTo Obar.OY Obar.phiY O_p.OY O_p.phiY J_rev_orig.Vsrc J_rev_orig.f
      (Obar.Q 0 a' b' z') (O_p.Q 0 ab1 ab2 z) :=
    ⟨(hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose),
      hSame_q0, hp1_ex'.choose_spec.2, hp1_f⟩
  -- Step C: Both `(Obar.Q 0 a' b' z')` and `(ref₁_bar i₁, ybar₁)` map under `J_rev_orig` to `O_p.Q 0 ab1 ab2 z`!
  have hJrev_orig : IsCalibratedAffineComparison (opToCalibratedAffine Obar) (opToCalibratedAffine O_p) J_rev_orig :=
    by have h := hCal.2.2.2.2.2.2.1 _ _ _ _ _ hJorig_b; rw [hCal.2.2.1] at h; exact h
  have hSame_y1 : AtlasSame O_p.OY O_p.phiY (O_p.Q 0 ab1 ab2 z) (ref₁ j₁, y₁) :=
    h4desc_atlas_symm hAO ((hRef1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hIn1).1
  have hInv1 := hJrev_orig.2.2.2.2.2.2.2.1 _ _ hRev_fwd
  have hInv2 := hJrev_orig.2.2.2.2.2.2.2.1 _ _ hMap_orig
  rcases hInv1 with ⟨u1, hu1_same, hu1_vtgt, hu1_f⟩
  rcases hInv2 with ⟨u2, hu2_same, hu2_vtgt, hu2_f⟩
  have hF_same : AtlasSame Obar.OY Obar.phiY (J_rev_orig.fInv u1) (J_rev_orig.fInv u2) :=
    hJrev_orig.2.2.2.2.2.2.1.1 u1 u2 hu1_vtgt hu2_vtgt
      (h4desc_atlas_trans hAO (h4desc_atlas_symm hAO hu1_same) (h4desc_atlas_trans hAO hSame_y1 hu2_same))
  have hSkyBar_same : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 a' b' z') (ref₁_bar i₁, ybar₁) :=
    h4desc_atlas_trans hAObar (h4desc_atlas_symm hAObar hu1_f) (h4desc_atlas_trans hAObar hF_same hu2_f)
  -- Step D: `(Obar.Q 0 a' b' z')` lies in charts `ref₁_bar i₁`, `a₂`, `a₃` with coord `ybar₁`, hence `qbar₁ ∈ Obar.O3Op`!
  have hOY12 : ybar₁ ∈ Obar.OY (ref₁_bar i₁) a₂ := by rw [← hPC_qb]; exact (hObar.2.2.2.2.2.1 _ _).1 hOOp12
  have hOY13 : ybar₁ ∈ Obar.OY (ref₁_bar i₁) a₃ := by rw [← hPC_qb]; exact (hObar.2.2.2.2.2.1 _ _).1 hOOp13
  have hIn_a1 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') (ref₁_bar i₁) := hSkyBar_same.1
  have hCoord_a1 : atlasCoord Obar.phiY (Obar.Q 0 a' b' z') (ref₁_bar i₁) = ybar₁ := hSkyBar_same.2
  have hIn_a2 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') a₂ :=
    (h4desc_atlas_trans hAObar hSkyBar_same (show AtlasSame Obar.OY Obar.phiY (ref₁_bar i₁, ybar₁)
      (a₂, Obar.phiY (ref₁_bar i₁) a₂ ybar₁) from ⟨hOY12, rfl⟩)).1
  have hIn_a3 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') a₃ :=
    (h4desc_atlas_trans hAObar hSkyBar_same (show AtlasSame Obar.OY Obar.phiY (ref₁_bar i₁, ybar₁)
      (a₃, Obar.phiY (ref₁_bar i₁) a₃ ybar₁) from ⟨hOY13, rfl⟩)).1
  obtain ⟨W0, hW0_nhds, _, hW0_spec⟩ := hObar.2.2.2.2.2.2.2.2.1
  have hMem := (hW0_spec 0 (mem_of_mem_nhds hW0_nhds) a' b' z' (qbar₁.2 0) hqb_sec).2.2.1
    (ref₁_bar i₁) a₂ a₃ hIn_a1 hIn_a2 hIn_a3
  rwa [hCoord_a1, ← hqb_eq] at hMem


/- The Lebesgue number is for the intersections of one parent from every
choice. Near each center, intersect the comparison neighborhoods of all
active pairs, including pairs from different choices. -/
set_option maxHeartbeats 700000 in
private lemma h4desc_stars {k r : ℕ} {K : Set (H1PassiveParameterV1 k)}
    (hKc : IsCompact K) {M₀ : Fin r → ℕ}
    (U : ∀ e, Fin (M₀ e) → Set (H1PassiveParameterV1 k))
    (σ : ∀ e, Fin (M₀ e) → Fin (M₀ e))
    (hcov : ∀ e, K ⊆ ⋃ m, U e m)
    (ho : ∀ e m, IsOpen (U e m))
    (hs : ∀ e m, σ e (σ e m) = m)
    (hσ : ∀ e m, U e (σ e m) = h4ConjParamV1 ⁻¹' U e m)
    (hreal : ∀ e m, ∀ p ∈ U e m, h4ConjParamV1 p = p → σ e m = m)
    (H : ∀ (p : H1PassiveParameterV1 k) (e d : Fin r) (a : Fin (M₀ e)) (b : Fin (M₀ d)),
      p ∈ U e a ∩ U d b → Set (H1PassiveParameterV1 k))
    (hH : ∀ p e d a b hp, IsOpen (H p e d a b hp) ∧ p ∈ H p e d a b hp) :
    ∃ (N : ℕ) (s : Fin N → Fin N) (G : Fin N → Set (H1PassiveParameterV1 k))
      (parent : Fin N → ∀ e, Fin (M₀ e)) (c : Fin N → H1PassiveParameterV1 k),
      K ⊆ ⋃ i, G i ∧
      (∀ i, IsOpen (G i) ∧ s (s i) = i ∧ G (s i) = h4ConjParamV1 ⁻¹' G i ∧
        (∀ p ∈ G i, h4ConjParamV1 p = p → s i = i) ∧
        ∀ e, G i ⊆ U e (parent i e) ∧ parent (s i) e = σ e (parent i e)) ∧
      (∀ i, c (s i) = h4ConjParamV1 (c i)) ∧
      (∀ i j, (G i ∩ G j).Nonempty → ∀ e d, c i ∈ U e (parent i e) ∩ U d (parent j d)) ∧
      ∀ i e d a b hp, G i ⊆ H (c i) e d a b hp := by
  classical
  let K_sym := K ∪ h4ConjParamV1 '' K
  have hK : IsCompact K_sym := hKc.union (hKc.image h4desc_h4ConjParam_cont)
  let V := fun u : (∀ e, Fin (M₀ e)) => ⋂ e, U e (u e)
  have hc : K_sym ⊆ ⋃ u, V u := by
    intro p hp
    have hpU : ∀ e, ∃ m, p ∈ U e m := by
      intro e
      rcases hp with hp | ⟨q, hq, rfl⟩
      · exact Set.mem_iUnion.mp (hcov e hp)
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcov e hq)
        exact ⟨σ e m, by rw [hσ, Set.mem_preimage, h4desc_h4ConjParam_invol]; exact hm⟩
    exact Set.mem_iUnion.mpr ⟨fun e => (hpU e).choose, Set.mem_iInter.mpr fun e => (hpU e).choose_spec⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hK (c := V)
    (fun u => isOpen_iInter_of_finite fun e => ho e (u e)) hc
  have hGood : ∀ p, ∃ t : ℝ, 0 < t ∧ t < δ / 4 ∧
      ∀ e d a b hp, Metric.ball p t ⊆ H p e d a b hp := by
    intro p
    let Z := ⋂ (e : Fin r) (d : Fin r) (a : Fin (M₀ e)) (b : Fin (M₀ d)),
      if hp : p ∈ U e a ∩ U d b then H p e d a b hp else Set.univ
    have hop : IsOpen Z :=
      isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun d =>
        isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => by
          split_ifs with hp
          · exact (hH p e d a b hp).1
          · exact isOpen_univ
    have hpZ : p ∈ Z :=
      Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun d =>
        Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun b => by
          split_ifs with hp
          · exact (hH p e d a b hp).2
          · trivial
    obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp hop p hpZ
    refine ⟨min t (δ / 8), lt_min ht (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    intro e d a b hp x hx
    have h := hsub (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hxZ := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h e) d) a) b
    simpa only [dite_eq_left hp] using hxZ
  let rRaw := fun p => (hGood p).choose
  let radOf := fun p => min (rRaw p) (rRaw (h4ConjParamV1 p))
  have hradOf_pos : ∀ p ∈ K_sym, 0 < radOf p := fun p _ =>
    lt_min (hGood p).choose_spec.1 (hGood _).choose_spec.1
  obtain ⟨N_real, N_pair, cR, rR, cP, rP, hcR, hcP, hCov⟩ := h4desc_paired_ball_cover hK radOf hradOf_pos
  -- Assemble a paired ball cover.
  let M := N_real + N_pair + N_pair
  let paramSwap : Fin M → Fin M := Fin.append
    (Fin.append (fun l => Fin.castAdd N_pair (Fin.castAdd N_pair l)) (fun s => Fin.natAdd (N_real + N_pair) s))
    (fun s => Fin.castAdd N_pair (Fin.natAdd N_real s))
  have hInd : ∀ (P : Fin M → Prop), (∀ l : Fin N_real, P (Fin.castAdd N_pair (Fin.castAdd N_pair l))) →
      (∀ s : Fin N_pair, P (Fin.castAdd N_pair (Fin.natAdd N_real s))) →
      (∀ s : Fin N_pair, P (Fin.natAdd (N_real + N_pair) s)) → ∀ m, P m := fun P h1 h2 h3 m =>
    Fin.addCases (motive := P) (Fin.addCases (motive := fun m' => P (Fin.castAdd N_pair m')) h1 h2) h3 m
  have hSw_invol : ∀ m : Fin M, paramSwap (paramSwap m) = m := hInd _
    (fun l => by simp only [paramSwap, Fin.append_left])
    (fun s => by simp only [paramSwap, Fin.append_left, Fin.append_right])
    (fun s => by simp only [paramSwap, Fin.append_left, Fin.append_right])
  let center : Fin M → H1PassiveParameterV1 k :=
    Fin.append (Fin.append cR cP) (fun s => h4ConjParamV1 (cP s))
  let rad : Fin M → ℝ := Fin.append (Fin.append rR rP) rP
  let Ω : Fin M → Set (H1PassiveParameterV1 k) := fun m => Metric.ball (center m) (rad m)
  have hCenter_swap : ∀ m : Fin M, center (paramSwap m) = h4ConjParamV1 (center m) := hInd _
    (fun l => by simp only [paramSwap, center, Fin.append_left]; exact (hcR l).2.1.symm)
    (fun s => by simp only [paramSwap, center, Fin.append_left, Fin.append_right])
    (fun s => by simp only [paramSwap, center, Fin.append_left, Fin.append_right, h4desc_h4ConjParam_invol])
  have hRad_swap : ∀ m : Fin M, rad (paramSwap m) = rad m := hInd _
    (fun l => by simp only [paramSwap, Fin.append_left])
    (fun s => by simp only [paramSwap, rad, Fin.append_left, Fin.append_right])
    (fun s => by simp only [paramSwap, rad, Fin.append_left, Fin.append_right])
  have hRad_le_raw : ∀ m : Fin M, rad m ≤ rRaw (center m) := hInd _
    (fun l => by simp only [rad, center, Fin.append_left]; exact (hcR l).2.2.2.trans (min_le_left _ _))
    (fun s => by
      simp only [rad, center, Fin.append_left, Fin.append_right]; exact (hcP s).2.2.2.1.trans (min_le_left _ _))
    (fun s => by simp only [rad, center, Fin.append_right]; exact (hcP s).2.2.2.1.trans (min_le_right _ _))
  have hRad_lt : ∀ m, rad m < δ / 4 := fun m =>
    lt_of_le_of_lt (hRad_le_raw m) (hGood (center m)).choose_spec.2.1
  let parent : Fin M → ∀ e, Fin (M₀ e) := Fin.append
    (Fin.append (fun l => (hLeb (cR l) (hcR l).1).choose)
      (fun s => (hLeb (cP s) (hcP s).1).choose))
    (fun s e => σ e ((hLeb (cP s) (hcP s).1).choose e))
  have hParent_swap : ∀ m : Fin M, ∀ e, parent (paramSwap m) e = σ e (parent m e) := hInd _
    (fun l e => by
      simp only [paramSwap, parent, Fin.append_left]
      exact (hreal e _ _ (Set.mem_iInter.mp ((hLeb (cR l) (hcR l).1).choose_spec
        (Metric.mem_ball_self hδ)) e) (hcR l).2.1).symm)
    (fun s e => by simp only [paramSwap, parent, Fin.append_left, Fin.append_right])
    (fun s e => by simp only [paramSwap, parent, Fin.append_left, Fin.append_right, hs])
  have hPad : ∀ m : Fin M, ∀ e, Metric.ball (center m) δ ⊆ U e (parent m e) := hInd _
    (fun l e x hx => by
      simp only [parent, Fin.append_left]
      exact Set.mem_iInter.mp ((hLeb (cR l) (hcR l).1).choose_spec (by simpa only [center,
        Fin.append_left] using hx : x ∈ Metric.ball (cR l) δ)) e)
    (fun s e x hx => by
      simp only [parent, Fin.append_left, Fin.append_right]
      exact Set.mem_iInter.mp ((hLeb (cP s) (hcP s).1).choose_spec (by simpa only [center,
        Fin.append_left, Fin.append_right] using hx : x ∈ Metric.ball (cP s) δ)) e)
    (fun s e x hx => by
      simp only [parent, Fin.append_right, hσ, Set.mem_preimage]
      have hx' : h4ConjParamV1 x ∈ Metric.ball (cP s) δ := by
        change x ∈ h4ConjParamV1 ⁻¹' Metric.ball (cP s) δ
        rw [h4desc_h4ConjParam_ball]
        simpa only [center, Fin.append_right] using hx
      exact Set.mem_iInter.mp ((hLeb (cP s) (hcP s).1).choose_spec hx') e)
  have hΩ_swap : ∀ m : Fin M, Ω (paramSwap m) = h4ConjParamV1 ⁻¹' (Ω m) := fun m => by
    dsimp only [Ω]; rw [hCenter_swap m, hRad_swap m, h4desc_h4ConjParam_ball]
  have hΩ_real : ∀ m : Fin M, ∀ p ∈ Ω m, h4ConjParamV1 p = p → paramSwap m = m := by
    have hTri : ∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m → h4ConjParamV1 p = p →
        rad m ≤ dist (center m) (h4ConjParamV1 (center m)) / 2 → False := by
      intro m p hp hFix hr_half
      rw [Metric.mem_ball] at hp
      have h1' := dist_triangle (center m) p (h4ConjParamV1 (center m))
      have h2' : dist p (h4ConjParamV1 (center m)) = dist p (center m) := by
        conv_lhs => rw [← hFix]
        exact h4desc_h4ConjParam_dist p (center m)
      rw [dist_comm (center m) p, h2'] at h1'; linarith
    refine hInd _ (fun l _ _ _ => by simp only [paramSwap, Fin.append_left]) (fun s p hp hFix => ?_)
      (fun s p hp hFix => ?_)
    · exact (hTri _ p hp hFix (by simp only [rad, center, Fin.append_left, Fin.append_right]; exact (hcP s).2.2.2.2)).elim
    · refine (hTri _ p hp hFix ?_).elim
      simp only [rad, center, Fin.append_right, h4desc_h4ConjParam_invol]; rw [dist_comm]; exact (hcP s).2.2.2.2
  refine ⟨M, paramSwap, Ω, parent, center, ?_, fun i => ⟨Metric.isOpen_ball,
    hSw_invol i, hΩ_swap i, hΩ_real i, fun e => ⟨(Metric.ball_subset_ball
      (by linarith [hRad_lt i] : rad i ≤ δ)).trans (hPad i e), hParent_swap i e⟩⟩,
    hCenter_swap, ?_, fun i e d a b hp => (Metric.ball_subset_ball
      (hRad_le_raw i)).trans ((hGood _).choose_spec.2.2 e d a b hp)⟩
  · intro p hp
    rcases hCov (Or.inl hp) with hR | hP
    · rcases Set.mem_iUnion.mp hR with ⟨l, hl⟩
      refine Set.mem_iUnion.mpr ⟨Fin.castAdd N_pair (Fin.castAdd N_pair l), ?_⟩
      simp only [Ω, center, rad, Fin.append_left]; exact hl
    · rcases Set.mem_iUnion.mp hP with ⟨s, hs' | hs'⟩
      · refine Set.mem_iUnion.mpr ⟨Fin.castAdd N_pair (Fin.natAdd N_real s), ?_⟩
        simp only [Ω, center, rad, Fin.append_left, Fin.append_right]; exact hs'
      · refine Set.mem_iUnion.mpr ⟨Fin.natAdd (N_real + N_pair) s, ?_⟩
        simp only [Ω, center, rad, Fin.append_right]; exact hs'
  · rintro i j ⟨x, hx, hy⟩ e d
    have hd : dist (center i) (center j) < δ := by
      rw [Metric.mem_ball] at hx hy
      have h := dist_triangle (center i) x (center j)
      rw [dist_comm (center i) x] at h
      linarith [hRad_lt i, hRad_lt j]
    exact ⟨hPad i e (Metric.mem_ball_self hδ), hPad j d (Metric.mem_ball.mpr hd)⟩

/- Use one representative of each orbit of the involution on ordered edges.
On a fixed edge, the local witnesses already coincide. -/
private lemma h4desc_choose {N : ℕ} {X : Type} (s : Fin N → Fin N)
    (hs : ∀ i, s (s i) = i) (R : Fin N → Fin N → X → X → Prop)
    (h : ∀ i j, ∃ x y, R i j x y ∧ R (s i) (s j) y x ∧ (s i = i → s j = j → x = y)) :
    ∃ f : Fin N → Fin N → X, ∀ i j, R i j (f i j) (f (s i) (s j)) := by
  classical
  choose x y hxy hyx hfix using h
  let first := fun i j => i < s i ∨ (i = s i ∧ j ≤ s j)
  let f := fun i j => if first i j then x i j else y (s i) (s j)
  refine ⟨f, fun i j => ?_⟩
  by_cases he : s i = i ∧ s j = j
  · have ht : first i j := Or.inr ⟨he.1.symm, le_of_eq he.2.symm⟩
    rw [he.1, he.2]
    have heq := hxy i j
    rw [← hfix i j he.1 he.2] at heq
    simpa only [f, ite_eq_left ht] using heq
  · have inv : first (s i) (s j) ↔ ¬ first i j := by
      simp only [first, hs]
      omega
    by_cases ht : first i j
    · have hnt : ¬ first (s i) (s j) := mt inv.mp (not_not.mpr ht)
      simpa only [f, ite_eq_left ht, ite_eq_right hnt, hs] using hxy i j
    · have ht' := inv.mpr ht
      simpa only [f, ite_eq_right ht, ite_eq_left ht', hs] using hyx (s i) (s j)

/- No comparison is chosen in this step. Prove the B5 domain and equation
for any three comparisons of the indicated parents on the actual windows. -/
set_option maxHeartbeats 1000000 in
private lemma h4desc_triple
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hTriGev : T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {K Ω₀ Ω₁ Ω₂ Ω₃ G₁ G₂ G₃ : Set (H1PassiveParameterV1 k)} {ε : ℝ}
    {n₁ n₂ n₃ : ℕ}
    {A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁}
    {B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂}
    {C₃ C₃' : H4FineRealChartV1 (k := k) (ι := ι) n₃}
    {W₁₂ W₁₂' : Fin n₁ → Fin n₂ → Set F1PhasePt}
    {W₂₃ W₂₃' : Fin n₂ → Fin n₃ → Set F1PhasePt}
    {W₁₃ W₁₃' : Fin n₁ → Fin n₃ → Set F1PhasePt}
    {P₁₂ P₁₂' : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym}
    {P₂₃ P₂₃' : H1PassiveParameterV1 k → Fin n₂ → Fin n₃ → F1ZSym}
    {P₁₃ P₁₃' : H1PassiveParameterV1 k → Fin n₁ → Fin n₃ → F1ZSym}
    (ha : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₁ A A')
    (ha' : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₁) A' A)
    (hb : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₂ B B')
    (hb' : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₂) B' B)
    (hc : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₃ C₃ C₃')
    (hc' : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₃) C₃' C₃)
    (hab : IsH4FineRealEdgeV1 O G₁ G₂ A A' B B' W₁₂ W₁₂' P₁₂ P₁₂')
    (hbc : IsH4FineRealEdgeV1 O G₂ G₃ B B' C₃ C₃' W₂₃ W₂₃' P₂₃ P₂₃')
    (hac : IsH4FineRealEdgeV1 O G₁ G₃ A A' C₃ C₃' W₁₃ W₁₃' P₁₃ P₁₃')
    {p : H1PassiveParameterV1 k}
    (hp1 : p ∈ Ω₁) (hp2 : p ∈ Ω₂) (hp3 : p ∈ Ω₃)
    (hg1 : p ∈ G₁) (hg2 : p ∈ G₂) (hg3 : p ∈ G₃) :
    IsH4FineRealTripleV1 O p A A' B B' C₃ C₃' W₁₂ W₂₃ W₁₃ P₁₂ P₂₃ P₁₃ := by
  have hCh1 := ha.2.2.2.1
  have hCh2 := hb.2.2.2.1
  have hCh3 := hc.2.2.2.1
  have hCh1' := ha'.2.2.2.1
  have hCh2' := hb'.2.2.2.1
  have hCh3' := hc'.2.2.2.1
  have hpb1 : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₁ := by
    rw [Set.mem_preimage, h4desc_h4ConjParam_invol]; exact hp1
  have hpb2 : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₂ := by
    rw [Set.mem_preimage, h4desc_h4ConjParam_invol]; exact hp2
  have hpb3 : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₃ := by
    rw [Set.mem_preimage, h4desc_h4ConjParam_invol]; exact hp3
  have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 hp1))
  have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
    hRefRig.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.1
  have hOpBar_src : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) := by
    have h := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p hp1)); rwa [hLam] at h
  have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (A'.R (h4ConjParamV1 p)) := by
    have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1; rwa [hLam] at h
  have hR2b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (B'.R (h4ConjParamV1 p)) := by
    have h := (hCh2'.2.2.2.2.2.2.2.1 _ hpb2).1; rwa [hLam] at h
  have hR3b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (C₃'.R (h4ConjParamV1 p)) := by
    have h := (hCh3'.2.2.2.2.2.2.2.1 _ hpb3).1; rwa [hLam] at h
  constructor
  · intro ab1 ab2 z t ht
    obtain ⟨ab1', ab2', z', hz1, hz2, hPP⟩ := h4desc_p1p1_to_unit_disk ab1 ab2 z
    obtain ⟨j₁, hj₁⟩ := ha.2.2.2.2.2.2.1 p hp1 ab1' ab2' z' hz1 hz2
    obtain ⟨j₂, hj₂⟩ := hb.2.2.2.2.2.2.1 p hp2 ab1' ab2' z' hz1 hz2
    obtain ⟨j₃, hj₃⟩ := hc.2.2.2.2.2.2.1 p hp3 ab1' ab2' z' hz1 hz2
    let i₁ := A'.chartSwap j₁
    let i₂ := B'.chartSwap j₂
    let i₃ := C₃'.chartSwap j₃
    have hSw1j : A.chartSwap i₁ = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2j : B.chartSwap i₂ = j₂ := (hCh2.2.2.2.1 j₂).1
    have hSw3j : C₃.chartSwap i₃ = j₃ := (hCh3.2.2.2.1 j₃).1
    have h12 := hab.2 p ⟨hg1, hg2⟩ ab1' ab2' z' hz1 hz2 j₁ j₂ hj₁ hj₂
    have h13 := hac.2 p ⟨hg1, hg3⟩ ab1' ab2' z' hz1 hz2 j₁ j₃ hj₁ hj₃
    have h23 := hbc.2 p ⟨hg2, hg3⟩ ab1' ab2' z' hz1 hz2 j₂ j₃ hj₂ hj₃
    have hT1 := h4desc_q0_atlasSame_inChart (A.R p) (hCh1.2.2.2.2.2.2.2.1 p hp1).1 hPP h12.1
    have hT2 := h4desc_q0_atlasSame_inChart (B.R p) (hCh2.2.2.2.2.2.2.2.1 p hp2).1 hPP h12.2.1
    have hT3 := h4desc_q0_atlasSame_inChart (C₃.R p) (hCh3.2.2.2.2.2.2.2.1 p hp3).1 hPP h13.2.1
    have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hS1 := (((hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hT1.1).1
    have hS2 := (((hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₂ hT2.1).1
    have hS3 := (((hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₃ hT3.1).1
    have hS12 := h4desc_atlas_trans hAO hS1 (h4desc_atlas_symm hAO hS2)
    let q₁ := f1ContactToPhase (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁) t
    have hq1_12 : q₁ ∈ W₁₂ i₁ i₂ := by have h := h12.2.2 t ht; rw [← hT1.2] at h; exact h
    have hq1_13 : q₁ ∈ W₁₃ i₁ i₃ := by have h := h13.2.2 t ht; rw [← hT1.2] at h; exact h
    have hq1_O3 : q₁ ∈ (O p.1 p.2).O3Op (A.ref j₁) (B.ref j₂) (C₃.ref j₃) := by
      obtain ⟨W0, hW0_nhds, _, hW0_spec⟩ := hOp.2.2.2.2.2.2.2.2.1
      have hMem := (hW0_spec 0 (mem_of_mem_nhds hW0_nhds) ab1 ab2 z t ht).2.2.1
        (A.ref j₁) (B.ref j₂) (C₃.ref j₃)
        (h4desc_atlas_symm hAO hS1).1 (h4desc_atlas_symm hAO hS2).1 (h4desc_atlas_symm hAO hS3).1
      have e : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (A.ref j₁) =
          atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁ := (h4desc_atlas_symm hAO hS1).2
      rw [e] at hMem; exact hMem
    have hSymp_23 : f1ContactSymplect ((O p.1 p.2).phiY (A.ref j₁) (B.ref j₂))
        ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)) q₁ ∈ W₂₃ i₂ i₃ := by
      have hSec : f1ContactSymplect ((O p.1 p.2).phiY (A.ref j₁) (B.ref j₂))
          ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)) q₁ ∈ f1ConicSector := by
        have hG12 := (hab.1.1 i₁ i₂).2.2.2.2.2 p ⟨hg1, hg2⟩
        rw [hSw1j, hSw2j] at hG12
        exact ((hCh2.2.2.2.2.2.2.2.1 p hp2).1.2.2.2.2.1 j₂).1 ((hG12.2.2.2.1 hq1_12).1)
      have hEq : f1ContactSymplect ((O p.1 p.2).phiY (A.ref j₁) (B.ref j₂))
          ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)) q₁ =
          f1ContactToPhase (atlasCoord (B.R p).phiY ((B.R p).Q 0 ab1' ab2' z') j₂)
            (((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)
              (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁))⁻¹ * t) := by
        dsimp only [f1ContactSymplect, q₁]
        have e : (O p.1 p.2).phiY (A.ref j₁) (B.ref j₂)
            (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁) =
            atlasCoord (B.R p).phiY ((B.R p).Q 0 ab1 ab2 z) j₂ := hS12.2
        rw [h4desc_phaseToContact_contactToPhase _ ht, e, hT2.2]; rfl
      have hNe : ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)
          (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁))⁻¹ * t ≠ 0 := by
        rw [hEq] at hSec; exact hSec
      rw [hEq]; exact h23.2.2 _ hNe
    have hObar_O3 : opCompPhaseMap (conjOpTuple (A'.R (h4ConjParamV1 p)))
        (conjCalibratedAffineHom (A'.J_aff (h4ConjParamV1 p))) i₁ j₁ q₁ ∈
        (h4ConjParamOpV1 O p).O3Op (A'.ref i₁)
          (B'.ref i₂) (C₃'.ref i₃) := by
      have hJorig_b : IsCalibratedAffineComparison (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
          (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2))) (A'.J_aff_orig (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.1.2.2.2.1 _ hpb1).1; simpa only [h4desc_h4ConjParam_invol] using h
      have hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine (A'.R (h4ConjParamV1 p)))
          (conjCalibratedAffineTuple (opToCalibratedAffine (A.R p)))
          (A'.J_aff (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).2.2.2.2.2.2.2.2.2.2.1
        simp only [h4desc_h4ConjParam_invol, h4desc_opToCal_conj] at h; exact h
      have hG12 := (hab.1.1 i₁ i₂).2.2.2.2.2 p ⟨hg1, hg2⟩
      have hG13 := (hac.1.1 i₁ i₃).2.2.2.2.2 p ⟨hg1, hg3⟩
      rw [hSw1j] at hG12 hG13
      exact h4desc_obar_sky_O3Op hCal hConjOp hJrevCoc hOp hOpBar_src
        (hCh1.2.2.2.2.2.2.2.1 p hp1).1 hR1b
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.1
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.2.2.2.2.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).2.2.2.2.2.2.2.1
        (hCh1.2.2.2.2.1.2.2.2.1 p hp1).1 hJorig_b (hCh1.2.2.2.2.1.2.2.2.1 p hp1).2.2.2.2.1
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.2.2.2.2.2.2.2.1 hJ1b ht hT1.1
        (hG12.2.1 hq1_12) (hG12.2.2.2.2.1 hq1_12) (hG13.2.2.2.2.1 hq1_13)
    exact ⟨i₁, i₂, i₃, by rw [hSw1j]; exact hT1.1, by rw [hSw2j]; exact hT2.1,
      by rw [hSw3j]; exact hT3.1,
      ⟨⟨by rwa [hSw1j], by rwa [hSw1j]⟩, by rwa [hSw1j, hSw2j, hSw3j]⟩,
      by rwa [hSw1j, hSw2j], by rwa [hSw1j]⟩
  · intro i₁ i₂ i₃
    have hG12 := hab.1.1 i₁ i₂
    have hG23 := hbc.1.1 i₂ i₃
    have hG13 := hac.1.1 i₁ i₃
    have hG12p := hG12.2.2.2.2.2 p ⟨hg1, hg2⟩
    have hG23p := hG23.2.2.2.2.2 p ⟨hg2, hg3⟩
    have hG13p := hG13.2.2.2.2.2 p ⟨hg1, hg3⟩
    exact hTriGev.1 hOp hOpBar_src hR1b hR2b hR3b
      (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.1
      (hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.1 (hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.2.1
      (hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.1 (hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.2.1
      ((hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp1).1 i₁).1
      ((hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp2).1 i₂).1
      ((hCh3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp3).1 i₃).1
      hG12.1 hG12.2.1 hG12.2.2.1 hG12p.1 hG12p.2.1 hG12p.2.2.1 hG12p.2.2.2.1 hG12p.2.2.2.2.1 hG12p.2.2.2.2.2.1
      hG23.1 hG23.2.1 hG23.2.2.1 hG23p.1 hG23p.2.1 hG23p.2.2.1 hG23p.2.2.2.1 hG23p.2.2.2.2.1 hG23p.2.2.2.2.2.1
      hG13.1 hG13.2.1 hG13.2.2.1 hG13p.1 hG13p.2.1 hG13p.2.2.1 hG13p.2.2.2.1 hG13p.2.2.2.2.1 hG13p.2.2.2.2.2.1

set_option maxHeartbeats 1100000 in
/-- Choose the uniform tolerance first. For each finite system, shrink over
the whole compact set, select the comparisons in conjugate pairs, then use
their actual domains and units in the triple argument. -/
theorem S_h_4c2d_independent_fine_real_descent_v1_projective_v1_v1
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hTriGev : T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1)
    (hTwo : T_h_4c2d_lorentz_two_fine_real_choices_v1_projective_v1) :
    T_h_4c2d_independent_fine_real_descent_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K Ω₀ ho hs hK hK₀ hB
  classical
  obtain ⟨ε, hε, hloc⟩ := hTwo F K Ω₀ ho hs hK hK₀ hB
  refine ⟨ε, hε, ?_⟩
  intro f₁ r M n Ω swap A hcov hside
  have hbar : ∀ e m, IsH4FineRealSideV1Projective F f₁ K Ω₀ ε
      (h4ConjParamV1 ⁻¹' Ω e m) (A e (swap e m)) (A e m) := by
    intro e m
    have h := (hside e (swap e m)).2.2.2
    rwa [(hside e m).1, (hside e m).2.1] at h
  have hlocal : ∀ p e d u v, p ∈ Ω e u ∩ Ω d v →
      HasH4RealComparisonNearV1 O (Ω e u) (Ω d v)
        (A e u) (A e (swap e u)) (A d v) (A d (swap d v)) p :=
    fun p e d u v hp => hloc f₁ _ _ _ _ _ _ (hside e u).2.2.2 (hbar e u)
      (hside d v).2.2.2 (hbar d v) p hp
  let H := fun p e d u v hp => (hlocal p e d u v hp).choose
  have hH : ∀ p e d u v hp, IsOpen (H p e d u v hp) ∧ p ∈ H p e d u v hp := by
    intro p e d u v hp
    obtain ⟨_, _, _, _, hh⟩ := (hlocal p e d u v hp).choose_spec
    exact ⟨hh.1, hh.2.1⟩
  obtain ⟨N, s, G, parent, c, hGK, hG, hcs, hover, hsmall⟩ :=
    h4desc_stars hK Ω swap hcov (fun e m => (hside e m).2.2.2.2.2.2.1.1)
      (fun e m => (hside e m).1) (fun e m => (hside e m).2.1)
      (fun e m => (hside e m).2.2.1) H hH
  let R := fun i e => A e (parent i e)
  have hi : ∀ i, s (s i) = i := fun i => (hG i).2.1
  have hRS : ∀ i e, R (s i) e = A e (swap e (parent i e)) :=
    fun i e => congrArg (A e) ((hG i).2.2.2.2 e).2
  have hedge : ∀ e d, ∃ w : Fin N → Fin N →
      (Fin (n e) → Fin (n d) → Set F1PhasePt) ×
        (H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym),
      ∀ i j, IsH4FineRealEdgeV1 O (G i) (G j) (R i e) (R (s i) e) (R j d) (R (s j) d)
        (w i j).1 (w (s i) (s j)).1 (w i j).2 (w (s i) (s j)).2 := by
    intro e d
    refine h4desc_choose (X := (Fin (n e) → Fin (n d) → Set F1PhasePt) ×
      (H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym)) s hi (fun i j x y => IsH4FineRealEdgeV1 O (G i) (G j)
      (R i e) (R (s i) e) (R j d) (R (s j) d) x.1 y.1 x.2 y.2) ?_
    intro i j
    by_cases hne : (G i ∩ G j).Nonempty
    · have hp := hover i j hne e d
      obtain ⟨W, W', P, P', _, _, _, _, hfix, hgl, hgl', hact, hact'⟩ :=
        (hlocal (c i) e d (parent i e) (parent j d) hp).choose_spec
      have hsub : G i ∩ G j ⊆ H (c i) e d (parent i e) (parent j d) hp :=
        Set.inter_subset_left.trans (hsmall i e d _ _ hp)
      have hsub' : G (s i) ∩ G (s j) ⊆ h4ConjParamV1 ⁻¹' H (c i) e d (parent i e) (parent j d) hp := by
        rw [(hG i).2.2.1, (hG j).2.2.1]
        exact fun _ hx => hsub hx
      refine ⟨(W, P), (W', P'), ?_, ?_, ?_⟩
      · rw [hRS i e, hRS j d]
        exact ⟨h4desc_ovGlue_mono (hG i).1 (hG j).1 hsub hgl, fun p h => hact p (hsub h)⟩
      · rw [hi, hi, hRS i e, hRS j d]
        exact ⟨h4desc_ovGlue_mono (hG (s i)).1 (hG (s j)).1 hsub' hgl', fun p h => hact' p (hsub' h)⟩
      · intro hsi hsj
        have heq := hfix ((hcs i).symm.trans (congrArg c hsi))
          ((hRS i e).symm.trans (congrArg (fun z => R z e) hsi))
          ((hRS j d).symm.trans (congrArg (fun z => R z d) hsj))
        exact Prod.ext heq.1.symm heq.2.symm
    · have hem : G i ∩ G j = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hem' : G (s i) ∩ G (s j) = ∅ := by
        rw [(hG i).2.2.1, (hG j).2.2.1, ← Set.preimage_inter, hem, Set.preimage_empty]
      refine ⟨(fun _ _ => ∅, fun _ _ _ => f1ZOne), (fun _ _ => ∅, fun _ _ _ => f1ZOne),
        ⟨?_, fun _ hp => (hem ▸ hp).elim⟩, ⟨?_, fun _ hp => (hem' ▸ hp).elim⟩, fun _ _ => rfl⟩
      · exact h4desc_ovGlue_empty O hem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      · exact h4desc_ovGlue_empty O hem' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  choose w hw using hedge
  refine ⟨N, s, G, parent, fun i j e d => (w e d i j).1, fun i j e d => (w e d i j).2,
    hGK, hG, fun i j e d => hw e d i j, ?_⟩
  have hdirect : ∀ i e, IsH4FineRealSideV1Projective F f₁ K Ω₀ ε
      (Ω e (parent i e)) (R i e) (R (s i) e) := by
    intro i e
    rw [hRS]
    exact (hside e (parent i e)).2.2.2
  have hconj : ∀ i e, IsH4FineRealSideV1Projective F f₁ K Ω₀ ε
      (h4ConjParamV1 ⁻¹' Ω e (parent i e)) (R (s i) e) (R i e) := by
    intro i e
    rw [hRS]
    exact hbar e (parent i e)
  rintro i j l e d f p ⟨⟨h1, h2⟩, h3⟩
  exact h4desc_triple hCal hConjOp hRefRig hJrevCoc hTriGev
    (hdirect i e) (hconj i e) (hdirect j d) (hconj j d) (hdirect l f) (hconj l f)
    (hw e d i j) (hw d f j l) (hw e f i l)
    (((hG i).2.2.2.2 e).1 h1) (((hG j).2.2.2.2 d).1 h2) (((hG l).2.2.2.2 f).1 h3)
    h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards

end
