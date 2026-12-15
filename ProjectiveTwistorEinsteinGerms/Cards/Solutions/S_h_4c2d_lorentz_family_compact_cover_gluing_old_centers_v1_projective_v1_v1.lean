module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4b (`S_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1_v1`)

Implements the 5-step triangle-inequality paired ball refinement over `s3-4b2a`:
1. Invokes `s3-4b2a` (`paired_cover_pad`) to obtain `(M₀, swap₀, Ω_raw, Ω_mid, d_pad)` with uniform
   refinement size `n > 0` and all-pairs `F.base.opParent` coverage on every `Ω_raw a₁ ∩ Ω_raw a₂`;
2. At every `p₀ ∈ K_sym`, invokes `s3-4a2b` Clause (2) (`overlap_gluing`) on every pair
   `(a₁, a₂)` with `p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂`, then intersects `Ω_mid (a₀(p₀))` with all
   `Ω_gl(p₀, a₁, a₂)` and symmetrizes the ball radius `radOf p := min (rRaw p) (rRaw (h4ConjParamV1 p))`;
3. Extracts a finite `h4ConjParamV1`-paired ball cover `{Ω m = B(c m, r m)}_{m : Fin M}` with
   `r m < d_pad / 4` and parent map `parent : Fin M → Fin M₀` obeying `parent (paramSwap m) = swap₀ (parent m)`;
4. On every pair `(m₁, m₂)` with `Ω m₁ ∩ Ω m₂ ≠ ∅`, picks the larger-radius ball `m_*` (so
   `Ω m₁ ∩ Ω m₂ ⊆ Ω m_* ⊆ Ω_gl(c m_*, parent m₁, parent m₂)`), respecting conjugate pairing
   `(m₁', m₂')` via lexicographic tie-breaking and literal equality on self-conjugate pairs;
5. Verifies B5 `W3` triple-overlap sky coverage (via `InCore` + `O.O3Op` + `Obar.O3Op`), the exact
   triple-overlap associator cocycle (`s3-4b1a` Clause 1), common Gevrey-1 bounds (`s3-4b1a` Clause 2),
   and `J6LorentzDualityNaturality` (`T_h_4c2d_lorentz_family_j7_duality_v1` Clause 1).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Conjugation, Atlas, Polydisk, and Overlap-Gluing Restriction Helpers -/

private lemma s34b_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34b_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s34b_conjVec_invol p.1) (star_star p.2)

private lemma s34b_h4ConjParam_dist {k : ℕ} (p q : H1PassiveParameterV1 k) :
    dist (h4ConjParamV1 p) (h4ConjParamV1 q) = dist p q := by
  simp only [h4ConjParamV1, Prod.dist_eq, dist_pi_def, conjVec, Complex.star_def,
    Complex.dist_conj_conj, Complex.nndist_conj_conj]

private lemma s34b_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  Isometry.continuous (isometry_iff_dist_eq.mpr s34b_h4ConjParam_dist)

private lemma s34b_h4ConjParam_ball {k : ℕ} (c : H1PassiveParameterV1 k) (r : ℝ) :
    h4ConjParamV1 ⁻¹' Metric.ball c r = Metric.ball (h4ConjParamV1 c) r := by
  ext p; simp only [Set.mem_preimage, Metric.mem_ball]
  rw [← s34b_h4ConjParam_dist p (h4ConjParamV1 c), s34b_h4ConjParam_invol]

private lemma s34b_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34b_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34b_p1p1_to_unit_disk (ab1 ab2 : Bool) (z : ℂ × ℂ) :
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

private lemma s34b_q0_atlasSame_inChart {ι : Type} {Lam : ℂ} (R : IndependentOperatorTuple ι)
    (hR : IsIndependentOperatorObjectV2 Lam R) {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ}
    (hP : P1P1Same ab1 ab2 z ab1' ab2' z') {j : ι}
    (hIn : AtlasInChart R.OY (R.Q 0 ab1' ab2' z') j) :
    AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j ∧
      atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j = atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j := by
  have hA := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hS := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z ab1' ab2' z' hP
  have hT := s34b_atlas_trans hA hS
    (show AtlasSame R.OY R.phiY (R.Q 0 ab1' ab2' z') (j, atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j) from ⟨hIn, rfl⟩)
  exact ⟨hT.1, hT.2⟩

private lemma s34b_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34b_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private lemma s34b_family_mono {k : ℕ} {m : ℤ} {U : Set F1PhasePt}
    {X₁ X₂ : Set (H1PassiveParameterV1 k)} {P : H1PassiveParameterV1 k → F1ZSym}
    (hX₂ : IsOpen X₂) (hSub : X₂ ⊆ X₁) (hP : f4FamilyIsAnalytic m X₁ U P) :
    f4FamilyIsAnalytic m X₂ U P :=
  ⟨⟨hX₂, hP.1.2.1, hP.1.2.2.1, fun p hp => hP.1.2.2.2.1 p (hSub hp),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono_left hSub), fun p hp => (hP.1.2.2.2.2 r).2 p (hSub hp)⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hSub) hKc hKs⟩

private lemma s34b_family_empty {k : ℕ} (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym) :
    f4FamilyIsAnalytic m (∅ : Set (H1PassiveParameterV1 k)) (∅ : Set F1PhasePt) P :=
  ⟨⟨isOpen_empty, isOpen_empty, fun _ h => h.elim, fun _ h => h.elim,
    fun _ => ⟨fun _ hx => hx.1.elim, fun _ h => h.elim⟩⟩,
   fun _ _ _ hSs _ _ => ⟨1, 1, by norm_num, by norm_num, fun _ hμ => (hSs hμ).elim⟩⟩

private lemma s34b_ovGlue_self {k : ℕ} {ι : Type}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω_big : Set (H1PassiveParameterV1 k)} {n₁ n₂ : ℕ}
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
    (hG : IsRootedOpRealFamilyOverlapGluingV1 O Ω_big Ω_big n₁ n₂
      ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
      R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl_bar P P_bar)
    (e1 : ref₁_bar = ref₁) (e2 : ref₂_bar = ref₂) (e3 : chartSwap₁_bar = chartSwap₁)
    (e4 : chartSwap₂_bar = chartSwap₂) (e5 : R₁_bar = R₁) (e6 : R₂_bar = R₂)
    (e7 : J_aff₁_bar = J_aff₁) (e8 : J_aff₂_bar = J_aff₂) (eW : W_gl_bar = W_gl) (eP : P_bar = P) :
    IsRootedOpRealFamilyOverlapGluingV1 O Ω_big Ω_big n₁ n₂
      ref₁ ref₁ ref₂ ref₂ chartSwap₁ chartSwap₁ chartSwap₂ chartSwap₂
      R₁ R₁ R₂ R₂ J_aff₁ J_aff₁ J_aff₂ J_aff₂
      JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl P P := by
  subst e1 e2 e3 e4 e5 e6 e7 e8 eW eP
  exact hG

private lemma s34b_ovGlue_mono {k : ℕ} {ι : Type}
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
      s34b_family_mono (hO1.inter hO2) hSub' h.2.2.2.1,
      s34b_family_mono (hO1.inter hO2) hSub' h.2.2.2.2.1,
      fun p hp => h.2.2.2.2.2 p (hSub' hp)⟩
  · rcases hG.2.2.2 with ⟨W_sq_gl, h1, h2⟩
    exact ⟨W_sq_gl, fun j₁ j₂ => let h := h1 j₁ j₂; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => h.2.2.2.2 p (hSub' hp)⟩,
      fun p hp => h2 p (hSub' hp)⟩

private lemma s34b_ovGlue_empty {k : ℕ} {ι : Type}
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
      s34b_family_empty 0 _, s34b_family_empty 0 _, fun _ h => h.elim⟩,
    fun _ h => h.elim, fun _ h => h.elim,
    ⟨fun _ _ => ∅, fun _ _ => ⟨isOpen_empty, fun _ h => h.elim, Set.empty_subset _, Set.empty_subset _, fun _ h => h.elim⟩,
     fun _ h => h.elim⟩⟩

/-! ### Section 2: Finite Paired Ball Cover & B5 `Obar_p.O3Op` Helper -/

private lemma s34b_paired_ball_cover {k : ℕ}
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
    isClosed_eq s34b_h4ConjParam_cont continuous_id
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

private lemma s34b_obar_sky_O3Op {Lam : ℂ} {ι : Type} {n : ℕ}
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
  have hPC1 : f1PhaseToContact q₁ = y₁ := s34b_phaseToContact_contactToPhase y₁ ht
  have hqb_sec : qbar₁ ∈ f1ConicSector := (hObar.2.2.2.2.1 (ref₁_bar i₁)).1 ((hObar.1.2.1 (ref₁_bar i₁) a₂).2.2 hOOp12)
  have hPC_qb : f1PhaseToContact qbar₁ = ybar₁ :=
    (s34b_phaseToContact_contactToPhase (atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, f1PhaseToContact q₁)) i₁)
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
    exact ⟨r, hrSame, (hWid_nbhd.1 r.1).2 hrW, s34b_atlas_symm hAO hrSame⟩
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
    hJorig.2.2.2.2.2.1.1 p2 p1 hp2_aff hp1_aff (s34b_atlas_trans hAO (s34b_atlas_symm hAO hp2_same) hp1_same)
  have hSame_q0 : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 a' b' z')
      (hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose) :=
    s34b_atlas_trans hAObar (s34b_atlas_symm hAObar hp2_f) (s34b_atlas_trans hAObar h12 ⟨hp1_ex'.choose_spec.1, rfl⟩)
  have hRev_fwd : AtlasMapsTo Obar.OY Obar.phiY O_p.OY O_p.phiY J_rev_orig.Vsrc J_rev_orig.f
      (Obar.Q 0 a' b' z') (O_p.Q 0 ab1 ab2 z) :=
    ⟨(hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose),
      hSame_q0, hp1_ex'.choose_spec.2, hp1_f⟩
  -- Step C: Both `(Obar.Q 0 a' b' z')` and `(ref₁_bar i₁, ybar₁)` map under `J_rev_orig` to `O_p.Q 0 ab1 ab2 z`!
  have hJrev_orig : IsCalibratedAffineComparison (opToCalibratedAffine Obar) (opToCalibratedAffine O_p) J_rev_orig :=
    by have h := hCal.2.2.2.2.2.2.1 _ _ _ _ _ hJorig_b; rw [hCal.2.2.1] at h; exact h
  have hSame_y1 : AtlasSame O_p.OY O_p.phiY (O_p.Q 0 ab1 ab2 z) (ref₁ j₁, y₁) :=
    s34b_atlas_symm hAO ((hRef1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hIn1).1
  have hInv1 := hJrev_orig.2.2.2.2.2.2.2.1 _ _ hRev_fwd
  have hInv2 := hJrev_orig.2.2.2.2.2.2.2.1 _ _ hMap_orig
  rcases hInv1 with ⟨u1, hu1_same, hu1_vtgt, hu1_f⟩
  rcases hInv2 with ⟨u2, hu2_same, hu2_vtgt, hu2_f⟩
  have hF_same : AtlasSame Obar.OY Obar.phiY (J_rev_orig.fInv u1) (J_rev_orig.fInv u2) :=
    hJrev_orig.2.2.2.2.2.2.1.1 u1 u2 hu1_vtgt hu2_vtgt
      (s34b_atlas_trans hAO (s34b_atlas_symm hAO hu1_same) (s34b_atlas_trans hAO hSame_y1 hu2_same))
  have hSkyBar_same : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 a' b' z') (ref₁_bar i₁, ybar₁) :=
    s34b_atlas_trans hAObar (s34b_atlas_symm hAObar hu1_f) (s34b_atlas_trans hAObar hF_same hu2_f)
  -- Step D: `(Obar.Q 0 a' b' z')` lies in charts `ref₁_bar i₁`, `a₂`, `a₃` with coord `ybar₁`, hence `qbar₁ ∈ Obar.O3Op`!
  have hOY12 : ybar₁ ∈ Obar.OY (ref₁_bar i₁) a₂ := by rw [← hPC_qb]; exact (hObar.2.2.2.2.2.1 _ _).1 hOOp12
  have hOY13 : ybar₁ ∈ Obar.OY (ref₁_bar i₁) a₃ := by rw [← hPC_qb]; exact (hObar.2.2.2.2.2.1 _ _).1 hOOp13
  have hIn_a1 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') (ref₁_bar i₁) := hSkyBar_same.1
  have hCoord_a1 : atlasCoord Obar.phiY (Obar.Q 0 a' b' z') (ref₁_bar i₁) = ybar₁ := hSkyBar_same.2
  have hIn_a2 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') a₂ :=
    (s34b_atlas_trans hAObar hSkyBar_same (show AtlasSame Obar.OY Obar.phiY (ref₁_bar i₁, ybar₁)
      (a₂, Obar.phiY (ref₁_bar i₁) a₂ ybar₁) from ⟨hOY12, rfl⟩)).1
  have hIn_a3 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') a₃ :=
    (s34b_atlas_trans hAObar hSkyBar_same (show AtlasSame Obar.OY Obar.phiY (ref₁_bar i₁, ybar₁)
      (a₃, Obar.phiY (ref₁_bar i₁) a₃ ybar₁) from ⟨hOY13, rfl⟩)).1
  obtain ⟨W0, hW0_nhds, _, hW0_spec⟩ := hObar.2.2.2.2.2.2.2.2.1
  have hMem := (hW0_spec 0 (mem_of_mem_nhds hW0_nhds) a' b' z' (qbar₁.2 0) hqb_sec).2.2.1
    (ref₁_bar i₁) a₂ a₃ hIn_a1 hIn_a2 hIn_a3
  rwa [hCoord_a1, ← hqb_eq] at hMem

/-! ### Section 3: Main Proof (`S_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1_v1`) -/

set_option maxHeartbeats 1600000 in
theorem S_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1_v1
    (hCal : T_5_7_calibrated_affine_equivalence_v1) (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hJ7 : T_h_4c2d_lorentz_family_j7_duality_v1)
    (hOvGlue : T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1)
    (hTriGev : T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1)
    (hCovPad : T_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1) :
    T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_sym Ω₀ f₁ φ_exp ψ_exp
    hK hK_ne hK_sym hΩ₀_o hK_sub hΩ₀_sub hΩ₀_sym hHaus hLocal
  classical
  -- Step 1: Finite padded paired cover `(M₀, swap₀, Ω_raw, Ω_mid, d_pad)` with all-pairs `opParent`.
  obtain ⟨M₀, swap₀, Ω_raw, Ω_mid, ρ_base₀, n, ref₀, chartSwap₀, R₀, h_to₀, h_from₀,
    J_aff_orig₀, J_aff₀, U_tgt₀, U_sq₀, U_ov₀, JOp₀, TOp₀, ZOp₀, jMod₀, comp₀,
    V_mod₀, V_mid₀, V_sq₀, q0₀, rZ₀, rTh₀, phi_st₀, straight₀, iso₀, isoInv₀, τ_J₀,
    InCore₀, d_pad, hn_pos, hd_pad_pos, hMid_cov, hRaw_props, hAllPairs⟩ :=
    hCovPad F K_sym Ω₀ f₁ φ_exp ψ_exp hK hK_ne hK_sym hΩ₀_o hK_sub hΩ₀_sub hΩ₀_sym hHaus hLocal
  -- Step 2: At every `(p₀ ∈ K_sym, a₁, a₂)` with `p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂`, call `s3-4a2b` Clause (2).
  have hPairGlue : ∀ (p₀ : H1PassiveParameterV1 k) (a₁ a₂ : Fin M₀),
      p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂ →
      ∃ (Ω_gl : Set (H1PassiveParameterV1 k))
        (W_gl W_gl_bar : Fin n → Fin n → Set F1PhasePt)
        (P P_bar : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
        let a₁' := swap₀ a₁; let a₂' := swap₀ a₂; let Ω_gl_bar := h4ConjParamV1 ⁻¹' Ω_gl
        IsOpen Ω_gl ∧ p₀ ∈ Ω_gl ∧ Ω_gl ⊆ Ω_raw a₁ ∩ Ω_raw a₂ ∧
        (h4ConjParamV1 p₀ = p₀ → a₁' = a₁ → a₂' = a₂ → W_gl_bar = W_gl ∧ P_bar = P) ∧
        IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl Ω_gl n n
          (ref₀ a₁) (ref₀ a₁') (ref₀ a₂) (ref₀ a₂')
          (chartSwap₀ a₁) (chartSwap₀ a₁') (chartSwap₀ a₂) (chartSwap₀ a₂')
          (R₀ a₁) (R₀ a₁') (R₀ a₂) (R₀ a₂') (J_aff₀ a₁) (J_aff₀ a₁') (J_aff₀ a₂) (J_aff₀ a₂')
          (JOp₀ a₁) (JOp₀ a₂) (ZOp₀ a₁) (ZOp₀ a₂) (jMod₀ a₁) (jMod₀ a₂) W_gl W_gl_bar P P_bar ∧
        IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl_bar Ω_gl_bar n n
          (ref₀ a₁') (ref₀ a₁) (ref₀ a₂') (ref₀ a₂)
          (chartSwap₀ a₁') (chartSwap₀ a₁) (chartSwap₀ a₂') (chartSwap₀ a₂)
          (R₀ a₁') (R₀ a₁) (R₀ a₂') (R₀ a₂) (J_aff₀ a₁') (J_aff₀ a₁) (J_aff₀ a₂') (J_aff₀ a₂)
          (JOp₀ a₁') (JOp₀ a₂') (ZOp₀ a₁') (ZOp₀ a₂') (jMod₀ a₁') (jMod₀ a₂') W_gl_bar W_gl P_bar P ∧
        (∀ p ∈ Ω_gl, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∀ j₁ j₂ : Fin n, InCore₀ a₁ p j₁ ab1 ab2 z → InCore₀ a₂ p j₂ ab1 ab2 z →
            AtlasInChart (R₀ a₁ p).OY ((R₀ a₁ p).Q 0 ab1 ab2 z) j₁ ∧
            AtlasInChart (R₀ a₂ p).OY ((R₀ a₂ p).Q 0 ab1 ab2 z) j₂ ∧
            ∀ t : ℂ, t ≠ 0 →
              f1ContactToPhase (atlasCoord (R₀ a₁ p).phiY ((R₀ a₁ p).Q 0 ab1 ab2 z) j₁) t ∈
                W_gl (chartSwap₀ a₁' j₁) (chartSwap₀ a₂' j₂)) ∧
        (∀ pb ∈ Ω_gl_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∀ i₁ i₂ : Fin n, InCore₀ a₁' pb i₁ ab1 ab2 z → InCore₀ a₂' pb i₂ ab1 ab2 z →
            AtlasInChart (R₀ a₁' pb).OY ((R₀ a₁' pb).Q 0 ab1 ab2 z) i₁ ∧
            AtlasInChart (R₀ a₂' pb).OY ((R₀ a₂' pb).Q 0 ab1 ab2 z) i₂ ∧
            ∀ t : ℂ, t ≠ 0 →
              f1ContactToPhase (atlasCoord (R₀ a₁' pb).phiY ((R₀ a₁' pb).Q 0 ab1 ab2 z) i₁) t ∈
                W_gl_bar (chartSwap₀ a₁ i₁) (chartSwap₀ a₂ i₂)) := by
    intro p₀ a₁ a₂ hp₀
    have hP1 := hRaw_props a₁; have hP1' := hRaw_props (swap₀ a₁)
    have hP2 := hRaw_props a₂; have hP2' := hRaw_props (swap₀ a₂)
    have hCh1 := hP1.2.2.2.2.2.2.2.2.1 (Ω_raw a₁) hP1.2.1 subset_rfl
    have hCh1' : IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ω_raw a₁) (ρ_base₀ (swap₀ a₁)) n
        (ref₀ (swap₀ a₁)) (ref₀ a₁) (chartSwap₀ (swap₀ a₁)) (chartSwap₀ a₁) (R₀ (swap₀ a₁)) (R₀ a₁)
        (h_to₀ (swap₀ a₁)) (h_to₀ a₁) (h_from₀ (swap₀ a₁)) (J_aff_orig₀ (swap₀ a₁)) (J_aff_orig₀ a₁)
        (J_aff₀ (swap₀ a₁)) (J_aff₀ a₁) (U_tgt₀ (swap₀ a₁)) (U_tgt₀ a₁) (U_sq₀ (swap₀ a₁)) (U_sq₀ a₁)
        (U_ov₀ (swap₀ a₁)) (JOp₀ (swap₀ a₁)) (JOp₀ a₁) (TOp₀ (swap₀ a₁)) (ZOp₀ (swap₀ a₁)) (ZOp₀ a₁)
        (jMod₀ (swap₀ a₁)) (jMod₀ a₁) (comp₀ (swap₀ a₁)) (V_mod₀ (swap₀ a₁)) (V_mod₀ a₁)
        (V_mid₀ (swap₀ a₁)) (V_mid₀ a₁) (V_sq₀ (swap₀ a₁)) (q0₀ (swap₀ a₁)) (rZ₀ (swap₀ a₁)) (rTh₀ (swap₀ a₁))
        (phi_st₀ (swap₀ a₁)) (straight₀ (swap₀ a₁)) (iso₀ (swap₀ a₁)) (isoInv₀ (swap₀ a₁)) (isoInv₀ a₁)
        (τ_J₀ (swap₀ a₁)) (τ_J₀ a₁) := by
      have h := hP1'.2.2.2.2.2.2.2.2.1 (Ω_raw (swap₀ a₁)) hP1'.2.1 subset_rfl
      rwa [hP1.1, hP1.2.2.2.2.1] at h
    have hCh2 := hP2.2.2.2.2.2.2.2.2.1 (Ω_raw a₂) hP2.2.1 subset_rfl
    have hCh2' : IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ω_raw a₂) (ρ_base₀ (swap₀ a₂)) n
        (ref₀ (swap₀ a₂)) (ref₀ a₂) (chartSwap₀ (swap₀ a₂)) (chartSwap₀ a₂) (R₀ (swap₀ a₂)) (R₀ a₂)
        (h_to₀ (swap₀ a₂)) (h_to₀ a₂) (h_from₀ (swap₀ a₂)) (J_aff_orig₀ (swap₀ a₂)) (J_aff_orig₀ a₂)
        (J_aff₀ (swap₀ a₂)) (J_aff₀ a₂) (U_tgt₀ (swap₀ a₂)) (U_tgt₀ a₂) (U_sq₀ (swap₀ a₂)) (U_sq₀ a₂)
        (U_ov₀ (swap₀ a₂)) (JOp₀ (swap₀ a₂)) (JOp₀ a₂) (TOp₀ (swap₀ a₂)) (ZOp₀ (swap₀ a₂)) (ZOp₀ a₂)
        (jMod₀ (swap₀ a₂)) (jMod₀ a₂) (comp₀ (swap₀ a₂)) (V_mod₀ (swap₀ a₂)) (V_mod₀ a₂)
        (V_mid₀ (swap₀ a₂)) (V_mid₀ a₂) (V_sq₀ (swap₀ a₂)) (q0₀ (swap₀ a₂)) (rZ₀ (swap₀ a₂)) (rTh₀ (swap₀ a₂))
        (phi_st₀ (swap₀ a₂)) (straight₀ (swap₀ a₂)) (iso₀ (swap₀ a₂)) (isoInv₀ (swap₀ a₂)) (isoInv₀ a₂)
        (τ_J₀ (swap₀ a₂)) (τ_J₀ a₂) := by
      have h := hP2'.2.2.2.2.2.2.2.2.1 (Ω_raw (swap₀ a₂)) hP2'.2.1 subset_rfl
      rwa [hP2.1, hP2.2.2.2.2.1] at h
    have hB7 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (j₁ j₂ : Fin n) (β₁ β₂ : β),
          let i₁ := chartSwap₀ (swap₀ a₁) j₁; let i₂ := chartSwap₀ (swap₀ a₂) j₂
          let p₀bar := h4ConjParamV1 p₀
          let q₁ := f1ContactToPhase (atlasCoord (R₀ a₁ p₀).phiY ((R₀ a₁ p₀).Q 0 ab1 ab2 z) j₁) 1
          let q₂ := f1ContactToPhase (atlasCoord (R₀ a₂ p₀).phiY ((R₀ a₂ p₀).Q 0 ab1 ab2 z) j₂) 1
          let qbar₁ := opCompPhaseMap (conjOpTuple (R₀ (swap₀ a₁) p₀bar))
            (conjCalibratedAffineHom (J_aff₀ (swap₀ a₁) p₀bar)) i₁ j₁ q₁
          let qbar₂ := opCompPhaseMap (conjOpTuple (R₀ (swap₀ a₂) p₀bar))
            (conjCalibratedAffineHom (J_aff₀ (swap₀ a₂) p₀bar)) i₂ j₂ q₂
          AtlasInChart (R₀ a₁ p₀).OY ((R₀ a₁ p₀).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₀ a₂ p₀).OY ((R₀ a₂ p₀).Q 0 ab1 ab2 z) j₂ ∧
          q₁ ∈ U_sq₀ a₁ j₁ ∧ q₂ ∈ U_sq₀ a₂ j₂ ∧
          qbar₁ ∈ f1ConjPhaseSet (U_sq₀ (swap₀ a₁) i₁ ∩ U_tgt₀ (swap₀ a₁) j₁) ∧
          qbar₂ ∈ f1ConjPhaseSet (U_sq₀ (swap₀ a₂) i₂ ∩ U_tgt₀ (swap₀ a₂) j₂) ∧
          (F.base.opParent β₁).i = ref₀ a₁ j₁ ∧ (F.base.opParent β₁).j = ref₀ a₂ j₂ ∧
          p₀ ∈ (F.base.opParent β₁).param ∧ q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
          (F.base.opParent β₂).i = ref₀ (swap₀ a₁) i₁ ∧ (F.base.opParent β₂).j = ref₀ (swap₀ a₂) i₂ ∧
          p₀bar ∈ (F.base.opParent β₂).param ∧
          (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
          (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j := by
      intro ab1 ab2 z
      obtain ⟨ab1', ab2', z', hz1, hz2, hPP⟩ := s34b_p1p1_to_unit_disk ab1 ab2 z
      obtain ⟨j₁, hj₁⟩ := hP1.2.2.2.2.2.2.2.2.2.2.2.2 p₀ hp₀.1 ab1' ab2' z' hz1 hz2
      obtain ⟨j₂, hj₂⟩ := hP2.2.2.2.2.2.2.2.2.2.2.2.2 p₀ hp₀.2 ab1' ab2' z' hz1 hz2
      obtain ⟨β₁, β₂, hIn1', hIn2', hRest⟩ := hAllPairs a₁ a₂ p₀ hp₀ j₁ j₂ ab1' ab2' z' hj₁ hj₂
      have hT1 := s34b_q0_atlasSame_inChart (R₀ a₁ p₀) (hCh1.2.2.2.2.2.2.2.1 p₀ hp₀.1).1 hPP hIn1'
      have hT2 := s34b_q0_atlasSame_inChart (R₀ a₂ p₀) (hCh2.2.2.2.2.2.2.2.1 p₀ hp₀.2).1 hPP hIn2'
      exact ⟨j₁, j₂, β₁, β₂, hT1.1, hT2.1, by simpa only [hT1.2, hT2.2] using hRest⟩
    have hCl_f : ∀ (j₁ j₂ : Fin n) (ab1 ab2 : Bool),
        IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
          x.1 ∈ Ω_raw a₁ ∩ Ω_raw a₂ ∧ ¬ (InCore₀ a₁ x.1 j₁ ab1 ab2 x.2 ∧ InCore₀ a₂ x.1 j₂ ab1 ab2 x.2)} := by
      intro j₁ j₂ ab1 ab2
      have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
            x.1 ∈ Ω_raw a₁ ∩ Ω_raw a₂ ∧ ¬ (InCore₀ a₁ x.1 j₁ ab1 ab2 x.2 ∧ InCore₀ a₂ x.1 j₂ ab1 ab2 x.2)} =
          ((Ω_raw a₁ ∩ Ω_raw a₂) ×ˢ Set.univ) ∩
            ({x | x.1 ∈ Ω_raw a₁ ∧ ¬ InCore₀ a₁ x.1 j₁ ab1 ab2 x.2} ∪
             {x | x.1 ∈ Ω_raw a₂ ∧ ¬ InCore₀ a₂ x.1 j₂ ab1 ab2 x.2}) := by
        ext x; constructor
        · rintro ⟨⟨h1, h2⟩, hn⟩
          refine ⟨⟨⟨h1, h2⟩, trivial⟩, ?_⟩
          by_cases hc1 : InCore₀ a₁ x.1 j₁ ab1 ab2 x.2
          · exact Or.inr ⟨h2, fun hc2 => hn ⟨hc1, hc2⟩⟩
          · exact Or.inl ⟨h1, hc1⟩
        · rintro ⟨⟨h12, _⟩, ⟨_, hn1⟩ | ⟨_, hn2⟩⟩
          · exact ⟨h12, fun h => hn1 h.1⟩
          · exact ⟨h12, fun h => hn2 h.2⟩
      rw [hEq]
      exact ((hP1.2.1.inter hP2.2.1).prod isOpen_univ).inter
        ((hP1.2.2.2.2.2.2.2.2.2.2.2.1 j₁ ab1 ab2).union (hP2.2.2.2.2.2.2.2.2.2.2.2.1 j₂ ab1 ab2))
    have hCl_b : ∀ (j₁ j₂ : Fin n) (ab1 ab2 : Bool),
        IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
          x.1 ∈ (h4ConjParamV1 ⁻¹' Ω_raw a₁) ∩ (h4ConjParamV1 ⁻¹' Ω_raw a₂) ∧
            ¬ (InCore₀ (swap₀ a₁) x.1 j₁ ab1 ab2 x.2 ∧ InCore₀ (swap₀ a₂) x.1 j₂ ab1 ab2 x.2)} := by
      intro j₁ j₂ ab1 ab2
      rw [← hP1.2.2.2.2.1, ← hP2.2.2.2.2.1]
      have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
            x.1 ∈ Ω_raw (swap₀ a₁) ∩ Ω_raw (swap₀ a₂) ∧
              ¬ (InCore₀ (swap₀ a₁) x.1 j₁ ab1 ab2 x.2 ∧ InCore₀ (swap₀ a₂) x.1 j₂ ab1 ab2 x.2)} =
          ((Ω_raw (swap₀ a₁) ∩ Ω_raw (swap₀ a₂)) ×ˢ Set.univ) ∩
            ({x | x.1 ∈ Ω_raw (swap₀ a₁) ∧ ¬ InCore₀ (swap₀ a₁) x.1 j₁ ab1 ab2 x.2} ∪
             {x | x.1 ∈ Ω_raw (swap₀ a₂) ∧ ¬ InCore₀ (swap₀ a₂) x.1 j₂ ab1 ab2 x.2}) := by
        ext x; constructor
        · rintro ⟨⟨h1, h2⟩, hn⟩; refine ⟨⟨⟨h1, h2⟩, trivial⟩, ?_⟩
          by_cases hc1 : InCore₀ (swap₀ a₁) x.1 j₁ ab1 ab2 x.2
          · exact Or.inr ⟨h2, fun hc2 => hn ⟨hc1, hc2⟩⟩
          · exact Or.inl ⟨h1, hc1⟩
        · rintro ⟨⟨h12, _⟩, ⟨_, hn1⟩ | ⟨_, hn2⟩⟩
          · exact ⟨h12, fun h => hn1 h.1⟩
          · exact ⟨h12, fun h => hn2 h.2⟩
      rw [hEq]
      exact ((hP1'.2.1.inter hP2'.2.1).prod isOpen_univ).inter
        ((hP1'.2.2.2.2.2.2.2.2.2.2.2.1 j₁ ab1 ab2).union (hP2'.2.2.2.2.2.2.2.2.2.2.2.1 j₂ ab1 ab2))
    obtain ⟨Ω_gl, W_gl, W_gl_bar, P, P_bar, hΩgl_o, hp₀_gl, hΩgl_sub, _, hSelf_gl, hOv1, hOv2, hIC1, hIC2⟩ :=
      hOvGlue.2 F f₁ (Ω_raw a₁) (Ω_raw a₂) (ρ_base₀ a₁) (ρ_base₀ (swap₀ a₁)) (ρ_base₀ a₂) (ρ_base₀ (swap₀ a₂))
        n n (ref₀ a₁) (ref₀ (swap₀ a₁)) (ref₀ a₂) (ref₀ (swap₀ a₂))
        (chartSwap₀ a₁) (chartSwap₀ (swap₀ a₁)) (chartSwap₀ a₂) (chartSwap₀ (swap₀ a₂))
        (R₀ a₁) (R₀ (swap₀ a₁)) (R₀ a₂) (R₀ (swap₀ a₂))
        (h_to₀ a₁) (h_to₀ (swap₀ a₁)) (h_from₀ a₁) (h_from₀ (swap₀ a₁))
        (h_to₀ a₂) (h_to₀ (swap₀ a₂)) (h_from₀ a₂) (h_from₀ (swap₀ a₂))
        (J_aff_orig₀ a₁) (J_aff_orig₀ (swap₀ a₁)) (J_aff_orig₀ a₂) (J_aff_orig₀ (swap₀ a₂))
        (J_aff₀ a₁) (J_aff₀ (swap₀ a₁)) (J_aff₀ a₂) (J_aff₀ (swap₀ a₂))
        (U_tgt₀ a₁) (U_tgt₀ (swap₀ a₁)) (U_sq₀ a₁) (U_sq₀ (swap₀ a₁)) (U_ov₀ a₁) (U_ov₀ (swap₀ a₁))
        (U_tgt₀ a₂) (U_tgt₀ (swap₀ a₂)) (U_sq₀ a₂) (U_sq₀ (swap₀ a₂)) (U_ov₀ a₂) (U_ov₀ (swap₀ a₂))
        (JOp₀ a₁) (JOp₀ (swap₀ a₁)) (TOp₀ a₁) (TOp₀ (swap₀ a₁)) (ZOp₀ a₁) (ZOp₀ (swap₀ a₁))
        (jMod₀ a₁) (jMod₀ (swap₀ a₁)) (comp₀ a₁) (comp₀ (swap₀ a₁))
        (JOp₀ a₂) (JOp₀ (swap₀ a₂)) (TOp₀ a₂) (TOp₀ (swap₀ a₂)) (ZOp₀ a₂) (ZOp₀ (swap₀ a₂))
        (jMod₀ a₂) (jMod₀ (swap₀ a₂)) (comp₀ a₂) (comp₀ (swap₀ a₂))
        (V_mod₀ a₁) (V_mod₀ (swap₀ a₁)) (V_mid₀ a₁) (V_mid₀ (swap₀ a₁)) (V_sq₀ a₁) (V_sq₀ (swap₀ a₁))
        (q0₀ a₁) (q0₀ (swap₀ a₁)) (rZ₀ a₁) (rTh₀ a₁) (rZ₀ (swap₀ a₁)) (rTh₀ (swap₀ a₁))
        (phi_st₀ a₁) (phi_st₀ (swap₀ a₁)) (straight₀ a₁) (straight₀ (swap₀ a₁))
        (iso₀ a₁) (isoInv₀ a₁) (iso₀ (swap₀ a₁)) (isoInv₀ (swap₀ a₁)) (τ_J₀ a₁) (τ_J₀ (swap₀ a₁))
        (V_mod₀ a₂) (V_mod₀ (swap₀ a₂)) (V_mid₀ a₂) (V_mid₀ (swap₀ a₂)) (V_sq₀ a₂) (V_sq₀ (swap₀ a₂))
        (q0₀ a₂) (q0₀ (swap₀ a₂)) (rZ₀ a₂) (rTh₀ a₂) (rZ₀ (swap₀ a₂)) (rTh₀ (swap₀ a₂))
        (phi_st₀ a₂) (phi_st₀ (swap₀ a₂)) (straight₀ a₂) (straight₀ (swap₀ a₂))
        (iso₀ a₂) (isoInv₀ a₂) (iso₀ (swap₀ a₂)) (isoInv₀ (swap₀ a₂)) (τ_J₀ a₂) (τ_J₀ (swap₀ a₂))
        p₀ (InCore₀ a₁) (InCore₀ a₂) (InCore₀ (swap₀ a₁)) (InCore₀ (swap₀ a₂))
        hCh1 hCh1' hCh2 hCh2'
        hP1.2.2.2.2.2.2.2.2.2.2.1 (by rw [← hP1.2.2.2.2.1]; exact hP1'.2.2.2.2.2.2.2.2.2.2.1)
        hP2.2.2.2.2.2.2.2.2.2.2.1 (by rw [← hP2.2.2.2.2.1]; exact hP2'.2.2.2.2.2.2.2.2.2.2.1)
        hp₀ hB7 hCl_f hCl_b
        (fun j₁ j₂ ab1 ab2 z _ _ h1 h2 => hAllPairs a₁ a₂ p₀ hp₀ j₁ j₂ ab1 ab2 z h1 h2)
        (fun i₁ i₂ ab1 ab2 z _ _ h1 h2 => by
          have hp₀b : h4ConjParamV1 p₀ ∈ Ω_raw (swap₀ a₁) ∩ Ω_raw (swap₀ a₂) :=
            ⟨by rw [hP1.2.2.2.2.1, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp₀.1,
              by rw [hP2.2.2.2.2.1, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp₀.2⟩
          have h := hAllPairs (swap₀ a₁) (swap₀ a₂) (h4ConjParamV1 p₀) hp₀b i₁ i₂ ab1 ab2 z h1 h2
          simpa only [hP1.1, hP2.1, s34b_h4ConjParam_invol] using h)
    refine ⟨Ω_gl, W_gl, W_gl_bar, P, P_bar, hΩgl_o, hp₀_gl, hΩgl_sub, ?_, hOv1, hOv2, hIC1, hIC2⟩
    intro hFix hEq1 hEq2
    exact hSelf_gl hFix (by rw [hEq1]) (by rw [hEq1]) (by rw [hEq1]) (by rw [hEq1]) (by rw [hEq1])
      (by rw [hEq1]) (by rw [hEq1]) (by rw [hEq1]) (by rw [hEq2]) (by rw [hEq2]) (by rw [hEq2])
      (by rw [hEq2]) (by rw [hEq2]) (by rw [hEq2]) (by rw [hEq2]) (by rw [hEq2])
  -- Step 3: For each `p₀ ∈ K_sym`, choose `a₀(p₀)` with `p₀ ∈ Ω_mid (a₀ p₀)` and radius `rRaw p₀ < d_pad / 4`
  -- so `Metric.ball p₀ (rRaw p₀)` lies inside `Ω_mid (a₀ p₀)` AND every `Ω_gl(p₀, a₁, a₂)` for `p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂`.
  have hGoodBall : ∀ p₀ ∈ K_sym,
      ∃ (a₀ : Fin M₀) (r0 : ℝ),
        p₀ ∈ Ω_mid a₀ ∧ 0 < r0 ∧ r0 < d_pad / 4 ∧ Metric.ball p₀ r0 ⊆ Ω_mid a₀ ∧
        ∀ (a₁ a₂ : Fin M₀) (hp : p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂),
          Metric.ball p₀ r0 ⊆ (hPairGlue p₀ a₁ a₂ hp).choose := by
    intro p₀ hp₀K
    rcases Set.mem_iUnion.mp (hMid_cov hp₀K) with ⟨a₀, ha₀⟩
    let S_gl : Set (H1PassiveParameterV1 k) :=
      Ω_mid a₀ ∩ ⋂ (a₁ : Fin M₀) (a₂ : Fin M₀),
        if hp : p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂ then (hPairGlue p₀ a₁ a₂ hp).choose else Set.univ
    have hSgl_o : IsOpen S_gl := (hRaw_props a₀).2.2.1.inter <|
      isOpen_iInter_of_finite fun a₁ => isOpen_iInter_of_finite fun a₂ => by
        by_cases hp : p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂
        · rw [dite_eq_left hp]; exact (hPairGlue p₀ a₁ a₂ hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
        · rw [dite_eq_right hp]; exact isOpen_univ
    have hp₀_Sgl : p₀ ∈ S_gl := ⟨ha₀, Set.mem_iInter.mpr fun a₁ => Set.mem_iInter.mpr fun a₂ => by
      by_cases hp : p₀ ∈ Ω_raw a₁ ∩ Ω_raw a₂
      · rw [dite_eq_left hp]; exact (hPairGlue p₀ a₁ a₂ hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      · rw [dite_eq_right hp]; trivial⟩
    obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp hSgl_o p₀ hp₀_Sgl
    refine ⟨a₀, min r1 (d_pad / 8), ha₀, lt_min hr1 (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
      fun x hx => (hB1 (Metric.ball_subset_ball (min_le_left _ _) hx)).1,
      fun a₁ a₂ hp x hx => ?_⟩
    have hMem := Set.mem_iInter.mp (Set.mem_iInter.mp (hB1 (Metric.ball_subset_ball (min_le_left _ _) hx)).2 a₁) a₂
    simpa only [dite_eq_left hp] using hMem
  let rRaw : H1PassiveParameterV1 k → ℝ := fun p => if hp : p ∈ K_sym then (hGoodBall p hp).choose_spec.choose else 1
  let radOf : H1PassiveParameterV1 k → ℝ := fun p => min (rRaw p) (rRaw (h4ConjParamV1 p))
  have hradOf_pos : ∀ p ∈ K_sym, 0 < radOf p := fun p hp =>
    lt_min (by dsimp only [rRaw]; rw [dite_eq_left hp]; exact (hGoodBall p hp).choose_spec.choose_spec.2.1)
      (by dsimp only [rRaw]; rw [dite_eq_left (hK_sym p hp)]; exact (hGoodBall _ (hK_sym p hp)).choose_spec.choose_spec.2.1)
  obtain ⟨N_real, N_pair, cR, rR, cP, rP, hcR, hcP, hCov⟩ := s34b_paired_ball_cover hK radOf hradOf_pos
  -- Step 4: Assemble finite paired ball cover `(M, paramSwap, c, r, Ω, parent)`.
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
  have hc_K : ∀ m : Fin M, center m ∈ K_sym := hInd _
    (fun l => by simp only [center, Fin.append_left]; exact (hcR l).1)
    (fun s => by simp only [center, Fin.append_left, Fin.append_right]; exact (hcP s).1)
    (fun s => by simp only [center, Fin.append_right]; exact hK_sym _ (hcP s).1)
  have hCenter_swap : ∀ m : Fin M, center (paramSwap m) = h4ConjParamV1 (center m) := hInd _
    (fun l => by simp only [paramSwap, center, Fin.append_left]; exact (hcR l).2.1.symm)
    (fun s => by simp only [paramSwap, center, Fin.append_left, Fin.append_right])
    (fun s => by simp only [paramSwap, center, Fin.append_left, Fin.append_right, s34b_h4ConjParam_invol])
  have hRad_swap : ∀ m : Fin M, rad (paramSwap m) = rad m := hInd _
    (fun l => by simp only [paramSwap, Fin.append_left])
    (fun s => by simp only [paramSwap, rad, Fin.append_left, Fin.append_right])
    (fun s => by simp only [paramSwap, rad, Fin.append_left, Fin.append_right])
  have hRad_le_raw : ∀ m : Fin M, rad m ≤ rRaw (center m) := hInd _
    (fun l => by simp only [rad, center, Fin.append_left]; exact (hcR l).2.2.2.trans (min_le_left _ _))
    (fun s => by
      simp only [rad, center, Fin.append_left, Fin.append_right]; exact (hcP s).2.2.2.1.trans (min_le_left _ _))
    (fun s => by simp only [rad, center, Fin.append_right]; exact (hcP s).2.2.2.1.trans (min_le_right _ _))
  have hRad_lt : ∀ m : Fin M, rad m < d_pad / 4 := fun m => by
    have h1 := hRad_le_raw m; dsimp only [rRaw] at h1; rw [dite_eq_left (hc_K m)] at h1
    exact lt_of_le_of_lt h1 (hGoodBall (center m) (hc_K m)).choose_spec.choose_spec.2.2.1
  let parent : Fin M → Fin M₀ := Fin.append
    (Fin.append (fun l => (hGoodBall (cR l) (hcR l).1).choose) (fun s => (hGoodBall (cP s) (hcP s).1).choose))
    (fun s => swap₀ (hGoodBall (cP s) (hcP s).1).choose)
  have hParent_swap : ∀ m : Fin M, parent (paramSwap m) = swap₀ (parent m) := hInd _
    (fun l => by
      simp only [paramSwap, parent, Fin.append_left]
      have hMid := (hGoodBall (cR l) (hcR l).1).choose_spec.choose_spec.1
      have hInRaw : cR l ∈ Ω_raw (hGoodBall (cR l) (hcR l).1).choose :=
        (hRaw_props _).2.2.2.2.2.2.1 _ hMid (Metric.mem_ball_self hd_pad_pos)
      exact ((hRaw_props _).2.2.2.2.2.2.2.1 _ hInRaw (hcR l).2.1).symm)
    (fun s => by simp only [paramSwap, parent, Fin.append_left, Fin.append_right])
    (fun s => by simp only [paramSwap, parent, Fin.append_left, Fin.append_right]; exact ((hRaw_props _).1).symm)
  have hCenter_mid : ∀ m : Fin M, center m ∈ Ω_mid (parent m) := hInd _
    (fun l => by simp only [center, parent, Fin.append_left]; exact (hGoodBall (cR l) (hcR l).1).choose_spec.choose_spec.1)
    (fun s => by
      simp only [center, parent, Fin.append_left, Fin.append_right]
      exact (hGoodBall (cP s) (hcP s).1).choose_spec.choose_spec.1)
    (fun s => by
      simp only [center, parent, Fin.append_right]
      rw [(hRaw_props _).2.2.2.2.2.1]; simp only [Set.mem_preimage, s34b_h4ConjParam_invol]
      exact (hGoodBall (cP s) (hcP s).1).choose_spec.choose_spec.1)
  have hΩ_sub_raw : ∀ m : Fin M, Ω m ⊆ Ω_raw (parent m) := fun m x hx =>
    (hRaw_props (parent m)).2.2.2.2.2.2.1 (center m) (hCenter_mid m)
      (Metric.ball_subset_ball (by linarith [hRad_lt m]) hx)
  have hΩ_swap : ∀ m : Fin M, Ω (paramSwap m) = h4ConjParamV1 ⁻¹' (Ω m) := fun m => by
    dsimp only [Ω]; rw [hCenter_swap m, hRad_swap m, s34b_h4ConjParam_ball]
  have hΩ_real : ∀ m : Fin M, ∀ p ∈ Ω m, h4ConjParamV1 p = p → paramSwap m = m := by
    have hTri : ∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m → h4ConjParamV1 p = p →
        rad m ≤ dist (center m) (h4ConjParamV1 (center m)) / 2 → False := by
      intro m p hp hFix hr_half
      rw [Metric.mem_ball] at hp
      have h1' := dist_triangle (center m) p (h4ConjParamV1 (center m))
      have h2' : dist p (h4ConjParamV1 (center m)) = dist p (center m) := by
        conv_lhs => rw [← hFix]
        exact s34b_h4ConjParam_dist p (center m)
      rw [dist_comm (center m) p, h2'] at h1'; linarith
    refine hInd _ (fun l _ _ _ => by simp only [paramSwap, Fin.append_left]) (fun s p hp hFix => ?_)
      (fun s p hp hFix => ?_)
    · exact (hTri _ p hp hFix (by simp only [rad, center, Fin.append_left, Fin.append_right]; exact (hcP s).2.2.2.2)).elim
    · refine (hTri _ p hp hFix ?_).elim
      simp only [rad, center, Fin.append_right, s34b_h4ConjParam_invol]; rw [dist_comm]; exact (hcP s).2.2.2.2
  have hΩ_sub_gl : ∀ (m : Fin M) (a₁ a₂ : Fin M₀) (hp : center m ∈ Ω_raw a₁ ∩ Ω_raw a₂),
      Ω m ⊆ (hPairGlue (center m) a₁ a₂ hp).choose := fun m a₁ a₂ hp =>
    (Metric.ball_subset_ball (by
      have h := hRad_le_raw m; dsimp only [rRaw] at h; rwa [dite_eq_left (hc_K m)] at h)).trans
      ((hGoodBall (center m) (hc_K m)).choose_spec.choose_spec.2.2.2.2 a₁ a₂ hp)
  -- Step 5: Construct pairwise `(W_gl m₁ m₂, P_gl m₁ m₂)` respecting exact conjugate pairing `(m₁', m₂')`!
  have hOv_center : ∀ (m₁ m₂ : Fin M), (Ω m₁ ∩ Ω m₂).Nonempty →
      let mStar := if rad m₁ ≥ rad m₂ then m₁ else m₂
      center mStar ∈ Ω_raw (parent m₁) ∩ Ω_raw (parent m₂) ∧
      Ω m₁ ∩ Ω m₂ ⊆ Ω mStar := by
    rintro m₁ m₂ ⟨x, hx1, hx2⟩
    rw [Metric.mem_ball] at hx1 hx2
    by_cases hge : rad m₁ ≥ rad m₂
    · simp only [ite_eq_left hge]
      have hd12 : dist (center m₁) (center m₂) < d_pad := by
        have htr := dist_triangle (center m₁) x (center m₂)
        rw [dist_comm (center m₁) x] at htr
        linarith [hRad_lt m₁, hRad_lt m₂]
      exact ⟨⟨(hRaw_props (parent m₁)).2.2.2.2.2.2.1 _ (hCenter_mid m₁) (Metric.mem_ball_self hd_pad_pos),
        (hRaw_props (parent m₂)).2.2.2.2.2.2.1 _ (hCenter_mid m₂) (Metric.mem_ball.mpr hd12)⟩,
        Set.inter_subset_left⟩
    · simp only [ite_eq_right hge]
      have hd21 : dist (center m₂) (center m₁) < d_pad := by
        have htr := dist_triangle (center m₂) x (center m₁)
        rw [dist_comm (center m₂) x] at htr
        linarith [hRad_lt m₁, hRad_lt m₂]
      exact ⟨⟨(hRaw_props (parent m₁)).2.2.2.2.2.2.1 _ (hCenter_mid m₁) (Metric.mem_ball.mpr hd21),
        (hRaw_props (parent m₂)).2.2.2.2.2.2.1 _ (hCenter_mid m₂) (Metric.mem_ball_self hd_pad_pos)⟩,
        Set.inter_subset_right⟩
  -- Canonical representative for unordered conjugate pairs `{(m₁, m₂), (m₁', m₂')}`:
  let isCanon : Fin M → Fin M → Bool := fun m₁ m₂ =>
    let m₁' := paramSwap m₁; let m₂' := paramSwap m₂
    decide (m₁.1 < m₁'.1 ∨ (m₁.1 = m₁'.1 ∧ m₂.1 ≤ m₂'.1))
  have hCanon_dich : ∀ m₁ m₂ : Fin M,
      let m₁' := paramSwap m₁; let m₂' := paramSwap m₂
      (m₁' = m₁ ∧ m₂' = m₂ → isCanon m₁ m₂ = true) ∧
      (¬ (m₁' = m₁ ∧ m₂' = m₂) → (isCanon m₁ m₂ = true ↔ isCanon m₁' m₂' = false)) := by
    intro m₁ m₂; dsimp only [isCanon]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
    · intro hne
      have hne' : m₁.1 ≠ (paramSwap m₁).1 ∨ m₂.1 ≠ (paramSwap m₂).1 := by
        by_contra hc; push Not at hc; exact hne ⟨(Fin.ext hc.1).symm, (Fin.ext hc.2).symm⟩
      simp only [hSw_invol, decide_eq_true_eq, decide_eq_false_iff_not]; omega
  -- Extract `(W_raw, W_raw_bar, P_raw, P_raw_bar)` on any nonempty `(m₁, m₂)`.
  let getRaw : ∀ (m₁ m₂ : Fin M), (Ω m₁ ∩ Ω m₂).Nonempty →
      (Fin n → Fin n → Set F1PhasePt) × (Fin n → Fin n → Set F1PhasePt) ×
      (H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym) ×
      (H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym) := fun m₁ m₂ hne =>
    let mStar := if rad m₁ ≥ rad m₂ then m₁ else m₂
    let h := hPairGlue (center mStar) (parent m₁) (parent m₂) (hOv_center m₁ m₂ hne).1
    (h.choose_spec.choose, h.choose_spec.choose_spec.choose,
     h.choose_spec.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  have hNe_swap : ∀ m₁ m₂ : Fin M, (Ω (paramSwap m₁) ∩ Ω (paramSwap m₂)).Nonempty ↔ (Ω m₁ ∩ Ω m₂).Nonempty := by
    intro m₁ m₂; rw [hΩ_swap m₁, hΩ_swap m₂]
    exact ⟨fun ⟨p, hp⟩ => ⟨h4ConjParamV1 p, hp⟩, fun ⟨p, hp⟩ => ⟨h4ConjParamV1 p, by
      simp only [Set.mem_inter_iff, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp⟩⟩
  let W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt := fun m₁ m₂ =>
    if hne : (Ω m₁ ∩ Ω m₂).Nonempty then
      if isCanon m₁ m₂ then (getRaw m₁ m₂ hne).1
      else (getRaw (paramSwap m₁) (paramSwap m₂) ((hNe_swap m₁ m₂).mpr hne)).2.1
    else fun _ _ => ∅
  let P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym := fun m₁ m₂ =>
    if hne : (Ω m₁ ∩ Ω m₂).Nonempty then
      if isCanon m₁ m₂ then (getRaw m₁ m₂ hne).2.2.1
      else (getRaw (paramSwap m₁) (paramSwap m₂) ((hNe_swap m₁ m₂).mpr hne)).2.2.2
    else fun _ _ _ => f1ZOne
  -- Verify BOTH `IsRootedOpRealFamilyOverlapGluingV1` AND `InCore₀` coverage for every `(m₁, m₂)`!
  have hPair_all : ∀ m₁ m₂ : Fin M,
      let m₁' := paramSwap m₁; let m₂' := paramSwap m₂
      IsRootedOpRealFamilyOverlapGluingV1 O (Ω m₁) (Ω m₂) n n
        (ref₀ (parent m₁)) (ref₀ (parent m₁')) (ref₀ (parent m₂)) (ref₀ (parent m₂'))
        (chartSwap₀ (parent m₁)) (chartSwap₀ (parent m₁')) (chartSwap₀ (parent m₂)) (chartSwap₀ (parent m₂'))
        (R₀ (parent m₁)) (R₀ (parent m₁')) (R₀ (parent m₂)) (R₀ (parent m₂'))
        (J_aff₀ (parent m₁)) (J_aff₀ (parent m₁')) (J_aff₀ (parent m₂)) (J_aff₀ (parent m₂'))
        (JOp₀ (parent m₁)) (JOp₀ (parent m₂)) (ZOp₀ (parent m₁)) (ZOp₀ (parent m₂))
        (jMod₀ (parent m₁)) (jMod₀ (parent m₂))
        (W_gl m₁ m₂) (W_gl m₁' m₂') (P_gl m₁ m₂) (P_gl m₁' m₂') ∧
      (∀ p ∈ Ω m₁ ∩ Ω m₂, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
        ∀ j₁ j₂ : Fin n, InCore₀ (parent m₁) p j₁ ab1 ab2 z → InCore₀ (parent m₂) p j₂ ab1 ab2 z →
          AtlasInChart (R₀ (parent m₁) p).OY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₀ (parent m₂) p).OY ((R₀ (parent m₂) p).Q 0 ab1 ab2 z) j₂ ∧
          ∀ t : ℂ, t ≠ 0 →
            f1ContactToPhase (atlasCoord (R₀ (parent m₁) p).phiY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁) t ∈
              W_gl m₁ m₂ (chartSwap₀ (parent m₁') j₁) (chartSwap₀ (parent m₂') j₂)) := by
    intro m₁ m₂
    by_cases hne : (Ω m₁ ∩ Ω m₂).Nonempty
    · have hne' : (Ω (paramSwap m₁) ∩ Ω (paramSwap m₂)).Nonempty := (hNe_swap m₁ m₂).mpr hne
      by_cases hSelf : paramSwap m₁ = m₁ ∧ paramSwap m₂ = m₂
      · have hC : isCanon m₁ m₂ = true := (hCanon_dich m₁ m₂).1 hSelf
        let mStar := if rad m₁ ≥ rad m₂ then m₁ else m₂
        have hStarFix : h4ConjParamV1 (center mStar) = center mStar := by
          dsimp only [mStar]; split_ifs
          · rw [← hCenter_swap m₁, hSelf.1]
          · rw [← hCenter_swap m₂, hSelf.2]
        have hSp1 : swap₀ (parent m₁) = parent m₁ := by rw [← hParent_swap m₁, hSelf.1]
        have hSp2 : swap₀ (parent m₂) = parent m₂ := by rw [← hParent_swap m₂, hSelf.2]
        have hSpec := (hPairGlue (center mStar) (parent m₁) (parent m₂) (hOv_center m₁ m₂ hne).1).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        have hEqW : W_gl m₁ m₂ = (getRaw m₁ m₂ hne).1 := by dsimp only [W_gl]; rw [dite_eq_left hne, ite_eq_left hC]
        have hEqP : P_gl m₁ m₂ = (getRaw m₁ m₂ hne).2.2.1 := by dsimp only [P_gl]; rw [dite_eq_left hne, ite_eq_left hC]
        have hBarEq := hSpec.2.2.2.1 hStarFix hSp1 hSp2
        have hSub : Ω m₁ ∩ Ω m₂ ⊆ (hPairGlue (center mStar) (parent m₁) (parent m₂) (hOv_center m₁ m₂ hne).1).choose :=
          (hOv_center m₁ m₂ hne).2.trans (hΩ_sub_gl mStar _ _ (hOv_center m₁ m₂ hne).1)
        refine ⟨?_, fun p hp ab1 ab2 z h1 h2 j₁ j₂ hc1 hc2 => ?_⟩
        · rw [hSelf.1, hSelf.2, hEqW, hEqP]
          exact s34b_ovGlue_mono Metric.isOpen_ball Metric.isOpen_ball hSub
            (s34b_ovGlue_self hSpec.2.2.2.2.1 (by rw [hSp1]) (by rw [hSp2]) (by rw [hSp1]) (by rw [hSp2])
              (by rw [hSp1]) (by rw [hSp2]) (by rw [hSp1]) (by rw [hSp2]) hBarEq.1 hBarEq.2)
        · rw [hEqW, hParent_swap m₁, hParent_swap m₂]
          exact hSpec.2.2.2.2.2.2.1 p (hSub hp) ab1 ab2 z h1 h2 j₁ j₂ hc1 hc2
      · by_cases hC : isCanon m₁ m₂ = true
        · have hC' : isCanon (paramSwap m₁) (paramSwap m₂) = false := ((hCanon_dich m₁ m₂).2 hSelf).mp hC
          let mStar := if rad m₁ ≥ rad m₂ then m₁ else m₂
          have hSpec := (hPairGlue (center mStar) (parent m₁) (parent m₂) (hOv_center m₁ m₂ hne).1).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          have hEqW : W_gl m₁ m₂ = (getRaw m₁ m₂ hne).1 := by dsimp only [W_gl]; rw [dite_eq_left hne, ite_eq_left hC]
          have hEqWb : W_gl (paramSwap m₁) (paramSwap m₂) = (getRaw m₁ m₂ hne).2.1 := by
            dsimp only [W_gl]; rw [dite_eq_left hne', ite_eq_right (by rw [hC']; decide)]
            simp only [hSw_invol]
          have hEqP : P_gl m₁ m₂ = (getRaw m₁ m₂ hne).2.2.1 := by dsimp only [P_gl]; rw [dite_eq_left hne, ite_eq_left hC]
          have hEqPb : P_gl (paramSwap m₁) (paramSwap m₂) = (getRaw m₁ m₂ hne).2.2.2 := by
            dsimp only [P_gl]; rw [dite_eq_left hne', ite_eq_right (by rw [hC']; decide)]
            simp only [hSw_invol]
          have hSub : Ω m₁ ∩ Ω m₂ ⊆ (hPairGlue (center mStar) (parent m₁) (parent m₂) (hOv_center m₁ m₂ hne).1).choose :=
            (hOv_center m₁ m₂ hne).2.trans (hΩ_sub_gl mStar _ _ (hOv_center m₁ m₂ hne).1)
          refine ⟨?_, fun p hp ab1 ab2 z h1 h2 j₁ j₂ hc1 hc2 => ?_⟩
          · rw [hEqW, hEqWb, hEqP, hEqPb, hParent_swap m₁, hParent_swap m₂]
            exact s34b_ovGlue_mono Metric.isOpen_ball Metric.isOpen_ball hSub hSpec.2.2.2.2.1
          · rw [hEqW, hParent_swap m₁, hParent_swap m₂]
            exact hSpec.2.2.2.2.2.2.1 p (hSub hp) ab1 ab2 z h1 h2 j₁ j₂ hc1 hc2
        · have hCf : isCanon m₁ m₂ = false := Bool.eq_false_iff.mpr hC
          have hC' : isCanon (paramSwap m₁) (paramSwap m₂) = true := by
            have h := (hCanon_dich (paramSwap m₁) (paramSwap m₂)).2 (by simpa only [hSw_invol] using fun ⟨h1, h2⟩ => hSelf ⟨h1.symm, h2.symm⟩)
            simp only [hSw_invol] at h; exact h.mpr hCf
          let mStar := if rad (paramSwap m₁) ≥ rad (paramSwap m₂) then paramSwap m₁ else paramSwap m₂
          have hSpec := (hPairGlue (center mStar) (parent (paramSwap m₁)) (parent (paramSwap m₂)) (hOv_center (paramSwap m₁) (paramSwap m₂) hne').1).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          have hEqW : W_gl m₁ m₂ = (getRaw (paramSwap m₁) (paramSwap m₂) hne').2.1 := by
            dsimp only [W_gl]; rw [dite_eq_left hne, ite_eq_right hC]
          have hEqWb : W_gl (paramSwap m₁) (paramSwap m₂) = (getRaw (paramSwap m₁) (paramSwap m₂) hne').1 := by
            dsimp only [W_gl]; rw [dite_eq_left hne', ite_eq_left hC']
          have hEqP : P_gl m₁ m₂ = (getRaw (paramSwap m₁) (paramSwap m₂) hne').2.2.2 := by
            dsimp only [P_gl]; rw [dite_eq_left hne, ite_eq_right hC]
          have hEqPb : P_gl (paramSwap m₁) (paramSwap m₂) = (getRaw (paramSwap m₁) (paramSwap m₂) hne').2.2.1 := by
            dsimp only [P_gl]; rw [dite_eq_left hne', ite_eq_left hC']
          have hSub' : Ω (paramSwap m₁) ∩ Ω (paramSwap m₂) ⊆
              (hPairGlue (center mStar) (parent (paramSwap m₁)) (parent (paramSwap m₂)) (hOv_center (paramSwap m₁) (paramSwap m₂) hne').1).choose :=
            (hOv_center (paramSwap m₁) (paramSwap m₂) hne').2.trans (hΩ_sub_gl mStar _ _ (hOv_center (paramSwap m₁) (paramSwap m₂) hne').1)
          have hSub : Ω m₁ ∩ Ω m₂ ⊆
              h4ConjParamV1 ⁻¹' (hPairGlue (center mStar) (parent (paramSwap m₁)) (parent (paramSwap m₂)) (hOv_center (paramSwap m₁) (paramSwap m₂) hne').1).choose := by
            intro p hp; apply hSub'
            rw [hΩ_swap m₁, hΩ_swap m₂]; simp only [Set.mem_inter_iff, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp
          have e1 : swap₀ (parent (paramSwap m₁)) = parent m₁ := by rw [hParent_swap m₁, (hRaw_props _).1]
          have e2 : swap₀ (parent (paramSwap m₂)) = parent m₂ := by rw [hParent_swap m₂, (hRaw_props _).1]
          refine ⟨?_, fun p hp ab1 ab2 z h1 h2 j₁ j₂ hc1 hc2 => ?_⟩
          · rw [hEqW, hEqWb, hEqP, hEqPb, ← e1, ← e2]
            exact s34b_ovGlue_mono Metric.isOpen_ball Metric.isOpen_ball hSub hSpec.2.2.2.2.2.1
          · rw [hEqW]
            rw [← e1] at hc1; rw [← e2] at hc2; rw [← e1, ← e2]
            exact hSpec.2.2.2.2.2.2.2 p (hSub hp) ab1 ab2 z h1 h2 j₁ j₂ hc1 hc2
    · have hEmp : Ω m₁ ∩ Ω m₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hEqW : W_gl m₁ m₂ = fun _ _ => ∅ := by dsimp only [W_gl]; rw [dite_eq_right hne]
      have hEqP : P_gl m₁ m₂ = fun _ _ _ => f1ZOne := by dsimp only [P_gl]; rw [dite_eq_right hne]
      refine ⟨?_, fun p hp => (hEmp ▸ hp).elim⟩
      rw [hEqW, hEqP]
      exact s34b_ovGlue_empty O hEmp n n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Step 6: Assemble all conclusions of `T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1`!
  have hCov_K : K_sym ⊆ ⋃ m : Fin M, Ω m := by
    intro p hpK
    rcases hCov hpK with hR | hP
    · rcases Set.mem_iUnion.mp hR with ⟨l, hl⟩
      refine Set.mem_iUnion.mpr ⟨Fin.castAdd N_pair (Fin.castAdd N_pair l), ?_⟩
      simp only [Ω, center, rad, Fin.append_left]; exact hl
    · rcases Set.mem_iUnion.mp hP with ⟨s, hs | hsb⟩
      · refine Set.mem_iUnion.mpr ⟨Fin.castAdd N_pair (Fin.natAdd N_real s), ?_⟩
        simp only [Ω, center, rad, Fin.append_left, Fin.append_right]; exact hs
      · refine Set.mem_iUnion.mpr ⟨Fin.natAdd (N_real + N_pair) s, ?_⟩
        simp only [Ω, center, rad, Fin.append_right]; exact hsb
  have hChart_m : ∀ m : Fin M,
      let m' := paramSwap m
      IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (ρ_base₀ (parent m)) n
        (ref₀ (parent m)) (ref₀ (parent m')) (chartSwap₀ (parent m)) (chartSwap₀ (parent m'))
        (R₀ (parent m)) (R₀ (parent m')) (h_to₀ (parent m)) (h_to₀ (parent m')) (h_from₀ (parent m))
        (J_aff_orig₀ (parent m)) (J_aff_orig₀ (parent m')) (J_aff₀ (parent m)) (J_aff₀ (parent m'))
        (U_tgt₀ (parent m)) (U_tgt₀ (parent m')) (U_sq₀ (parent m)) (U_sq₀ (parent m')) (U_ov₀ (parent m))
        (JOp₀ (parent m)) (JOp₀ (parent m')) (TOp₀ (parent m)) (ZOp₀ (parent m)) (ZOp₀ (parent m'))
        (jMod₀ (parent m)) (jMod₀ (parent m')) (comp₀ (parent m))
        (V_mod₀ (parent m)) (V_mod₀ (parent m')) (V_mid₀ (parent m)) (V_mid₀ (parent m'))
        (V_sq₀ (parent m)) (q0₀ (parent m)) (rZ₀ (parent m)) (rTh₀ (parent m))
        (phi_st₀ (parent m)) (straight₀ (parent m)) (iso₀ (parent m)) (isoInv₀ (parent m))
        (isoInv₀ (parent m')) (τ_J₀ (parent m)) (τ_J₀ (parent m')) := fun m => by
    dsimp only; rw [hParent_swap m]
    exact (hRaw_props (parent m)).2.2.2.2.2.2.2.2.1 (Ω m) Metric.isOpen_ball (hΩ_sub_raw m)
  refine ⟨M, paramSwap, Ω, fun m => ρ_base₀ (parent m), n,
    fun m => ref₀ (parent m), fun m => chartSwap₀ (parent m), fun m => R₀ (parent m),
    fun m => h_to₀ (parent m), fun m => h_from₀ (parent m), fun m => J_aff_orig₀ (parent m),
    fun m => J_aff₀ (parent m), fun m => U_tgt₀ (parent m), fun m => U_sq₀ (parent m),
    fun m => U_ov₀ (parent m), fun m => JOp₀ (parent m), fun m => TOp₀ (parent m),
    fun m => ZOp₀ (parent m), fun m => jMod₀ (parent m), fun m => comp₀ (parent m),
    fun m => V_mod₀ (parent m), fun m => V_mid₀ (parent m), fun m => V_sq₀ (parent m),
    fun m => q0₀ (parent m), fun m => rZ₀ (parent m), fun m => rTh₀ (parent m),
    fun m => phi_st₀ (parent m), fun m => straight₀ (parent m), fun m => iso₀ (parent m),
    fun m => isoInv₀ (parent m), fun m => τ_J₀ (parent m), W_gl, P_gl,
    hn_pos, isOpen_iUnion fun _ => Metric.isOpen_ball, hCov_K,
    Set.iUnion_subset fun m => (hΩ_sub_raw m).trans (hRaw_props (parent m)).2.2.2.1,
    fun m => ⟨hSw_invol m, (hΩ_sub_raw m).trans (hRaw_props (parent m)).2.2.2.1, hΩ_swap m, hΩ_real m⟩,
    fun m => ⟨hChart_m m,
      fun p hp => ⟨(hRaw_props (parent m)).2.2.2.2.2.2.2.2.2.1 p (hΩ_sub_raw m hp),
        hJ7.1 (L p.1 p.2) (comp₀ (parent m) p)⟩,
      fun p hp => (hRaw_props (parent m)).2.2.2.2.2.2.2.2.2.2.1 p (hΩ_sub_raw m hp)⟩,
    fun m₁ m₂ => (hPair_all m₁ m₂).1, ?_, ?_, ?_⟩
  · -- B5 non-vacuous `W3` triple-overlap sky coverage!
    intro m₁ m₂ m₃ p ⟨⟨hp1, hp2⟩, hp3⟩ ab1 ab2 z t ht
    obtain ⟨ab1', ab2', z', hz1, hz2, hPP⟩ := s34b_p1p1_to_unit_disk ab1 ab2 z
    obtain ⟨j₁, hj₁⟩ := (hRaw_props (parent m₁)).2.2.2.2.2.2.2.2.2.2.2.2 p (hΩ_sub_raw m₁ hp1) ab1' ab2' z' hz1 hz2
    obtain ⟨j₂, hj₂⟩ := (hRaw_props (parent m₂)).2.2.2.2.2.2.2.2.2.2.2.2 p (hΩ_sub_raw m₂ hp2) ab1' ab2' z' hz1 hz2
    obtain ⟨j₃, hj₃⟩ := (hRaw_props (parent m₃)).2.2.2.2.2.2.2.2.2.2.2.2 p (hΩ_sub_raw m₃ hp3) ab1' ab2' z' hz1 hz2
    let i₁ := chartSwap₀ (parent (paramSwap m₁)) j₁
    let i₂ := chartSwap₀ (parent (paramSwap m₂)) j₂
    let i₃ := chartSwap₀ (parent (paramSwap m₃)) j₃
    have hCh1 := hChart_m m₁; have hCh2 := hChart_m m₂; have hCh3 := hChart_m m₃
    have hSw1j : chartSwap₀ (parent m₁) i₁ = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2j : chartSwap₀ (parent m₂) i₂ = j₂ := (hCh2.2.2.2.1 j₂).1
    have hSw3j : chartSwap₀ (parent m₃) i₃ = j₃ := (hCh3.2.2.2.1 j₃).1
    have h12 := (hPair_all m₁ m₂).2 p ⟨hp1, hp2⟩ ab1' ab2' z' hz1 hz2 j₁ j₂ hj₁ hj₂
    have h13 := (hPair_all m₁ m₃).2 p ⟨hp1, hp3⟩ ab1' ab2' z' hz1 hz2 j₁ j₃ hj₁ hj₃
    have h23 := (hPair_all m₂ m₃).2 p ⟨hp2, hp3⟩ ab1' ab2' z' hz1 hz2 j₂ j₃ hj₂ hj₃
    have hT1 := s34b_q0_atlasSame_inChart (R₀ (parent m₁) p) (hCh1.2.2.2.2.2.2.2.1 p hp1).1 hPP h12.1
    have hT2 := s34b_q0_atlasSame_inChart (R₀ (parent m₂) p) (hCh2.2.2.2.2.2.2.2.1 p hp2).1 hPP h12.2.1
    have hT3 := s34b_q0_atlasSame_inChart (R₀ (parent m₃) p) (hCh3.2.2.2.2.2.2.2.1 p hp3).1 hPP h13.2.1
    have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 hp1))
    have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hS1 := (((hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hT1.1).1
    have hS2 := (((hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₂ hT2.1).1
    have hS3 := (((hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₃ hT3.1).1
    have hS12 := s34b_atlas_trans hAO hS1 (s34b_atlas_symm hAO hS2)
    let q₁ := f1ContactToPhase (atlasCoord (R₀ (parent m₁) p).phiY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁) t
    have hq1_12 : q₁ ∈ W_gl m₁ m₂ i₁ i₂ := by have h := h12.2.2 t ht; rw [← hT1.2] at h; exact h
    have hq1_13 : q₁ ∈ W_gl m₁ m₃ i₁ i₃ := by have h := h13.2.2 t ht; rw [← hT1.2] at h; exact h
    have hq1_O3 : q₁ ∈ (O p.1 p.2).O3Op (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂) (ref₀ (parent m₃) j₃) := by
      obtain ⟨W0, hW0_nhds, _, hW0_spec⟩ := hOp.2.2.2.2.2.2.2.2.1
      have hMem := (hW0_spec 0 (mem_of_mem_nhds hW0_nhds) ab1 ab2 z t ht).2.2.1
        (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂) (ref₀ (parent m₃) j₃)
        (s34b_atlas_symm hAO hS1).1 (s34b_atlas_symm hAO hS2).1 (s34b_atlas_symm hAO hS3).1
      have e : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref₀ (parent m₁) j₁) =
          atlasCoord (R₀ (parent m₁) p).phiY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁ := (s34b_atlas_symm hAO hS1).2
      rw [e] at hMem; exact hMem
    have hSymp_23 : f1ContactSymplect ((O p.1 p.2).phiY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂))
        ((O p.1 p.2).cY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂)) q₁ ∈ W_gl m₂ m₃ i₂ i₃ := by
      have hSec : f1ContactSymplect ((O p.1 p.2).phiY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂))
          ((O p.1 p.2).cY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂)) q₁ ∈ f1ConicSector := by
        have hG12 := ((hPair_all m₁ m₂).1.1 i₁ i₂).2.2.2.2.2 p ⟨hp1, hp2⟩
        rw [hSw1j, hSw2j] at hG12
        exact ((hCh2.2.2.2.2.2.2.2.1 p hp2).1.2.2.2.2.1 j₂).1 ((hG12.2.2.2.1 hq1_12).1)
      have hEq : f1ContactSymplect ((O p.1 p.2).phiY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂))
          ((O p.1 p.2).cY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂)) q₁ =
          f1ContactToPhase (atlasCoord (R₀ (parent m₂) p).phiY ((R₀ (parent m₂) p).Q 0 ab1' ab2' z') j₂)
            (((O p.1 p.2).cY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂)
              (atlasCoord (R₀ (parent m₁) p).phiY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁))⁻¹ * t) := by
        dsimp only [f1ContactSymplect, q₁]
        have e : (O p.1 p.2).phiY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂)
            (atlasCoord (R₀ (parent m₁) p).phiY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁) =
            atlasCoord (R₀ (parent m₂) p).phiY ((R₀ (parent m₂) p).Q 0 ab1 ab2 z) j₂ := hS12.2
        rw [s34b_phaseToContact_contactToPhase _ ht, e, hT2.2]; rfl
      have hNe : ((O p.1 p.2).cY (ref₀ (parent m₁) j₁) (ref₀ (parent m₂) j₂)
          (atlasCoord (R₀ (parent m₁) p).phiY ((R₀ (parent m₁) p).Q 0 ab1 ab2 z) j₁))⁻¹ * t ≠ 0 := by
        rw [hEq] at hSec; exact hSec
      rw [hEq]; exact h23.2.2 _ hNe
    have hObar_O3 : opCompPhaseMap (conjOpTuple (R₀ (parent (paramSwap m₁)) (h4ConjParamV1 p)))
        (conjCalibratedAffineHom (J_aff₀ (parent (paramSwap m₁)) (h4ConjParamV1 p))) i₁ j₁ q₁ ∈
        (h4ConjParamOpV1 O p).O3Op (ref₀ (parent (paramSwap m₁)) i₁)
          (ref₀ (parent (paramSwap m₂)) i₂) (ref₀ (parent (paramSwap m₃)) i₃) := by
      have hCh1' := hChart_m (paramSwap m₁)
      have hpb1 : h4ConjParamV1 p ∈ Ω (paramSwap m₁) := by rw [hΩ_swap m₁, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp1
      have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
        hRefRig.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.1
      have hOpBar_src : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) := by
        have h := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p hp1)); rwa [hLam] at h
      have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₀ (parent (paramSwap m₁)) (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1; rwa [hLam] at h
      have hJorig_b : IsCalibratedAffineComparison (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
          (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2))) (J_aff_orig₀ (parent (paramSwap m₁)) (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.1.2.2.2.1 _ hpb1).1; simpa only [s34b_h4ConjParam_invol] using h
      have hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine (R₀ (parent (paramSwap m₁)) (h4ConjParamV1 p)))
          (conjCalibratedAffineTuple (opToCalibratedAffine (R₀ (parent m₁) p)))
          (J_aff₀ (parent (paramSwap m₁)) (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).2.2.2.2.2.2.2.2.2.2.1
        rw [hSw_invol m₁] at h; simp only [s34b_h4ConjParam_invol, s34b_opToCal_conj] at h; exact h
      have hG12 := ((hPair_all m₁ m₂).1.1 i₁ i₂).2.2.2.2.2 p ⟨hp1, hp2⟩
      have hG13 := ((hPair_all m₁ m₃).1.1 i₁ i₃).2.2.2.2.2 p ⟨hp1, hp3⟩
      rw [hSw1j] at hG12 hG13
      exact s34b_obar_sky_O3Op hCal hConjOp hJrevCoc hOp hOpBar_src
        (hCh1.2.2.2.2.2.2.2.1 p hp1).1 hR1b
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.1
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.2.2.2.2.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).2.2.2.2.2.2.2.1
        (hCh1.2.2.2.2.1.2.2.2.1 p hp1).1 hJorig_b (hCh1.2.2.2.2.1.2.2.2.1 p hp1).2.2.2.2.1
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.2.2.2.2.2.2.2.1 hJ1b ht hT1.1
        (hG12.2.1 hq1_12) (hG12.2.2.2.2.1 hq1_12) (hG13.2.2.2.2.1 hq1_13)
    exact ⟨i₁, i₂, i₃, by beta_reduce; rw [hSw1j]; exact hT1.1, by beta_reduce; rw [hSw2j]; exact hT2.1,
      by beta_reduce; rw [hSw3j]; exact hT3.1,
      ⟨⟨by beta_reduce; rwa [hSw1j], by beta_reduce; rwa [hSw1j]⟩, by beta_reduce; rwa [hSw1j, hSw2j, hSw3j]⟩,
      by beta_reduce; rwa [hSw1j, hSw2j], by beta_reduce; rwa [hSw1j]⟩
  · -- Triple-overlap associator cocycle on `W3` via `s3-4b1a` Clause (1)!
    intro m₁ m₂ m₃ i₁ i₂ i₃ _ _ _ _ _ _ _ _ _ p ⟨⟨hp1, hp2⟩, hp3⟩
    have hCh1 := hChart_m m₁; have hCh2 := hChart_m m₂; have hCh3 := hChart_m m₃
    have hCh1' := hChart_m (paramSwap m₁); have hCh2' := hChart_m (paramSwap m₂); have hCh3' := hChart_m (paramSwap m₃)
    have hpb1 : h4ConjParamV1 p ∈ Ω (paramSwap m₁) := by rw [hΩ_swap m₁, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp1
    have hpb2 : h4ConjParamV1 p ∈ Ω (paramSwap m₂) := by rw [hΩ_swap m₂, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp2
    have hpb3 : h4ConjParamV1 p ∈ Ω (paramSwap m₃) := by rw [hΩ_swap m₃, Set.mem_preimage, s34b_h4ConjParam_invol]; exact hp3
    have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 hp1))
    have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
      hRefRig.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.1
    have hOpBar_src : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) := by
      have h := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p hp1)); rwa [hLam] at h
    have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₀ (parent (paramSwap m₁)) (h4ConjParamV1 p)) := by
      have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1; rwa [hLam] at h
    have hR2b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₀ (parent (paramSwap m₂)) (h4ConjParamV1 p)) := by
      have h := (hCh2'.2.2.2.2.2.2.2.1 _ hpb2).1; rwa [hLam] at h
    have hR3b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₀ (parent (paramSwap m₃)) (h4ConjParamV1 p)) := by
      have h := (hCh3'.2.2.2.2.2.2.2.1 _ hpb3).1; rwa [hLam] at h
    have hG12 := (hPair_all m₁ m₂).1.1 i₁ i₂
    have hG23 := (hPair_all m₂ m₃).1.1 i₂ i₃
    have hG13 := (hPair_all m₁ m₃).1.1 i₁ i₃
    have hG12p := hG12.2.2.2.2.2 p ⟨hp1, hp2⟩
    have hG23p := hG23.2.2.2.2.2 p ⟨hp2, hp3⟩
    have hG13p := hG13.2.2.2.2.2 p ⟨hp1, hp3⟩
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
  · -- Common uniform Gevrey-1 bounds across all finite charts via `s3-4b1a` Clause (2)!
    exact hTriGev.2.1 Ω (fun m => U_sq₀ (parent m)) (fun m => ZOp₀ (parent m))
      (fun m j => ((hChart_m m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).2.1)

end ProjectiveTwistorEinsteinGerms.Cards

end
