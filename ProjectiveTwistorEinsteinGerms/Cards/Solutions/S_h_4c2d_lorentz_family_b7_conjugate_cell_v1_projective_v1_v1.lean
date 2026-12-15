module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4a2b2a (`S_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1_v1`)

Proves `T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1`:
1. Clause (1): B7 at `p₀` implies B7 at `p₀bar := h4ConjParamV1 p₀` via `IsCalibratedAffineComparison`
   sky preservation at `0`, `s3-4a2a` (`Obar_p₀.Φ (qbar₁) = qbar₂`), B8 on `R₂_bar`, conicity, and
   `s3-4a2a1` Clause (2) mutual-inverse phase maps.
2. Clause (2): Single paired local gluing cell `(Ω_c, W_z, U_u_c, U_sq_c, U_b_c, P_u_c, P_b_c)`
   around a B7-witnessed sky point `(p₀, ab1, ab2, z)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma s34c_conjVec_invol {d : ℕ} (v : Fin d → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => by simp [conjVec]

private lemma s34c_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  rcases p with ⟨x, e⟩
  exact Prod.ext (s34c_conjVec_invol x) (star_star e)

private lemma s34c_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (Complex.continuous_conj.comp continuous_snd)

private lemma s34c_conjPhase_cont :
    Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
  (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd))

private lemma s34c_f1ConjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) := hU.preimage s34c_conjPhase_cont

private lemma s34c_f1ConjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  change (conjVec q.1, conjVec (c • q.2)) ∈ U
  have h1 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => by simp [conjVec]
  rw [h1]; exact hU (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)

private lemma s34c_contactToPhase_scale (y : P9Pt) (c t : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, mul_assoc])

private lemma s34c_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34c_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34c_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, conjVec]

private lemma s34c_tube_eq {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s34c_opCompPhaseMap_hom {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  dsimp only [opCompPhaseMap]
  rw [s34c_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34c_contactToPhase_scale]

private lemma s34c_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
        simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
        simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s34c_h2ConicTube_eq (y : P9Pt) (r : ℝ) (q : F1PhasePt) :
    q ∈ h2ConicTube (p9ToH2Pt y) r ↔ q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y r := by
  simp only [h2ConicTube, f1ConicSector, Set.mem_ofPred_eq, Metric.mem_ball, s34c_p9ToH2_dist]

private lemma s34c_h2ConicTube_open (y : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y) r) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hC : ContinuousOn f1PhaseToContact {q : F1PhasePt | q.2 0 ≠ 0} := fun q hq =>
    continuousWithinAt_pi.mpr fun i => by
      fin_cases i
      · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
      · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
      · exact (((continuous_apply 1).comp continuous_snd).continuousWithinAt).div
          (((continuous_apply 0).comp continuous_snd).continuousWithinAt) hq
      · exact (((continuous_apply 2).comp continuous_snd).continuousWithinAt).div
          (((continuous_apply 0).comp continuous_snd).continuousWithinAt) hq
      · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt
  have hEq : h2ConicTube (p9ToH2Pt y) r = {q : F1PhasePt | q.2 0 ≠ 0} ∩ f1PhaseToContact ⁻¹' Metric.ball y r := by
    ext q; exact s34c_h2ConicTube_eq y r q
  rw [hEq]; exact hC.isOpen_inter_preimage h1 Metric.isOpen_ball

private lemma s34c_h2ConicTube_conic (y : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y) r) :=
  fun q hq c hc => by
    rw [s34c_h2ConicTube_eq] at hq ⊢
    exact ⟨mul_ne_zero hc hq.1, by rw [s34c_phaseToContact_smul q hc]; exact hq.2⟩

private lemma s34c_h2ConicTube_mono {y : P9Pt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    h2ConicTube (p9ToH2Pt y) r₁ ⊆ h2ConicTube (p9ToH2Pt y) r₂ := fun q hq => by
  rw [s34c_h2ConicTube_eq] at hq ⊢; exact ⟨hq.1, Metric.ball_subset_ball h hq.2⟩

private lemma s34c_contactToPhase_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 4
  · fin_cases i
    · exact continuous_const
    · exact continuous_const.mul (continuous_apply 2)
    · exact continuous_const.mul (continuous_apply 3)

private lemma s34c_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (hpq : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨hpq.2 ▸ hA.2.2.2.2.1 p.1 q.1 hpq.1, hpq.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1⟩

private lemma s34c_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h.1, h.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34c_atlasSame_conj {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p q : ι × P9Pt} (h : AtlasSame O φ p q) :
    AtlasSame (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
      (conjAtlasPt p) (conjAtlasPt q) :=
  ⟨by change conjVec (conjVec p.2) ∈ O p.1 q.1; rw [s34c_conjVec_invol]; exact h.1,
   by change conjVec (φ p.1 q.1 (conjVec (conjVec p.2))) = conjVec q.2; rw [s34c_conjVec_invol, h.2]⟩

private lemma s34c_atlasMapsTo_conj {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {φ1 : ι → ι → P9Pt → P9Pt}
    {O2 : κ → κ → Set P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p : ι × P9Pt} {q : κ × P9Pt}
    (h : AtlasMapsTo O1 φ1 O2 φ2 V f p q) :
    AtlasMapsTo (fun i j => conjVec ⁻¹' O1 i j) (fun i j y => conjVec (φ1 i j (conjVec y)))
      (fun i j => conjVec ⁻¹' O2 i j) (fun i j y => conjVec (φ2 i j (conjVec y)))
      (conjAtlasSets V) (fun r => conjAtlasPt (f (conjAtlasPt r)))
      (conjAtlasPt p) (conjAtlasPt q) := by
  rcases h with ⟨p₀, hp, hV, hf⟩
  refine ⟨conjAtlasPt p₀, s34c_atlasSame_conj hp, ?_, ?_⟩
  · change conjVec (conjVec p₀.2) ∈ V p₀.1; rwa [s34c_conjVec_invol]
  · have hEq : conjAtlasPt (conjAtlasPt p₀) = p₀ := Prod.ext rfl (s34c_conjVec_invol p₀.2)
    dsimp only; rw [hEq]; exact s34c_atlasSame_conj hf

private lemma s34c_conj_conj_OY {ι : Type} (T : IndependentOperatorTuple ι) :
    (fun i j => conjVec ⁻¹' (conjOpTuple T).OY i j) = T.OY := by
  funext i j; ext y; change conjVec (conjVec y) ∈ T.OY i j ↔ y ∈ T.OY i j; rw [s34c_conjVec_invol]

private lemma s34c_conj_conj_phiY {ι : Type} (T : IndependentOperatorTuple ι) :
    (fun i j y => conjVec ((conjOpTuple T).phiY i j (conjVec y))) = T.phiY := by
  funext i j y; change conjVec (conjVec (T.phiY i j (conjVec (conjVec y)))) = T.phiY i j y
  rw [s34c_conjVec_invol, s34c_conjVec_invol]

private lemma s34c_family_mono {k : ℕ} {m : ℤ} {U : Set F1PhasePt}
    {X₁ X₂ : Set (H1PassiveParameterV1 k)} {P : H1PassiveParameterV1 k → F1ZSym}
    (hX₂ : IsOpen X₂) (hSub : X₂ ⊆ X₁) (hP : f4FamilyIsAnalytic m X₁ U P) :
    f4FamilyIsAnalytic m X₂ U P :=
  ⟨⟨hX₂, hP.1.2.1, hP.1.2.2.1, fun p hp => hP.1.2.2.2.1 p (hSub hp),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono_left hSub), fun p hp => (hP.1.2.2.2.2 r).2 p (hSub hp)⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hSub) hKc hKs⟩

set_option maxHeartbeats 1200000 in
private lemma s34c_point_to_bar
    (hJFac : T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1)
    (hLocGl : T_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)) (ρ₁ ρ₁_bar ρ₂ ρ₂_bar : ℝ)
    (n₁ n₂ : ℕ)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ chartSwap₁_bar : Fin n₁ → Fin n₁)
    (chartSwap₂ chartSwap₂_bar : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂))
    (h_to₁ h_to₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₁))
    (h_from₁ h_from₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) ι)
    (h_to₂ h_to₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₂))
    (h_from₂ h_from₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) ι)
    (J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff₁ J_aff₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂ J_aff₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂))
    (U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar : Fin n₁ → Set F1PhasePt)
    (U_ov₁ U_ov₁_bar : Fin n₁ → Fin n₁ → Set F1PhasePt)
    (U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar : Fin n₂ → Set F1PhasePt)
    (U_ov₂ U_ov₂_bar : Fin n₂ → Fin n₂ → Set F1PhasePt)
    (JOp₁ JOp₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym)
    (TOp₁ TOp₁_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₁ → F1ZSym)
    (ZOp₁ ZOp₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1ZSym)
    (jMod₁ jMod₁_bar : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (comp₁ comp₁_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₁) (Fin n₁))
    (JOp₂ JOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (TOp₂ TOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → Fin n₂ → F1ZSym)
    (ZOp₂ ZOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym)
    (jMod₂ jMod₂_bar : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (comp₂ comp₂_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₂) (Fin n₂))
    (V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar : Fin n₁ → Set H3ModQ)
    (q0₁ q0₁_bar : Fin n₁ → ℂ × ℂ) (rZ₁ rTh₁ rZ₁_bar rTh₁_bar : ℝ)
    (phi_st₁ phi_st₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1PhasePt → F1PhasePt)
    (straight₁ straight₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym)
    (iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar : Fin n₂ → Set H3ModQ)
    (q0₂ q0₂_bar : Fin n₂ → ℂ × ℂ) (rZ₂ rTh₂ rZ₂_bar rTh₂_bar : ℝ)
    (phi_st₂ phi_st₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1PhasePt → F1PhasePt)
    (straight₂ straight₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (hCh1 : IsRootedOpRealFamilyChartV1Projective F f₁ Ω₁ ρ₁ n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
      h_to₁ h_to₁_bar h_from₁ J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ JOp₁ JOp₁_bar TOp₁ ZOp₁ ZOp₁_bar
      jMod₁ jMod₁_bar comp₁ V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ q0₁ rZ₁ rTh₁
      phi_st₁ straight₁ iso₁ isoInv₁ isoInv₁_bar τ_J₁ τ_J₁_bar)
    (hCh1b : IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ω₁) ρ₁_bar n₁ ref₁_bar ref₁ chartSwap₁_bar chartSwap₁ R₁_bar R₁
      h_to₁_bar h_to₁ h_from₁_bar J_aff_orig₁_bar J_aff_orig₁ J_aff₁_bar J_aff₁
      U_tgt₁_bar U_tgt₁ U_sq₁_bar U_sq₁ U_ov₁_bar JOp₁_bar JOp₁ TOp₁_bar ZOp₁_bar ZOp₁
      jMod₁_bar jMod₁ comp₁_bar V_mod₁_bar V_mod₁ V_mid₁_bar V_mid₁ V_sq₁_bar q0₁_bar
      rZ₁_bar rTh₁_bar phi_st₁_bar straight₁_bar iso₁_bar isoInv₁_bar isoInv₁ τ_J₁_bar τ_J₁)
    (hCh2 : IsRootedOpRealFamilyChartV1Projective F f₁ Ω₂ ρ₂ n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar R₂ R₂_bar
      h_to₂ h_to₂_bar h_from₂ J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
      U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ JOp₂ JOp₂_bar TOp₂ ZOp₂ ZOp₂_bar
      jMod₂ jMod₂_bar comp₂ V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ q0₂ rZ₂ rTh₂
      phi_st₂ straight₂ iso₂ isoInv₂ isoInv₂_bar τ_J₂ τ_J₂_bar)
    (hCh2b : IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ω₂) ρ₂_bar n₂ ref₂_bar ref₂ chartSwap₂_bar chartSwap₂ R₂_bar R₂
      h_to₂_bar h_to₂ h_from₂_bar J_aff_orig₂_bar J_aff_orig₂ J_aff₂_bar J_aff₂
      U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar JOp₂_bar JOp₂ TOp₂_bar ZOp₂_bar ZOp₂
      jMod₂_bar jMod₂ comp₂_bar V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar q0₂_bar
      rZ₂_bar rTh₂_bar phi_st₂_bar straight₂_bar iso₂_bar isoInv₂_bar isoInv₂ τ_J₂_bar τ_J₂)
    (hB8_1 : ∀ p ∈ Ω₁, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₁) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref₁ j, y) →
      y ∈ (R₁ p).UY j → AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1' ab2' z') j)
    (hB8_2 : ∀ p ∈ Ω₂, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₂) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref₂ j, y) →
      y ∈ (R₂ p).UY j → AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1' ab2' z') j)
    (hB8_2b : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω₂, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₂) (y : P9Pt),
      AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (ref₂_bar j, y) →
      y ∈ (R₂_bar pb).UY j → AtlasInChart (R₂_bar pb).OY ((R₂_bar pb).Q 0 ab1' ab2' z') j)
    {p₀ : H1PassiveParameterV1 k} (hp₀ : p₀ ∈ Ω₁ ∩ Ω₂)
    {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ} {j₁ : Fin n₁} {j₂ : Fin n₂} {β₁ β₂ : β}
    (hMaps : AtlasMapsTo (R₁_bar (h4ConjParamV1 p₀)).OY (R₁_bar (h4ConjParamV1 p₀)).phiY
      (conjOpTuple (R₁ p₀)).OY (conjOpTuple (R₁ p₀)).phiY
      (J_aff₁_bar (h4ConjParamV1 p₀)).Vsrc (J_aff₁_bar (h4ConjParamV1 p₀)).f
      ((R₁_bar (h4ConjParamV1 p₀)).Q 0 ab1' ab2' z') (conjAtlasPt ((R₁ p₀).Q 0 ab1 ab2 z)))
    (hIn1 : AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁)
    (hIn2 : AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂)
    (hq1 : f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1 ∈ U_sq₁ j₁)
    (hq2 : f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1 ∈ U_sq₂ j₂)
    (hqb1 : opCompPhaseMap (conjOpTuple (R₁_bar (h4ConjParamV1 p₀)))
        (conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p₀))) (chartSwap₁_bar j₁) j₁
        (f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1) ∈
      f1ConjPhaseSet (U_sq₁_bar (chartSwap₁_bar j₁) ∩ U_tgt₁_bar j₁))
    (hqb2 : opCompPhaseMap (conjOpTuple (R₂_bar (h4ConjParamV1 p₀)))
        (conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p₀))) (chartSwap₂_bar j₂) j₂
        (f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1) ∈
      f1ConjPhaseSet (U_sq₂_bar (chartSwap₂_bar j₂) ∩ U_tgt₂_bar j₂))
    (hβ1i : (F.base.opParent β₁).i = ref₁ j₁) (hβ1j : (F.base.opParent β₁).j = ref₂ j₂)
    (hβ1p : p₀ ∈ (F.base.opParent β₁).param)
    (hβ1Ui : f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1 ∈ (F.base.opParent β₁).U_i)
    (hβ1Uj : f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1 ∈ (F.base.opParent β₁).U_j)
    (hβ2i : (F.base.opParent β₂).i = ref₁_bar (chartSwap₁_bar j₁))
    (hβ2j : (F.base.opParent β₂).j = ref₂_bar (chartSwap₂_bar j₂))
    (hβ2p : h4ConjParamV1 p₀ ∈ (F.base.opParent β₂).param)
    (hβ2Ui : (conjVec (opCompPhaseMap (conjOpTuple (R₁_bar (h4ConjParamV1 p₀)))
        (conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p₀))) (chartSwap₁_bar j₁) j₁
        (f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1)).1,
      conjVec (opCompPhaseMap (conjOpTuple (R₁_bar (h4ConjParamV1 p₀)))
        (conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p₀))) (chartSwap₁_bar j₁) j₁
        (f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1)).2) ∈ (F.base.opParent β₂).U_i)
    (hβ2Uj : (conjVec (opCompPhaseMap (conjOpTuple (R₂_bar (h4ConjParamV1 p₀)))
        (conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p₀))) (chartSwap₂_bar j₂) j₂
        (f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1)).1,
      conjVec (opCompPhaseMap (conjOpTuple (R₂_bar (h4ConjParamV1 p₀)))
        (conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p₀))) (chartSwap₂_bar j₂) j₂
        (f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1)).2) ∈ (F.base.opParent β₂).U_j) :
    let p₀bar := h4ConjParamV1 p₀
    let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
    let q₁ := f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
    let qbar₁ := opCompPhaseMap (conjOpTuple (R₁_bar p₀bar)) (conjCalibratedAffineHom (J_aff₁_bar p₀bar)) i₁ j₁ q₁
    let r₁ := f1ContactToPhase (atlasCoord (R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁) 1
    let r₂ := f1ContactToPhase (atlasCoord (R₂_bar p₀bar).phiY ((R₂_bar p₀bar).Q 0 ab1' ab2' z') i₂) 1
    let rbar₁ := opCompPhaseMap (conjOpTuple (R₁ p₀)) (conjCalibratedAffineHom (J_aff₁ p₀)) j₁ i₁ r₁
    let rbar₂ := opCompPhaseMap (conjOpTuple (R₂ p₀)) (conjCalibratedAffineHom (J_aff₂ p₀)) j₂ i₂ r₂
    AtlasInChart (R₁_bar p₀bar).OY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁ ∧
    AtlasInChart (R₂_bar p₀bar).OY ((R₂_bar p₀bar).Q 0 ab1' ab2' z') i₂ ∧
    atlasCoord (R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁ = conjVec (f1PhaseToContact qbar₁) ∧
    r₁ ∈ U_sq₁_bar i₁ ∧ r₂ ∈ U_sq₂_bar i₂ ∧
    rbar₁ ∈ f1ConjPhaseSet (U_sq₁ j₁ ∩ U_tgt₁ i₁) ∧
    rbar₂ ∈ f1ConjPhaseSet (U_sq₂ j₂ ∩ U_tgt₂ i₂) ∧
    r₁ ∈ (F.base.opParent β₂).U_i ∧ r₂ ∈ (F.base.opParent β₂).U_j ∧
    (conjVec rbar₁.1, conjVec rbar₁.2) ∈ (F.base.opParent β₁).U_i ∧
    (conjVec rbar₂.1, conjVec rbar₂.2) ∈ (F.base.opParent β₁).U_j := by
  intro p₀bar i₁ i₂ q₁ qbar₁ r₁ r₂ rbar₁ rbar₂
  have hSw1 : chartSwap₁ i₁ = j₁ := (hCh1.2.2.2.1 j₁).1
  have hSw2 : chartSwap₂ i₂ = j₂ := (hCh2.2.2.2.1 j₂).1
  have hp₀b : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω₁ ∧ p₀bar ∈ h4ConjParamV1 ⁻¹' Ω₂ :=
    ⟨by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω₁; rw [s34c_h4ConjParam_invol]; exact hp₀.1,
     by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω₂; rw [s34c_h4ConjParam_invol]; exact hp₀.2⟩
  have hCh1_0 := hCh1.2.2.2.2.2.2.2.1 p₀ hp₀.1
  have hCh2_0 := hCh2.2.2.2.2.2.2.2.1 p₀ hp₀.2
  have hCh1b_0 := hCh1b.2.2.2.2.2.2.2.1 p₀bar hp₀b.1
  have hCh2b_0 := hCh2b.2.2.2.2.2.2.2.1 p₀bar hp₀b.2
  have hUtgt1 := hCh1.2.2.2.2.2.2.2.2.1 i₁; have hUsq1 := hCh1.2.2.2.2.2.2.2.2.2.1 j₁
  have hUsq1b := hCh1b.2.2.2.2.2.2.2.2.2.1 i₁
  have hUtgt2 := hCh2.2.2.2.2.2.2.2.2.1 i₂; have hUsq2 := hCh2.2.2.2.2.2.2.2.2.2.1 j₂
  have hUtgt2b := hCh2b.2.2.2.2.2.2.2.2.1 j₂; have hUsq2b := hCh2b.2.2.2.2.2.2.2.2.2.1 i₂
  let q₂ := f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
  let qbar₂ := opCompPhaseMap (conjOpTuple (R₂_bar p₀bar)) (conjCalibratedAffineHom (J_aff₂_bar p₀bar)) i₂ j₂ q₂
  let Rbar₁ := conjOpTuple (R₁_bar p₀bar)
  let J_rev₁ := conjCalibratedAffineHom (J_aff₁_bar p₀bar)
  -- Local gluing at `(p₀, i₁, i₂, ab1, ab2, z)` yields `Obar_p₀.Φ (qbar₁) = qbar₂`!
  obtain ⟨Ω_loc, r_loc, _, _, hp₀_loc, _, hr_loc, _, _, _, _, _, hLoc_p⟩ :=
    hLocGl F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
      chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
      h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
      J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
      JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
      JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
      V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
      phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
      V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
      phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
      p₀ i₁ i₂ ab1 ab2 z β₁ β₂ hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hp₀
      (hSw1.symm ▸ hIn1) (hSw2.symm ▸ hIn2) (hSw1.symm ▸ hq1) (hSw2.symm ▸ hq2)
      (hSw1.symm ▸ hqb1) (hSw2.symm ▸ hqb2)
      (hSw1.symm ▸ hβ1i) (hSw2.symm ▸ hβ1j) hβ1p (hSw1.symm ▸ hβ1Ui)
      hβ2i hβ2j hβ2p (hSw1.symm ▸ hβ2Ui)
  have hLoc0 := hLoc_p p₀ hp₀_loc
  have hq1_loc : q₁ ∈ h2ConicTube (p9ToH2Pt (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) (chartSwap₁ i₁))) r_loc := by
    rw [s34c_h2ConicTube_eq, hSw1]
    exact ⟨one_ne_zero, by rw [s34c_phaseToContact_contactToPhase _ one_ne_zero]; exact Metric.mem_ball_self hr_loc⟩
  have hPhEq := hLoc0.2.2.2.2.1 q₁ hq1_loc
  have hDtgt1 := hUtgt1.2.2.2 p₀ hp₀.1 (hUsq1.2.2.2.1 hq1)
  rw [hSw1] at hDtgt1
  have hqb1_sec : qbar₁.2 0 ≠ 0 := by
    have h := hUsq1b.2.2.1 hqb1.1; change (conjVec qbar₁.2) 0 ≠ 0 at h; simpa [conjVec] using h
  have hqb2_sec : qbar₂.2 0 ≠ 0 := by
    have h := hUsq2b.2.2.1 hqb2.1; change (conjVec qbar₂.2) 0 ≠ 0 at h; simpa [conjVec] using h
  have hA_R1 : IsHoloAtlas 5 (R₁ p₀).UY (R₁ p₀).OY (R₁ p₀).phiY := hCh1_0.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hA_Rbar1 : IsHoloAtlas 5 Rbar₁.UY Rbar₁.OY Rbar₁.phiY := hCh1_0.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hMaps_rev : AtlasMapsTo Rbar₁.OY Rbar₁.phiY (R₁ p₀).OY (R₁ p₀).phiY J_rev₁.Vsrc J_rev₁.f
      (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) ((R₁ p₀).Q 0 ab1 ab2 z) := by
    have h1 := s34c_atlasMapsTo_conj hMaps
    have hEq2 : conjAtlasPt (conjAtlasPt ((R₁ p₀).Q 0 ab1 ab2 z)) = (R₁ p₀).Q 0 ab1 ab2 z :=
      Prod.ext rfl (s34c_conjVec_invol _)
    rw [hEq2, s34c_conj_conj_OY, s34c_conj_conj_phiY] at h1
    exact h1
  have hMaps_inv : AtlasMapsTo (R₁ p₀).OY (R₁ p₀).phiY Rbar₁.OY Rbar₁.phiY J_rev₁.Vtgt J_rev₁.fInv
      ((R₁ p₀).Q 0 ab1 ab2 z) (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) :=
    hCh1_0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 _ _ hMaps_rev
  rcases hMaps_inv with ⟨p1, hp1_same, hp1_vtgt, hp1_img⟩
  have hY1_vtgt : atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ ∈ J_rev₁.Vtgt j₁ := by
    have h := hDtgt1.2.1; rwa [s34c_phaseToContact_contactToPhase _ one_ne_zero] at h
  have hSame_fInv : AtlasSame Rbar₁.OY Rbar₁.phiY
      (J_rev₁.fInv (j₁, atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁))
      (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) :=
    s34c_atlas_trans hA_Rbar1
      (hCh1_0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1.1 _ _ hY1_vtgt hp1_vtgt
        (s34c_atlas_trans hA_R1 (s34c_atlas_symm hA_R1 ⟨hIn1, rfl⟩) hp1_same)) hp1_img
  have hfInv_in : AtlasInChart Rbar₁.OY (J_rev₁.fInv (j₁, atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁)) i₁ := by
    have h := hDtgt1.2.2.1; rwa [s34c_phaseToContact_contactToPhase _ one_ne_zero] at h
  have hYbar1_eq : atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁)) i₁ =
      f1PhaseToContact qbar₁ := by
    dsimp only [qbar₁, opCompPhaseMap]
    rw [s34c_phaseToContact_contactToPhase _ one_ne_zero]
    exact (s34c_phaseToContact_contactToPhase _ (by
      have := hqb1_sec; dsimp only [qbar₁, opCompPhaseMap] at this
      rwa [s34c_phaseToContact_contactToPhase _ one_ne_zero] at this)).symm
  have hSame_bar1_conj : AtlasSame Rbar₁.OY Rbar₁.phiY
      (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) (i₁, f1PhaseToContact qbar₁) :=
    s34c_atlas_trans hA_Rbar1 (s34c_atlas_symm hA_Rbar1 hSame_fInv) ⟨hfInv_in, hYbar1_eq⟩
  have hIn1b : AtlasInChart (R₁_bar p₀bar).OY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁ := by
    have h := hSame_bar1_conj.1
    change conjVec (conjVec ((R₁_bar p₀bar).Q 0 ab1' ab2' z').2) ∈ (R₁_bar p₀bar).OY ((R₁_bar p₀bar).Q 0 ab1' ab2' z').1 i₁ at h
    rwa [s34c_conjVec_invol] at h
  have hCoord1b : atlasCoord (R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁ =
      conjVec (f1PhaseToContact qbar₁) := by
    have h := congrArg conjVec hSame_bar1_conj.2
    change conjVec (conjVec ((R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1' ab2' z').1 i₁
      (conjVec (conjVec ((R₁_bar p₀bar).Q 0 ab1' ab2' z').2)))) = conjVec (f1PhaseToContact qbar₁) at h
    rwa [s34c_conjVec_invol, s34c_conjVec_invol] at h
  have hA_O0 : IsHoloAtlas 5 (O p₀.1 p₀.2).UY (O p₀.1 p₀.2).OY (O p₀.1 p₀.2).phiY :=
    (F.base.fibre p₀ (F.param_subset (hCh1.2.1 hp₀.1))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hO0_phi : (O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂) (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) =
      atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ := by
    have hS1 := ((hCh1_0.2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hIn1).1
    have hS2 := ((hCh2_0.2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₂ hIn2).1
    exact (s34c_atlas_trans hA_O0 hS1 (s34c_atlas_symm hA_O0 hS2)).2
  have hObar_phi : (h4ConjParamOpV1 O p₀).phiY (ref₁_bar i₁) (ref₂_bar i₂) (f1PhaseToContact qbar₁) =
      f1PhaseToContact qbar₂ ∧ f1PhaseToContact qbar₁ ∈ (h4ConjParamOpV1 O p₀).OY (ref₁_bar i₁) (ref₂_bar i₂) := by
    have hInObar : qbar₁ ∈ (h4ConjParamOpV1 O p₀).OOp (ref₁_bar i₁) (ref₂_bar i₂) := by
      have h := hLoc0.2.2.2.1 hq1_loc; rwa [hSw1] at h
    have hOb := F.base.fibre p₀bar (F.param_subset (hCh1b.2.1 hp₀b.1))
    have hInOY : f1PhaseToContact qbar₁ ∈ (h4ConjParamOpV1 O p₀).OY (ref₁_bar i₁) (ref₂_bar i₂) := by
      have hMem := (hOb.2.2.2.2.2.1 (ref₁_bar i₁) (ref₂_bar i₂)).1
        (show (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (O p₀bar.1 p₀bar.2).OOp (ref₁_bar i₁) (ref₂_bar i₂) from hInObar)
      change conjVec (f1PhaseToContact qbar₁) ∈ (O p₀bar.1 p₀bar.2).OY (ref₁_bar i₁) (ref₂_bar i₂)
      rwa [← s34c_phaseToContact_conj]
    have hConEq := congrArg f1PhaseToContact hPhEq
    have hL_sec : (f1ContactSymplect ((h4ConjParamOpV1 O p₀).phiY (ref₁_bar i₁) (ref₂_bar i₂))
        ((h4ConjParamOpV1 O p₀).cY (ref₁_bar i₁) (ref₂_bar i₂)) qbar₁).2 0 ≠ 0 := by
      have hM := (hOb.2.2.2.2.1 (ref₂_bar i₂)).1 ((hOb.1.2.1 (ref₂_bar i₂) (ref₁_bar i₁)).2.2
        ((hOb.2.2.2.2.2.1 (ref₁_bar i₁) (ref₂_bar i₂)).2
          (show (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (O p₀bar.1 p₀bar.2).OOp (ref₁_bar i₁) (ref₂_bar i₂) from hInObar)))
      dsimp only [f1ContactSymplect, h4ConjParamOpV1, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine] at hM ⊢
      rw [s34c_phaseToContact_conj] at hM
      have hC : (star ((O p₀bar.1 p₀bar.2).cY (ref₁_bar i₁) (ref₂_bar i₂) (conjVec (f1PhaseToContact qbar₁))))⁻¹ * qbar₁.2 0 =
          star (((O p₀bar.1 p₀bar.2).cY (ref₁_bar i₁) (ref₂_bar i₂) (conjVec (f1PhaseToContact qbar₁)))⁻¹ * (conjVec qbar₁.2) 0) := by
        simp [conjVec]
      change (star _)⁻¹ * qbar₁.2 0 ≠ 0; rw [hC]; exact star_ne_zero.mpr hM
    have hL_c : f1PhaseToContact (f1ContactSymplect ((h4ConjParamOpV1 O p₀).phiY (ref₁_bar i₁) (ref₂_bar i₂))
        ((h4ConjParamOpV1 O p₀).cY (ref₁_bar i₁) (ref₂_bar i₂)) qbar₁) =
        (h4ConjParamOpV1 O p₀).phiY (ref₁_bar i₁) (ref₂_bar i₂) (f1PhaseToContact qbar₁) :=
      s34c_phaseToContact_contactToPhase _ hL_sec
    have hR_in_sq : f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂)) ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁ ∈ U_sq₂ j₂ := by
      have h := hLoc0.2.2.1 hq1_loc; rwa [hSw1, hSw2] at h
    have hR_sec : (f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂)) ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁).2 0 ≠ 0 :=
      hUsq2.2.2.1 hR_in_sq
    have hR_y2 : f1PhaseToContact (f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂))
        ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁) = atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ := by
      have h1 : f1PhaseToContact q₁ = atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ :=
        s34c_phaseToContact_contactToPhase _ one_ne_zero
      have h2 : f1PhaseToContact (f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂))
          ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁) =
          (O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂) (f1PhaseToContact q₁) :=
        s34c_phaseToContact_contactToPhase _ hR_sec
      rw [h2, h1, hO0_phi]
    have hR_c : f1PhaseToContact (opCompPhaseMap (conjOpTuple (R₂_bar p₀bar))
        (conjCalibratedAffineHom (J_aff₂_bar p₀bar)) i₂ j₂
        (f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂)) ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁)) =
        f1PhaseToContact qbar₂ := by
      have hSc : f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂)) ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁ =
          (q₂.1, (f1ContactSymplect ((O p₀.1 p₀.2).phiY (ref₁ j₁) (ref₂ j₂)) ((O p₀.1 p₀.2).cY (ref₁ j₁) (ref₂ j₂)) q₁).2 0 • q₂.2) := by
        have ht := (s34c_tube_eq hR_sec).symm; rwa [hR_y2] at ht
      rw [hSc, s34c_opCompPhaseMap_hom _ _ _ _ _ hR_sec, s34c_phaseToContact_smul _ hR_sec]
    rw [hSw1, hSw2] at hConEq
    exact ⟨hL_c.symm.trans (hConEq.trans hR_c), hInOY⟩
  have hOb_phi : conjVec (f1PhaseToContact qbar₁) ∈ (O p₀bar.1 p₀bar.2).OY (ref₁_bar i₁) (ref₂_bar i₂) ∧
      (O p₀bar.1 p₀bar.2).phiY (ref₁_bar i₁) (ref₂_bar i₂) (conjVec (f1PhaseToContact qbar₁)) =
        conjVec (f1PhaseToContact qbar₂) := by
    refine ⟨hObar_phi.2, ?_⟩
    have h := congrArg conjVec hObar_phi.1
    change conjVec (conjVec ((O p₀bar.1 p₀bar.2).phiY (ref₁_bar i₁) (ref₂_bar i₂) (conjVec (f1PhaseToContact qbar₁)))) = _ at h
    rwa [s34c_conjVec_invol] at h
  have hA_Ob : IsHoloAtlas 5 (O p₀bar.1 p₀bar.2).UY (O p₀bar.1 p₀bar.2).OY (O p₀bar.1 p₀bar.2).phiY :=
    (F.base.fibre p₀bar (F.param_subset (hCh1b.2.1 hp₀b.1))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSame_O2b : AtlasSame (O p₀bar.1 p₀bar.2).OY (O p₀bar.1 p₀bar.2).phiY
      ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z') (ref₂_bar i₂, conjVec (f1PhaseToContact qbar₂)) := by
    have hS1 := ((hCh1b_0.2.2.1.2.2.2.2.1.self_of_nhds ab1' ab2' z').2 i₁ hIn1b).1
    rw [hCoord1b] at hS1
    exact s34c_atlas_trans hA_Ob (s34c_atlas_symm hA_Ob hS1) ⟨hOb_phi.1, hOb_phi.2⟩
  have hY2b_in_UY : conjVec (f1PhaseToContact qbar₂) ∈ (R₂_bar p₀bar).UY i₂ := by
    have hU := (hCh2b_0.1.2.2.2.2.1 i₂).2 (hUtgt2b.2.2.2 p₀bar hp₀b.2 hqb2.2).1
    change f1PhaseToContact (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (R₂_bar p₀bar).UY i₂ at hU
    rwa [s34c_phaseToContact_conj] at hU
  have hIn2b : AtlasInChart (R₂_bar p₀bar).OY ((R₂_bar p₀bar).Q 0 ab1' ab2' z') i₂ :=
    hB8_2b p₀bar hp₀b.2 ab1' ab2' z' i₂ _ hSame_O2b hY2b_in_UY
  have hCoord2b : atlasCoord (R₂_bar p₀bar).phiY ((R₂_bar p₀bar).Q 0 ab1' ab2' z') i₂ =
      conjVec (f1PhaseToContact qbar₂) := by
    have hS2 := ((hCh2b_0.2.2.1.2.2.2.2.1.self_of_nhds ab1' ab2' z').2 i₂ hIn2b).1
    have hEq := s34c_atlas_trans hA_Ob hS2 hSame_O2b
    have hId := (hA_Ob.2.2.1 (ref₂_bar i₂)).2 _ ((hA_Ob.2.1 _ _).2 hEq.1)
    exact hId.symm.trans hEq.2
  have hr1_eq : r₁ = ((conjVec qbar₁.1, conjVec qbar₁.2).1,
      ((conjVec qbar₁.2) 0)⁻¹ • (conjVec qbar₁.1, conjVec qbar₁.2).2) := by
    have hs : (conjVec qbar₁.2) 0 ≠ 0 := by simpa [conjVec] using hqb1_sec
    have ht := s34c_tube_eq (q := (conjVec qbar₁.1, conjVec qbar₁.2)) hs
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg (fun v : Fin 3 → ℂ => ((conjVec qbar₁.2) 0)⁻¹ • v) (congrArg Prod.snd ht)
    dsimp only at h1 h2; rw [smul_smul, inv_mul_cancel₀ hs, one_smul] at h2
    dsimp only [r₁]; rw [hCoord1b, ← s34c_phaseToContact_conj]
    exact Prod.ext h1 h2
  have hr2_eq : r₂ = ((conjVec qbar₂.1, conjVec qbar₂.2).1,
      ((conjVec qbar₂.2) 0)⁻¹ • (conjVec qbar₂.1, conjVec qbar₂.2).2) := by
    have hs : (conjVec qbar₂.2) 0 ≠ 0 := by simpa [conjVec] using hqb2_sec
    have ht := s34c_tube_eq (q := (conjVec qbar₂.1, conjVec qbar₂.2)) hs
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg (fun v : Fin 3 → ℂ => ((conjVec qbar₂.2) 0)⁻¹ • v) (congrArg Prod.snd ht)
    dsimp only at h1 h2; rw [smul_smul, inv_mul_cancel₀ hs, one_smul] at h2
    dsimp only [r₂]; rw [hCoord2b, ← s34c_phaseToContact_conj]
    exact Prod.ext h1 h2
  have hc1_ne : ((conjVec qbar₁.2) 0)⁻¹ ≠ 0 := inv_ne_zero (by simpa [conjVec] using hqb1_sec)
  have hc2_ne : ((conjVec qbar₂.2) 0)⁻¹ ≠ 0 := inv_ne_zero (by simpa [conjVec] using hqb2_sec)
  obtain ⟨Ωf1, rf1, _, _, _, hp₀_f1, _, hrf1, _, _, _, _, _, hTube1, _, _, _, hInv1, _, _⟩ :=
    hJFac.2 F f₁ Ω₁ ρ₁ ρ₁_bar n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
      h_to₁ h_to₁_bar h_from₁ h_from₁_bar J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar
      jMod₁ jMod₁_bar comp₁ comp₁_bar V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar
      q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar phi_st₁ phi_st₁_bar straight₁ straight₁_bar
      iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar p₀ i₁ q₁ hCh1 hCh1b hp₀.1
      (hSw1.symm ▸ hq1) (hSw1.symm ▸ hqb1)
  have hInv1_q1 := hInv1 p₀ hp₀_f1 q₁ (hTube1 (by rw [s34c_h2ConicTube_eq]; exact ⟨one_ne_zero, Metric.mem_ball_self hrf1⟩))
  obtain ⟨Ωf2, rf2, _, _, _, hp₀_f2, _, hrf2, _, _, _, _, _, hTube2, _, _, _, hInv2, _, _⟩ :=
    hJFac.2 F f₁ Ω₂ ρ₂ ρ₂_bar n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar R₂ R₂_bar
      h_to₂ h_to₂_bar h_from₂ h_from₂_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
      U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar
      jMod₂ jMod₂_bar comp₂ comp₂_bar V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar
      q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar phi_st₂ phi_st₂_bar straight₂ straight₂_bar
      iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar p₀ i₂ q₂ hCh2 hCh2b hp₀.2
      (hSw2.symm ▸ hq2) (hSw2.symm ▸ hqb2)
  have hInv2_q2 := hInv2 p₀ hp₀_f2 q₂ (hTube2 (by rw [s34c_h2ConicTube_eq]; exact ⟨one_ne_zero, Metric.mem_ball_self hrf2⟩))
  have hrbar1_eq : (conjVec rbar₁.1, conjVec rbar₁.2) = (q₁.1, star ((conjVec qbar₁.2) 0)⁻¹ • q₁.2) := by
    dsimp only [rbar₁]; rw [hr1_eq, s34c_opCompPhaseMap_hom _ _ _ _ _ hc1_ne]
    have hS : conjVec (((conjVec qbar₁.2) 0)⁻¹ • (opCompPhaseMap (conjOpTuple (R₁ p₀)) (conjCalibratedAffineHom (J_aff₁ p₀)) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).2) =
        star ((conjVec qbar₁.2) 0)⁻¹ • conjVec (opCompPhaseMap (conjOpTuple (R₁ p₀)) (conjCalibratedAffineHom (J_aff₁ p₀)) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).2 :=
      funext fun l => by simp [conjVec]
    rw [hS]
    have hInv1' : (conjVec (opCompPhaseMap (conjOpTuple (R₁ p₀)) (conjCalibratedAffineHom (J_aff₁ p₀)) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).1,
        conjVec (opCompPhaseMap (conjOpTuple (R₁ p₀)) (conjCalibratedAffineHom (J_aff₁ p₀)) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).2) = q₁ := by
      simpa only [s34c_h4ConjParam_invol, hSw1] using hInv1_q1
    have h1 := congrArg Prod.fst hInv1'
    have h2 := congrArg (star ((conjVec qbar₁.2) 0)⁻¹ • ·) (congrArg Prod.snd hInv1')
    exact Prod.ext h1 h2
  have hrbar2_eq : (conjVec rbar₂.1, conjVec rbar₂.2) = (q₂.1, star ((conjVec qbar₂.2) 0)⁻¹ • q₂.2) := by
    dsimp only [rbar₂]; rw [hr2_eq, s34c_opCompPhaseMap_hom _ _ _ _ _ hc2_ne]
    have hS : conjVec (((conjVec qbar₂.2) 0)⁻¹ • (opCompPhaseMap (conjOpTuple (R₂ p₀)) (conjCalibratedAffineHom (J_aff₂ p₀)) j₂ i₂ (conjVec qbar₂.1, conjVec qbar₂.2)).2) =
        star ((conjVec qbar₂.2) 0)⁻¹ • conjVec (opCompPhaseMap (conjOpTuple (R₂ p₀)) (conjCalibratedAffineHom (J_aff₂ p₀)) j₂ i₂ (conjVec qbar₂.1, conjVec qbar₂.2)).2 :=
      funext fun l => by simp [conjVec]
    rw [hS]
    have hInv2' : (conjVec (opCompPhaseMap (conjOpTuple (R₂ p₀)) (conjCalibratedAffineHom (J_aff₂ p₀)) j₂ i₂ (conjVec qbar₂.1, conjVec qbar₂.2)).1,
        conjVec (opCompPhaseMap (conjOpTuple (R₂ p₀)) (conjCalibratedAffineHom (J_aff₂ p₀)) j₂ i₂ (conjVec qbar₂.1, conjVec qbar₂.2)).2) = q₂ := by
      simpa only [s34c_h4ConjParam_invol, hSw2] using hInv2_q2
    have h1 := congrArg Prod.fst hInv2'
    have h2 := congrArg (star ((conjVec qbar₂.2) 0)⁻¹ • ·) (congrArg Prod.snd hInv2')
    exact Prod.ext h1 h2
  have hsc1 : star ((conjVec qbar₁.2) 0)⁻¹ ≠ 0 := star_ne_zero.mpr hc1_ne
  have hsc2 : star ((conjVec qbar₂.2) 0)⁻¹ ≠ 0 := star_ne_zero.mpr hc2_ne
  refine ⟨hIn1b, hIn2b, hCoord1b,
    by rw [hr1_eq]; exact hUsq1b.2.1 _ hqb1.1 _ hc1_ne,
    by rw [hr2_eq]; exact hUsq2b.2.1 _ hqb2.1 _ hc2_ne,
    by change (conjVec rbar₁.1, conjVec rbar₁.2) ∈ U_sq₁ j₁ ∩ U_tgt₁ i₁
       rw [hrbar1_eq]; exact ⟨hUsq1.2.1 _ hq1 _ hsc1, hUtgt1.2.1 _ (hUsq1.2.2.2.1 hq1) _ hsc1⟩,
    by change (conjVec rbar₂.1, conjVec rbar₂.2) ∈ U_sq₂ j₂ ∩ U_tgt₂ i₂
       rw [hrbar2_eq]; exact ⟨hUsq2.2.1 _ hq2 _ hsc2, hUtgt2.2.1 _ (hUsq2.2.2.2.1 hq2) _ hsc2⟩,
    by rw [hr1_eq]; exact (F.base.opParent β₂).U_i_conic _ hβ2Ui _ hc1_ne,
    by rw [hr2_eq]; exact (F.base.opParent β₂).U_j_conic _ hβ2Uj _ hc2_ne,
    by rw [hrbar1_eq]; exact (F.base.opParent β₁).U_i_conic _ hβ1Ui _ hsc1,
    by rw [hrbar2_eq]; exact (F.base.opParent β₁).U_j_conic _ hβ1Uj _ hsc2⟩

set_option maxHeartbeats 1200000 in
/-- Theorem S3.4a2b2a: B7 conjugate sky pullback and single paired local gluing cell. -/
theorem S_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1_v1
    (hJFac : T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1)
    (hLocGl : T_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1) :
    T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1 := by
  refine ⟨?_, ?_⟩
  · -- Clause (1): B7 → B7_bar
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
      p₀ Ωbar₁ Ωbar₂ p₀bar hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hB8_2b hp₀ hB7 ab1' ab2' z'
    have hp₀b : p₀bar ∈ Ωbar₁ ∩ Ωbar₂ :=
      ⟨by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω₁; rw [s34c_h4ConjParam_invol]; exact hp₀.1,
       by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω₂; rw [s34c_h4ConjParam_invol]; exact hp₀.2⟩
    have hJ1b_comp := (hCh1b.2.2.2.2.2.2.2.1 p₀bar hp₀b.1).2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨r1, r2, hSky⟩ := hJ1b_comp.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hBase0 : (J_aff₁_bar p₀bar).base 0 = 0 := hJ1b_comp.2.1
    let ab1 := (r2 ab2' z'.2).1; let ab2 := (r1 ab1' z'.1).1
    let z : ℂ × ℂ := conjAngular ((r1 ab1' z'.1).2, (r2 ab2' z'.2).2)
    have hMaps : AtlasMapsTo (R₁_bar p₀bar).OY (R₁_bar p₀bar).phiY
        (conjOpTuple (R₁ p₀)).OY (conjOpTuple (R₁ p₀)).phiY
        (J_aff₁_bar p₀bar).Vsrc (J_aff₁_bar p₀bar).f
        ((R₁_bar p₀bar).Q 0 ab1' ab2' z') (conjAtlasPt ((R₁ p₀).Q 0 ab1 ab2 z)) := by
      have h := (hSky ab1' ab2' z').1; rw [hBase0] at h
      have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := by ext l; simp [LorentzWavePair.sigma]
      simpa [p₀bar, s34c_h4ConjParam_invol, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, hSig0, ab1, ab2, z] using h
    obtain ⟨j₁, j₂, β₁, β₂, hW⟩ := hB7 ab1 ab2 z
    have hSw1 : chartSwap₁ (chartSwap₁_bar j₁) = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2 : chartSwap₂ (chartSwap₂_bar j₂) = j₂ := (hCh2.2.2.2.1 j₂).1
    obtain ⟨hIn1b, hIn2b, _, hr1_sq, hr2_sq, hrbar1_m, hrbar2_m, hr1_b2, hr2_b2, hrbar1_b1, hrbar2_b1⟩ :=
      s34c_point_to_bar hJFac hLocGl F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
        chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
        J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
        JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
        JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
        V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
        phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
        V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
        phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
        hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hB8_2b hp₀ hMaps
        hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1
        hW.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.1
        hW.2.2.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨chartSwap₁_bar j₁, chartSwap₂_bar j₂, β₂, β₁, ?_⟩
    simpa only [p₀bar, s34c_h4ConjParam_invol, hSw1, hSw2] using
      (⟨hIn1b, hIn2b, hr1_sq, hr2_sq, hrbar1_m, hrbar2_m,
        hW.2.2.2.2.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr1_b2, hr2_b2,
        hW.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2.1, hrbar1_b1, hrbar2_b1⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  · -- Clause (2): Single paired local gluing cell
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
      p₀ ab1 ab2 z j₁ j₂ β₁ β₂ Ωbar₁ Ωbar₂ p₀bar Rbar₁ Rbar₂ Rbar₁_b Rbar₂_b J_rev₁ J_rev₂ J_rev₁_b J_rev₂_b
      i₁ i₂ q₁ q₂ qbar₁ qbar₂ hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀
      hIn1 hIn2 hq1 hq2 hqb1 hqb2 hβ1i hβ1j hβ1p hβ1Ui hβ1Uj hβ2i hβ2j hβ2p hβ2Ui hβ2Uj
    have hSw1 : chartSwap₁ i₁ = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2 : chartSwap₂ i₂ = j₂ := (hCh2.2.2.2.1 j₂).1
    have hp₀b : p₀bar ∈ Ωbar₁ ∩ Ωbar₂ :=
      ⟨by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω₁; rw [s34c_h4ConjParam_invol]; exact hp₀.1,
       by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω₂; rw [s34c_h4ConjParam_invol]; exact hp₀.2⟩
    -- 1. Unbarred local gluing via `s3-4a2a`
    obtain ⟨Ω_u, r_u, P_u, hΩu_o, hp₀_u, hΩu_sub, hr_u, hUu_sub, hPu_an, hPu_adj, hΦu_cont, _, hUu_p⟩ :=
      hLocGl F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
        chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
        J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
        JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
        JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
        V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
        phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
        V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
        phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
        p₀ i₁ i₂ ab1 ab2 z β₁ β₂ hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hp₀
        (hSw1.symm ▸ hIn1) (hSw2.symm ▸ hIn2) (hSw1.symm ▸ hq1) (hSw2.symm ▸ hq2)
        (hSw1.symm ▸ hqb1) (hSw2.symm ▸ hqb2)
        (hSw1.symm ▸ hβ1i) (hSw2.symm ▸ hβ1j) hβ1p (hSw1.symm ▸ hβ1Ui)
        hβ2i hβ2j hβ2p (hSw1.symm ▸ hβ2Ui)
    let y₁₀ := atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁
    let U_u_c := h2ConicTube (p9ToH2Pt y₁₀) r_u
    -- 2. Conjugate sky point `(ab1', ab2', z')` via `J_aff₁ p₀` sky preservation + `s3-4a2a1.2`!
    have hCh1_0 := hCh1.2.2.2.2.2.2.2.1 p₀ hp₀.1
    have hJ1_comp := hCh1_0.2.2.2.2.2.2.2.2.2.2.1
    have hJrev1_comp := hCh1_0.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨r1, r2, hSky⟩ := hJ1_comp.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hBase0 : (J_aff₁ p₀).base 0 = 0 := hJ1_comp.2.1
    let ab1' := (r2 ab2 z.2).1; let ab2' := (r1 ab1 z.1).1
    let z' : ℂ × ℂ := conjAngular ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    have hMaps_fwd : AtlasMapsTo (R₁ p₀).OY (R₁ p₀).phiY (Rbar₁ p₀).OY (Rbar₁ p₀).phiY
        (J_aff₁ p₀).Vsrc (J_aff₁ p₀).f ((R₁ p₀).Q 0 ab1 ab2 z)
        (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) := by
      have h := (hSky ab1 ab2 z).1; rw [hBase0] at h
      have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := by ext l; simp [LorentzWavePair.sigma]
      simpa [Rbar₁, p₀bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, hSig0, ab1', ab2', z'] using h
    have hA_R1 : IsHoloAtlas 5 (R₁ p₀).UY (R₁ p₀).OY (R₁ p₀).phiY := hCh1_0.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hA_Rbar1 : IsHoloAtlas 5 (Rbar₁ p₀).UY (Rbar₁ p₀).OY (Rbar₁ p₀).phiY := hCh1_0.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    obtain ⟨Ωf1, rf1, _, _, _, hp₀_f1, _, hrf1, _, _, _, _, _, hTube1, _, _, _, hInv1, _, _⟩ :=
      hJFac.2 F f₁ Ω₁ ρ₁ ρ₁_bar n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar
        jMod₁ jMod₁_bar comp₁ comp₁_bar V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar
        q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar phi_st₁ phi_st₁_bar straight₁ straight₁_bar
        iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar p₀ i₁ q₁ hCh1 hCh1b hp₀.1
        (hSw1.symm ▸ hq1) (hSw1.symm ▸ hqb1)
    have hInv1_q1 := hInv1 p₀ hp₀_f1 q₁ (hTube1 (by rw [s34c_h2ConicTube_eq]; exact ⟨one_ne_zero, Metric.mem_ball_self hrf1⟩))
    have hDtgt1b := (hCh1b.2.2.2.2.2.2.2.2.1 j₁).2.2.2 p₀bar hp₀b.1 hqb1.2
    have hqb1_sec : qbar₁.2 0 ≠ 0 := by
      have h := (hCh1b.2.2.2.2.2.2.2.2.2.1 i₁).2.2.1 hqb1.1; change (conjVec qbar₁.2) 0 ≠ 0 at h; simpa [conjVec] using h
    have hYbar1_vtgt : conjVec (f1PhaseToContact qbar₁) ∈ (J_rev₁_b p₀bar).Vtgt i₁ := by
      have h := hDtgt1b.2.1; rw [s34c_phaseToContact_conj] at h; exact h
    have hfInv1b_in : AtlasInChart (Rbar₁_b p₀bar).OY ((J_rev₁_b p₀bar).fInv (i₁, conjVec (f1PhaseToContact qbar₁))) j₁ := by
      have h := hDtgt1b.2.2.1; rw [s34c_phaseToContact_conj] at h; exact h
    have hfInv1b_y : atlasCoord (Rbar₁_b p₀bar).phiY ((J_rev₁_b p₀bar).fInv (i₁, conjVec (f1PhaseToContact qbar₁))) j₁ = conjVec y₁₀ := by
      have hInv1' : (conjVec (opCompPhaseMap (Rbar₁_b p₀bar) (J_rev₁_b p₀bar) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).1,
          conjVec (opCompPhaseMap (Rbar₁_b p₀bar) (J_rev₁_b p₀bar) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).2) = q₁ := by
        simpa only [Rbar₁_b, J_rev₁_b, p₀bar, s34c_h4ConjParam_invol, hSw1] using hInv1_q1
      have hPc := congrArg (fun r => conjVec (f1PhaseToContact r)) hInv1'
      rw [s34c_phaseToContact_conj, s34c_conjVec_invol, s34c_phaseToContact_contactToPhase _ one_ne_zero] at hPc
      have hSc : (opCompPhaseMap (Rbar₁_b p₀bar) (J_rev₁_b p₀bar) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)).2 0 ≠ 0 := by
        intro h0; have := congrArg (fun r : F1PhasePt => r.2 0) hInv1'; simp [conjVec, h0, q₁, f1ContactToPhase] at this
      have hPc2 : f1PhaseToContact (opCompPhaseMap (Rbar₁_b p₀bar) (J_rev₁_b p₀bar) j₁ i₁ (conjVec qbar₁.1, conjVec qbar₁.2)) =
          atlasCoord (Rbar₁_b p₀bar).phiY ((J_rev₁_b p₀bar).fInv (i₁, conjVec (f1PhaseToContact qbar₁))) j₁ := by
        dsimp only [opCompPhaseMap] at hSc ⊢; rw [s34c_phaseToContact_conj] at hSc ⊢
        exact s34c_phaseToContact_contactToPhase _ hSc
      exact hPc2.symm.trans hPc
    have hMaps_J1_qbar1 : AtlasMapsTo (R₁ p₀).OY (R₁ p₀).phiY (Rbar₁ p₀).OY (Rbar₁ p₀).phiY
        (J_aff₁ p₀).Vsrc (J_aff₁ p₀).f ((R₁ p₀).Q 0 ab1 ab2 z) (i₁, f1PhaseToContact qbar₁) := by
      have hInv_aff : AtlasMapsTo (Rbar₁ p₀).OY (Rbar₁ p₀).phiY (R₁ p₀).OY (R₁ p₀).phiY
          (J_aff₁ p₀).Vtgt (J_aff₁ p₀).fInv (i₁, f1PhaseToContact qbar₁) ((R₁ p₀).Q 0 ab1 ab2 z) := by
        refine ⟨(i₁, f1PhaseToContact qbar₁), ?_, ?_, ?_⟩
        · have hUY : f1PhaseToContact qbar₁ ∈ (Rbar₁ p₀).UY i₁ := by
            have h := ((hCh1b.2.2.2.2.2.2.2.1 p₀bar hp₀b.1).1.2.2.2.2.1 i₁).2 hDtgt1b.1
            change f1PhaseToContact (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (R₁_bar p₀bar).UY i₁ at h
            rw [s34c_phaseToContact_conj] at h; exact h
          exact ⟨(hA_Rbar1.2.2.1 i₁).1.symm ▸ hUY, (hA_Rbar1.2.2.1 i₁).2 _ hUY⟩
        · have h := hYbar1_vtgt
          dsimp only [J_rev₁_b, p₀bar, conjCalibratedAffineHom, conjAtlasSets] at h
          change conjVec (conjVec (f1PhaseToContact qbar₁)) ∈ (J_aff₁ (h4ConjParamV1 (h4ConjParamV1 p₀))).Vtgt i₁ at h
          rwa [s34c_h4ConjParam_invol, s34c_conjVec_invol] at h
        · have hS_u := s34c_atlasSame_conj (show AtlasSame (Rbar₁_b p₀bar).OY (Rbar₁_b p₀bar).phiY
              ((J_rev₁_b p₀bar).fInv (i₁, conjVec (f1PhaseToContact qbar₁))) (j₁, conjVec y₁₀) from ⟨hfInv1b_in, hfInv1b_y⟩)
          have hEqR : AtlasSame (R₁ p₀).OY (R₁ p₀).phiY ((J_aff₁ p₀).fInv (i₁, f1PhaseToContact qbar₁)) (j₁, y₁₀) := by
            have hR : Rbar₁_b p₀bar = conjOpTuple (R₁ p₀) := by
              dsimp only [Rbar₁_b, p₀bar]; rw [s34c_h4ConjParam_invol]
            have hJ : J_rev₁_b p₀bar = conjCalibratedAffineHom (J_aff₁ p₀) := by
              dsimp only [J_rev₁_b, p₀bar]; rw [s34c_h4ConjParam_invol]
            rw [hR, hJ, s34c_conj_conj_OY, s34c_conj_conj_phiY] at hS_u
            simpa only [conjCalibratedAffineHom, conjAtlasPt, s34c_conjVec_invol] using hS_u
          exact s34c_atlas_trans hA_R1 hEqR (s34c_atlas_symm hA_R1 ⟨hIn1, rfl⟩)
      exact hJ1_comp.2.2.2.2.2.2.2.2.1 _ _ hInv_aff
    have hSame_bar1_conj : AtlasSame (Rbar₁ p₀).OY (Rbar₁ p₀).phiY
        (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) (i₁, f1PhaseToContact qbar₁) := by
      rcases hMaps_fwd with ⟨p1, hp1, hp1V, hp1Img⟩
      rcases hMaps_J1_qbar1 with ⟨p2, hp2, hp2V, hp2Img⟩
      exact s34c_atlas_trans hA_Rbar1 (s34c_atlas_symm hA_Rbar1 hp1Img)
        (s34c_atlas_trans hA_Rbar1 (hJ1_comp.2.2.2.2.2.1.1 p1 p2 hp1V hp2V
          (s34c_atlas_trans hA_R1 (s34c_atlas_symm hA_R1 hp1) hp2)) hp2Img)
    have hMaps_bar1 : AtlasMapsTo (R₁_bar p₀bar).OY (R₁_bar p₀bar).phiY
        (conjOpTuple (R₁ p₀)).OY (conjOpTuple (R₁ p₀)).phiY
        (J_aff₁_bar p₀bar).Vsrc (J_aff₁_bar p₀bar).f
        ((R₁_bar p₀bar).Q 0 ab1' ab2' z') (conjAtlasPt ((R₁ p₀).Q 0 ab1 ab2 z)) := by
      have hDtgt1 := (hCh1.2.2.2.2.2.2.2.2.1 i₁).2.2.2 p₀ hp₀.1 ((hCh1.2.2.2.2.2.2.2.2.2.1 j₁).2.2.2.1 hq1)
      rw [hSw1] at hDtgt1
      have hY1_vtgt : y₁₀ ∈ (J_rev₁ p₀).Vtgt j₁ := by
        have h := hDtgt1.2.1; rwa [s34c_phaseToContact_contactToPhase _ one_ne_zero] at h
      have hfInv1_in : AtlasInChart (Rbar₁ p₀).OY ((J_rev₁ p₀).fInv (j₁, y₁₀)) i₁ := by
        have h := hDtgt1.2.2.1; rwa [s34c_phaseToContact_contactToPhase _ one_ne_zero] at h
      have hfInv1_y : atlasCoord (Rbar₁ p₀).phiY ((J_rev₁ p₀).fInv (j₁, y₁₀)) i₁ = f1PhaseToContact qbar₁ := by
        dsimp only [qbar₁, opCompPhaseMap]; rw [s34c_phaseToContact_contactToPhase _ one_ne_zero]
        exact (s34c_phaseToContact_contactToPhase _ (by
          have := hqb1_sec; dsimp only [qbar₁, opCompPhaseMap] at this
          rwa [s34c_phaseToContact_contactToPhase _ one_ne_zero] at this)).symm
      have hRevFwd := hJrev1_comp.2.2.2.2.2.2.2.2.1 _ _
        (show AtlasMapsTo (R₁ p₀).OY (R₁ p₀).phiY (Rbar₁ p₀).OY (Rbar₁ p₀).phiY (J_rev₁ p₀).Vtgt (J_rev₁ p₀).fInv
            ((R₁ p₀).Q 0 ab1 ab2 z) (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) from
          ⟨(j₁, y₁₀), ⟨hIn1, rfl⟩, hY1_vtgt,
            s34c_atlas_trans hA_Rbar1 (q := (i₁, f1PhaseToContact qbar₁)) ⟨hfInv1_in, hfInv1_y⟩ (s34c_atlas_symm hA_Rbar1 hSame_bar1_conj)⟩)
      have hC := s34c_atlasMapsTo_conj hRevFwd
      have hEq1 : conjAtlasPt (conjAtlasPt ((R₁_bar p₀bar).Q 0 ab1' ab2' z')) = (R₁_bar p₀bar).Q 0 ab1' ab2' z' :=
        Prod.ext rfl (s34c_conjVec_invol _)
      rw [hEq1] at hC
      dsimp only [opToCalibratedAffine, Rbar₁, J_rev₁] at hC
      have hS1 : (fun i j => conjVec ⁻¹' (conjOpTuple (R₁_bar (h4ConjParamV1 p₀))).OY i j) = (R₁_bar p₀bar).OY :=
        s34c_conj_conj_OY (R₁_bar p₀bar)
      have hS2 : (fun i j y => conjVec ((conjOpTuple (R₁_bar (h4ConjParamV1 p₀))).phiY i j (conjVec y))) = (R₁_bar p₀bar).phiY :=
        s34c_conj_conj_phiY (R₁_bar p₀bar)
      have hS3 : conjAtlasSets (conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p₀))).Vsrc = (J_aff₁_bar p₀bar).Vsrc := by
        funext i; ext y; change conjVec (conjVec y) ∈ (J_aff₁_bar p₀bar).Vsrc i ↔ y ∈ (J_aff₁_bar p₀bar).Vsrc i; rw [s34c_conjVec_invol]
      have hS4 : (fun r => conjAtlasPt ((conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p₀))).f (conjAtlasPt r))) = (J_aff₁_bar p₀bar).f := by
        funext ⟨i, y⟩
        change conjAtlasPt (conjAtlasPt ((J_aff₁_bar p₀bar).f (i, conjVec (conjVec y)))) = (J_aff₁_bar p₀bar).f (i, y)
        rw [s34c_conjVec_invol]; exact Prod.ext rfl (s34c_conjVec_invol _)
      rw [hS1, hS2, hS3, hS4] at hC
      exact hC
    -- 3. Barred local gluing via `s34c_point_to_bar` + `s3-4a2a`!
    obtain ⟨hIn1b, hIn2b, hCoord1b, hr1_sq, hr2_sq, hrbar1_m, hrbar2_m, hr1_b2, hr2_b2, hrbar1_b1, hrbar2_b1⟩ :=
      s34c_point_to_bar hJFac hLocGl F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
        chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
        J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
        JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
        JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
        V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
        phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
        V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
        phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
        hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hB8_2b hp₀ hMaps_bar1
        hIn1 hIn2 hq1 hq2 hqb1 hqb2 hβ1i hβ1j hβ1p hβ1Ui hβ1Uj hβ2i hβ2j hβ2p hβ2Ui hβ2Uj
    have hΩ1_invol : h4ConjParamV1 ⁻¹' Ωbar₁ = Ω₁ := by ext p; simp [Ωbar₁, s34c_h4ConjParam_invol]
    have hΩ2_invol : h4ConjParamV1 ⁻¹' Ωbar₂ = Ω₂ := by ext p; simp [Ωbar₂, s34c_h4ConjParam_invol]
    obtain ⟨Ω_b, r_b, P_b, hΩb_o, hp₀b_in, _, hr_b, hUb_sub, hPb_an, hPb_adj, _, _, hUb_p⟩ :=
      hLocGl F f₁ Ωbar₁ Ωbar₂ ρ₁_bar ρ₁ ρ₂_bar ρ₂ n₁ n₂
        ref₁_bar ref₁ ref₂_bar ref₂ chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂
        R₁_bar R₁ R₂_bar R₂ h_to₁_bar h_to₁ h_from₁_bar h_from₁ h_to₂_bar h_to₂ h_from₂_bar h_from₂
        J_aff_orig₁_bar J_aff_orig₁ J_aff_orig₂_bar J_aff_orig₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
        U_tgt₁_bar U_tgt₁ U_sq₁_bar U_sq₁ U_ov₁_bar U_ov₁ U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar U_ov₂
        JOp₁_bar JOp₁ TOp₁_bar TOp₁ ZOp₁_bar ZOp₁ jMod₁_bar jMod₁ comp₁_bar comp₁
        JOp₂_bar JOp₂ TOp₂_bar TOp₂ ZOp₂_bar ZOp₂ jMod₂_bar jMod₂ comp₂_bar comp₂
        V_mod₁_bar V_mod₁ V_mid₁_bar V_mid₁ V_sq₁_bar V_sq₁ q0₁_bar q0₁ rZ₁_bar rTh₁_bar rZ₁ rTh₁
        phi_st₁_bar phi_st₁ straight₁_bar straight₁ iso₁_bar isoInv₁_bar iso₁ isoInv₁ τ_J₁_bar τ_J₁
        V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar V_sq₂ q0₂_bar q0₂ rZ₂_bar rTh₂_bar rZ₂ rTh₂
        phi_st₂_bar phi_st₂ straight₂_bar straight₂ iso₂_bar isoInv₂_bar iso₂ isoInv₂ τ_J₂_bar τ_J₂
        p₀bar j₁ j₂ ab1' ab2' z' β₂ β₁
        hCh1b (hΩ1_invol.symm ▸ hCh1) hCh2b (hΩ2_invol.symm ▸ hCh2) hB8_1b hB8_2b hp₀b
        hIn1b hIn2b hr1_sq hr2_sq
        (by simpa only [p₀bar, s34c_h4ConjParam_invol, hSw1] using hrbar1_m)
        (by simpa only [p₀bar, s34c_h4ConjParam_invol, hSw2] using hrbar2_m)
        hβ2i hβ2j hβ2p hr1_b2
        hβ1i hβ1j (by simpa only [p₀bar, s34c_h4ConjParam_invol] using hβ1p)
        (by simpa only [p₀bar, s34c_h4ConjParam_invol] using hrbar1_b1)
    let y₁b := atlasCoord (R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁
    let U_b_c := h2ConicTube (p9ToH2Pt y₁b) r_b
    -- 4. Shrink `(Ω_u, r_u)` to `(Ω_sq, r_sq)` so `Φ_J1 p` maps `U_sq_c` into `f1ConjPhaseSet U_b_c`!
    have hqbar1_in_Ub : qbar₁ ∈ f1ConjPhaseSet U_b_c := by
      change (conjVec qbar₁.1, conjVec qbar₁.2) ∈ U_b_c
      rw [s34c_h2ConicTube_eq, s34c_phaseToContact_conj, ← hCoord1b]
      exact ⟨by simpa [conjVec] using hqb1_sec, Metric.mem_ball_self hr_b⟩
    have hCont_pt : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt =>
        opCompPhaseMap (Rbar₁ x.1) (J_rev₁ x.1) i₁ j₁ (f1ContactToPhase x.2 1)) (p₀, y₁₀) := by
      have hAt : ContinuousAt (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          opCompPhaseMap (Rbar₁ x.1) (J_rev₁ x.1) i₁ j₁ x.2) (p₀, q₁) := by
        have hq1_mem : q₁ ∈ h2ConicTube (p9ToH2Pt (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) (chartSwap₁ i₁))) r_u := by
          rw [s34c_h2ConicTube_eq]
          exact ⟨one_ne_zero, by rw [s34c_phaseToContact_contactToPhase _ one_ne_zero, hSw1]; exact Metric.mem_ball_self (x := atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) hr_u⟩
        have h' := hΦu_cont.continuousAt (x := (p₀, q₁))
          ((hΩu_o.prod (s34c_h2ConicTube_open _ _)).mem_nhds ⟨hp₀_u, hq1_mem⟩)
        simpa only [Rbar₁, J_rev₁, hSw1] using h'
      have hSwap : Continuous (fun x : H1PassiveParameterV1 k × P9Pt => (x.1, f1ContactToPhase x.2 1)) :=
        continuous_fst.prodMk (s34c_contactToPhase_cont.comp continuous_snd)
      exact hAt.comp (f := fun x : H1PassiveParameterV1 k × P9Pt => (x.1, f1ContactToPhase x.2 1))
        (x := (p₀, y₁₀)) hSwap.continuousAt
    have hEv_sq := hCont_pt.eventually ((s34c_f1ConjPhaseSet_open (s34c_h2ConicTube_open y₁b r_b)).mem_nhds hqbar1_in_Ub)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hEv_sq
    rcases hEv_sq with ⟨P_p, hP_p, P_y, hP_y, hMaps_sq0⟩
    obtain ⟨Ω_sq0, hΩsq0_sub, hΩsq0_o, hp₀_sq0⟩ := _root_.mem_nhds_iff.mp hP_p
    obtain ⟨r_sq0, hr_sq0, hBy_sub⟩ := Metric.mem_nhds_iff.mp hP_y
    let r_sq := min r_u r_sq0
    have hr_sq : 0 < r_sq := lt_min hr_u hr_sq0
    let U_sq_c := h2ConicTube (p9ToH2Pt y₁₀) r_sq
    have hUsq_sub_Uu : U_sq_c ⊆ U_u_c := s34c_h2ConicTube_mono (min_le_left _ _)
    -- 5. Sky-point `(p, z)` continuity on `R₁` (for `U_sq_c`) and `R₂` (for `U_sq₂ j₂`) via `s3-4a2a1.1`!
    obtain ⟨Ω_sk1, W_z1, hΩsk1_o, hp₀_sk1, _, hWz1_o, hz_Wz1, hSk1⟩ :=
      hJFac.1 F f₁ Ω₁ ρ₁ n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
        h_to₁ h_to₁_bar h_from₁ J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ JOp₁ JOp₁_bar TOp₁ ZOp₁ ZOp₁_bar
        jMod₁ jMod₁_bar comp₁ V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ q0₁ rZ₁ rTh₁
        phi_st₁ straight₁ iso₁ isoInv₁ isoInv₁_bar τ_J₁ τ_J₁_bar p₀ ab1 ab2 z j₁ U_sq_c
        hCh1 hB8_1 hp₀.1 hIn1 (s34c_h2ConicTube_open _ _) (s34c_h2ConicTube_conic _ _)
        (hUsq_sub_Uu.trans ((hSw1 ▸ hUu_sub).trans (hCh1.2.2.2.2.2.2.2.2.2.1 j₁).2.2.2.1))
        (by rw [s34c_h2ConicTube_eq]; exact ⟨one_ne_zero, by rw [s34c_phaseToContact_contactToPhase _ one_ne_zero]; exact Metric.mem_ball_self hr_sq⟩)
    obtain ⟨Ω_sk2, W_z2, hΩsk2_o, hp₀_sk2, _, hWz2_o, hz_Wz2, hSk2⟩ :=
      hJFac.1 F f₁ Ω₂ ρ₂ n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar R₂ R₂_bar
        h_to₂ h_to₂_bar h_from₂ J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
        U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ JOp₂ JOp₂_bar TOp₂ ZOp₂ ZOp₂_bar
        jMod₂ jMod₂_bar comp₂ V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ q0₂ rZ₂ rTh₂
        phi_st₂ straight₂ iso₂ isoInv₂ isoInv₂_bar τ_J₂ τ_J₂_bar p₀ ab1 ab2 z j₂ (U_sq₂ j₂)
        hCh2 hB8_2 hp₀.2 hIn2 (hCh2.2.2.2.2.2.2.2.2.2.1 j₂).1 (hCh2.2.2.2.2.2.2.2.2.2.1 j₂).2.1
        (hCh2.2.2.2.2.2.2.2.2.2.1 j₂).2.2.2.1 hq2
    let Ω_c := Ω_u ∩ Ω_sq0 ∩ (h4ConjParamV1 ⁻¹' Ω_b) ∩ Ω_sk1 ∩ Ω_sk2
    have hΩc_o : IsOpen Ω_c := (((hΩu_o.inter hΩsq0_o).inter (hΩb_o.preimage s34c_h4ConjParam_cont)).inter hΩsk1_o).inter hΩsk2_o
    have hp₀_c : p₀ ∈ Ω_c := ⟨⟨⟨⟨hp₀_u, hp₀_sq0⟩, hp₀b_in⟩, hp₀_sk1⟩, hp₀_sk2⟩
    have hΩc_sub_u : Ω_c ⊆ Ω_u := fun _ h => h.1.1.1.1
    have hΩcb_sub_b : h4ConjParamV1 ⁻¹' Ω_c ⊆ Ω_b := fun pb hpb => by
      have h := hpb.1.1.2; change h4ConjParamV1 (h4ConjParamV1 pb) ∈ Ω_b at h; rwa [s34c_h4ConjParam_invol] at h
    refine ⟨Ω_c, W_z1 ∩ W_z2, U_u_c, U_sq_c, U_b_c, P_u, P_b,
      hΩc_o, hp₀_c, hΩc_sub_u.trans hΩu_sub, hWz1_o.inter hWz2_o, ⟨hz_Wz1, hz_Wz2⟩,
      s34c_h2ConicTube_open _ _, s34c_h2ConicTube_conic _ _, by simpa only [hSw1] using hUu_sub,
      s34c_h2ConicTube_open _ _, s34c_h2ConicTube_conic _ _, hUsq_sub_Uu,
      s34c_h2ConicTube_open _ _, s34c_h2ConicTube_conic _ _, hUb_sub,
      s34c_family_mono hΩc_o hΩc_sub_u (by simpa only [hSw1] using hPu_an),
      s34c_family_mono hΩc_o hΩc_sub_u (by simpa only [hSw1] using hPu_adj),
      s34c_family_mono (hΩc_o.preimage s34c_h4ConjParam_cont) hΩcb_sub_b hPb_an,
      s34c_family_mono (hΩc_o.preimage s34c_h4ConjParam_cont) hΩcb_sub_b hPb_adj,
      fun p hp => ?_, fun pb hpb => ?_,
      fun p hp z' hz' => ⟨(hSk1 p hp.1.2 z' hz'.1).1, (hSk2 p hp.2 z' hz'.2).1, (hSk1 p hp.1.2 z' hz'.1).2⟩⟩
    · have hu := hUu_p p (hΩc_sub_u hp); rw [hSw1, hSw2] at hu
      refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2, fun q hq => ?_⟩
      rw [s34c_h2ConicTube_eq] at hq
      have h1 := hMaps_sq0 (hΩsq0_sub hp.1.1.1.2) (hBy_sub (Metric.ball_subset_ball (min_le_right _ _) hq.2))
      rw [← s34c_tube_eq hq.1, s34c_opCompPhaseMap_hom _ _ _ _ _ hq.1]
      exact s34c_f1ConjPhaseSet_conic (s34c_h2ConicTube_conic y₁b r_b) _ h1 (q.2 0) hq.1
    · have hb := hUb_p pb (hΩcb_sub_b hpb)
      simpa only [Rbar₁_b, Rbar₂_b, J_rev₁_b, J_rev₂_b, hSw1, hSw2] using hb

end ProjectiveTwistorEinsteinGerms.Cards

end
