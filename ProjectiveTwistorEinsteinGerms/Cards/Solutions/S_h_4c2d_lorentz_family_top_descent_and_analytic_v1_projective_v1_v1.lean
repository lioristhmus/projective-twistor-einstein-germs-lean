module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.2c (`S_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1` from `s3-2c1`, `s3-2a`, `T_f_1`, `T_f_8`,
`T_h_4b2a`, and `T_h_4c2a`:
- **Section 1**: Basic conjugation, conic shrink, `f4FamilyIsAnalytic`, `g5Ad`, and identity local-Darboux helpers;
- **Section 2**: Fiberwise `TOp` existence and general `D3` associator descent retaining both `R.COp` and `Rbar.COp`;
- **Section 3**: Joint holomorphy `f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2)` for `TOp` and `f1ZAdjoint 0 TOp` via
  4-stage local `ψ_ov`, `T_f_8` Clause (7), Schwarz reflection, `T_h_4c2a` Clause (5), and `s3-2a` gluing;
- **Section 4**: Main theorem assembly. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Conjugation, Conic Shrink, `f4FamilyIsAnalytic`, and `g5Ad` Helpers -/

private lemma s32c_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s32c_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma s32c_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s32c_conjVec_invol p.1) (star_star p.2)
private lemma s32c_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) := (s32c_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
private lemma s32c_conjPhase_cont : Continuous g5ConjPhasePt := (s32c_conjVec_cont.comp continuous_fst).prodMk (s32c_conjVec_cont.comp continuous_snd)
private lemma s32c_conjPhase_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q := Prod.ext (s32c_conjVec_invol q.1) (s32c_conjVec_invol q.2)
private lemma s32c_conjPhaseSet_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext q; simp only [f1ConjPhaseSet, Set.mem_ofPred_eq, s32c_conjVec_invol]
private lemma s32c_conjPhaseSet_open {U : Set F1PhasePt} (h : IsOpen U) : IsOpen (f1ConjPhaseSet U) := h.preimage s32c_conjPhase_cont
private lemma s32c_conjPhaseSet_conic {U : Set F1PhasePt} (h : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  show (conjVec q.1, conjVec (c • q.2)) ∈ U
  rw [show conjVec (c • q.2) = star c • conjVec q.2 from funext fun l => by simp [conjVec]]
  exact h (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
private lemma s32c_conjPhaseSet_sub {U V : Set F1PhasePt} (h : U ⊆ V) : f1ConjPhaseSet U ⊆ f1ConjPhaseSet V := fun _ hq => h hq

private lemma s32c_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma s32c_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma s32c_c2p_one (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    (q.1, (q.2 0)⁻¹ • q.2) = f1ContactToPhase (f1PhaseToContact q) 1 :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ hq, div_eq_inv_mul])
private lemma s32c_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma s32c_contactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, s32c_phaseToContact_smul q ht]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, s32c_phaseToContact_smul q ht] <;> ring
private lemma s32c_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, t • q.2) = ((opCompPhaseMap O1 h i j q).1, t • (opCompPhaseMap O1 h i j q).2) := by
  refine Prod.ext (by simp [opCompPhaseMap, f1ContactToPhase, s32c_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [opCompPhaseMap, f1ContactToPhase, s32c_phaseToContact_smul q ht] <;> ring
private lemma s32c_conjContactSymplect (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (w : F1PhasePt) :
    f1ContactSymplect (fun y => conjVec (Φ (conjVec y))) (fun y => star (c (conjVec y))) w =
      g5ConjPhasePt (f1ContactSymplect Φ c (g5ConjPhasePt w)) := by
  have hP : conjVec (f1PhaseToContact w) = f1PhaseToContact (g5ConjPhasePt w) := by
    funext l; fin_cases l <;> simp [conjVec, f1PhaseToContact, g5ConjPhasePt]
  exact Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, g5ConjPhasePt, conjVec, hP])
    (funext fun i => by fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, g5ConjPhasePt, conjVec, hP])

private lemma s32c_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]
private lemma s32c_h2ConicTube_eq_lift (y₀ : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y₀) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y₀ r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s32c_p9ToH2_dist]
private lemma s32c_phaseToContact_cont : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun l => by
    fin_cases l
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma s32c_c2p_one_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
  (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).prodMk
    (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_const.mul (continuous_apply 2); exact continuous_const.mul (continuous_apply 3))
private lemma s32c_h2ConicTube_props (y₀ : P9Pt) (r : ℝ) :
    IsOpen (h2ConicTube (p9ToH2Pt y₀) r) ∧ f1IsConic (h2ConicTube (p9ToH2Pt y₀) r) ∧ h2ConicTube (p9ToH2Pt y₀) r ⊆ f1ConicSector := by
  rw [s32c_h2ConicTube_eq_lift]
  exact ⟨s32c_phaseToContact_cont.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) Metric.isOpen_ball,
    fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [s32c_phaseToContact_smul q hc]; exact hq.2⟩, fun _ h => h.1⟩
private lemma s32c_conicPreimage_open_conic {D V : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) (hVc : f1IsConic V)
    (hC : ContinuousOn Φ D) (hSm : ∀ q ∈ D, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) :
    IsOpen {q ∈ D | Φ q ∈ V} ∧ f1IsConic {q ∈ D | Φ q ∈ V} :=
  ⟨hC.isOpen_inter_preimage hDo hVo, fun q hq c hc => ⟨hDc q hq.1 c hc, by rw [hSm q hq.1 c hc]; exact hVc (Φ q) hq.2 c hc⟩⟩

private lemma s32c_conic_joint_shrink {k : ℕ} {Ω₀ : Set (H1PassiveParameterV1 k)} {D V : Set F1PhasePt}
    {Ψ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt} {p₁ : H1PassiveParameterV1 k} {q₁ : F1PhasePt}
    (hΩ₀ : IsOpen Ω₀) (hp₁ : p₁ ∈ Ω₀)
    (hDo : IsOpen D) (hDc : f1IsConic D) (hDsec : D ⊆ f1ConicSector) (hq₁ : q₁ ∈ D)
    (hVo : IsOpen V) (hVc : f1IsConic V)
    (hCont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Ψ x.1 x.2) (Ω₀ ×ˢ D))
    (hSm : ∀ p ∈ Ω₀, ∀ q ∈ D, ∀ c : ℂ, c ≠ 0 → Ψ p (q.1, c • q.2) = ((Ψ p q).1, c • (Ψ p q).2))
    (hHit : Ψ p₁ q₁ ∈ V) :
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (U' : Set F1PhasePt),
      IsOpen Ω' ∧ p₁ ∈ Ω' ∧ Ω' ⊆ Ω₀ ∧ IsOpen U' ∧ f1IsConic U' ∧ q₁ ∈ U' ∧ U' ⊆ D ∧
      ∀ p ∈ Ω', Set.MapsTo (Ψ p) U' V := by
  let y₁ := f1PhaseToContact q₁; have hq₁_sec : q₁ ∈ f1ConicSector := hDsec hq₁
  have hq₁'_D : f1ContactToPhase y₁ 1 ∈ D := (s32c_c2p_one q₁ hq₁_sec) ▸ hDc q₁ hq₁ (q₁.2 0)⁻¹ (inv_ne_zero hq₁_sec)
  have hq₁'_V : Ψ p₁ (f1ContactToPhase y₁ 1) ∈ V := by
    rw [← s32c_c2p_one q₁ hq₁_sec, hSm p₁ hp₁ q₁ hq₁ _ (inv_ne_zero hq₁_sec)]
    exact hVc _ hHit _ (inv_ne_zero hq₁_sec)
  let g : H1PassiveParameterV1 k × P9Pt → H1PassiveParameterV1 k × F1PhasePt := fun z => (z.1, f1ContactToPhase z.2 1)
  have hg_cont : Continuous g := continuous_fst.prodMk (s32c_c2p_one_cont.comp continuous_snd)
  have hSo : IsOpen (g ⁻¹' ((Ω₀ ×ˢ D) ∩ (fun x : H1PassiveParameterV1 k × F1PhasePt => Ψ x.1 x.2) ⁻¹' V)) :=
    (hCont.isOpen_inter_preimage (hΩ₀.prod hDo) hVo).preimage hg_cont
  obtain ⟨Ω', W, hΩ'o, hWo, hp₁', hy₁', hSub⟩ := isOpen_prod_iff.mp hSo p₁ y₁ ⟨⟨hp₁, hq₁'_D⟩, hq₁'_V⟩
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hWo y₁ hy₁'
  let U' := h2ConicTube (p9ToH2Pt y₁) r
  refine ⟨Ω', U', hΩ'o, hp₁', fun p hp => (hSub (show (p, y₁) ∈ Ω' ×ˢ W from ⟨hp, hy₁'⟩)).1.1,
    (s32c_h2ConicTube_props y₁ r).1, (s32c_h2ConicTube_props y₁ r).2.1,
    by dsimp only [U']; rw [s32c_h2ConicTube_eq_lift]; exact ⟨hq₁_sec, Metric.mem_ball_self hr⟩,
    fun q hq => by
      dsimp only [U'] at hq; rw [s32c_h2ConicTube_eq_lift] at hq
      have hM := hSub (show (p₁, f1PhaseToContact q) ∈ Ω' ×ˢ W from ⟨hp₁', hBall hq.2⟩)
      exact (s32c_tube_eq hq.1) ▸ hDc _ hM.1.2 (q.2 0) hq.1,
    fun p hp q hq => by
      dsimp only [U'] at hq; rw [s32c_h2ConicTube_eq_lift] at hq
      have hM := hSub (show (p, f1PhaseToContact q) ∈ Ω' ×ˢ W from ⟨hp, hBall hq.2⟩)
      rw [← s32c_tube_eq hq.1, hSm p hM.1.1 _ hM.1.2 (q.2 0) hq.1]
      exact hVc _ hM.2 (q.2 0) hq.1⟩

private lemma s32c_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm
private lemma s32c_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma s32c_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private lemma s32c_localOpMap_comp {A B C : Set F1PhasePt} {φ₁ φ₂ : F1ZSym → F1ZSym} {Φ₁ Φ₂ : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap A B φ₁ (fun f q => f (Φ₁ q))) (h2 : f1IsLocalOpMap B C φ₂ (fun f q => f (Φ₂ q)))
    (hMap2 : Set.MapsTo Φ₂ C B) :
    f1IsLocalOpMap A C (fun P => φ₂ (φ₁ P)) (fun f q => f (Φ₁ (Φ₂ q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    s32c_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => s32c_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => s32c_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq => by
      rw [(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq]; exact (h1.2.2.2.2.1 m P hP).2 (Φ₂ q) (hMap2 hq)⟩,
    fun m n P Q hP hQ => s32c_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1),
    fun m P hP => s32c_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1)⟩

private lemma s32c_g5IsNormUnit_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (h : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V P :=
  ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U V P hVo hVc hsub h.1,
   ⟨fun d hd q hq => h.2.1.1 d hd q (hsub hq), fun q hq => h.2.1.2 q (hsub hq)⟩,
   s32c_f1ZEqOn_mono hsub h.2.2.1, s32c_f1ZEqOn_mono hsub h.2.2.2⟩

private lemma s32c_g5IsNormUnit_prod (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym} (hP : g5IsNormalizedUnitary U P) (hQ : g5IsNormalizedUnitary U Q) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 P Q) := by
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hUo := hP.1.2.1
  have hPQ : f1ZIsAnalytic 0 U (f1ZProd 0 0 P Q) := by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 U P Q hP.1 hQ.1
  have hPs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U P hP.1
  have hQs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U Q hQ.1
  have hQsPs : f1ZIsAnalytic 0 U (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P)) := by
    simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 U _ _ hQs hPs
  have h1st : f1FirstUnitClass U (f1ZProd 0 0 P Q) := ⟨hPQ.1, fun q hq => by
    have h0 : f1ZProd 0 0 P Q 0 q.1 q.2 = P 0 q.1 q.2 * Q 0 q.1 q.2 := by
      simp [f1ZProd, f1OfDrop, f1DropProd, f1ToDrop, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece]
    rw [h0, hP.2.1.2 q hq, hQ.2.1.2 q hq, one_mul]⟩
  have hAdj : f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 P Q)) (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P)) := by
    simpa using h7.2.2.2.2.2.2.2.2.2.2.2.1 U 0 0 P Q hP.1 hQ.1
  have hL : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 P Q)) (f1ZProd 0 0 P Q)) f1ZOne :=
    s32c_f1ZEqOn_trans (h7.1 U hUo 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s32c_f1ZEqOn_trans (by simpa using h7.2.2.1 U 0 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) (f1ZProd 0 0 P Q) hQs hPs hPQ)
        (s32c_f1ZEqOn_trans (h7.1 U hUo 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 Q) _ Q (fun _ _ _ => rfl)
          (s32c_f1ZEqOn_trans (s32c_f1ZEqOn_symm (by simpa using h7.2.2.1 U 0 0 0 (f1ZAdjoint 0 P) P Q hPs hP.1 hQ.1))
            (s32c_f1ZEqOn_trans (h7.1 U hUo 0 0 _ _ _ _ hP.2.2.1 (fun _ _ _ => rfl)) (h7.2.2.2.1 U 0 Q hQ.1)))) hQ.2.2.1))
  have hR : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 P Q) (f1ZAdjoint 0 (f1ZProd 0 0 P Q))) f1ZOne :=
    s32c_f1ZEqOn_trans (h7.1 U hUo 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s32c_f1ZEqOn_trans (by simpa using h7.2.2.1 U 0 0 0 P Q (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P)) hP.1 hQ.1 hQsPs)
        (s32c_f1ZEqOn_trans (h7.1 U hUo 0 0 P P _ (f1ZAdjoint 0 P) (fun _ _ _ => rfl)
          (s32c_f1ZEqOn_trans (s32c_f1ZEqOn_symm (by simpa using h7.2.2.1 U 0 0 0 Q (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) hQ.1 hQs hPs))
            (s32c_f1ZEqOn_trans (h7.1 U hUo 0 0 _ _ _ _ hQ.2.2.2 (fun _ _ _ => rfl)) (h7.2.2.2.1 U 0 (f1ZAdjoint 0 P) hPs)))) hP.2.2.2))
  exact ⟨hPQ, h1st, hL, hR⟩

private lemma s32c_g5IsNormUnit_map (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hF1 : T_f_1_local_model_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hL : f1IsLocalOpMap D_src D_tgt φ (fun f q => f (Φ q))) (hMap : Set.MapsTo Φ D_tgt D_src)
    {P : F1ZSym} (hP : g5IsNormalizedUnitary D_src P) : g5IsNormalizedUnitary D_tgt (φ P) := by
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hφP := hL.2.2.2.2.1 0 P hP.1
  have hPs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 D_src P hP.1
  have hUo := hφP.1.2.1
  have hAdj : f1ZEqOn D_tgt (f1ZAdjoint 0 (φ P)) (φ (f1ZAdjoint 0 P)) := s32c_f1ZEqOn_symm (hL.2.2.2.2.2.2 0 P hP.1)
  refine ⟨hφP.1, ⟨hφP.1.1, fun q hq => by have h := hφP.2 q hq; dsimp only [f1Principal] at h; rw [h]; exact hP.2.1.2 (Φ q) (hMap hq)⟩, ?_, ?_⟩
  · exact s32c_f1ZEqOn_trans (h7.1 D_tgt hUo 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s32c_f1ZEqOn_trans (s32c_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 P) P hPs hP.1))
        (s32c_f1ZEqOn_trans (hL.1 _ _ hP.2.2.1) hL.2.1))
  · exact s32c_f1ZEqOn_trans (h7.1 D_tgt hUo 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s32c_f1ZEqOn_trans (s32c_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 P (f1ZAdjoint 0 P) hP.1 hPs))
        (s32c_f1ZEqOn_trans (hL.1 _ _ hP.2.2.2) hL.2.1))

private lemma s32c_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {m : ℤ} {T T' P P' : F1ZSym} (hT : f1ZEqOn U T T') (hP : f1ZEqOn U P P') :
    f1ZEqOn U (g5Ad T m P) (g5Ad T' m P') :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m T T' P P' hT hP)
    (hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc 0 T T' hT)

private lemma s32c_g5Ad_mul (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {m : ℤ} {T₁ T₂ P : F1ZSym}
    (hT₁ : f1ZIsAnalytic 0 U T₁) (hT₂ : f1ZIsAnalytic 0 U T₂) (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (g5Ad (f1ZProd 0 0 T₁ T₂) m P) (g5Ad T₁ m (g5Ad T₂ m P)) := by
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hUo := hT₁.2.1; have hT₁s := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U T₁ hT₁
  have hT₂s := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U T₂ hT₂
  have hT₂P : f1ZIsAnalytic m U (f1ZProd 0 m T₂ P) := by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m U T₂ P hT₂ hP
  have hAdj : f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 T₁ T₂)) (f1ZProd 0 0 (f1ZAdjoint 0 T₂) (f1ZAdjoint 0 T₁)) := by
    simpa using h7.2.2.2.2.2.2.2.2.2.2.2.1 U 0 0 T₁ T₂ hT₁ hT₂
  have hA1 : f1ZEqOn U (f1ZProd 0 m (f1ZProd 0 0 T₁ T₂) P) (f1ZProd 0 m T₁ (f1ZProd 0 m T₂ P)) := by
    simpa using h7.2.2.1 U 0 0 m T₁ T₂ P hT₁ hT₂ hP
  have hA2 : f1ZEqOn U (f1ZProd m 0 (f1ZProd 0 m T₁ (f1ZProd 0 m T₂ P)) (f1ZProd 0 0 (f1ZAdjoint 0 T₂) (f1ZAdjoint 0 T₁)))
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m T₁ (f1ZProd 0 m T₂ P)) (f1ZAdjoint 0 T₂)) (f1ZAdjoint 0 T₁)) := by
    simpa using s32c_f1ZEqOn_symm (h7.2.2.1 U m 0 0 (f1ZProd 0 m T₁ (f1ZProd 0 m T₂ P)) (f1ZAdjoint 0 T₂) (f1ZAdjoint 0 T₁)
      (by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m U T₁ _ hT₁ hT₂P) hT₂s hT₁s)
  have hA3 : f1ZEqOn U (f1ZProd m 0 (f1ZProd 0 m T₁ (f1ZProd 0 m T₂ P)) (f1ZAdjoint 0 T₂)) (f1ZProd 0 m T₁ (g5Ad T₂ m P)) := by
    simpa [g5Ad] using h7.2.2.1 U 0 m 0 T₁ (f1ZProd 0 m T₂ P) (f1ZAdjoint 0 T₂) hT₁ hT₂P hT₂s
  exact s32c_f1ZEqOn_trans (h7.1 U hUo m 0 _ _ _ _ hA1 hAdj)
    (s32c_f1ZEqOn_trans hA2 (h7.1 U hUo m 0 _ _ _ _ hA3 (fun _ _ _ => rfl)))

private lemma s32c_localOpMap_g5Ad (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E}
    (hL : f1IsLocalOpMap D_src D_tgt φ E) {m : ℤ} {T P : F1ZSym}
    (hT : f1ZIsAnalytic 0 D_src T) (hP : f1ZIsAnalytic m D_src P) :
    f1ZEqOn D_tgt (φ (g5Ad T m P)) (g5Ad (φ T) m (φ P)) := by
  have hTP : f1ZIsAnalytic m D_src (f1ZProd 0 m T P) := by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m D_src T P hT hP
  have hTs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 D_src T hT
  have hUo := (hL.2.2.2.2.1 0 T hT).1.2.1
  exact s32c_f1ZEqOn_trans (hL.2.2.2.2.2.1 m 0 (f1ZProd 0 m T P) (f1ZAdjoint 0 T) hTP hTs)
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 D_tgt hUo m 0 _ _ _ _ (hL.2.2.2.2.2.1 0 m T P hT hP) (hL.2.2.2.2.2.2 0 T hT))

private lemma s32c_f4Family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic d Ω U A) (hEq : ∀ p ∈ Ω, f1ZEqOn U (A p) (B p)) :
    f4FamilyIsAnalytic d Ω U B := by
  refine ⟨⟨hA.1.1, hA.1.2.1, hA.1.2.2.1, fun p hp m hm q hq => by rw [← hEq p hp m q hq]; exact hA.1.2.2.2.1 p hp m hm q hq,
    fun r => ⟨fun x hx => ((hA.1.2.2.2.2 r).1 x hx).congr (Filter.eventually_of_mem ((hA.1.1.prod hA.1.2.1).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq t ht => by
      dsimp only [f1ZPiece]; rw [← hEq p hp _ (q.1, t • q.2) (hA.1.2.2.1 q hq t ht), ← hEq p hp _ q hq]
      exact (hA.1.2.2.2.2 r).2 p hp q hq t ht⟩⟩, fun S K hSc hSsub hKc hKsub => ?_⟩
  obtain ⟨M, A0, hM0, hA0, hG⟩ := hA.2 S K hSc hSsub hKc hKsub
  exact ⟨M, A0, hM0, hA0, fun p hp => ⟨(hG p hp).1, (hG p hp).2.1, fun r q hq => by
    dsimp only [f1ToDrop]; rw [← hEq p (hSsub hp) _ q (hKsub hq)]; exact (hG p hp).2.2 r q hq⟩⟩

private lemma s32c_f4Family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic d Ω U A) (hB : f4FamilyIsAnalytic d Ω U B) :
    f4FamilyIsAnalytic d Ω U (fun p => f1ZSub (A p) (B p)) := by
  refine ⟨⟨hA.1.1, hA.1.2.1, hA.1.2.2.1, fun p hp m hm q hq => by
      dsimp only [f1ZSub]; rw [hA.1.2.2.2.1 p hp m hm q hq, hB.1.2.2.2.1 p hp m hm q hq, sub_self],
    fun r => ⟨(hA.1.2.2.2.2 r).1.sub (hB.1.2.2.2.2 r).1, fun p hp q hq t ht => by
      dsimp only [f1ZPiece, f1ZSub]
      rw [show A p (d - r) q.1 (t • q.2) = t ^ (d - r) * A p (d - r) q.1 q.2 from (hA.1.2.2.2.2 r).2 p hp q hq t ht,
        show B p (d - r) q.1 (t • q.2) = t ^ (d - r) * B p (d - r) q.1 q.2 from (hB.1.2.2.2.2 r).2 p hp q hq t ht, mul_sub]⟩⟩,
    fun S K hSc hSsub hKc hKsub => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hA.2 S K hSc hSsub hKc hKsub
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hB.2 S K hSc hSsub hKc hKsub
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun p hp => ⟨add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r q hq => ?_⟩⟩
  have h1 := (hG1 p hp).2.2 r q hq; have h2 := (hG2 p hp).2.2 r q hq
  have hp1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA1.le (le_max_left _ _) r
  have hp2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA2.le (le_max_right _ _) r
  calc ‖f1ToDrop d (f1ZSub (A p) (B p)) r q.1 q.2‖
      ≤ ‖f1ToDrop d (A p) r q.1 q.2‖ + ‖f1ToDrop d (B p) r q.1 q.2‖ := norm_sub_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add h1 h2
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial := by gcongr
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma s32c_f4Family_constCoordY {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY c) := by
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ d hd _ _ => by dsimp only [f1ZCoordY, f1OfDrop]; split_ifs with h; omega; rfl,
    fun r => ⟨?_, fun _ _ q _ t _ => by cases r <;> simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]⟩⟩,
    fun _ K _ _ hKc _ => ?_⟩
  · cases r with
    | zero =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordY c (0 - (0 : ℕ)) x.2.1 x.2.2) = fun x => x.2.1 c from funext fun x => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]]
      exact (((ContinuousLinearMap.proj (R := ℂ) c).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticOnNhd (Ω ×ˢ U)
    | succ r' =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 from funext fun x => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]]
      exact analyticOnNhd_const
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun _ _ => ⟨le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (le_trans (norm_le_pi_norm q.1 c) (le_trans (le_max_left ‖q.1‖ ‖q.2‖) (hM q hq))) (le_max_right 0 M)
    | succ r' =>
      have h0 : f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = 0 := by simp [f1ZCoordY, f1OfDrop, f1DropQ0]
      change ‖f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _; rw [h0, norm_zero]; positivity

private lemma s32c_f4Family_constCoordP {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f4FamilyIsAnalytic 1 Ω U (fun _ => f1ZCoordP c) := by
  have hZero : ∀ (r' : ℕ) (y p : F1Coord), f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) y p = 0 := fun r' y p => by
    have hnz : ¬ (1 + (r' : ℤ) ≤ 0) := by omega
    simp [f1ZCoordP, f1OfDrop, f1DropQ0, hnz]
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ d hd _ _ => by dsimp only [f1ZCoordP, f1OfDrop]; split_ifs with h; omega; rfl,
    fun r => ⟨?_, fun _ _ q _ t _ => by
      cases r with
      | zero => simp [f1ZPiece, f1ZCoordP, f1OfDrop, f1DropQ0]
      | succ r' => dsimp only [f1ZPiece]; rw [hZero r', hZero r', mul_zero]⟩⟩,
    fun _ K _ _ hKc _ => ?_⟩
  · cases r with
    | zero =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordP c (1 - (0 : ℕ)) x.2.1 x.2.2) = fun x => x.2.2 c from funext fun x => by simp [f1ZCoordP, f1OfDrop, f1DropQ0]]
      exact (((ContinuousLinearMap.proj (R := ℂ) c).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticOnNhd (Ω ×ˢ U)
    | succ r' =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 from funext fun x => hZero r' x.2.1 x.2.2]
      exact analyticOnNhd_const
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun _ _ => ⟨le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (le_trans (norm_le_pi_norm q.2 c) (le_trans (le_max_right ‖q.1‖ ‖q.2‖) (hM q hq))) (le_max_right 0 M)
    | succ r' =>
      change ‖f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _; rw [hZero r' q.1 q.2, norm_zero]; positivity

private lemma s32c_f4Family_const_of_analytic {m : ℤ} {U : Set F1PhasePt} {A : F1ZSym}
    (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m (Set.univ : Set ℂ) U (fun _ => A) := by
  refine ⟨⟨isOpen_univ, hA.2.1, hA.2.2.1, fun _ _ d hd q hq => hA.1 d hd q hq,
    fun r => ⟨(hA.2.2.2.1 r).1.comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticOnNhd (Set.univ ×ˢ U)) (fun _ hx => hx.2),
      fun _ _ q hq t ht => (hA.2.2.2.1 r).2 q hq t ht⟩⟩, fun _ K _ _ hKc hKsub => ?_⟩
  obtain ⟨M, A0, hM0, hA0, hG⟩ := hA.2.2.2.2 K hKc hKsub
  exact ⟨M, A0, hM0, hA0, fun _ _ => ⟨hM0, hA0, hG⟩⟩

private lemma s32c_f4Family_fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : E → F1ZSym} (hA : f4FamilyIsAnalytic d Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic d U (A p) := by
  refine ⟨fun m hm q hq => hA.1.2.2.2.1 p hp m hm q hq,
    ⟨hA.1.2.1, hA.1.2.2.1,
     fun r => ⟨(hA.1.2.2.2.2 r).1.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun _ hq => ⟨hp, hq⟩),
       fun q hq t ht => (hA.1.2.2.2.2 r).2 p hp q hq t ht⟩,
     fun K hKc hKsub => ?_⟩⟩
  obtain ⟨M, A0, _, _, hG⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hKsub
  exact ⟨M, A0, (hG p rfl).1, (hG p rfl).2.1, (hG p rfl).2.2⟩

private lemma s32c_sheafLocal_family_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Ω : Set E} {U_src U_tgt : Set F1PhasePt} {op : E → F1ZSym → F1ZSym} {Ψ : E → F1PhasePt → F1PhasePt}
    (hSo : IsOpen U_src) (hSc : f1IsConic U_src) (hTo : IsOpen U_tgt) (hTc : f1IsConic U_tgt)
    (hSL : ∀ p ∈ Ω, Set.MapsTo (Ψ p) U_tgt U_src ∧ f1IsSheafLocalOpMap U_src U_tgt (op p) (Ψ p))
    (hY : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω U_tgt (fun p => op p (f1ZCoordY c)))
    (hP : ∀ c : Fin 3, f4FamilyIsAnalytic 1 Ω U_tgt (fun p => op p (f1ZCoordP c))) :
    ContinuousOn (fun x : E × F1PhasePt => Ψ x.1 x.2) (Ω ×ˢ U_tgt) := by
  have hCY : ∀ c : Fin 3, ContinuousOn (fun x : E × F1PhasePt => (Ψ x.1 x.2).1 c) (Ω ×ˢ U_tgt) := fun c =>
    (((hY c).1.2.2.2.2 0).1.continuousOn).congr fun x hx => by
      have hL := (hSL x.1 hx.1).2 U_src U_tgt hSo hSc subset_rfl hTo hTc subset_rfl (hSL x.1 hx.1).1
      have hPr := (hL.2.2.2.2.1 0 (f1ZCoordY c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_src hSo hSc).2.1 c)).2 x.2 hx.2
      dsimp only [f1ZPiece, f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] at hPr ⊢; simpa using hPr.symm
  have hCP : ∀ c : Fin 3, ContinuousOn (fun x : E × F1PhasePt => (Ψ x.1 x.2).2 c) (Ω ×ˢ U_tgt) := fun c =>
    (((hP c).1.2.2.2.2 0).1.continuousOn).congr fun x hx => by
      have hL := (hSL x.1 hx.1).2 U_src U_tgt hSo hSc subset_rfl hTo hTc subset_rfl (hSL x.1 hx.1).1
      have hPr := (hL.2.2.2.2.1 1 (f1ZCoordP c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_src hSo hSc).2.2 c)).2 x.2 hx.2
      dsimp only [f1ZPiece, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] at hPr ⊢; simpa using hPr.symm
  exact (continuousOn_pi.mpr hCY).prodMk (continuousOn_pi.mpr hCP)

private lemma s32c_id_localDarboux {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (hUsec : U ⊆ f1ConicSector) :
    ∀ q0 ∈ U, let y0' := f1PhaseToContact q0
      ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
        0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧ AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
        AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧ c_c y0' ≠ 0 ∧
        (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt, p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y0') r0 ⊆ U ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ U ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, id q = f1ContactSymplect Φ_c c_c q := fun q0 hq0 => by
  let y0' := f1PhaseToContact q0; have h1U : f1ContactToPhase y0' 1 ∈ U := (s32c_c2p_one q0 (hUsec hq0)) ▸ hUc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero (hUsec hq0))
  obtain ⟨r0, hr0, hB⟩ := Metric.isOpen_iff.mp (hUo.preimage s32c_c2p_one_cont) y0' h1U
  have hTube : h2ConicTube (p9ToH2Pt y0') r0 ⊆ U := fun q hq => by
    rw [s32c_h2ConicTube_eq_lift] at hq; exact (s32c_tube_eq hq.1) ▸ hUc _ (hB hq.2) (q.2 0) hq.1
  refine ⟨r0, id, id, fun _ => 1, hr0, analyticOnNhd_id, analyticOnNhd_id, analyticOnNhd_const, one_ne_zero,
    fun y _ v => by simp [fderiv_id], Filter.Eventually.of_forall fun _ => rfl, Filter.Eventually.of_forall fun _ => rfl,
    hTube, hTube, fun q hq => ?_⟩
  rw [s32c_h2ConicTube_eq_lift] at hq
  exact Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq.1])

private lemma s32c_id_sheafLocal (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (U : Set F1PhasePt) :
    f1IsSheafLocalOpMap U U id id := fun V1 V2 _ _ _ h2o h2c _ hMap =>
  ⟨fun _ _ h => s32c_f1ZEqOn_mono hMap h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun m P hP => ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 m V1 V2 P h2o h2c hMap hP, fun _ _ => rfl⟩,
   fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma s32c_euler_ad_on_sub (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    {U V : Set F1PhasePt} {ψ : F1ZSym → F1ZSym} (hUsec : U ⊆ f1ConicSector)
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVsub : V ⊆ U)
    (hLoc : ∀ W ⊆ U, IsOpen W → f1IsConic W → f1IsLocalOpMap W W ψ id)
    (hDiff : ∀ c : Fin 3, f1ZIsAnalytic 0 U (f4CoordDiff (fun _ : ℂ => ψ) 0 c))
    {m : ℤ} {A : F1ZSym} (hA : f1ZIsAnalytic m V A) :
    f1ZEqOn V (ψ A) (g5Ad (f1EulerInnerUnit (f4CoordDiff (fun _ : ℂ => ψ) 0)) m A) :=
  ((hF8.2.2.2.2.2.2 ℂ Set.univ V (fun _ => ψ) isOpen_univ hVo hVc (hVsub.trans hUsec)
    (fun _ _ W hW hWo hWc => hLoc W (hW.trans hVsub) hWo hWc)
    (fun c => s32c_f4Family_const_of_analytic (hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U V _ hVo hVc hVsub (hDiff c)))).2.2.1 0 trivial).2.2.2.2.1 m A hA

/-! ### Section 2: Fiberwise `TOp` Existence and General `D3` Associator Descent -/

private lemma s32c_TOp_fiber_package
    (hS2c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {n : ℕ} {Lam : ℂ} {R Rbar : IndependentOperatorTuple (Fin n)} {J_rev : CalibratedAffineHom (Fin n) (Fin n)}
    {chartSwap : Fin n → Fin n} {JOp JOpInv : Fin n → F1ZSym → F1ZSym} {ΦInv : Fin n → F1PhasePt → F1PhasePt}
    (hR : IsIndependentOperatorObjectV2 Lam R) (hRbar : IsIndependentOperatorObjectV2 Lam Rbar)
    (hJrev : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev)
    (hDtgt : ∀ i, opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i))
    (hJ : ∀ i,
      f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i)) (JOp i) (opCompPhaseMap Rbar J_rev i (chartSwap i)) ∧
      f1IsSheafLocalOpMap (opCompDtgt Rbar R J_rev i (chartSwap i)) (Rbar.UOp i) (JOpInv i) (ΦInv i) ∧
      Set.MapsTo (opCompPhaseMap Rbar J_rev i (chartSwap i)) (opCompDtgt Rbar R J_rev i (chartSwap i)) (Rbar.UOp i) ∧
      Set.MapsTo (ΦInv i) (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i)) ∧
      (∀ q ∈ opCompDtgt Rbar R J_rev i (chartSwap i), ΦInv i (opCompPhaseMap Rbar J_rev i (chartSwap i) q) = q) ∧
      (∀ w ∈ Rbar.UOp i, opCompPhaseMap Rbar J_rev i (chartSwap i) (ΦInv i w) = w) ∧
      (∀ w ∈ Rbar.UOp i, ∀ c : ℂ, c ≠ 0 → ΦInv i (w.1, c • w.2) = ((ΦInv i w).1, c • (ΦInv i w).2))) :
    (∀ i, AnalyticOnNhd ℂ (opCompPhaseMap Rbar J_rev i (chartSwap i)) (R.UOp (chartSwap i)) ∧ AnalyticOnNhd ℂ (ΦInv i) (Rbar.UOp i)) ∧
    (∀ i1 i2 : Fin n, let Dov := opCompDov Rbar R J_rev i1 i2 (chartSwap i1) (chartSwap i2)
      ∃ T : F1ZSym, g5IsNormalizedUnitary Dov T ∧
        ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 (chartSwap i2) (f1ContactSymplect (R.phiY (chartSwap i1) (chartSwap i2)) (R.cY (chartSwap i1) (chartSwap i2)) q)) V_tgt V_src →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp i1 (Rbar.phiOp i1 i2 P)) (g5Ad T m (R.phiOp (chartSwap i1) (chartSwap i2) (JOp i2 P)))) ∧
    (∀ (TOp : Fin n → Fin n → F1ZSym),
      (∀ i1 i2 : Fin n, let Dov := opCompDov Rbar R J_rev i1 i2 (chartSwap i1) (chartSwap i2)
        g5IsNormalizedUnitary Dov (TOp i1 i2) ∧
        ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 (chartSwap i2) (f1ContactSymplect (R.phiY (chartSwap i1) (chartSwap i2)) (R.cY (chartSwap i1) (chartSwap i2)) q)) V_tgt V_src →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp i1 (Rbar.phiOp i1 i2 P)) (g5Ad (TOp i1 i2) m (R.phiOp (chartSwap i1) (chartSwap i2) (JOp i2 P)))) →
      ∀ i1 i2 i3 : Fin n, let D3 := opCompD3 Rbar R J_rev i1 i2 i3 (chartSwap i1) (chartSwap i2) (chartSwap i3)
        f1ZEqOn D3 (f1ZProd 0 0 (f1ZProd 0 0 (TOp i1 i2) (R.phiOp (chartSwap i1) (chartSwap i2) (TOp i2 i3))) (R.COp (chartSwap i1) (chartSwap i2) (chartSwap i3)))
          (f1ZProd 0 0 (JOp i1 (Rbar.COp i1 i2 i3)) (TOp i1 i3))) := by
  obtain ⟨hAnJ, hDovG, hD3G⟩ := hS2c1.2 hR hRbar hJrev hDtgt hJ
  have hPhiR_cont : ∀ a b, ContinuousOn (f1ContactSymplect (R.phiY a b) (R.cY a b)) (R.OOp a b) := fun a b =>
    (hS2c1.1 (hR.1.1 b).1 (hR.1.1 b).2 (hR.1.2.1 a b).1 (hR.1.2.1 a b).2.1 (fun q hq => (hR.1.2.1 b a).2.2 ((hR.2.2.2.2.2.1 a b).2 hq)) (hR.2.1 a b)).continuousOn
  have hPhiRb_cont : ∀ a b, ContinuousOn (f1ContactSymplect (Rbar.phiY a b) (Rbar.cY a b)) (Rbar.OOp a b) := fun a b =>
    (hS2c1.1 (hRbar.1.1 b).1 (hRbar.1.1 b).2 (hRbar.1.2.1 a b).1 (hRbar.1.2.1 a b).2.1 (fun q hq => (hRbar.1.2.1 b a).2.2 ((hRbar.2.2.2.2.2.1 a b).2 hq)) (hRbar.2.1 a b)).continuousOn
  refine ⟨hAnJ, fun i1 i2 => ?_, fun TOp hTOp i1 i2 i3 => ?_⟩
  · let j1 := chartSwap i1; let j2 := chartSwap i2; let Dov := opCompDov Rbar R J_rev i1 i2 j1 j2
    let Φ_R : F1PhasePt → F1PhasePt := fun q => opCompPhaseMap Rbar J_rev i2 j2 (f1ContactSymplect (R.phiY j1 j2) (R.cY j1 j2) q)
    let Φ_L : F1PhasePt → F1PhasePt := fun q => f1ContactSymplect (Rbar.phiY i1 i2) (Rbar.cY i1 i2) (opCompPhaseMap Rbar J_rev i1 j1 q)
    obtain ⟨hDo, hDc, hDsec, hCoc, hLD⟩ := hDovG i1 i2
    have hSL_psi1 : f1IsSheafLocalOpMap (Rbar.UOp i2) Dov (fun P => R.phiOp j1 j2 (JOp i2 P)) Φ_R :=
      hB2a.2.2.2.2.1 (Rbar.UOp i2) (R.UOp j2) Dov (JOp i2) (R.phiOp j1 j2)
        (opCompPhaseMap Rbar J_rev i2 j2) (f1ContactSymplect (R.phiY j1 j2) (R.cY j1 j2))
        (hR.1.1 j2).1 (hR.1.1 j2).2 (hAnJ i2).1.continuousOn (fun q _ c hc => s32c_opCompPhaseMap_smul Rbar J_rev i2 j2 q hc)
        (fun q hq => (hR.1.2.1 j2 j1).2.2 ((hR.2.2.2.2.2.1 j1 j2).2 hq.1)) (by simpa [hDtgt i2] using (hJ i2).1)
        (fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => hR.2.1 j1 j2 V1 V2 h1 h2 h3 h4 h5 (h6.trans fun _ h => h.1) h7)
    have hSL_L : f1IsSheafLocalOpMap (Rbar.UOp i2) Dov (fun P => JOp i1 (Rbar.phiOp i1 i2 P)) Φ_L :=
      hB2a.2.2.2.2.1 (Rbar.UOp i2) (Rbar.OOp i1 i2) Dov (Rbar.phiOp i1 i2) (JOp i1)
        (f1ContactSymplect (Rbar.phiY i1 i2) (Rbar.cY i1 i2)) (opCompPhaseMap Rbar J_rev i1 j1)
        (hRbar.1.2.1 i1 i2).1 (hRbar.1.2.1 i1 i2).2.1 (hPhiRb_cont i1 i2) (fun q _ c hc => s32c_contactSymplect_smul _ _ q hc)
        (fun q hq => hq.2.2.2.2.2.1) (hRbar.2.1 i1 i2)
        (fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => (hJ i1).1 V1 V2 h1 h2 (h3.trans (hRbar.1.2.1 i1 i2).2.2) h4 h5
          (h6.trans fun _ h => by rw [hDtgt i1]; exact (hR.1.2.1 j1 j2).2.2 h.1) h7)
    have hSL_psi2 : f1IsSheafLocalOpMap (Rbar.UOp i2) Dov (fun P => JOp i1 (Rbar.phiOp i1 i2 P)) Φ_R := fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => by
      have hL := hSL_L V1 V2 h1 h2 h3 h4 h5 h6 (fun q hq => by have hC : Φ_L q = Φ_R q := hCoc q (h6 hq); rw [hC]; exact h7 hq)
      exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1, fun q hq => by
        have hC : Φ_L q = Φ_R q := hCoc q (h6 hq); rw [(hL.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hC]⟩, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := hC2a.2.2.2.2.2 (Rbar.UOp i2) Dov Φ_R
      (fun P => R.phiOp j1 j2 (JOp i2 P)) (fun P => JOp i1 (Rbar.phiOp i1 i2 P))
      (hRbar.1.1 i2).1 (hRbar.1.1 i2).2 (hRbar.2.2.2.2.1 i2).1 hDo hDc hDsec hLD hSL_psi1 hSL_psi2
    exact ⟨T, ⟨h1, h2, h3, h4⟩, h5⟩
  · let j1 := chartSwap i1; let j2 := chartSwap i2; let j3 := chartSwap i3
    let D3 := opCompD3 Rbar R J_rev i1 i2 i3 j1 j2 j3
    let Φ_3 : F1PhasePt → F1PhasePt := fun q => opCompPhaseMap Rbar J_rev i3 j3 (f1ContactSymplect (R.phiY j1 j3) (R.cY j1 j3) q)
    obtain ⟨hD3o, hD3c, hD3sec, hD3_12, hD3_13, hD3_23, hD3_LD⟩ := hD3G i1 i2 i3
    let LHS := f1ZProd 0 0 (f1ZProd 0 0 (TOp i1 i2) (R.phiOp j1 j2 (TOp i2 i3))) (R.COp j1 j2 j3)
    let RHS := f1ZProd 0 0 (JOp i1 (Rbar.COp i1 i2 i3)) (TOp i1 i3)
    have hT12_u : g5IsNormalizedUnitary D3 (TOp i1 i2) := s32c_g5IsNormUnit_mono hB2a hD3o hD3c hD3_12 (hTOp i1 i2).1
    have hT13_u : g5IsNormalizedUnitary D3 (TOp i1 i3) := s32c_g5IsNormUnit_mono hB2a hD3o hD3c hD3_13 (hTOp i1 i3).1
    have hT23_u : g5IsNormalizedUnitary D3 (R.phiOp j1 j2 (TOp i2 i3)) :=
      s32c_g5IsNormUnit_map hB2a hF1 (hR.2.1 j1 j2 (opCompDov Rbar R J_rev i2 i3 j2 j3) D3
        (hDovG i2 i3).1 (hDovG i2 i3).2.1 (fun _ h => (hR.1.2.1 j2 j3).2.2 h.1)
        hD3o hD3c (fun _ h => (hR.1.2.2.1 j1 j2 j3).2.2.1 h.1) hD3_23) hD3_23 (hTOp i2 i3).1
    have hCR_u : g5IsNormalizedUnitary D3 (R.COp j1 j2 j3) := by
      have hC := hR.1.2.2.2.2.2.2.2.1 j1 j2 j3; exact s32c_g5IsNormUnit_mono hB2a hD3o hD3c (fun _ h => h.1) ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2⟩
    have hCRbar_u : g5IsNormalizedUnitary D3 (JOp i1 (Rbar.COp i1 i2 i3)) := by
      have hC := hRbar.1.2.2.2.2.2.2.2.1 i1 i2 i3
      exact s32c_g5IsNormUnit_map hB2a hF1 ((hJ i1).1 (Rbar.O3Op i1 i2 i3) D3
        (hRbar.1.2.2.1 i1 i2 i3).1 (hRbar.1.2.2.1 i1 i2 i3).2.1 (((hRbar.1.2.2.1 i1 i2 i3).2.2.1).trans (hRbar.1.2.1 i1 i2).2.2)
        hD3o hD3c (fun _ h => by rw [hDtgt i1]; exact (hR.1.2.1 j1 j2).2.2 ((hR.1.2.2.1 j1 j2 j3).2.2.1 h.1))
        (fun _ h => h.2.2.2.2.2.2.2)) (fun _ h => h.2.2.2.2.2.2.2) ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2⟩
    have hLHS_u := s32c_g5IsNormUnit_prod hF1 hB2a (s32c_g5IsNormUnit_prod hF1 hB2a hT12_u hT23_u) hCR_u
    have hRHS_u := s32c_g5IsNormUnit_prod hF1 hB2a hCRbar_u hT13_u
    have hSL_psi1 : f1IsSheafLocalOpMap (Rbar.UOp i3) D3 (fun P => R.phiOp j1 j3 (JOp i3 P)) Φ_3 :=
      hB2a.2.2.2.2.1 (Rbar.UOp i3) (R.UOp j3) D3 (JOp i3) (R.phiOp j1 j3)
        (opCompPhaseMap Rbar J_rev i3 j3) (f1ContactSymplect (R.phiY j1 j3) (R.cY j1 j3))
        (hR.1.1 j3).1 (hR.1.1 j3).2 (hAnJ i3).1.continuousOn (fun q _ c hc => s32c_opCompPhaseMap_smul Rbar J_rev i3 j3 q hc)
        (fun q hq => (hR.1.2.1 j3 j1).2.2 ((hR.2.2.2.2.2.1 j1 j3).2 ((hR.1.2.2.1 j1 j2 j3).2.2.2 hq.1))) (by simpa [hDtgt i3] using (hJ i3).1)
        (fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => hR.2.1 j1 j3 V1 V2 h1 h2 h3 h4 h5 (h6.trans fun _ h => (hR.1.2.2.1 j1 j2 j3).2.2.2 h.1) h7)
    refine hC2a.2.2.2.2.1 (Rbar.UOp i3) D3 Φ_3 (fun P => R.phiOp j1 j3 (JOp i3 P)) LHS RHS
      (hRbar.1.1 i3).1 (hRbar.1.1 i3).2 (hRbar.2.2.2.2.1 i3).1 hD3o hD3c hD3sec hD3_LD hSL_psi1
      hLHS_u.1 hLHS_u.2.1 hLHS_u.2.2.1 hLHS_u.2.2.2 hRHS_u.1 hRHS_u.2.1 hRHS_u.2.2.1 fun V_src V_tgt hVso hVsc hVs hVto hVtc hVt hMap m A hA => ?_
    let W2 : Set F1PhasePt := {w ∈ Rbar.OOp i2 i3 | f1ContactSymplect (Rbar.phiY i2 i3) (Rbar.cY i2 i3) w ∈ V_src}
    have hW2_oc := s32c_conicPreimage_open_conic (hRbar.1.2.1 i2 i3).1 (hRbar.1.2.1 i2 i3).2.1 hVso hVsc (hPhiRb_cont i2 i3) (fun w _ c hc => s32c_contactSymplect_smul _ _ w hc)
    let W1 : Set F1PhasePt := {w ∈ Rbar.O3Op i1 i2 i3 | f1ContactSymplect (Rbar.phiY i1 i3) (Rbar.cY i1 i3) w ∈ V_src}
    have hW1_oc := s32c_conicPreimage_open_conic (hRbar.1.2.2.1 i1 i2 i3).1 (hRbar.1.2.2.1 i1 i2 i3).2.1 hVso hVsc
      ((hPhiRb_cont i1 i3).mono (hRbar.1.2.2.1 i1 i2 i3).2.2.2) (fun w _ c hc => s32c_contactSymplect_smul _ _ w hc)
    let V3 : Set F1PhasePt := {q ∈ R.UOp j3 | opCompPhaseMap Rbar J_rev i3 j3 q ∈ V_src}
    have hV3_oc := s32c_conicPreimage_open_conic (hR.1.1 j3).1 (hR.1.1 j3).2 hVso hVsc (hAnJ i3).1.continuousOn (fun q _ c hc => s32c_opCompPhaseMap_smul Rbar J_rev i3 j3 q hc)
    let V2 : Set F1PhasePt := {q ∈ opCompDov Rbar R J_rev i2 i3 j2 j3 | f1ContactSymplect (R.phiY j2 j3) (R.cY j2 j3) q ∈ V3}
    have hV2_oc := s32c_conicPreimage_open_conic (hDovG i2 i3).1 (hDovG i2 i3).2.1 hV3_oc.1 hV3_oc.2 ((hPhiR_cont j2 j3).mono fun _ h => h.1) (fun q _ c hc => s32c_contactSymplect_smul _ _ q hc)
    have hSymComp : ∀ {Op : IndependentOperatorTuple (Fin n)} (hOp : IsIndependentOperatorObjectV2 Lam Op) (a b c : Fin n) (q : F1PhasePt),
        q ∈ Op.O3Op a b c → f1ContactSymplect (Op.phiY b c) (Op.cY b c) (f1ContactSymplect (Op.phiY a b) (Op.cY a b) q) = f1ContactSymplect (Op.phiY a c) (Op.cY a c) q :=
      fun {Op} hOp a b c q hq => by
        have h12 := (hOp.2.2.2.2.2.1 a b).1 ((hOp.1.2.2.1 a b c).2.2.1 hq)
        have h23 := (hOp.2.2.2.2.2.1 b c).1 (hOp.2.2.2.2.2.2.1 a b c hq)
        have hSec12 := (hOp.2.2.2.2.1 b).1 ((hOp.1.2.1 b a).2.2 ((hOp.2.2.2.2.2.1 a b).2 ((hOp.1.2.2.1 a b c).2.2.1 hq)))
        have ht12 : (Op.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using hSec12
        have hPt12 : f1PhaseToContact (f1ContactSymplect (Op.phiY a b) (Op.cY a b) q) = Op.phiY a b (f1PhaseToContact q) := s32c_phaseToContact_contactToPhase _ ht12
        rw [hPt12] at h23
        have hPhi := (hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1.2.2.2.2.2.2.1 a b c (f1PhaseToContact q) h12 h23).2
        have hMult := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1.2.2 a b c (f1PhaseToContact q) h12 h23
        change f1ContactToPhase (Op.phiY b c (f1PhaseToContact (f1ContactSymplect (Op.phiY a b) (Op.cY a b) q)))
          ((Op.cY b c (f1PhaseToContact (f1ContactSymplect (Op.phiY a b) (Op.cY a b) q)))⁻¹ * (f1ContactSymplect (Op.phiY a b) (Op.cY a b) q).2 0) =
          f1ContactToPhase (Op.phiY a c (f1PhaseToContact q)) ((Op.cY a c (f1PhaseToContact q))⁻¹ * q.2 0)
        dsimp only [opToCalibratedAffine] at hPhi hMult
        rw [hPt12, hPhi, ← hMult]
        exact congrArg (f1ContactToPhase (Op.phiY a c (f1PhaseToContact q))) (by
          change (Op.cY b c (Op.phiY a b (f1PhaseToContact q)))⁻¹ * ((Op.cY a b (f1PhaseToContact q))⁻¹ * q.2 0) =
            (Op.cY b c (Op.phiY a b (f1PhaseToContact q)) * Op.cY a b (f1PhaseToContact q))⁻¹ * q.2 0
          rw [mul_inv_rev]; ring)
    have hVt_V2 : Set.MapsTo (f1ContactSymplect (R.phiY j1 j2) (R.cY j1 j2)) V_tgt V2 := fun q hq =>
      ⟨hD3_23 (hVt hq), by
        rw [hSymComp hR j1 j2 j3 q (hVt hq).1]
        exact ⟨(hR.1.2.1 j3 j1).2.2 ((hR.2.2.2.2.2.1 j1 j3).2 ((hR.1.2.2.1 j1 j2 j3).2.2.2 (hVt hq).1)), hMap hq⟩⟩
    have hVt_V3 : Set.MapsTo (f1ContactSymplect (R.phiY j1 j3) (R.cY j1 j3)) V_tgt V3 := fun q hq =>
      ⟨(hR.1.2.1 j3 j1).2.2 ((hR.2.2.2.2.2.1 j1 j3).2 ((hR.1.2.2.1 j1 j2 j3).2.2.2 (hVt hq).1)), hMap hq⟩
    have hVt_W1 : Set.MapsTo (opCompPhaseMap Rbar J_rev i1 j1) V_tgt W1 := fun q hq =>
      ⟨(hVt hq).2.2.2.2.2.2.2, by
        have hC := (hDovG i1 i3).2.2.2.1 q (hD3_13 (hVt hq)); dsimp only at hC; rw [hC]; exact hMap hq⟩
    have hVt_W2 : Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 j2 (f1ContactSymplect (R.phiY j1 j2) (R.cY j1 j2) q)) V_tgt W2 := fun q hq => by
      have hC12 := (hDovG i1 i2).2.2.2.1 q (hD3_12 (hVt hq)); have hC13 := (hDovG i1 i3).2.2.2.1 q (hD3_13 (hVt hq))
      dsimp only at hC12 hC13
      exact ⟨by dsimp only [j1, j2]; rw [← hC12]; exact hRbar.2.2.2.2.2.2.1 i1 i2 i3 (hVt hq).2.2.2.2.2.2.2, by
        dsimp only [j1, j2]; rw [← hC12, hSymComp hRbar i1 i2 i3 _ (hVt hq).2.2.2.2.2.2.2, hC13]; exact hMap hq⟩
    have hJ3A : f1ZIsAnalytic m V3 (JOp i3 A) := ((hJ i3).1 V_src V3 hVso hVsc hVs hV3_oc.1 hV3_oc.2 (by rw [hDtgt i3]; exact fun _ h => h.1) (fun _ h => h.2) |>.2.2.2.2.1 m A hA).1
    have hP1 : f1ZIsAnalytic m V_tgt (R.phiOp j1 j3 (JOp i3 A)) :=
      (hR.2.1 j1 j3 V3 V_tgt hV3_oc.1 hV3_oc.2 (fun _ h => h.1) hVto hVtc (hVt.trans fun _ h => (hR.1.2.2.1 j1 j2 j3).2.2.2 h.1) hVt_V3 |>.2.2.2.2.1 m _ hJ3A).1
    have hRb23A : f1ZIsAnalytic m W2 (Rbar.phiOp i2 i3 A) := (hRbar.2.1 i2 i3 V_src W2 hVso hVsc hVs hW2_oc.1 hW2_oc.2 (fun _ h => h.1) (fun _ h => h.2) |>.2.2.2.2.1 m A hA).1
    have hR23J3A : f1ZIsAnalytic m V2 (R.phiOp j2 j3 (JOp i3 A)) := (hR.2.1 j2 j3 V3 V2 hV3_oc.1 hV3_oc.2 (fun _ h => h.1) hV2_oc.1 hV2_oc.2 (fun _ h => h.1.1) (fun _ h => h.2) |>.2.2.2.2.1 m _ hJ3A).1
    have hT12_Vt := (s32c_g5IsNormUnit_mono hB2a hVto hVtc hVt hT12_u).1; have hT23_Vt := (s32c_g5IsNormUnit_mono hB2a hVto hVtc hVt hT23_u).1
    have hCR_Vt := (s32c_g5IsNormUnit_mono hB2a hVto hVtc hVt hCR_u).1; have hCRb_Vt := (s32c_g5IsNormUnit_mono hB2a hVto hVtc hVt hCRbar_u).1
    have hT13_Vt := (s32c_g5IsNormUnit_mono hB2a hVto hVtc hVt hT13_u).1
    have hL_eq : f1ZEqOn V_tgt (g5Ad LHS m (R.phiOp j1 j3 (JOp i3 A))) (JOp i1 (Rbar.phiOp i1 i2 (Rbar.phiOp i2 i3 A))) := by
      have h1 := s32c_g5Ad_mul hF1 hB2a (by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 V_tgt _ _ hT12_Vt hT23_Vt) hCR_Vt hP1
      have h2 := s32c_g5Ad_mul hF1 hB2a hT12_Vt hT23_Vt
        (by simpa [g5Ad] using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m 0 V_tgt _ _ (by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m V_tgt _ _ hCR_Vt hP1) (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 V_tgt _ hCR_Vt))
      have hAssocR := s32c_f1ZEqOn_symm (hR.2.2.1 j1 j2 j3 V3 V_tgt hV3_oc.1 hV3_oc.2 (fun _ h => h.1) hVto hVtc (hVt.trans fun _ h => h.1) hVt_V3 m _ hJ3A)
      have hR12_loc := hR.2.1 j1 j2 V2 V_tgt hV2_oc.1 hV2_oc.2 (fun _ h => (hR.1.2.1 j2 j3).2.2 h.1.1) hVto hVtc (hVt.trans fun _ h => (hR.1.2.2.1 j1 j2 j3).2.2.1 h.1) hVt_V2
      have hPull := s32c_f1ZEqOn_symm (s32c_localOpMap_g5Ad hF1 hB2a hR12_loc (s32c_g5IsNormUnit_mono hB2a hV2_oc.1 hV2_oc.2 (fun _ h => h.1) (hTOp i2 i3).1).1 hR23J3A)
      have hStep23 := s32c_f1ZEqOn_symm ((hTOp i2 i3).2 V_src V2 hVso hVsc hVs hV2_oc.1 hV2_oc.2 (fun _ h => h.1) (fun q hq => hq.2.2) m A hA)
      have hStep12 := s32c_f1ZEqOn_symm ((hTOp i1 i2).2 W2 V_tgt hW2_oc.1 hW2_oc.2 (fun _ h => (hRbar.1.2.1 i2 i3).2.2 h.1) hVto hVtc (hVt.trans hD3_12) hVt_W2 m _ hRb23A)
      exact s32c_f1ZEqOn_trans h1 (s32c_f1ZEqOn_trans h2 (s32c_f1ZEqOn_trans
        (s32c_g5Ad_congr hF1 hVto hVtc (fun _ _ _ => rfl) (s32c_f1ZEqOn_trans
          (s32c_g5Ad_congr hF1 hVto hVtc (fun _ _ _ => rfl) hAssocR) (s32c_f1ZEqOn_trans hPull (hR12_loc.1 _ _ hStep23)))) hStep12))
    have hR_eq : f1ZEqOn V_tgt (g5Ad RHS m (R.phiOp j1 j3 (JOp i3 A))) (JOp i1 (Rbar.phiOp i1 i2 (Rbar.phiOp i2 i3 A))) := by
      have h1 := s32c_g5Ad_mul hF1 hB2a hCRb_Vt hT13_Vt hP1
      have hStep13 := s32c_f1ZEqOn_symm ((hTOp i1 i3).2 V_src V_tgt hVso hVsc hVs hVto hVtc (hVt.trans hD3_13) hMap m A hA)
      have hJ1_loc := (hJ i1).1 W1 V_tgt hW1_oc.1 hW1_oc.2 (fun _ h => (hRbar.1.2.1 i1 i2).2.2 ((hRbar.1.2.2.1 i1 i2 i3).2.2.1 h.1))
        hVto hVtc (hVt.trans fun _ h => by rw [hDtgt i1]; exact (hR.1.2.1 j1 j2).2.2 ((hR.1.2.2.1 j1 j2 j3).2.2.1 h.1)) hVt_W1
      have hRb13A : f1ZIsAnalytic m W1 (Rbar.phiOp i1 i3 A) :=
        (hRbar.2.1 i1 i3 V_src W1 hVso hVsc hVs hW1_oc.1 hW1_oc.2 (fun _ h => (hRbar.1.2.2.1 i1 i2 i3).2.2.2 h.1) (fun _ h => h.2) |>.2.2.2.2.1 m A hA).1
      have hCRb_W1 := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 (Rbar.O3Op i1 i2 i3) W1 _ hW1_oc.1 hW1_oc.2 (fun _ h => h.1) (hRbar.1.2.2.2.2.2.2.2.1 i1 i2 i3).1
      have hPull := s32c_f1ZEqOn_symm (s32c_localOpMap_g5Ad hF1 hB2a hJ1_loc hCRb_W1 hRb13A)
      have hAssocRb := s32c_f1ZEqOn_symm (hRbar.2.2.1 i1 i2 i3 V_src W1 hVso hVsc hVs hW1_oc.1 hW1_oc.2 (fun _ h => h.1) (fun _ h => h.2) m A hA)
      exact s32c_f1ZEqOn_trans h1 (s32c_f1ZEqOn_trans (s32c_g5Ad_congr hF1 hVto hVtc (fun _ _ _ => rfl) hStep13)
        (s32c_f1ZEqOn_trans hPull (hJ1_loc.1 _ _ hAssocRb)))
    exact s32c_f1ZEqOn_trans hL_eq (s32c_f1ZEqOn_symm hR_eq)

/-! ### Section 3: Joint Holomorphy `f4FamilyIsAnalytic 0` of `TOp` and `f1ZAdjoint 0 TOp` on `U_ov` -/

private lemma s32c_TOp_f4Family
    (hS2c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hF1 : T_f_1_local_model_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {Ω_s : Set (H1PassiveParameterV1 k)} {n : ℕ} {ref refBar : Fin n → ι} {chartSwap chartSwapBar : Fin n → Fin n}
    {R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)}
    {J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)}
    {U_tgt U_tgt_bar : Fin n → Set F1PhasePt} {U_ov : Fin n → Fin n → Set F1PhasePt}
    {JOp JOpInv JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym}
    {TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym}
    (hΩo : IsOpen Ω_s) (hΩsub : Ω_s ⊆ F.param) (hΩb_sub : h4ConjParamV1 ⁻¹' Ω_s ⊆ F.param)
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hFib : ∀ p ∈ Ω_s,
      let pbar := h4ConjParamV1 p; let Rbar := conjOpTuple (R_bar pbar); let J_rev := conjCalibratedAffineHom (J_aff_bar pbar)
      IsIndependentOperatorObjectV2 (L p.1 p.2) (R p) ∧ IsIndependentOperatorObjectV2 (L p.1 p.2) Rbar ∧
      IsOpFiniteRefinementV2 (O p.1 p.2) (R p) ref ∧ IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
      (∀ x y, (R p).phiOp x y = (O p.1 p.2).phiOp (ref x) (ref y)) ∧
      (∀ x y, (R_bar pbar).phiOp x y = (O pbar.1 pbar.2).phiOp (refBar x) (refBar y)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine (R p)) J_rev ∧
      (∀ i, opCompDtgt Rbar (R p) J_rev i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
      (∀ i, opCompDtgt (conjOpTuple (R p)) (R_bar pbar) (conjCalibratedAffineHom (J_aff p)) i (chartSwapBar i) = (R_bar pbar).UOp (chartSwapBar i)))
    (hUtgt_an : ∀ i, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
      (∀ p ∈ Ω_s, U_tgt i ⊆ (R p).UOp (chartSwap i)) ∧
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_s (U_tgt i) (fun p => JOp p i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 Ω_s (U_tgt i) (fun p => JOp p i (f1ZCoordP c))))
    (hUtgtb_an : ∀ i, IsOpen (U_tgt_bar i) ∧ f1IsConic (U_tgt_bar i) ∧ U_tgt_bar i ⊆ f1ConicSector ∧
      (∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_s, U_tgt_bar i ⊆ (R_bar pbar).UOp (chartSwapBar i)) ∧
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_s) (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 (h4ConjParamV1 ⁻¹' Ω_s) (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordP c))))
    (hJ : ∀ i,
      let Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i (chartSwap i)
      let ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p q =>
        let r := opCompPhaseMap (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p)) (chartSwap i) i (conjVec q.1, conjVec q.2)
        (conjVec r.1, conjVec r.2)
      (∀ p ∈ Ω_s,
        f1IsSheafLocalOpMap ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) ((R p).UOp (chartSwap i)) (JOp p i) (Φ p) ∧
        f1IsSheafLocalOpMap ((R p).UOp (chartSwap i)) ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) (JOpInv p i) (ΦInv p) ∧
        Set.MapsTo (Φ p) ((R p).UOp (chartSwap i)) ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) ∧
        Set.MapsTo (ΦInv p) ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) ((R p).UOp (chartSwap i)) ∧
        (∀ q ∈ (R p).UOp (chartSwap i), ΦInv p (Φ p q) = q) ∧
        (∀ w ∈ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i, Φ p (ΦInv p w) = w) ∧
        (∀ V_tgt V_rev V_inv, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ (R p).UOp (chartSwap i) →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ (R p).UOp (chartSwap i) → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv p) V_rev V_tgt → Set.MapsTo (Φ p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp p i (JOpInv p i P)) P)) ∧
      (∀ Ω'' V_src V_tgt m P, IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src →
        (∀ p ∈ Ω'', V_src ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i → (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))) ∧
      (∀ Ω'' V_tgt V_rev m P, IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
        IsOpen V_rev → f1IsConic V_rev → (∀ p ∈ Ω'', V_rev ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) →
        (∀ p ∈ Ω'', Set.MapsTo (ΦInv p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => JOpInv p i (P p))))
    (hJbar : ∀ i pbar, pbar ∈ h4ConjParamV1 ⁻¹' Ω_s →
      f1IsSheafLocalOpMap ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp i) ((R_bar pbar).UOp (chartSwapBar i))
        (JOp_bar pbar i) (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pbar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) i (chartSwapBar i)))
    (i1 i2 : Fin n)
    (hUov : IsOpen (U_ov i1 i2) ∧ f1IsConic (U_ov i1 i2) ∧ U_ov i1 i2 ⊆ f1ConicSector ∧ U_ov i1 i2 ⊆ U_tgt i1 ∧
      (∀ p ∈ Ω_s,
        let Rbar := conjOpTuple (R_bar (h4ConjParamV1 p)); let J_rev := conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
        U_ov i1 i2 ⊆ opCompDov Rbar (R p) J_rev i1 i2 (chartSwap i1) (chartSwap i2) ∧
        Set.MapsTo (f1ContactSymplect ((R p).phiY (chartSwap i1) (chartSwap i2)) ((R p).cY (chartSwap i1) (chartSwap i2))) (U_ov i1 i2) (U_tgt i2) ∧
        Set.MapsTo (opCompPhaseMap Rbar J_rev i1 (chartSwap i1)) (U_ov i1 i2) (f1ConjPhaseSet (U_tgt_bar (chartSwap i1))) ∧
        Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 (chartSwap i2) (f1ContactSymplect ((R p).phiY (chartSwap i1) (chartSwap i2)) ((R p).cY (chartSwap i1) (chartSwap i2)) q))
          (U_ov i1 i2) (f1ConjPhaseSet (U_tgt_bar (chartSwap i2)))) ∧
      ((U_ov i1 i2).Nonempty → ∃ b_R b_L : β,
        (F.base.opParent b_R).i = ref (chartSwap i1) ∧ (F.base.opParent b_R).j = ref (chartSwap i2) ∧
        Ω_s ⊆ (F.base.opParent b_R).param ∧ U_ov i1 i2 ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = refBar i1 ∧ (F.base.opParent b_L).j = refBar i2 ∧
        h4ConjParamV1 ⁻¹' Ω_s ⊆ (F.base.opParent b_L).param ∧
        ∀ p ∈ Ω_s, Set.MapsTo (opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i1 (chartSwap i1))
          (U_ov i1 i2) (f1ConjPhaseSet (F.base.opParent b_L).U_i)))
    (hTOp_pt : ∀ p ∈ Ω_s,
      let Rbar := conjOpTuple (R_bar (h4ConjParamV1 p)); let J_rev := conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
      let Dov := opCompDov Rbar (R p) J_rev i1 i2 (chartSwap i1) (chartSwap i2)
      g5IsNormalizedUnitary Dov (TOp p i1 i2) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 (chartSwap i2) (f1ContactSymplect ((R p).phiY (chartSwap i1) (chartSwap i2)) ((R p).cY (chartSwap i1) (chartSwap i2)) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp p i1 (Rbar.phiOp i1 i2 P)) (g5Ad (TOp p i1 i2) m ((R p).phiOp (chartSwap i1) (chartSwap i2) (JOp p i2 P)))) :
    f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2) (fun p => TOp p i1 i2) ∧
    f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2) (fun p => f1ZAdjoint 0 (TOp p i1 i2)) := by
  let j1 := chartSwap i1; let j2 := chartSwap i2
  let Φ : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun i p =>
    opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i (chartSwap i)
  let ΦInv : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun i p q =>
    let r := opCompPhaseMap (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p)) (chartSwap i) i (conjVec q.1, conjVec q.2)
    (conjVec r.1, conjVec r.2)
  have hΦInv_smul : ∀ i p w (c : ℂ), c ≠ 0 → ΦInv i p (w.1, c • w.2) = ((ΦInv i p w).1, c • (ΦInv i p w).2) := fun i p w c hc => by
    dsimp only [ΦInv]
    rw [show conjVec (c • w.2) = star c • conjVec w.2 from funext fun l => by simp [conjVec],
      s32c_opCompPhaseMap_smul _ _ _ _ (conjVec w.1, conjVec w.2) (star_ne_zero.mpr hc)]
    exact Prod.ext rfl (funext fun l => by simp [conjVec])
  have hΦ_cont : ∀ i, ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ i x.1 x.2) (Ω_s ×ˢ U_tgt i) := fun i => by
    have hCY : ∀ c : Fin 3, ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => (Φ i x.1 x.2).1 c) (Ω_s ×ˢ U_tgt i) := fun c =>
      ((((hUtgt_an i).2.2.2.2 c).1).1.2.2.2.2 0).1.continuousOn.congr fun x hx => by
        have hL := ((hJ i).1 x.1 hx.1).1 ((conjOpTuple (R_bar (h4ConjParamV1 x.1))).UOp i) ((R x.1).UOp (chartSwap i))
          ((hFib x.1 hx.1).2.1.1.1 i).1 ((hFib x.1 hx.1).2.1.1.1 i).2 subset_rfl
          ((hFib x.1 hx.1).1.1.1 (chartSwap i)).1 ((hFib x.1 hx.1).1.1.1 (chartSwap i)).2 subset_rfl ((hJ i).1 x.1 hx.1).2.2.1
        have hPr := (hL.2.2.2.2.1 0 (f1ZCoordY c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ((hFib x.1 hx.1).2.1.1.1 i).1 ((hFib x.1 hx.1).2.1.1.1 i).2).2.1 c)).2 x.2 ((hUtgt_an i).2.2.2.1 x.1 hx.1 hx.2)
        dsimp only [f1ZPiece, f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] at hPr ⊢; simpa using hPr.symm
    have hCP : ∀ c : Fin 3, ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => (Φ i x.1 x.2).2 c) (Ω_s ×ˢ U_tgt i) := fun c =>
      ((((hUtgt_an i).2.2.2.2 c).2).1.2.2.2.2 0).1.continuousOn.congr fun x hx => by
        have hL := ((hJ i).1 x.1 hx.1).1 ((conjOpTuple (R_bar (h4ConjParamV1 x.1))).UOp i) ((R x.1).UOp (chartSwap i))
          ((hFib x.1 hx.1).2.1.1.1 i).1 ((hFib x.1 hx.1).2.1.1.1 i).2 subset_rfl
          ((hFib x.1 hx.1).1.1.1 (chartSwap i)).1 ((hFib x.1 hx.1).1.1.1 (chartSwap i)).2 subset_rfl ((hJ i).1 x.1 hx.1).2.2.1
        have hPr := (hL.2.2.2.2.1 1 (f1ZCoordP c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ((hFib x.1 hx.1).2.1.1.1 i).1 ((hFib x.1 hx.1).2.1.1.1 i).2).2.2 c)).2 x.2 ((hUtgt_an i).2.2.2.1 x.1 hx.1 hx.2)
        dsimp only [f1ZPiece, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] at hPr ⊢; simpa using hPr.symm
    exact (continuousOn_pi.mpr hCY).prodMk (continuousOn_pi.mpr hCP)
  have hΦInv_cont : ∀ i, ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => ΦInv i x.1 x.2) (Ω_s ×ˢ f1ConjPhaseSet (U_tgt_bar (chartSwap i))) := fun i => by
    let j := chartSwap i
    let Ψ_bar : H1PassiveParameterV1 k × F1PhasePt → F1PhasePt := fun x =>
      opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 x.1))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 x.1))) j i x.2
    have hBar_cont : ContinuousOn Ψ_bar ((h4ConjParamV1 ⁻¹' Ω_s) ×ˢ U_tgt_bar j) := by
      have hL_bar : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_s,
          f1IsLocalOpMap ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp j) ((R_bar pbar).UOp i) (JOp_bar pbar j)
            (fun f q => f (Ψ_bar (pbar, q))) := fun pbar hpbar => by
        have hp : h4ConjParamV1 pbar ∈ Ω_s := hpbar
        have hRb_o : IsOpen ((R_bar pbar).UOp i) := by have h := ((hFib _ hp).2.1.1.1 i).1; simpa [conjOpTuple, s32c_conjPhaseSet_invol, s32c_conjParam_invol] using s32c_conjPhaseSet_open h
        have hRb_c : f1IsConic ((R_bar pbar).UOp i) := by have h := ((hFib _ hp).2.1.1.1 i).2; simpa [conjOpTuple, s32c_conjPhaseSet_invol, s32c_conjParam_invol] using s32c_conjPhaseSet_conic h
        have hJb : f1IsSheafLocalOpMap ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp j) ((R_bar pbar).UOp i) (JOp_bar pbar j)
            (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pbar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) j i) := by
          have h := hJbar j pbar hpbar; rwa [(hSwap i).2] at h
        exact hJb ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp j) ((R_bar pbar).UOp i)
          (s32c_conjPhaseSet_open ((hFib _ hp).1.1.1 j).1) (s32c_conjPhaseSet_conic ((hFib _ hp).1.1.1 j).2) subset_rfl
          hRb_o hRb_c subset_rfl (fun q hq => by
            have hq' := ((hJ i).1 (h4ConjParamV1 pbar) hp).2.2.2.1 (x := (conjVec q.1, conjVec q.2))
              (by simpa [conjOpTuple, f1ConjPhaseSet, s32c_conjVec_invol, s32c_conjParam_invol] using hq)
            simpa [Ψ_bar, conjOpTuple, f1ConjPhaseSet, s32c_conjVec_invol, s32c_conjParam_invol] using hq')
      have hCY : ∀ c : Fin 3, ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => (Ψ_bar x).1 c) ((h4ConjParamV1 ⁻¹' Ω_s) ×ˢ U_tgt_bar j) := fun c =>
        ((((hUtgtb_an j).2.2.2.2 c).1).1.2.2.2.2 0).1.continuousOn.congr fun x hx => by
          have hPr := ((hL_bar x.1 hx.1).2.2.2.2.1 0 (f1ZCoordY c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (s32c_conjPhaseSet_open ((hFib _ hx.1).1.1.1 j).1) (s32c_conjPhaseSet_conic ((hFib _ hx.1).1.1.1 j).2)).2.1 c)).2 x.2
            (by have := (hUtgtb_an j).2.2.2.1 x.1 hx.1 hx.2; rwa [(hSwap i).2] at this)
          dsimp only [f1ZPiece, f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] at hPr ⊢; simpa using hPr.symm
      have hCP : ∀ c : Fin 3, ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => (Ψ_bar x).2 c) ((h4ConjParamV1 ⁻¹' Ω_s) ×ˢ U_tgt_bar j) := fun c =>
        ((((hUtgtb_an j).2.2.2.2 c).2).1.2.2.2.2 0).1.continuousOn.congr fun x hx => by
          have hPr := ((hL_bar x.1 hx.1).2.2.2.2.1 1 (f1ZCoordP c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (s32c_conjPhaseSet_open ((hFib _ hx.1).1.1.1 j).1) (s32c_conjPhaseSet_conic ((hFib _ hx.1).1.1.1 j).2)).2.2 c)).2 x.2
            (by have := (hUtgtb_an j).2.2.2.1 x.1 hx.1 hx.2; rwa [(hSwap i).2] at this)
          dsimp only [f1ZPiece, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] at hPr ⊢; simpa using hPr.symm
      exact (continuousOn_pi.mpr hCY).prodMk (continuousOn_pi.mpr hCP)
    rw [show (fun x : H1PassiveParameterV1 k × F1PhasePt => ΦInv i x.1 x.2) = fun x => g5ConjPhasePt (Ψ_bar (h4ConjParamV1 x.1, g5ConjPhasePt x.2)) from
      funext fun x => by dsimp only [ΦInv, Ψ_bar, g5ConjPhasePt]; rw [s32c_conjParam_invol]]
    exact s32c_conjPhase_cont.comp_continuousOn (hBar_cont.comp ((s32c_conjParam_cont.comp continuous_fst).prodMk (s32c_conjPhase_cont.comp continuous_snd)).continuousOn
      fun x hx => ⟨by simpa [Set.mem_preimage, s32c_conjParam_invol] using hx.1, hx.2⟩)
  -- Local gluing at every `(p₁, q₁) ∈ Ω_s × U_ov i1 i2`
  have hLoc : ∀ p₁ ∈ Ω_s, ∀ q₁ ∈ U_ov i1 i2, ∃ (Ω₁ : Set (H1PassiveParameterV1 k)) (U₁ : Set F1PhasePt),
      IsOpen Ω₁ ∧ p₁ ∈ Ω₁ ∧ Ω₁ ⊆ Ω_s ∧ IsOpen U₁ ∧ f1IsConic U₁ ∧ q₁ ∈ U₁ ∧ U₁ ⊆ U_ov i1 i2 ∧
      f4FamilyIsAnalytic 0 Ω₁ U₁ (fun p => TOp p i1 i2) ∧ f4FamilyIsAnalytic 0 Ω₁ U₁ (fun p => f1ZAdjoint 0 (TOp p i1 i2)) := fun p₁ hp₁ q₁ hq₁ => by
    obtain ⟨b_R, b_L, hbRi, hbRj, hbRp, hbRU, hbLi, hbLj, hbLp, hbLU⟩ := hUov.2.2.2.2.2 ⟨q₁, hq₁⟩
    let opR := F.base.opParent b_R; let opL := F.base.opParent b_L
    obtain ⟨Ω_R, U_src_R, U_tgt_R, U_rev_R, U_inv_R, phiInv_R,
        hΩRo, hp₁R, hΩR_op, _, hUsRo, hUsRc, _, hUtRo, hUtRc, hUtRsec, hUtR_op, hUrRo, hUrRc, hUrRsub, hUiRo, hUiRc, hUiRsub, hq₁UiR,
        hR_pt, _, hPhiInvR_an⟩ := hS2a.2.2.2.2 F b_R p₁ q₁ (hbRp hp₁) (hΩsub hp₁) (hbRU hq₁)
    let p₁bar := h4ConjParamV1 p₁
    have hp₁bar : p₁bar ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [p₁bar, Set.mem_preimage, s32c_conjParam_invol] using hp₁
    let w₁ := Φ i1 p₁ q₁
    obtain ⟨Ω_Lb, U_src_Lb, U_tgt_Lb, _, U_inv_Lb, _,
        hΩLbo, hp₁Lb, hΩLb_op, _, hUsLbo, hUsLbc, hUsLbsec, hUtLbo, hUtLbc, hUtLbsec, hUtLb_op, _, _, _, _, _, hUiLbsub, hw₁UiLb,
        hLb_pt, hPhiLb_an, _⟩ := hS2a.2.2.2.2 F b_L p₁bar (g5ConjPhasePt w₁) (hbLp hp₁bar) (hΩb_sub hp₁bar) (hbLU p₁ hp₁ hq₁)
    let Φ_R_op : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect ((O p.1 p.2).phiY opR.i opR.j) ((O p.1 p.2).cY opR.i opR.j)
    let ΦInv_R_op : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect ((O p.1 p.2).phiY opR.j opR.i) ((O p.1 p.2).cY opR.j opR.i)
    let Φ_Lb_op : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar => f1ContactSymplect ((O pbar.1 pbar.2).phiY opL.i opL.j) ((O pbar.1 pbar.2).cY opL.i opL.j)
    let Φ_L_op : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p w => g5ConjPhasePt (Φ_Lb_op (h4ConjParamV1 p) (g5ConjPhasePt w))
    have hΦL_smul : ∀ p w (c : ℂ), c ≠ 0 → Φ_L_op p (w.1, c • w.2) = ((Φ_L_op p w).1, c • (Φ_L_op p w).2) := fun p w c hc => by
      dsimp only [Φ_L_op, Φ_Lb_op, g5ConjPhasePt]
      rw [show conjVec (c • w.2) = star c • conjVec w.2 from funext fun l => by simp [conjVec],
        s32c_contactSymplect_smul _ _ (conjVec w.1, conjVec w.2) (star_ne_zero.mpr hc)]
      exact Prod.ext rfl (funext fun l => by simp [conjVec])
    -- Exact phase-map agreements from `IsOpFiniteRefinementV2`
    have hΦR_eq : ∀ p ∈ Ω_s, ∀ q ∈ (R p).OOp j1 j2, f1ContactSymplect ((R p).phiY j1 j2) ((R p).cY j1 j2) q = Φ_R_op p q := fun p hp q hq => by
      have hy := ((hFib p hp).1.2.2.2.2.2.1 j1 j2).1 hq
      have hRef := (hFib p hp).2.2.1.2.2.2.2.2.2.1 j1 j2 _ hy
      dsimp only [Φ_R_op, opR, f1ContactSymplect]; rw [hbRi, hbRj, hRef.1, hRef.2.1]
    have hΦL_eq : ∀ p ∈ Ω_s, ∀ w ∈ (conjOpTuple (R_bar (h4ConjParamV1 p))).OOp i1 i2,
        f1ContactSymplect ((conjOpTuple (R_bar (h4ConjParamV1 p))).phiY i1 i2) ((conjOpTuple (R_bar (h4ConjParamV1 p))).cY i1 i2) w = Φ_L_op p w := fun p hp w hw => by
      have hy_conj : f1PhaseToContact (g5ConjPhasePt w) ∈ (R_bar (h4ConjParamV1 p)).OY i1 i2 := by
        have h := ((hFib p hp).2.1.2.2.2.2.2.1 i1 i2).1 hw
        have hP : conjVec (f1PhaseToContact w) = f1PhaseToContact (g5ConjPhasePt w) := by funext l; fin_cases l <;> simp [conjVec, f1PhaseToContact, g5ConjPhasePt]
        rwa [← hP]
      have hRef := (hFib p hp).2.2.2.1.2.2.2.2.2.2.1 i1 i2 _ hy_conj
      change f1ContactSymplect (fun y => conjVec ((R_bar (h4ConjParamV1 p)).phiY i1 i2 (conjVec y)))
        (fun y => star ((R_bar (h4ConjParamV1 p)).cY i1 i2 (conjVec y))) w = Φ_L_op p w
      rw [s32c_conjContactSymplect]; dsimp only [Φ_L_op, Φ_Lb_op, opL, f1ContactSymplect]; rw [hbLi, hbLj, hRef.1, hRef.2.1]
    have hDov_coc : ∀ p ∈ Ω_s, ∀ q ∈ opCompDov (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i1 i2 j1 j2,
        Φ_L_op p (Φ i1 p q) = Φ i2 p (Φ_R_op p q) := fun p hp q hq => by
      have hF := hFib p hp
      have hG := (hS2c1.2 hF.1 hF.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 (fun i => by
        rw [hF.2.2.2.2.2.2.2.1 i]; exact ⟨((hJ i).1 p hp).1, ((hJ i).1 p hp).2.1, ((hJ i).1 p hp).2.2.1, ((hJ i).1 p hp).2.2.2.1,
          ((hJ i).1 p hp).2.2.2.2.1, ((hJ i).1 p hp).2.2.2.2.2.1, fun w _ c hc => hΦInv_smul i p w c hc⟩)).2.1 i1 i2
      rw [← hΦL_eq p hp _ hq.2.2.2.2.2.1, ← hΦR_eq p hp q hq.1]; exact hG.2.2.2.1 q hq
    -- Continuity of `Φ_R_op`, `ΦInv_R_op`, `Φ_L_op`
    have hΦR_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_R_op x.1 x.2) (Ω_R ×ˢ U_tgt_R) :=
      opR.forward_phase_an.continuousOn.mono (Set.prod_mono hΩR_op hUtR_op)
    have hΦInvR_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => ΦInv_R_op x.1 x.2) (Ω_R ×ˢ U_rev_R) :=
      s32c_sheafLocal_family_cont hB2a hUtRo hUtRc hUrRo hUrRc
        (fun p hp => ⟨(hR_pt p hp).2.2.1, (hR_pt p hp).2.2.2.2.2.2.1⟩)
        (fun c => hPhiInvR_an Ω_R U_tgt_R U_rev_R 0 _ hΩRo subset_rfl hUtRo hUtRc subset_rfl hUrRo hUrRc subset_rfl (fun p hp => (hR_pt p hp).2.2.1) (s32c_f4Family_constCoordY Ω_R U_tgt_R hΩRo hUtRo hUtRc c))
        (fun c => hPhiInvR_an Ω_R U_tgt_R U_rev_R 1 _ hΩRo subset_rfl hUtRo hUtRc subset_rfl hUrRo hUrRc subset_rfl (fun p hp => (hR_pt p hp).2.2.1) (s32c_f4Family_constCoordP Ω_R U_tgt_R hΩRo hUtRo hUtRc c))
    have hΦL_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_L_op x.1 x.2) ((h4ConjParamV1 ⁻¹' Ω_Lb) ×ˢ f1ConjPhaseSet U_tgt_Lb) :=
      s32c_conjPhase_cont.comp_continuousOn ((opL.forward_phase_an.continuousOn.mono (Set.prod_mono hΩLb_op hUtLb_op)).comp
        ((s32c_conjParam_cont.comp continuous_fst).prodMk (s32c_conjPhase_cont.comp continuous_snd)).continuousOn fun _ hx => ⟨hx.1, hx.2⟩)
    -- 4-stage backwards conic shrinking around `(p₁, q₁)`
    let U₀ := U_ov i1 i2 ∩ U_inv_R
    have hU₀o : IsOpen U₀ := hUov.1.inter hUiRo
    have hU₀c : f1IsConic U₀ := fun q hq c hc => ⟨hUov.2.1 q hq.1 c hc, hUiRc q hq.2 c hc⟩
    have hq₁_U₀ : q₁ ∈ U₀ := ⟨hq₁, hq₁UiR⟩
    let q₂ := Φ_R_op p₁ q₁; let w₂ := Φ i2 p₁ q₂
    have hq₂_R : q₂ = f1ContactSymplect ((R p₁).phiY j1 j2) ((R p₁).cY j1 j2) q₁ := (hΦR_eq p₁ hp₁ q₁ ((hUov.2.2.2.2.1 p₁ hp₁).1 hq₁).1).symm
    have hq₂_mem : q₂ ∈ U_rev_R ∩ U_tgt i2 := ⟨(hR_pt p₁ hp₁R).2.2.2.1 hq₁UiR, hq₂_R ▸ (hUov.2.2.2.2.1 p₁ hp₁).2.1 hq₁⟩
    have hw₂_eq : Φ_L_op p₁ w₁ = w₂ := hDov_coc p₁ hp₁ q₁ ((hUov.2.2.2.2.1 p₁ hp₁).1 hq₁)
    have hw₂_mem : w₂ ∈ f1ConjPhaseSet (U_tgt_bar j2) ∩ f1ConjPhaseSet U_src_Lb :=
      ⟨by dsimp only [w₂]; rw [hq₂_R]; exact (hUov.2.2.2.2.1 p₁ hp₁).2.2.2 hq₁, by
        show g5ConjPhasePt w₂ ∈ U_src_Lb; rw [← hw₂_eq]; dsimp only [Φ_L_op]; rw [s32c_conjPhase_invol]
        exact (hLb_pt p₁bar hp₁Lb).2.1 (hUiLbsub hw₁UiLb)⟩
    obtain ⟨Ω_A, Q₂, hΩAo, hp₁A, hΩAsub, hQ₂o, hQ₂c, hq₂_Q₂, hQ₂sub, hQ₂_maps⟩ :=
      s32c_conic_joint_shrink (hΩo.inter hΩRo) ⟨hp₁, hp₁R⟩ (hUrRo.inter (hUtgt_an i2).1)
        (fun q hq c hc => ⟨hUrRc q hq.1 c hc, (hUtgt_an i2).2.1 q hq.2 c hc⟩) (fun _ h => (hUtgt_an i2).2.2.1 h.2) hq₂_mem
        hU₀o hU₀c (hΦInvR_cont.mono (Set.prod_mono (fun _ h => h.2) (fun _ h => h.1)))
        (fun _ _ q _ c hc => s32c_contactSymplect_smul _ _ q hc)
        (by have hInvR := (hR_pt p₁ hp₁R).2.2.2.2.1 q₁ (hUiRsub hq₁UiR); dsimp only [ΦInv_R_op, Φ_R_op, q₂, opR] at hInvR ⊢; rw [hInvR]; exact hq₁_U₀)
    obtain ⟨Ω_B, W₂, hΩBo, hp₁B, hΩBsub, hW₂o, hW₂c, hw₂_W₂, hW₂sub, hW₂_maps⟩ :=
      s32c_conic_joint_shrink hΩAo hp₁A ((s32c_conjPhaseSet_open (hUtgtb_an j2).1).inter (s32c_conjPhaseSet_open hUsLbo))
        (fun w hw c hc => ⟨s32c_conjPhaseSet_conic (hUtgtb_an j2).2.1 w hw.1 c hc, s32c_conjPhaseSet_conic hUsLbc w hw.2 c hc⟩)
        (fun w hw => by have h := hUsLbsec hw.2; simpa [f1ConicSector, g5ConjPhasePt, conjVec] using h) hw₂_mem
        hQ₂o hQ₂c ((hΦInv_cont i2).mono (Set.prod_mono (fun _ h => (hΩAsub h).1) (fun _ h => h.1)))
        (fun p _ w _ c hc => hΦInv_smul i2 p w c hc)
        (by have hInv := ((hJ i2).1 p₁ hp₁).2.2.2.2.1 q₂ ((hUtgt_an i2).2.2.2.1 p₁ hp₁ hq₂_mem.2); dsimp only [ΦInv, Φ, w₂] at hInv ⊢; rw [hInv]; exact hq₂_Q₂)
    obtain ⟨Ω_C, W₁, hΩCo, hp₁C, hΩCsub, hW₁o, hW₁c, hw₁_W₁, hW₁sub, hW₁_maps⟩ :=
      s32c_conic_joint_shrink (hΩBo.inter (hΩLbo.preimage s32c_conjParam_cont)) ⟨hp₁B, hp₁Lb⟩
        ((s32c_conjPhaseSet_open hUtLbo).inter (s32c_conjPhaseSet_open (hUtgtb_an j1).1))
        (fun w hw c hc => ⟨s32c_conjPhaseSet_conic hUtLbc w hw.1 c hc, s32c_conjPhaseSet_conic (hUtgtb_an j1).2.1 w hw.2 c hc⟩)
        (fun w hw => by have h := hUtLbsec hw.1; simpa [f1ConicSector, g5ConjPhasePt, conjVec] using h)
        ⟨hUiLbsub hw₁UiLb, (hUov.2.2.2.2.1 p₁ hp₁).2.2.1 hq₁⟩
        hW₂o hW₂c (hΦL_cont.mono (Set.prod_mono (fun _ h => h.2) (fun _ h => h.1)))
        (fun p _ w _ c hc => hΦL_smul p w c hc)
        (hw₂_eq.symm ▸ hw₂_W₂)
    obtain ⟨Ω_D, U_D, hΩDo, hp₁D, hΩDsub, hUDo, hUDc, hq₁_UD, hUDsub, hUD_maps⟩ :=
      s32c_conic_joint_shrink hΩCo hp₁C hU₀o hU₀c (fun _ h => hUov.2.2.1 h.1) hq₁_U₀ hW₁o hW₁c
        ((hΦ_cont i1).mono (Set.prod_mono (fun _ h => (hΩAsub (hΩBsub (hΩCsub h).1)).1) (fun _ h => hUov.2.2.2.1 h.1)))
        (fun _ _ q _ c hc => s32c_opCompPhaseMap_smul _ _ _ _ q hc) hw₁_W₁
    obtain ⟨Ω₁, U₁, hΩ₁o, hp₁₁, hΩ₁sub, hU₁o, hU₁c, hq₁_U₁, hU₁sub, hU₁_mapsR⟩ :=
      s32c_conic_joint_shrink hΩDo hp₁D hUDo hUDc (fun _ h => hUov.2.2.1 (hUDsub h).1) hq₁_UD hQ₂o hQ₂c
        (hΦR_cont.mono (Set.prod_mono (fun _ h => (hΩAsub (hΩBsub (hΩCsub (hΩDsub h)).1)).2) (fun _ h => hUiRsub (hUDsub h).2)))
        (fun _ _ q _ c hc => s32c_contactSymplect_smul _ _ q hc) hq₂_Q₂
    have hΩ₁_s : Ω₁ ⊆ Ω_s := fun _ h => (hΩAsub (hΩBsub (hΩCsub (hΩDsub (hΩ₁sub h))).1)).1
    have hΩ₁_R : Ω₁ ⊆ Ω_R := fun _ h => (hΩAsub (hΩBsub (hΩCsub (hΩDsub (hΩ₁sub h))).1)).2
    have hΩ₁_Lb : Ω₁ ⊆ h4ConjParamV1 ⁻¹' Ω_Lb := fun _ h => (hΩCsub (hΩDsub (hΩ₁sub h))).2
    have hU₁_U₀ : U₁ ⊆ U₀ := hU₁sub.trans hUDsub
    have hU₁_ov : U₁ ⊆ U_ov i1 i2 := fun _ h => (hU₁_U₀ h).1
    have hW₁_Rb : ∀ p ∈ Ω₁, W₁ ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i1 := fun p hp w hw => by
      have hpbar : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [Set.mem_preimage, s32c_conjParam_invol] using hΩ₁_s hp
      have h := (hUtgtb_an j1).2.2.2.1 _ hpbar (hW₁sub hw).2; rwa [(hSwap i1).2] at h
    have hW₂_Rb : ∀ p ∈ Ω₁, W₂ ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i2 := fun p hp w hw => by
      have hpbar : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [Set.mem_preimage, s32c_conjParam_invol] using hΩ₁_s hp
      have h := (hUtgtb_an j2).2.2.2.1 _ hpbar (hW₂sub hw).1; rwa [(hSwap i2).2] at h
    -- Define local 4-stage operator family `ψ_ov`
    let ψ_ov : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p P =>
      JOp p i1 ((conjOpTuple (R_bar (h4ConjParamV1 p))).phiOp i1 i2 (JOpInv p i2 (phiInv_R p P)))
    -- (A) `f4FamilyIsAnalytic 0 Ω₁ U₁ (f4CoordDiff ψ_ov _ c)`
    have hDiff_an : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω₁ U₁ (fun p => f4CoordDiff ψ_ov p c) := fun c => by
      have hP0 := s32c_f4Family_constCoordY Ω₁ U₀ hΩ₁o hU₀o hU₀c c
      have hP1 := hPhiInvR_an Ω₁ U₀ Q₂ 0 _ hΩ₁o hΩ₁_R hU₀o hU₀c (fun _ h => hUiRsub h.2) hQ₂o hQ₂c (fun _ h => (hQ₂sub h).1)
        (fun p hp => hQ₂_maps p (hΩBsub (hΩCsub (hΩDsub (hΩ₁sub hp))).1)) hP0
      have hP2 := (hJ i2).2.2 Ω₁ Q₂ W₂ 0 _ hΩ₁o hΩ₁_s hQ₂o hQ₂c (fun _ h => (hQ₂sub h).2) hW₂o hW₂c hW₂_Rb
        (fun p hp => hW₂_maps p (hΩCsub (hΩDsub (hΩ₁sub hp))).1) hP1
      let Ω₁bar := h4ConjParamV1 ⁻¹' Ω₁
      have hΩ₁bar_o : IsOpen Ω₁bar := hΩ₁o.preimage s32c_conjParam_cont
      have hP2b : f4FamilyIsAnalytic 0 Ω₁bar (f1ConjPhaseSet W₂) (fun pbar => f1ZConj (JOpInv (h4ConjParamV1 pbar) i2 (phiInv_R (h4ConjParamV1 pbar) (f1ZCoordY c)))) :=
        hS2a.1.1 0 Ω₁bar W₂ _ hΩ₁bar_o (by simpa [Ω₁bar, Set.preimage_preimage, s32c_conjParam_invol] using hP2)
      have hP3b := hPhiLb_an Ω₁bar (f1ConjPhaseSet W₂) (f1ConjPhaseSet W₁) 0 _ hΩ₁bar_o
        (fun pbar hpbar => by simpa [s32c_conjParam_invol] using hΩ₁_Lb hpbar)
        (s32c_conjPhaseSet_open hW₂o) (s32c_conjPhaseSet_conic hW₂c) (fun w hw => by simpa [f1ConjPhaseSet, s32c_conjVec_invol] using (hW₂sub hw).2)
        (s32c_conjPhaseSet_open hW₁o) (s32c_conjPhaseSet_conic hW₁c) (fun w hw => by simpa [f1ConjPhaseSet, s32c_conjVec_invol] using (hW₁sub hw).1)
        (fun pbar hpbar w hw => by
          have hp : h4ConjParamV1 pbar ∈ Ω₁ := hpbar
          have hM := hW₁_maps _ (hΩDsub (hΩ₁sub hp)) hw
          dsimp only [Φ_L_op, Φ_Lb_op, opL, g5ConjPhasePt] at hM
          simpa [f1ConjPhaseSet, s32c_conjParam_invol, s32c_conjVec_invol] using hM) hP2b
      have hP3 : f4FamilyIsAnalytic 0 Ω₁ W₁ (fun p => (conjOpTuple (R_bar (h4ConjParamV1 p))).phiOp i1 i2 (JOpInv p i2 (phiInv_R p (f1ZCoordY c)))) := by
        have h := hS2a.1.1 0 Ω₁ (f1ConjPhaseSet W₁) _ hΩ₁o hP3b
        rw [s32c_conjPhaseSet_invol] at h
        refine s32c_f4Family_congr h fun p hp => ?_
        have hEq := (hFib p (hΩ₁_s hp)).2.2.2.2.2.1 i1 i2
        dsimp only [conjOpTuple, opL]; rw [hbLi, hbLj, ← hEq, s32c_conjParam_invol]; exact fun _ _ _ => rfl
      have hP4 := (hJ i1).2.1 Ω₁ W₁ U₁ 0 _ hΩ₁o hΩ₁_s hW₁o hW₁c hW₁_Rb hU₁o hU₁c (hU₁_ov.trans hUov.2.2.2.1)
        (fun p hp => (hUD_maps p (hΩ₁sub hp)).mono_left hU₁sub) hP3
      exact s32c_f4Family_sub hP4 (s32c_f4Family_constCoordY Ω₁ U₁ hΩ₁o hU₁o hU₁c c)
    -- (B) `f1IsLocalOpMap V V (ψ_ov p) id` for every `p ∈ Ω₁` and open conic `V ⊆ U₁`
    have hPsi_loc : ∀ p ∈ Ω₁, ∀ V ⊆ U₁, IsOpen V → f1IsConic V → f1IsLocalOpMap V V (ψ_ov p) id := fun p hp V hVsub hVo hVc => by
      have hp_s := hΩ₁_s hp; have hp_R := hΩ₁_R hp; have hp_Lb := hΩ₁_Lb hp
      have hpbar_s : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [Set.mem_preimage, s32c_conjParam_invol] using hp_s
      let V_q2 : Set F1PhasePt := {q ∈ Q₂ | ΦInv_R_op p q ∈ V}
      have hVq2_oc := s32c_conicPreimage_open_conic hQ₂o hQ₂c hVo hVc
        ((hΦInvR_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq => ⟨hp_R, (hQ₂sub hq).1⟩)) (fun q _ c hc => s32c_contactSymplect_smul _ _ q hc)
      let V_w2 : Set F1PhasePt := {w ∈ W₂ | ΦInv i2 p w ∈ V_q2}
      have hVw2_oc := s32c_conicPreimage_open_conic hW₂o hW₂c hVq2_oc.1 hVq2_oc.2
        (((hΦInv_cont i2).comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hp_s, (hW₂sub hw).1⟩)) (fun w _ c hc => hΦInv_smul i2 p w c hc)
      let V_w1 : Set F1PhasePt := {w ∈ W₁ | Φ_L_op p w ∈ V_w2}
      have hVw1_oc := s32c_conicPreimage_open_conic hW₁o hW₁c hVw2_oc.1 hVw2_oc.2
        ((hΦL_cont.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hp_Lb, (hW₁sub hw).1⟩))
        (fun w _ c hc => hΦL_smul p w c hc)
      have hV_Vw1 : Set.MapsTo (Φ i1 p) V V_w1 := fun q hq => by
        have hq1 := hVsub hq
        refine ⟨hUD_maps p (hΩ₁sub hp) (hU₁sub hq1), hW₁_maps p (hΩDsub (hΩ₁sub hp)) (hUD_maps p (hΩ₁sub hp) (hU₁sub hq1)), ?_⟩
        rw [hDov_coc p hp_s q ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov hq1))]
        have hInvJ := ((hJ i2).1 p hp_s).2.2.2.2.1 _ ((hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub (hU₁_mapsR p hp hq1)).2)
        have hInvR := (hR_pt p hp_R).2.2.2.2.1 q (hUiRsub (hU₁_U₀ hq1).2)
        dsimp only [ΦInv, Φ] at hInvJ; rw [show ΦInv i2 p (Φ i2 p (Φ_R_op p q)) = Φ_R_op p q from hInvJ]
        exact ⟨hU₁_mapsR p hp hq1, by dsimp only [ΦInv_R_op, Φ_R_op, opR] at hInvR ⊢; rw [hInvR]; exact hq⟩
      have hL1 := (hR_pt p hp_R).2.2.2.2.2.2.1 V V_q2 hVo hVc (fun _ h => hUiRsub (hU₁_U₀ (hVsub h)).2) hVq2_oc.1 hVq2_oc.2 (fun _ h => (hQ₂sub h.1).1) (fun _ h => h.2)
      have hL2 := ((hJ i2).1 p hp_s).2.1 V_q2 V_w2 hVq2_oc.1 hVq2_oc.2 (fun _ h => (hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub h.1).2) hVw2_oc.1 hVw2_oc.2 (fun _ h => hW₂_Rb p hp h.1) (fun _ h => h.2)
      have hL3 : f1IsLocalOpMap V_w2 V_w1 ((conjOpTuple (R_bar (h4ConjParamV1 p))).phiOp i1 i2) (fun f w => f (Φ_L_op p w)) := by
        have hSL_conj := hC2a.2.1.2.2.2.2 _ _ _ _ ((F.base.fibre _ (F.param_subset (hΩb_sub hpbar_s))).2.1 opL.i opL.j)
        have hEqOp : (fun P => f1ZConj ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiOp opL.i opL.j (f1ZConj P))) =
            (conjOpTuple (R_bar (h4ConjParamV1 p))).phiOp i1 i2 := funext fun P => by
          dsimp only [conjOpTuple, opL]; rw [hbLi, hbLj, ← (hFib p hp_s).2.2.2.2.2.1 i1 i2]
        rw [hEqOp] at hSL_conj
        exact hSL_conj V_w2 V_w1 hVw2_oc.1 hVw2_oc.2 (fun w hw => (hLb_pt _ hp_Lb).1 (hW₂sub hw.1).2)
          hVw1_oc.1 hVw1_oc.2 (fun w hw => (opL.actual _ (hΩLb_op hp_Lb)).1 (hUtLb_op (hW₁sub hw.1).1)) (fun _ h => h.2)
      have hL4 := ((hJ i1).1 p hp_s).1 V_w1 V hVw1_oc.1 hVw1_oc.2 (fun _ h => hW₁_Rb p hp h.1) hVo hVc (fun _ h => (hUtgt_an i1).2.2.2.1 p hp_s (hUov.2.2.2.1 (hU₁_ov (hVsub h)))) hV_Vw1
      have hComp := s32c_localOpMap_comp (s32c_localOpMap_comp (s32c_localOpMap_comp hL1 hL2 (fun _ h => h.2)) hL3 (fun _ h => h.2)) hL4 hV_Vw1
      have hId : ∀ q ∈ V, ΦInv_R_op p (ΦInv i2 p (Φ_L_op p (Φ i1 p q))) = q := fun q hq => by
        have hq1 := hVsub hq
        rw [hDov_coc p hp_s q ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov hq1))]
        have hInvJ := ((hJ i2).1 p hp_s).2.2.2.2.1 _ ((hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub (hU₁_mapsR p hp hq1)).2)
        have hInvR := (hR_pt p hp_R).2.2.2.2.1 q (hUiRsub (hU₁_U₀ hq1).2)
        dsimp only [ΦInv, Φ] at hInvJ; rw [show ΦInv i2 p (Φ i2 p (Φ_R_op p q)) = Φ_R_op p q from hInvJ]
        dsimp only [ΦInv_R_op, Φ_R_op, opR] at hInvR ⊢; exact hInvR
      exact ⟨hComp.1, hComp.2.1, hComp.2.2.1, hComp.2.2.2.1, fun m P hP => ⟨(hComp.2.2.2.2.1 m P hP).1, fun q hq => by
        have h := (hComp.2.2.2.2.1 m P hP).2 q hq; have hId' := hId q hq
        dsimp only [ΦInv_R_op, ΦInv, Φ_L_op, Φ_Lb_op, Φ, g5ConjPhasePt, opR, opL] at h hId' ⊢; rwa [hId'] at h⟩, hComp.2.2.2.2.2.1, hComp.2.2.2.2.2.2⟩
    -- (C) Apply `T_f_8` Clause (7) on `(Ω₁, U₁, ψ_ov)` and identify `TOp = P_loc` via `T_h_4c2a` Clause (5)
    let P_loc : H1PassiveParameterV1 k → F1ZSym := fun p => f1EulerInnerUnit (f4CoordDiff ψ_ov p)
    have hF8_loc := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω₁ U₁ ψ_ov hΩ₁o hU₁o hU₁c (hU₁_ov.trans hUov.2.2.1) hPsi_loc hDiff_an
    have hEq_TOp : ∀ p ∈ Ω₁, f1ZEqOn U₁ (TOp p i1 i2) (P_loc p) := fun p hp => by
      have hp_s := hΩ₁_s hp; have hp_R := hΩ₁_R hp
      have hTOp_u := s32c_g5IsNormUnit_mono hB2a hU₁o hU₁c (hU₁_ov.trans (hUov.2.2.2.2.1 p hp_s).1) (hTOp_pt p hp_s).1
      have hPloc_pt := hF8_loc.2.2.1 p hp
      refine hC2a.2.2.2.2.1 U₁ U₁ id id (TOp p i1 i2) (P_loc p) hU₁o hU₁c (hU₁_ov.trans hUov.2.2.1) hU₁o hU₁c (hU₁_ov.trans hUov.2.2.1)
        (s32c_id_localDarboux hU₁o hU₁c (hU₁_ov.trans hUov.2.2.1)) (s32c_id_sheafLocal hB2a U₁)
        hTOp_u.1 hTOp_u.2.1 hTOp_u.2.2.1 hTOp_u.2.2.2 (s32c_f4Family_fiber hF8_loc.1 hp) hPloc_pt.1 hPloc_pt.2.1
        fun V_src V_tgt hVso hVsc hVs hVto hVtc hVt hMap m A hA => ?_
      have hA_Vt : f1ZIsAnalytic m V_tgt A := hB2a.2.2.2.2.2.2.2.2.2.2.1 m V_src V_tgt A hVto hVtc hMap hA
      have hAd_P : f1ZEqOn V_tgt (ψ_ov p A) (g5Ad (P_loc p) m A) :=
        s32c_euler_ad_on_sub hB2a hF8 (hU₁_ov.trans hUov.2.2.1) hVto hVtc hVt (hPsi_loc p hp) (fun c => s32c_f4Family_fiber (hDiff_an c) hp) hA_Vt
      let V_q2 : Set F1PhasePt := {q ∈ Q₂ | ΦInv_R_op p q ∈ V_tgt}
      have hVq2_oc := s32c_conicPreimage_open_conic hQ₂o hQ₂c hVto hVtc
        ((hΦInvR_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq => ⟨hp_R, (hQ₂sub hq).1⟩)) (fun q _ c hc => s32c_contactSymplect_smul _ _ q hc)
      let V_w2 : Set F1PhasePt := {w ∈ W₂ | ΦInv i2 p w ∈ V_q2}
      have hVw2_oc := s32c_conicPreimage_open_conic hW₂o hW₂c hVq2_oc.1 hVq2_oc.2
        (((hΦInv_cont i2).comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hp_s, (hW₂sub hw).1⟩)) (fun w _ c hc => hΦInv_smul i2 p w c hc)
      let V_q2_in : Set F1PhasePt := {q ∈ V_q2 | Φ i2 p q ∈ V_w2}
      have hVq2in_oc := s32c_conicPreimage_open_conic hVq2_oc.1 hVq2_oc.2 hVw2_oc.1 hVw2_oc.2
        (((hΦ_cont i2).comp (continuousOn_const.prodMk continuousOn_id) fun q hq => ⟨hp_s, (hQ₂sub hq.1).2⟩)) (fun q _ c hc => s32c_opCompPhaseMap_smul _ _ _ _ q hc)
      have hP1A : f1ZIsAnalytic m V_q2 (phiInv_R p A) :=
        ((hR_pt p hp_R).2.2.2.2.2.2.1 V_tgt V_q2 hVto hVtc (fun _ h => hUiRsub (hU₁_U₀ (hVt h)).2) hVq2_oc.1 hVq2_oc.2 (fun _ h => (hQ₂sub h.1).1) (fun _ h => h.2) |>.2.2.2.2.1 m A hA_Vt).1
      have hP2A : f1ZIsAnalytic m V_w2 (JOpInv p i2 (phiInv_R p A)) :=
        (((hJ i2).1 p hp_s).2.1 V_q2 V_w2 hVq2_oc.1 hVq2_oc.2 (fun _ h => (hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub h.1).2) hVw2_oc.1 hVw2_oc.2 (fun _ h => hW₂_Rb p hp h.1) (fun _ h => h.2) |>.2.2.2.2.1 m _ hP1A).1
      have hVt_Vq2 : Set.MapsTo (Φ_R_op p) V_tgt V_q2 := fun q hq =>
        ⟨hU₁_mapsR p hp (hVt hq), by have hInvR := (hR_pt p hp_R).2.2.2.2.1 q (hUiRsub (hU₁_U₀ (hVt hq)).2); dsimp only [ΦInv_R_op, Φ_R_op, opR] at hInvR ⊢; rw [hInvR]; exact hq⟩
      have hVt_Vw2 : Set.MapsTo (fun q => Φ i2 p (f1ContactSymplect ((R p).phiY j1 j2) ((R p).cY j1 j2) q)) V_tgt V_w2 := fun q hq => by
        dsimp only
        rw [hΦR_eq p hp_s q ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov (hVt hq))).1, ← hDov_coc p hp_s q ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov (hVt hq)))]
        refine ⟨hW₁_maps p (hΩDsub (hΩ₁sub hp)) (hUD_maps p (hΩ₁sub hp) (hU₁sub (hVt hq))), ?_⟩
        rw [hDov_coc p hp_s q ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov (hVt hq)))]
        have hInvJ := ((hJ i2).1 p hp_s).2.2.2.2.1 _ ((hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub (hU₁_mapsR p hp (hVt hq))).2)
        dsimp only [ΦInv, Φ] at hInvJ; rw [show ΦInv i2 p (Φ i2 p (Φ_R_op p q)) = Φ_R_op p q from hInvJ]
        exact hVt_Vq2 hq
      have hVt_Vq2in : Set.MapsTo (f1ContactSymplect ((R p).phiY j1 j2) ((R p).cY j1 j2)) V_tgt V_q2_in := fun q hq =>
        ⟨by rw [hΦR_eq p hp_s q ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov (hVt hq))).1]; exact hVt_Vq2 hq, hVt_Vw2 hq⟩
      have hStep1 := (hTOp_pt p hp_s).2 V_w2 V_tgt hVw2_oc.1 hVw2_oc.2 (fun _ h => hW₂_Rb p hp h.1)
        hVto hVtc (hVt.trans (hU₁_ov.trans (hUov.2.2.2.2.1 p hp_s).1)) hVt_Vw2 m _ hP2A
      have hCancelJ := ((hJ i2).1 p hp_s).2.2.2.2.2.2 V_q2 V_w2 V_q2_in
        hVq2_oc.1 hVq2_oc.2 (fun _ h => (hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub h.1).2)
        hVw2_oc.1 hVw2_oc.2 (fun _ h => hW₂_Rb p hp h.1)
        hVq2in_oc.1 hVq2in_oc.2 (fun _ h => (hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub h.1.1).2) (fun _ h => h.1)
        (fun _ h => h.2) (fun _ h => h.2) m _ hP1A
      have hCancelR : f1ZEqOn V_tgt ((R p).phiOp j1 j2 (JOp p i2 (JOpInv p i2 (phiInv_R p A)))) A := by
        have h1 := ((hFib p hp_s).1.2.1 j1 j2 V_q2_in V_tgt hVq2in_oc.1 hVq2in_oc.2 (fun _ h => (hUtgt_an i2).2.2.2.1 p hp_s (hQ₂sub h.1.1).2)
          hVto hVtc (fun _ h => ((hUov.2.2.2.2.1 p hp_s).1 (hU₁_ov (hVt h))).1) hVt_Vq2in).1 _ _ hCancelJ
        have h2 := (hR_pt p hp_R).2.2.2.2.2.2.2.2 V_tgt V_q2 V_tgt hVto hVtc (fun _ h => hUiRsub (hU₁_U₀ (hVt h)).2)
          hVq2_oc.1 hVq2_oc.2 (fun _ h => (hQ₂sub h.1).1) hVto hVtc (fun _ h => (hU₁_U₀ (hVt h)).2) subset_rfl
          (fun _ h => h.2) hVt_Vq2 m A hA_Vt
        rw [show (O p.1 p.2).phiOp opR.i opR.j = (R p).phiOp j1 j2 by dsimp only [opR]; rw [hbRi, hbRj, ← (hFib p hp_s).2.2.2.2.1 j1 j2]] at h2
        exact s32c_f1ZEqOn_trans h1 h2
      have hAd_T : f1ZEqOn V_tgt (ψ_ov p A) (g5Ad (TOp p i1 i2) m A) :=
        s32c_f1ZEqOn_trans hStep1 (s32c_g5Ad_congr hF1 hVto hVtc (fun _ _ _ => rfl) hCancelR)
      exact s32c_f1ZEqOn_trans (s32c_f1ZEqOn_symm hAd_T) hAd_P
    exact ⟨Ω₁, U₁, hΩ₁o, hp₁₁, hΩ₁_s, hU₁o, hU₁c, hq₁_U₁, hU₁_ov,
      s32c_f4Family_congr hF8_loc.1 (fun p hp => s32c_f1ZEqOn_symm (hEq_TOp p hp)),
      s32c_f4Family_congr hF8_loc.2.1 (fun p hp => hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U₁ hU₁o hU₁c 0 _ _ (s32c_f1ZEqOn_symm (hEq_TOp p hp)))⟩
  exact ⟨hS2a.2.1 0 Ω_s (U_ov i1 i2) (fun p => TOp p i1 i2) hΩo hUov.1 hUov.2.1 (fun p hp q hq => by
      obtain ⟨Ω₁, U₁, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hLoc p hp q hq; exact ⟨Ω₁, U₁, h1, h2, h3, h4, h5, h6, h7, h8⟩),
    hS2a.2.1 0 Ω_s (U_ov i1 i2) (fun p => f1ZAdjoint 0 (TOp p i1 i2)) hΩo hUov.1 hUov.2.1 (fun p hp q hq => by
      obtain ⟨Ω₁, U₁, h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := hLoc p hp q hq; exact ⟨Ω₁, U₁, h1, h2, h3, h4, h5, h6, h7, h9⟩)⟩

/-! ### Section 4: Main Solution Theorem -/

/-- Final solution theorem for S3 Helper S3.2c. -/
theorem S_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1_v1
    (hS2c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1 :=
  ⟨fun hR hRbar hJrev hDtgt hJ => s32c_TOp_fiber_package hS2c1 hF1 hB2a hC2a hR hRbar hJrev hDtgt hJ,
   s32c_TOp_f4Family hS2c1 hS2a hF1 hF8 hB2a hC2a⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
