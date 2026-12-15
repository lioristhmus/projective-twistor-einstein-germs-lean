module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.2c1 (`S_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1_v1`)
Proves `T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1` from `T_f_1`, `T_h_4b2a`, and
`T_h_4c2a` via `6 × 6` symplectic Jacobian algebra and Liouville 1-form preservation. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Phase-Contact & Conic Preimage Primitives -/

private lemma s32c1_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s32c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s32c1_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, t • q.2) = ((opCompPhaseMap O1 h i j q).1, t • (opCompPhaseMap O1 h i j q).2) := by
  refine Prod.ext (by simp [opCompPhaseMap, f1ContactToPhase, s32c1_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [opCompPhaseMap, f1ContactToPhase, s32c1_phaseToContact_smul q ht] <;> ring

private lemma s32c1_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s32c1_h2ConicTube_eq_lift (y₀ : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y₀) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y₀ r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s32c1_p9ToH2_dist]

private lemma s32c1_phaseToContact_cont : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun l => by
    fin_cases l
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma s32c1_conicPreimage_open_conic {D V : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) (hVc : f1IsConic V)
    (hCont : ContinuousOn Φ D) (hSm : ∀ q ∈ D, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) :
    IsOpen {q ∈ D | Φ q ∈ V} ∧ f1IsConic {q ∈ D | Φ q ∈ V} :=
  ⟨hCont.isOpen_inter_preimage hDo hVo, fun q hq c hc => ⟨hDc q hq.1 c hc, by rw [hSm q hq.1 c hc]; exact hVc (Φ q) hq.2 c hc⟩⟩

private lemma s32c1_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) :
    f1ZEqOn U P R := fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s32c1_c2p_one (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    (q.1, (q.2 0)⁻¹ • q.2) = f1ContactToPhase (f1PhaseToContact q) 1 :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ hq, div_eq_inv_mul])

private lemma s32c1_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s32c1_an_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} {U : Set E}
    {f : E → Fin m → ℂ} (hf : ∀ i : Fin m, AnalyticOnNhd ℂ (fun x => f x i) U) :
    AnalyticOnNhd ℂ f U := by
  have hEq : f = fun x => ∑ i : Fin m, f x i • Pi.single i (1 : ℂ) := funext fun x => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact fun x hx => Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i x hx).smul analyticAt_const

private lemma s32c1_localOpMap_sub {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E}
    (hL : f1IsLocalOpMap D_src D_tgt φ E) (P Q : F1ZSym) :
    f1ZEqOn D_tgt (φ (f1ZSub P Q)) (f1ZSub (φ P) (φ Q)) := by
  have h1 : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [h1]
  refine s32c1_f1ZEqOn_trans (hL.2.2.1 P (f1ZSmul (-1) Q)) fun d q hq => ?_
  dsimp only [f1ZAdd, f1ZSub]; rw [hL.2.2.2.1 (-1) Q d q hq]; simp [f1ZSmul, sub_eq_add_neg]

/-! ### Section 2: `6 × 6` Symplectic Jacobian Local-Darboux Extraction -/

private def s32c1_coord6 (α : Fin 3 ⊕ Fin 3) (q : F1PhasePt) : ℂ := match α with | Sum.inl i => q.1 i | Sum.inr i => q.2 i
private def s32c1_basis6 (α : Fin 3 ⊕ Fin 3) : F1PhasePt := match α with | Sum.inl i => (Pi.single i 1, 0) | Sum.inr i => (0, Pi.single i 1)
private def s32c1_symSym (α : Fin 3 ⊕ Fin 3) : F1ZSym := match α with | Sum.inl i => f1ZCoordY i | Sum.inr i => f1ZCoordP i
private def s32c1_symOrd (α : Fin 3 ⊕ Fin 3) : ℤ := match α with | Sum.inl _ => 0 | Sum.inr _ => 1
private def s32c1_J6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fun α β => match α, β with
  | Sum.inl i, Sum.inr j => if i = j then -1 else 0
  | Sum.inr i, Sum.inl j => if i = j then 1 else 0
  | _, _ => 0

private lemma s32c1_J6_mul_neg : s32c1_J6 * (-s32c1_J6) = 1 := by
  ext α β; simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases α with i | i <;> rcases β with j | j
  · by_cases h : i = j <;> simp [s32c1_J6, h]
  · simp [s32c1_J6]
  · simp [s32c1_J6]
  · by_cases h : i = j <;> simp [s32c1_J6, h]

private lemma s32c1_neg_J6_mul : (-s32c1_J6) * s32c1_J6 = 1 := by
  ext α β; simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases α with i | i <;> rcases β with j | j
  · by_cases h : i = j <;> simp [s32c1_J6, h]
  · simp [s32c1_J6]
  · simp [s32c1_J6]
  · by_cases h : i = j <;> simp [s32c1_J6, h]

private lemma s32c1_phasePt_decomp (v : F1PhasePt) : v = ∑ β : Fin 3 ⊕ Fin 3, s32c1_coord6 β v • s32c1_basis6 β := by
  rw [Fintype.sum_sum_type]
  exact Prod.ext (funext fun i => by simp [s32c1_coord6, s32c1_basis6, Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
    (funext fun i => by simp [s32c1_coord6, s32c1_basis6, Prod.snd_sum, Finset.sum_apply, Pi.single_apply])

private lemma s32c1_sheafLocal_analytic_phase {D_src D_tgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hSo : IsOpen D_src) (hSc : f1IsConic D_src) (hTo : IsOpen D_tgt) (hTc : f1IsConic D_tgt)
    (hMap : Set.MapsTo Φ D_tgt D_src) (hSL : f1IsSheafLocalOpMap D_src D_tgt φ Φ) :
    AnalyticOnNhd ℂ Φ D_tgt := by
  have hL := hSL D_src D_tgt hSo hSc subset_rfl hTo hTc subset_rfl hMap
  have hAnY : ∀ i : Fin 3, AnalyticOnNhd ℂ (fun q => (Φ q).1 i) D_tgt := fun i => by
    have h := hL.2.2.2.2.1 0 (f1ZCoordY i) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.1 i)
    exact fun q hq => ((h.1.2.2.2.1 0).1 q hq).congr (Filter.eventually_of_mem (hTo.mem_nhds hq) fun x hx => by
      have hx' := h.2 x hx; dsimp only [f1Piece, f1ToDrop, f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] at hx' ⊢; simpa using hx')
  have hAnP : ∀ i : Fin 3, AnalyticOnNhd ℂ (fun q => (Φ q).2 i) D_tgt := fun i => by
    have h := hL.2.2.2.2.1 1 (f1ZCoordP i) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.2 i)
    exact fun q hq => ((h.1.2.2.2.1 0).1 q hq).congr (Filter.eventually_of_mem (hTo.mem_nhds hq) fun x hx => by
      have hx' := h.2 x hx; dsimp only [f1Piece, f1ToDrop, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] at hx' ⊢; simpa using hx')
  exact (s32c1_an_pi hAnY).prod (s32c1_an_pi hAnP)

private lemma s32c1_sheafLocal_gives_local_darboux
    (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D_src D_tgt : Set F1PhasePt} {φ φInv : F1ZSym → F1ZSym} {Φ ΦInv : F1PhasePt → F1PhasePt}
    (hSo : IsOpen D_src) (hSc : f1IsConic D_src) (hSsec : D_src ⊆ f1ConicSector)
    (hTo : IsOpen D_tgt) (hTc : f1IsConic D_tgt) (hTsec : D_tgt ⊆ f1ConicSector)
    (hMap : Set.MapsTo Φ D_tgt D_src) (hMapInv : Set.MapsTo ΦInv D_src D_tgt)
    (hInv1 : ∀ q ∈ D_tgt, ΦInv (Φ q) = q) (hInv2 : ∀ w ∈ D_src, Φ (ΦInv w) = w)
    (hSm : ∀ q ∈ D_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (hSmInv : ∀ w ∈ D_src, ∀ c : ℂ, c ≠ 0 → ΦInv (w.1, c • w.2) = ((ΦInv w).1, c • (ΦInv w).2))
    (hSL : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (hSLInv : f1IsSheafLocalOpMap D_tgt D_src φInv ΦInv) :
    AnalyticOnNhd ℂ Φ D_tgt ∧ AnalyticOnNhd ℂ ΦInv D_src ∧
    (∀ q0 ∈ D_tgt,
      let y0' := f1PhaseToContact q0
      ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
        0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
        AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧ AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
        c_c y0' ≠ 0 ∧
        (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt, p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y0') r0 ⊆ D_tgt ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ D_src ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q) := by
  have hΦ_an := s32c1_sheafLocal_analytic_phase hB2a hSo hSc hTo hTc hMap hSL
  have hΦInv_an := s32c1_sheafLocal_analytic_phase hB2a hTo hTc hSo hSc hMapInv hSLInv
  refine ⟨hΦ_an, hΦInv_an, fun q0 hq0 => ?_⟩
  have hL := hSL D_src D_tgt hSo hSc subset_rfl hTo hTc subset_rfl hMap
  have hPois : ∀ q ∈ D_tgt, ∀ α γ : Fin 3 ⊕ Fin 3,
      f1Poisson (fun x => s32c1_coord6 α (Φ x)) (fun x => s32c1_coord6 γ (Φ x)) q = s32c1_J6 α γ := fun q hq α γ => by
    have hAn : ∀ δ : Fin 3 ⊕ Fin 3, f1ZIsAnalytic (s32c1_symOrd δ) D_src (s32c1_symSym δ) ∧
        ∀ w, f1Principal (s32c1_symOrd δ) (s32c1_symSym δ) w = s32c1_coord6 δ w := fun δ => by
      rcases δ with i | i
      · exact ⟨(hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.1 i, fun w => by simp [s32c1_symOrd, s32c1_symSym, f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0, s32c1_coord6]⟩
      · exact ⟨(hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.2 i, fun w => by simp [s32c1_symOrd, s32c1_symSym, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0, s32c1_coord6]⟩
    have hφ1 := hL.2.2.2.2.1 _ _ (hAn α).1; have hφ2 := hL.2.2.2.2.1 _ _ (hAn γ).1
    have hCommEq : f1ZEqOn D_tgt (φ (f1ZComm (s32c1_symOrd α) (s32c1_symOrd γ) (s32c1_symSym α) (s32c1_symSym γ)))
        (f1ZComm (s32c1_symOrd α) (s32c1_symOrd γ) (φ (s32c1_symSym α)) (φ (s32c1_symSym γ))) :=
      s32c1_f1ZEqOn_trans (s32c1_localOpMap_sub hL _ _) fun d x hx => by
        dsimp only [f1ZSub, f1ZComm]
        rw [hL.2.2.2.2.2.1 _ _ _ _ (hAn α).1 (hAn γ).1 d x hx, hL.2.2.2.2.2.1 _ _ _ _ (hAn γ).1 (hAn α).1 d x hx]
    have hCommAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 D_src _ _ _ _ (hAn α).1 (hAn γ).1
    have hPrL : f1Principal (s32c1_symOrd α + s32c1_symOrd γ - 1) (φ (f1ZComm (s32c1_symOrd α) (s32c1_symOrd γ) (s32c1_symSym α) (s32c1_symSym γ))) q =
        f1Poisson (s32c1_coord6 α) (s32c1_coord6 γ) (Φ q) := by
      rw [(hL.2.2.2.2.1 _ _ hCommAn).2 q hq]; dsimp only
      rw [(hF1.2.1 D_src _ _ _ _ _ _ le_rfl le_rfl (hAn α).1 (hAn γ).1).2.2.2 (Φ q) (hMap hq),
        show f1Principal (s32c1_symOrd α) (s32c1_symSym α) = s32c1_coord6 α from funext (hAn α).2,
        show f1Principal (s32c1_symOrd γ) (s32c1_symSym γ) = s32c1_coord6 γ from funext (hAn γ).2]
    have hPrR : f1Principal (s32c1_symOrd α + s32c1_symOrd γ - 1) (f1ZComm (s32c1_symOrd α) (s32c1_symOrd γ) (φ (s32c1_symSym α)) (φ (s32c1_symSym γ))) q =
        f1Poisson (fun x => s32c1_coord6 α (Φ x)) (fun x => s32c1_coord6 γ (Φ x)) q := by
      rw [(hF1.2.1 D_tgt _ _ _ _ _ _ le_rfl le_rfl hφ1.1 hφ2.1).2.2.2 q hq]
      have hEv1 : f1Principal (s32c1_symOrd α) (φ (s32c1_symSym α)) =ᶠ[𝓝 q] (fun x => s32c1_coord6 α (Φ x)) :=
        Filter.eventually_of_mem (hTo.mem_nhds hq) fun x hx => by rw [hφ1.2 x hx]; exact (hAn α).2 (Φ x)
      have hEv2 : f1Principal (s32c1_symOrd γ) (φ (s32c1_symSym γ)) =ᶠ[𝓝 q] (fun x => s32c1_coord6 γ (Φ x)) :=
        Filter.eventually_of_mem (hTo.mem_nhds hq) fun x hx => by rw [hφ2.2 x hx]; exact (hAn γ).2 (Φ x)
      dsimp only [f1Poisson, f1DP, f1DY]
      exact Finset.sum_congr rfl fun i _ => by rw [hEv1.fderiv_eq, hEv2.fderiv_eq]
    have hJ : f1Poisson (s32c1_coord6 α) (s32c1_coord6 γ) (Φ q) = s32c1_J6 α γ := by
      have hC1 : ∀ i : Fin 3, fderiv ℂ (s32c1_coord6 (Sum.inl i)) (Φ q) = (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord) :=
        fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.fderiv
      have hC2 : ∀ i : Fin 3, fderiv ℂ (s32c1_coord6 (Sum.inr i)) (Φ q) = (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord) :=
        fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.fderiv
      rcases α with i | i <;> rcases γ with j | j
      · simp [f1Poisson, f1DP, f1DY, hC1, s32c1_J6]
      · by_cases h : i = j <;> simp [f1Poisson, f1DP, f1DY, hC1, hC2, s32c1_J6, Pi.single_apply, h]
      · by_cases h : i = j <;> simp [f1Poisson, f1DP, f1DY, hC1, hC2, s32c1_J6, Pi.single_apply, h]
      · simp [f1Poisson, f1DP, f1DY, hC2, s32c1_J6]
    rw [← hPrR]; dsimp only [f1Principal]; rw [← hCommEq _ q hq]; exact hPrL.trans hJ
  have hLiouv : ∀ q ∈ D_tgt, ∀ w : F1PhasePt,
      ∑ i : Fin 3, (Φ q).2 i * (fderiv ℂ Φ q w).1 i = ∑ i : Fin 3, q.2 i * w.1 i := fun q hq w => by
    let A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := fun α β => s32c1_coord6 α (fderiv ℂ Φ q (s32c1_basis6 β))
    let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := fun α β => s32c1_coord6 α (fderiv ℂ ΦInv (Φ q) (s32c1_basis6 β))
    have hDΦ : DifferentiableAt ℂ Φ q := (hΦ_an q hq).differentiableAt
    have hDΦI : DifferentiableAt ℂ ΦInv (Φ q) := (hΦInv_an (Φ q) (hMap hq)).differentiableAt
    have hCoordCLM : ∀ α, ∃ L : F1PhasePt →L[ℂ] ℂ, ∀ v, L v = s32c1_coord6 α v := fun α => by
      rcases α with i | i
      · exact ⟨(ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord), fun _ => rfl⟩
      · exact ⟨(ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord), fun _ => rfl⟩
    have hA_eq : ∀ α β, A α β = fderiv ℂ (fun x => s32c1_coord6 α (Φ x)) q (s32c1_basis6 β) := fun α β => by
      obtain ⟨L, hL⟩ := hCoordCLM α
      rw [show (fun x => s32c1_coord6 α (Φ x)) = L ∘ Φ from funext fun x => (hL (Φ x)).symm, fderiv_comp q L.differentiableAt hDΦ, ContinuousLinearMap.fderiv]
      exact (hL _).symm
    have hA_apply : ∀ v α, s32c1_coord6 α (fderiv ℂ Φ q v) = ∑ β, A α β * s32c1_coord6 β v := fun v α => by
      conv_lhs => rw [s32c1_phasePt_decomp v]
      rw [map_sum]; obtain ⟨L, hL⟩ := hCoordCLM α; rw [← hL, map_sum]
      exact Finset.sum_congr rfl fun β _ => by rw [map_smul, map_smul, smul_eq_mul, hL, mul_comm]
    have hB_apply : ∀ v α, s32c1_coord6 α (fderiv ℂ ΦInv (Φ q) v) = ∑ β, B α β * s32c1_coord6 β v := fun v α => by
      conv_lhs => rw [s32c1_phasePt_decomp v]
      rw [map_sum]; obtain ⟨L, hL⟩ := hCoordCLM α; rw [← hL, map_sum]
      exact Finset.sum_congr rfl fun β _ => by rw [map_smul, map_smul, smul_eq_mul, hL, mul_comm]
    have hBA : B * A = 1 := by
      ext α γ; simp only [Matrix.mul_apply, Matrix.one_apply]
      have hEv : (ΦInv ∘ Φ) =ᶠ[𝓝 q] id := Filter.eventually_of_mem (hTo.mem_nhds hq) hInv1
      have hId : fderiv ℂ ΦInv (Φ q) (fderiv ℂ Φ q (s32c1_basis6 γ)) = s32c1_basis6 γ :=
        congrFun (congrArg DFunLike.coe ((fderiv_comp q hDΦI hDΦ).symm.trans (hEv.fderiv_eq.trans (fderiv_fun_id (𝕜 := ℂ) (x := q))))) (s32c1_basis6 γ)
      rw [← hB_apply _ α, hId]; rcases α with i | i <;> rcases γ with j | j <;> simp [s32c1_coord6, s32c1_basis6, Pi.single_apply, eq_comm]
    have hAB : A * B = 1 := by
      ext α γ; simp only [Matrix.mul_apply, Matrix.one_apply]
      have hEv : (Φ ∘ ΦInv) =ᶠ[𝓝 (Φ q)] id := Filter.eventually_of_mem (hSo.mem_nhds (hMap hq)) hInv2
      have hId : fderiv ℂ Φ q (fderiv ℂ ΦInv (Φ q) (s32c1_basis6 γ)) = s32c1_basis6 γ := by
        have hDΦ' : DifferentiableAt ℂ Φ (ΦInv (Φ q)) := by rw [hInv1 q hq]; exact hDΦ
        have h := congrFun (congrArg DFunLike.coe ((fderiv_comp (Φ q) hDΦ' hDΦI).symm.trans (hEv.fderiv_eq.trans (fderiv_fun_id (𝕜 := ℂ) (x := Φ q))))) (s32c1_basis6 γ)
        rwa [hInv1 q hq] at h
      rw [← hA_apply _ α, hId]; rcases α with i | i <;> rcases γ with j | j <;> simp [s32c1_coord6, s32c1_basis6, Pi.single_apply, eq_comm]
    have hSym : A * s32c1_J6 * A.transpose = s32c1_J6 := by
      ext α γ; rw [← hPois q hq α γ]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, f1Poisson, f1DP, f1DY, hA_eq]
      simp [s32c1_J6, s32c1_basis6, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]
    have hBsym : B * s32c1_J6 * B.transpose = s32c1_J6 := by
      calc B * s32c1_J6 * B.transpose = B * (A * s32c1_J6 * A.transpose) * B.transpose := by rw [hSym]
        _ = (B * A) * s32c1_J6 * (B * A).transpose := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = s32c1_J6 := by rw [hBA, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hSymT : A.transpose * s32c1_J6 * A = s32c1_J6 := by
      have hP1 : (A.transpose * s32c1_J6 * A) * (-s32c1_J6) = 1 := by
        have hBn : B * (-s32c1_J6) * B.transpose = -s32c1_J6 := by rw [Matrix.mul_neg, Matrix.neg_mul, hBsym]
        calc (A.transpose * s32c1_J6 * A) * (-s32c1_J6)
            = (A.transpose * s32c1_J6 * A) * (B * (-s32c1_J6) * B.transpose) := by rw [hBn]
          _ = A.transpose * (s32c1_J6 * ((A * B) * (-s32c1_J6))) * B.transpose := by simp [Matrix.mul_assoc]
          _ = (B * A).transpose := by rw [hAB, Matrix.one_mul, s32c1_J6_mul_neg, Matrix.mul_one, Matrix.transpose_mul]
          _ = 1 := by rw [hBA, Matrix.transpose_one]
      calc A.transpose * s32c1_J6 * A = ((A.transpose * s32c1_J6 * A) * (-s32c1_J6)) * s32c1_J6 := by
              rw [Matrix.mul_assoc (A.transpose * s32c1_J6 * A) (-s32c1_J6) s32c1_J6, s32c1_neg_J6_mul, Matrix.mul_one]
        _ = s32c1_J6 := by rw [hP1, Matrix.one_mul]
    have hEul : fderiv ℂ Φ q (0, q.2) = (0, (Φ q).2) := by
      have hEq : (fun t : ℂ => ((Φ q).1, t • (Φ q).2)) =ᶠ[𝓝 (1 : ℂ)] (fun t : ℂ => Φ (q.1, t • q.2)) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds one_ne_zero) fun t ht => (hSm q hq t ht).symm
      have h1 : HasFDerivAt (fun t : ℂ => (q.1, t • q.2))
          ((0 : ℂ →L[ℂ] F1Coord).prod ((ContinuousLinearMap.id ℂ ℂ).smulRight q.2)) (1 : ℂ) :=
        (hasFDerivAt_const q.1 (1 : ℂ)).prodMk ((hasFDerivAt_id (1 : ℂ)).smul_const q.2)
      have hDΦ1 : HasFDerivAt Φ (fderiv ℂ Φ q) (q.1, (1 : ℂ) • q.2) := by simpa only [one_smul] using hDΦ.hasFDerivAt
      have h2 : HasFDerivAt (fun t : ℂ => Φ (q.1, t • q.2))
          ((fderiv ℂ Φ q).comp ((0 : ℂ →L[ℂ] F1Coord).prod ((ContinuousLinearMap.id ℂ ℂ).smulRight q.2))) (1 : ℂ) :=
        hDΦ1.comp (1 : ℂ) h1
      have h3 : HasFDerivAt (fun t : ℂ => ((Φ q).1, t • (Φ q).2))
          ((0 : ℂ →L[ℂ] F1Coord).prod ((ContinuousLinearMap.id ℂ ℂ).smulRight (Φ q).2)) (1 : ℂ) :=
        (hasFDerivAt_const (Φ q).1 (1 : ℂ)).prodMk ((hasFDerivAt_id (1 : ℂ)).smul_const (Φ q).2)
      simpa using congrArg (fun L : ℂ →L[ℂ] F1PhasePt => L 1) ((h2.congr_of_eventuallyEq hEq).unique h3)
    let u : Fin 3 ⊕ Fin 3 → ℂ := fun α => s32c1_coord6 α (0, q.2)
    let v : Fin 3 ⊕ Fin 3 → ℂ := fun α => s32c1_coord6 α w
    have hDot : ∀ x y : F1PhasePt, dotProduct (fun α => s32c1_coord6 α x) (s32c1_J6.mulVec (fun α => s32c1_coord6 α y)) =
        ∑ i : Fin 3, (x.2 i * y.1 i - x.1 i * y.2 i) := fun x y => by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, s32c1_J6, s32c1_coord6]
      simp [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]
    have hLHS : dotProduct (A.mulVec u) (s32c1_J6.mulVec (A.mulVec v)) = ∑ i : Fin 3, (Φ q).2 i * (fderiv ℂ Φ q w).1 i := by
      rw [show A.mulVec u = fun α => s32c1_coord6 α (0, (Φ q).2) from funext fun α => by rw [← hEul, hA_apply]; rfl,
        show A.mulVec v = fun α => s32c1_coord6 α (fderiv ℂ Φ q w) from funext fun α => by rw [hA_apply]; rfl, hDot]; simp
    have hRHS : dotProduct u (s32c1_J6.mulVec v) = ∑ i : Fin 3, q.2 i * w.1 i := by rw [hDot]; simp
    have hAdjDot : ∀ x : Fin 3 ⊕ Fin 3 → ℂ, dotProduct (A.mulVec u) x = dotProduct u (A.transpose.mulVec x) := fun x => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← hLHS, ← hRHS]
    calc dotProduct (A.mulVec u) (s32c1_J6.mulVec (A.mulVec v))
        = dotProduct u (A.transpose.mulVec (s32c1_J6.mulVec (A.mulVec v))) := hAdjDot _
      _ = dotProduct u ((A.transpose * s32c1_J6 * A).mulVec v) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u (s32c1_J6.mulVec v) := by rw [hSymT]
  let y0' : P9Pt := f1PhaseToContact q0
  let Φ_c : P9Pt → P9Pt := fun y => f1PhaseToContact (Φ (f1ContactToPhase y 1))
  let ΦInv_c : P9Pt → P9Pt := fun z => f1PhaseToContact (ΦInv (f1ContactToPhase z 1))
  let c_c : P9Pt → ℂ := fun y => ((Φ (f1ContactToPhase y 1)).2 0)⁻¹
  have hq0_sec : q0 ∈ f1ConicSector := hTsec hq0
  have hq_sm : (q0.1, (q0.2 0)⁻¹ • q0.2) = f1ContactToPhase y0' 1 := s32c1_c2p_one q0 hq0_sec
  have h1_in_T : f1ContactToPhase y0' 1 ∈ D_tgt := hq_sm ▸ hTc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_sec)
  have hz0_eq : Φ_c y0' = f1PhaseToContact (Φ q0) := by
    dsimp only [Φ_c]; rw [← hq_sm, hSm q0 hq0 _ (inv_ne_zero hq0_sec), s32c1_phaseToContact_smul _ (inv_ne_zero hq0_sec)]
  have h1_in_S : f1ContactToPhase (Φ_c y0') 1 ∈ D_src := by
    rw [hz0_eq]; exact (s32c1_c2p_one (Φ q0) (hSsec (hMap hq0))) ▸ hSc (Φ q0) (hMap hq0) ((Φ q0).2 0)⁻¹ (inv_ne_zero (hSsec (hMap hq0)))
  have hC2P_an : AnalyticOnNhd ℂ (fun y : P9Pt => f1ContactToPhase y 1) Set.univ :=
    (s32c1_an_pi fun i => by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticOnNhd Set.univ
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticOnNhd Set.univ
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticOnNhd Set.univ).prod
      (s32c1_an_pi fun i => by
        fin_cases i
        · exact analyticOnNhd_const
        · exact analyticOnNhd_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticOnNhd Set.univ)
        · exact analyticOnNhd_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticOnNhd Set.univ))
  have hP2C_an : AnalyticOnNhd ℂ f1PhaseToContact f1ConicSector := s32c1_an_pi fun l => by
    fin_cases l
    · exact ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticOnNhd _
    · exact ((ContinuousLinearMap.proj (R := ℂ) 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticOnNhd _
    · exact (((ContinuousLinearMap.proj (R := ℂ) 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _).div
        (((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _) fun _ h => h
    · exact (((ContinuousLinearMap.proj (R := ℂ) 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _).div
        (((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _) fun _ h => h
    · exact ((ContinuousLinearMap.proj (R := ℂ) 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticOnNhd _
  have hC2P_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := continuous_iff_continuousAt.mpr fun y => (hC2P_an y trivial).continuousAt
  obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp (hTo.preimage hC2P_cont) y0' h1_in_T
  obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp (hSo.preimage hC2P_cont) (Φ_c y0') h1_in_S
  let r0 := min r1 r2; have hr0 : 0 < r0 := lt_min hr1 hr2
  have hB1' : ∀ y ∈ Metric.ball y0' r0, f1ContactToPhase y 1 ∈ D_tgt := fun y hy => hB1 (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hB2' : ∀ z ∈ Metric.ball (Φ_c y0') r0, f1ContactToPhase z 1 ∈ D_src := fun z hz => hB2 (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hΦc_an : AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) := hP2C_an.comp (hΦ_an.comp (hC2P_an.mono (Set.subset_univ _)) hB1') (fun y hy => hSsec (hMap (hB1' y hy)))
  have hΦInvc_an : AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) := hP2C_an.comp (hΦInv_an.comp (hC2P_an.mono (Set.subset_univ _)) hB2') (fun z hz => hTsec (hMapInv (hB2' z hz)))
  have hc_an : AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) :=
    (((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd Set.univ |>.comp
      (hΦ_an.comp (hC2P_an.mono (Set.subset_univ _)) hB1') (fun _ _ => trivial)).inv (fun y hy => hSsec (hMap (hB1' y hy)))
  refine ⟨r0, Φ_c, ΦInv_c, c_c, hr0, hΦc_an, hΦInvc_an, hc_an, inv_ne_zero (hSsec (hMap h1_in_T)), ?_, ?_, ?_,
    fun q hq => by rw [s32c1_h2ConicTube_eq_lift] at hq; exact (s32c1_tube_eq hq.1) ▸ hTc _ (hB1' _ hq.2) (q.2 0) hq.1,
    fun q hq => by rw [s32c1_h2ConicTube_eq_lift] at hq; exact (s32c1_tube_eq hq.1) ▸ hSc _ (hB2' _ hq.2) (q.2 0) hq.1, ?_⟩
  · intro y hy v; let q := f1ContactToPhase y 1; have hqT : q ∈ D_tgt := hB1' y hy; have ht0 : (Φ q).2 0 ≠ 0 := hSsec (hMap hqT)
    have hD_c2p : HasFDerivAt (fun u : P9Pt => f1ContactToPhase u 1)
        (ContinuousLinearMap.prod
          (ContinuousLinearMap.pi fun i : Fin 3 => match i with
            | ⟨0, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0
            | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1
            | ⟨2, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4)
          (ContinuousLinearMap.pi fun i : Fin 3 => match i with
            | ⟨0, _⟩ => (0 : P9Pt →L[ℂ] ℂ)
            | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2
            | ⟨2, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3)) y := by
      refine HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i => ?_) (hasFDerivAt_pi.mpr fun i => ?_)
      · fin_cases i
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).hasFDerivAt
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).hasFDerivAt
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).hasFDerivAt
      · fin_cases i
        · exact hasFDerivAt_const (1 : ℂ) y
        · have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).hasFDerivAt (x := y)
          convert h using 1; funext u; simp
        · have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).hasFDerivAt (x := y)
          convert h using 1; funext u; simp
    let w : F1PhasePt := fderiv ℂ (fun u : P9Pt => f1ContactToPhase u 1) y v
    have hw1 : w.1 = ![v 0, v 1, v 4] := by dsimp only [w]; rw [hD_c2p.fderiv]; funext i; fin_cases i <;> rfl
    have hDΦq : DifferentiableAt ℂ Φ q := (hΦ_an q hqT).differentiableAt
    have hComp_an : DifferentiableAt ℂ (fun u : P9Pt => Φ (f1ContactToPhase u 1)) y := hDΦq.comp y hD_c2p.differentiableAt
    have hDΦw : fderiv ℂ (fun u : P9Pt => Φ (f1ContactToPhase u 1)) y v = fderiv ℂ Φ q w := by
      rw [show (fun u : P9Pt => Φ (f1ContactToPhase u 1)) = Φ ∘ fun u => f1ContactToPhase u 1 from rfl, fderiv_comp y hDΦq hD_c2p.differentiableAt]; rfl
    have hComp_c : ∀ (i : Fin 3) (j : Fin 5), (∀ u, Φ_c u j = (Φ (f1ContactToPhase u 1)).1 i) → fderiv ℂ Φ_c y v j = (fderiv ℂ Φ q w).1 i := fun i j hEq => by
      have hL1 : fderiv ℂ (fun u => Φ_c u j) y v = fderiv ℂ Φ_c y v j := by
        rw [show (fun u => Φ_c u j) = ContinuousLinearMap.proj (R := ℂ) j ∘ Φ_c from rfl, fderiv_comp y (ContinuousLinearMap.proj (R := ℂ) j).differentiableAt (hΦc_an y hy).differentiableAt, ContinuousLinearMap.fderiv]; rfl
      have hL2 : fderiv ℂ (fun u => (Φ (f1ContactToPhase u 1)).1 i) y v = (fderiv ℂ Φ q w).1 i := by
        let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        rw [← hDΦw, show (fun u => (Φ (f1ContactToPhase u 1)).1 i) = L ∘ (fun u => Φ (f1ContactToPhase u 1)) from rfl,
          fderiv_comp y L.differentiableAt hComp_an, ContinuousLinearMap.fderiv]; rfl
      rw [← hL1, ← hL2, show (fun u => Φ_c u j) = (fun u => (Φ (f1ContactToPhase u 1)).1 i) from funext hEq]
    have h0 := hComp_c 0 0 (fun _ => rfl); have h1 := hComp_c 1 1 (fun _ => rfl); have h4 := hComp_c 2 4 (fun _ => rfl)
    have hL := hLiouv q hqT w
    have hRHS : ∑ i : Fin 3, q.2 i * w.1 i = p81ContactForm y v := by rw [Fin.sum_univ_three, hw1]; simp [q, f1ContactToPhase, p81ContactForm]
    have hLHS : ∑ i : Fin 3, (Φ q).2 i * (fderiv ℂ Φ q w).1 i = (Φ q).2 0 * p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) := by
      have ht0' : (Φ (f1ContactToPhase y 1)).2 0 ≠ 0 := ht0
      rw [Fin.sum_univ_three, ← h0, ← h1, ← h4]
      dsimp only [q, p81ContactForm, Φ_c, f1PhaseToContact, Matrix.cons_val]
      field_simp [ht0']
    rw [hLHS, hRHS] at hL; dsimp only [c_c]; rw [← hL, inv_mul_cancel_left₀ ht0]
  · exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)) fun y hy => by
      have hqT := hB1' y hy; have ht0 : (Φ (f1ContactToPhase y 1)).2 0 ≠ 0 := hSsec (hMap hqT)
      have heq : f1ContactToPhase (Φ_c y) 1 = ((Φ (f1ContactToPhase y 1)).1, ((Φ (f1ContactToPhase y 1)).2 0)⁻¹ • (Φ (f1ContactToPhase y 1)).2) :=
        (s32c1_c2p_one (Φ (f1ContactToPhase y 1)) ht0).symm
      dsimp only [ΦInv_c]; rw [heq, hSmInv _ (hMap hqT) _ (inv_ne_zero ht0), hInv1 _ hqT, s32c1_phaseToContact_smul _ (inv_ne_zero ht0), s32c1_phaseToContact_contactToPhase y one_ne_zero]
  · exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)) fun z hz => by
      have hwS := hB2' z hz; have ht0 : (ΦInv (f1ContactToPhase z 1)).2 0 ≠ 0 := hTsec (hMapInv hwS)
      have heq : f1ContactToPhase (ΦInv_c z) 1 = ((ΦInv (f1ContactToPhase z 1)).1, ((ΦInv (f1ContactToPhase z 1)).2 0)⁻¹ • (ΦInv (f1ContactToPhase z 1)).2) :=
        (s32c1_c2p_one (ΦInv (f1ContactToPhase z 1)) ht0).symm
      dsimp only [Φ_c]; rw [heq, hSm _ (hMapInv hwS) _ (inv_ne_zero ht0), hInv2 _ hwS, s32c1_phaseToContact_smul _ (inv_ne_zero ht0), s32c1_phaseToContact_contactToPhase z one_ne_zero]
  · intro q hq; rw [s32c1_h2ConicTube_eq_lift] at hq
    let q1 := f1ContactToPhase (f1PhaseToContact q) 1
    have h1 : Φ q = ((Φ q1).1, q.2 0 • (Φ q1).2) := by
      have h := hSm q1 (hB1' _ hq.2) (q.2 0) hq.1; rwa [s32c1_tube_eq hq.1] at h
    have ht0 : (Φ q1).2 0 ≠ 0 := hSsec (hMap (hB1' _ hq.2))
    rw [h1]; refine Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => ?_)
    fin_cases i
    · change q.2 0 * (Φ q1).2 0 = ((Φ q1).2 0)⁻¹⁻¹ * q.2 0; rw [inv_inv, mul_comm]
    · change q.2 0 * (Φ q1).2 1 = ((Φ q1).2 0)⁻¹⁻¹ * q.2 0 * ((Φ q1).2 1 / (Φ q1).2 0); rw [inv_inv]; field_simp [ht0]
    · change q.2 0 * (Φ q1).2 2 = ((Φ q1).2 0)⁻¹⁻¹ * q.2 0 * ((Φ q1).2 2 / (Φ q1).2 0); rw [inv_inv]; field_simp [ht0]

/-! ### Section 3: `Dov` / `D3` Geometry, `Φ_L = Φ_R` Cocycle, and Main Solution Theorem -/

/-- Final solution theorem for S3 Helper S3.2c1. -/
theorem S_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1 := by
  refine ⟨fun h1 h2 h3 h4 h5 h6 => s32c1_sheafLocal_analytic_phase hB2a h1 h2 h3 h4 h5 h6, ?_⟩
  intro n Lam R Rbar J_rev chartSwap JOp JOpInv ΦInv hR hRbar hJrev hDtgt hJ
  have hLD_J : ∀ i, AnalyticOnNhd ℂ (opCompPhaseMap Rbar J_rev i (chartSwap i)) (R.UOp (chartSwap i)) ∧
      AnalyticOnNhd ℂ (ΦInv i) (Rbar.UOp i) ∧
      (∀ q0 ∈ R.UOp (chartSwap i), let y0' := f1PhaseToContact q0
        ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
          0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧ AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
          c_c y0' ≠ 0 ∧ (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt, p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y0') r0 ⊆ R.UOp (chartSwap i) ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ Rbar.UOp i ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, opCompPhaseMap Rbar J_rev i (chartSwap i) q = f1ContactSymplect Φ_c c_c q) := fun i => by
    have hi := hJ i; rw [hDtgt i] at hi
    exact s32c1_sheafLocal_gives_local_darboux hF1 hB2a (hRbar.1.1 i).1 (hRbar.1.1 i).2 (hRbar.2.2.2.2.1 i).1
      (hR.1.1 (chartSwap i)).1 (hR.1.1 (chartSwap i)).2 (hR.2.2.2.2.1 (chartSwap i)).1
      hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1 (fun q _ c hc => s32c1_opCompPhaseMap_smul Rbar J_rev i (chartSwap i) q hc)
      hi.2.2.2.2.2.2 hi.1 hi.2.1
  have hAR := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hARbar := hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hHCR := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1; have hHCRbar := hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hCR_an : ∀ a b, AnalyticOnNhd ℂ (R.phiY a b) (R.OY a b) ∧ AnalyticOnNhd ℂ (R.cY a b) (R.OY a b) := fun a b =>
    ⟨hC2a.1.2.1 P9Pt 5 (R.OY a b) (R.phiY a b) (hAR.2.1 a b).1 (hAR.2.2.2.1 a b),
     hC2a.1.1 P9Pt (R.OY a b) (R.cY a b) (hAR.2.1 a b).1 (hHCR.1.1 a b)⟩
  have hCR_darb : ∀ a b, ∀ y ∈ R.OY a b, R.cY a b y ≠ 0 ∧ ∀ v : P9Pt, p81ContactForm (R.phiY a b y) (fderiv ℂ (R.phiY a b) y v) = R.cY a b y * p81ContactForm y v := fun a b y hy => by
    have hmul := hHCR.1.2.2 a b a y hy (hAR.2.2.2.2.1 a b hy)
    rw [hHCR.1.2.1 a y ((hAR.2.1 a b).2 hy)] at hmul
    refine ⟨right_ne_zero_of_mul_eq_one hmul, fun v => ?_⟩
    have hv := hHCR.2.2.2.2 a b y hy v; dsimp only [opToCalibratedAffine] at hv
    have hy' : R.phiY a b y ∈ R.UY b := (hAR.2.1 b a).2 (hAR.2.2.2.2.1 a b hy)
    rw [hR.2.2.2.1 b _ hy', hR.2.2.2.1 a y ((hAR.2.1 a b).2 hy)] at hv; exact hv
  have hCRbar_darb : ∀ a b, ∀ y ∈ Rbar.OY a b, Rbar.cY a b y ≠ 0 ∧ ∀ v : P9Pt, p81ContactForm (Rbar.phiY a b y) (fderiv ℂ (Rbar.phiY a b) y v) = Rbar.cY a b y * p81ContactForm y v := fun a b y hy => by
    have hmul := hHCRbar.1.2.2 a b a y hy (hARbar.2.2.2.2.1 a b hy)
    rw [hHCRbar.1.2.1 a y ((hARbar.2.1 a b).2 hy)] at hmul
    refine ⟨right_ne_zero_of_mul_eq_one hmul, fun v => ?_⟩
    have hv := hHCRbar.2.2.2.2 a b y hy v; dsimp only [opToCalibratedAffine] at hv
    have hy' : Rbar.phiY a b y ∈ Rbar.UY b := (hARbar.2.1 b a).2 (hARbar.2.2.2.2.1 a b hy)
    rw [hRbar.2.2.2.1 b _ hy', hRbar.2.2.2.1 a y ((hARbar.2.1 a b).2 hy)] at hv; exact hv
  have hDov_eq : ∀ i₁ i₂, opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂) =
      {q ∈ R.OOp (chartSwap i₁) (chartSwap i₂) | opCompPhaseMap Rbar J_rev i₁ (chartSwap i₁) q ∈ Rbar.OOp i₁ i₂} := fun i₁ i₂ => by
    ext q; refine ⟨fun h => ⟨h.1, h.2.2.2.2.2.1⟩, fun ⟨h1, h2⟩ => ?_⟩
    have hq1 : q ∈ opCompDtgt Rbar R J_rev i₁ (chartSwap i₁) := by rw [hDtgt i₁]; exact (hR.1.2.1 _ _).2.2 h1
    have hq2 : f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)) q ∈ opCompDtgt Rbar R J_rev i₂ (chartSwap i₂) := by
      rw [hDtgt i₂]; exact (hR.1.2.1 _ _).2.2 ((hR.2.2.2.2.2.1 _ _).2 h1)
    have hPt2 : f1PhaseToContact (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)) q) =
        R.phiY (chartSwap i₁) (chartSwap i₂) (f1PhaseToContact q) :=
      s32c1_phaseToContact_contactToPhase _ (by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using (hR.2.2.2.2.1 (chartSwap i₂)).1 ((hR.1.2.1 _ _).2.2 ((hR.2.2.2.2.2.1 _ _).2 h1)))
    exact ⟨h1, hq1.2.1, hPt2 ▸ hq2.2.1, hq1.2.2.1, hPt2 ▸ hq2.2.2.1, h2, hq2.2.2.2⟩
  have hDov_oc : ∀ i₁ i₂, IsOpen (opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂)) ∧
      f1IsConic (opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂)) ∧
      opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂) ⊆ f1ConicSector := fun i₁ i₂ => by
    rw [hDov_eq i₁ i₂]
    have h := s32c1_conicPreimage_open_conic (hR.1.2.1 (chartSwap i₁) (chartSwap i₂)).1 (hR.1.2.1 (chartSwap i₁) (chartSwap i₂)).2.1
      (hRbar.1.2.1 i₁ i₂).1 (hRbar.1.2.1 i₁ i₂).2.1
      ((hLD_J i₁).1.continuousOn.mono (hR.1.2.1 (chartSwap i₁) (chartSwap i₂)).2.2) (fun q _ c hc => s32c1_opCompPhaseMap_smul Rbar J_rev i₁ (chartSwap i₁) q hc)
    exact ⟨h.1, h.2, fun _ hq => (hR.2.2.2.2.1 (chartSwap i₁)).1 ((hR.1.2.1 (chartSwap i₁) (chartSwap i₂)).2.2 hq.1)⟩
  have hC2P_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).prodMk
      (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_const.mul (continuous_apply 2); exact continuous_const.mul (continuous_apply 3))
  have hComp_LD : ∀ (i₁ i₂ : Fin n) (D : Set F1PhasePt),
      IsOpen D → f1IsConic D → D ⊆ R.OOp (chartSwap i₁) (chartSwap i₂) →
      ∀ q0 ∈ D, let j₁ := chartSwap i₁; let j₂ := chartSwap i₂; let y0' := f1PhaseToContact q0
        let Φ_R := fun q => opCompPhaseMap Rbar J_rev i₂ j₂ (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q)
        ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
          0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧ AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
          c_c y0' ≠ 0 ∧ (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt, p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y0') r0 ⊆ D ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ Rbar.UOp i₂ ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ_R q = f1ContactSymplect Φ_c c_c q := fun i₁ i₂ D hDo hDc hDsub q0 hq0 => by
    let j₁ := chartSwap i₁; let j₂ := chartSwap i₂; have hq0_OOp : q0 ∈ R.OOp j₁ j₂ := hDsub hq0
    have hq0_sec : q0 ∈ f1ConicSector := (hR.2.2.2.2.1 j₁).1 ((hR.1.2.1 j₁ j₂).2.2 hq0_OOp)
    have hq0_OY : f1PhaseToContact q0 ∈ R.OY j₁ j₂ := (hR.2.2.2.2.2.1 j₁ j₂).1 hq0_OOp
    let q0' := f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q0
    have hq0'_U : q0' ∈ R.UOp j₂ := (hR.1.2.1 j₂ j₁).2.2 ((hR.2.2.2.2.2.1 j₁ j₂).2 hq0_OOp)
    have hq0'_pt : f1PhaseToContact q0' = R.phiY j₁ j₂ (f1PhaseToContact q0) :=
      s32c1_phaseToContact_contactToPhase _ (by simpa [f1ConicSector, q0', f1ContactSymplect, f1ContactToPhase] using (hR.2.2.2.2.1 j₂).1 hq0'_U)
    obtain ⟨r2, Ψ_c, ΨInv_c, d_c, hr2, hΨ_an, hΨI_an, hd_an, hd0, hΨ_darb, hΨ_inv1, hΨ_inv2, _, hS2, hΨ_eq⟩ := (hLD_J i₂).2.2 q0' hq0'_U
    rw [hq0'_pt] at hΨ_an hΨI_an hd_an hd0 hΨ_darb hΨ_inv1 hΨ_inv2 hS2 hΨ_eq
    let y0' := f1PhaseToContact q0; let Φ_c : P9Pt → P9Pt := fun y => Ψ_c (R.phiY j₁ j₂ y)
    let ΦInv_c : P9Pt → P9Pt := fun z => R.phiY j₂ j₁ (ΨInv_c z); let c_c : P9Pt → ℂ := fun y => d_c (R.phiY j₁ j₂ y) * R.cY j₁ j₂ y
    have hOpen1 : IsOpen {y ∈ R.OY j₁ j₂ | R.phiY j₁ j₂ y ∈ Metric.ball (R.phiY j₁ j₂ y0') r2} :=
      (hCR_an j₁ j₂).1.continuousOn.isOpen_inter_preimage (hAR.2.1 j₁ j₂).1 Metric.isOpen_ball
    have hOpen2 : IsOpen {z ∈ Metric.ball (Ψ_c (R.phiY j₁ j₂ y0')) r2 | ΨInv_c z ∈ R.OY j₂ j₁} :=
      hΨI_an.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (hAR.2.1 j₂ j₁).1
    have h1_in_D : f1ContactToPhase y0' 1 ∈ D := (s32c1_c2p_one q0 hq0_sec) ▸ hDc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_sec)
    obtain ⟨ra, hra, hBa⟩ := Metric.isOpen_iff.mp hOpen1 y0' ⟨hq0_OY, Metric.mem_ball_self hr2⟩
    obtain ⟨rb, hrb, hBb⟩ := Metric.isOpen_iff.mp hOpen2 (Φ_c y0') ⟨Metric.mem_ball_self hr2, by rw [Filter.Eventually.self_of_nhds hΨ_inv1]; exact hAR.2.2.2.2.1 j₁ j₂ hq0_OY⟩
    obtain ⟨rc, hrc, hBc⟩ := Metric.isOpen_iff.mp (hDo.preimage hC2P_cont) y0' h1_in_D
    let r0 := min (min ra rb) (min rc r2); have hr0 : 0 < r0 := lt_min (lt_min hra hrb) (lt_min hrc hr2)
    have hsub_a : Metric.ball y0' r0 ⊆ Metric.ball y0' ra := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    have hsub_b : Metric.ball (Φ_c y0') r0 ⊆ Metric.ball (Φ_c y0') rb := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    have hsub_c : Metric.ball y0' r0 ⊆ Metric.ball y0' rc := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have hsub_2 : Metric.ball (Φ_c y0') r0 ⊆ Metric.ball (Φ_c y0') r2 := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨r0, Φ_c, ΦInv_c, c_c, hr0,
      hΨ_an.comp ((hCR_an j₁ j₂).1.mono fun y hy => (hBa (hsub_a hy)).1) (fun y hy => (hBa (hsub_a hy)).2),
      (hCR_an j₂ j₁).1.comp (hΨI_an.mono fun z hz => (hBb (hsub_b hz)).1) (fun z hz => (hBb (hsub_b hz)).2),
      (hd_an.comp ((hCR_an j₁ j₂).1.mono fun y hy => (hBa (hsub_a hy)).1) (fun y hy => (hBa (hsub_a hy)).2)).mul ((hCR_an j₁ j₂).2.mono fun y hy => (hBa (hsub_a hy)).1),
      mul_ne_zero hd0 (hCR_darb j₁ j₂ y0' hq0_OY).1, ?_, ?_, ?_,
      fun q hq => by rw [s32c1_h2ConicTube_eq_lift] at hq; exact (s32c1_tube_eq hq.1) ▸ hDc _ (hBc (hsub_c hq.2)) (q.2 0) hq.1,
      fun q hq => hS2 (by rw [s32c1_h2ConicTube_eq_lift] at hq ⊢; exact ⟨hq.1, hsub_2 hq.2⟩), ?_⟩
    · intro y hy v; have hya := hBa (hsub_a hy)
      dsimp only [Φ_c, c_c]; rw [show (fun x => Ψ_c (R.phiY j₁ j₂ x)) = Ψ_c ∘ R.phiY j₁ j₂ from rfl, fderiv_comp y (hΨ_an _ hya.2).differentiableAt ((hCR_an j₁ j₂).1 y hya.1).differentiableAt]
      simp only [ContinuousLinearMap.comp_apply]; rw [hΨ_darb _ hya.2 _, (hCR_darb j₁ j₂ y hya.1).2 v, mul_assoc]
    · exact Filter.eventually_of_mem (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hra)) (((hCR_an j₁ j₂).1 y0' hq0_OY).continuousAt.eventually hΨ_inv1))
        fun y ⟨hy1, hy2⟩ => by dsimp only [ΦInv_c, Φ_c]; rw [hy2]; exact hAR.2.2.2.2.2.1 j₁ j₂ y (hBa hy1).1
    · exact Filter.eventually_of_mem (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrb)) hΨ_inv2)
        fun z ⟨hz1, hz2⟩ => by
          dsimp only [Φ_c, ΦInv_c]
          have hInv : R.phiY j₁ j₂ (R.phiY j₂ j₁ (ΨInv_c z)) = ΨInv_c z := hAR.2.2.2.2.2.1 j₂ j₁ (ΨInv_c z) (hBb hz1).2
          rw [hInv, hz2]
    · intro q hq; rw [s32c1_h2ConicTube_eq_lift] at hq; have hya := hBa (hsub_a hq.2)
      have htne : (R.cY j₁ j₂ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero (hCR_darb j₁ j₂ _ hya.1).1) hq.1
      have hq'_in : f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q ∈ h2ConicTube (p9ToH2Pt (R.phiY j₁ j₂ y0')) r2 := by
        rw [s32c1_h2ConicTube_eq_lift]; exact ⟨by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using htne,
          by rw [f1ContactSymplect, s32c1_phaseToContact_contactToPhase _ htne]; exact hya.2⟩
      dsimp only; rw [hΨ_eq _ hq'_in]; dsimp only [f1ContactSymplect, Φ_c, c_c]
      rw [s32c1_phaseToContact_contactToPhase _ htne]
      exact Prod.ext rfl (funext fun i => by fin_cases i <;> (dsimp [f1ContactToPhase]; rw [mul_inv_rev]; ring))
  have hCoc : ∀ i₁ i₂, ∀ q ∈ opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂),
      f1ContactSymplect (Rbar.phiY i₁ i₂) (Rbar.cY i₁ i₂) (opCompPhaseMap Rbar J_rev i₁ (chartSwap i₁) q) =
        opCompPhaseMap Rbar J_rev i₂ (chartSwap i₂) (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)) q) := by
    intro i₁ i₂ q0 hq0; let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
    have hq0_OOp : q0 ∈ R.OOp j₁ j₂ := hq0.1; have hq0_sec : q0 ∈ f1ConicSector := (hR.2.2.2.2.1 j₁).1 ((hR.1.2.1 j₁ j₂).2.2 hq0_OOp)
    let y0' := f1PhaseToContact q0
    obtain ⟨r1, Φ1_c, _, c1_c, hr1, hΦ1_an, _, _, _, hΦ1_darb, _, _, _, _, hΦ1_eq⟩ := (hLD_J i₁).2.2 q0 ((hR.1.2.1 j₁ j₂).2.2 hq0_OOp)
    obtain ⟨rR, ΦR_c, _, cR_c, hrR, _, _, _, _, hΦR_darb, _, _, _, _, hΦR_eq⟩ := hComp_LD i₁ i₂ _ (hDov_oc i₁ i₂).1 (hDov_oc i₁ i₂).2.1 (fun _ h => h.1) q0 hq0
    dsimp only at hΦR_eq
    have hEv_eq : (fun y => Rbar.phiY i₁ i₂ (Φ1_c y)) =ᶠ[𝓝 y0'] ΦR_c := by
      have hOpen : IsOpen {y | f1ContactToPhase y 1 ∈ opCompDov Rbar R J_rev i₁ i₂ j₁ j₂ ∩ h2ConicTube (p9ToH2Pt y0') (min r1 rR)} :=
        ((hDov_oc i₁ i₂).1.inter (by rw [s32c1_h2ConicTube_eq_lift]; exact s32c1_phaseToContact_cont.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) Metric.isOpen_ball)).preimage hC2P_cont
      have hy0_mem : y0' ∈ {y | f1ContactToPhase y 1 ∈ opCompDov Rbar R J_rev i₁ i₂ j₁ j₂ ∩ h2ConicTube (p9ToH2Pt y0') (min r1 rR)} :=
        ⟨(s32c1_c2p_one q0 hq0_sec) ▸ (hDov_oc i₁ i₂).2.1 q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_sec),
         by rw [s32c1_h2ConicTube_eq_lift]; exact ⟨by simp [f1ConicSector, f1ContactToPhase], by rw [s32c1_phaseToContact_contactToPhase _ one_ne_zero]; exact Metric.mem_ball_self (lt_min hr1 hrR)⟩⟩
      exact Filter.eventually_of_mem (hOpen.mem_nhds hy0_mem) fun y ⟨hyD, hyT⟩ => by
        rw [s32c1_h2ConicTube_eq_lift] at hyT
        have hy1 : f1ContactToPhase y 1 ∈ h2ConicTube (p9ToH2Pt y0') r1 := by rw [s32c1_h2ConicTube_eq_lift]; exact ⟨hyT.1, Metric.ball_subset_ball (min_le_left _ _) hyT.2⟩
        have hyR : f1ContactToPhase y 1 ∈ h2ConicTube (p9ToH2Pt y0') rR := by rw [s32c1_h2ConicTube_eq_lift]; exact ⟨hyT.1, Metric.ball_subset_ball (min_le_right _ _) hyT.2⟩
        have hP2Cy : f1PhaseToContact (f1ContactToPhase y 1) = y := s32c1_phaseToContact_contactToPhase y one_ne_zero
        have hP1 : Φ1_c y = atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁ := by
          have h := congrArg f1PhaseToContact (hΦ1_eq _ hy1)
          have hSec1 : opCompPhaseMap Rbar J_rev i₁ j₁ (f1ContactToPhase y 1) ∈ f1ConicSector := (hRbar.2.2.2.2.1 i₁).1 ((hRbar.1.2.1 i₁ i₂).2.2 hyD.2.2.2.2.2.1)
          have ht1 : (c1_c y)⁻¹ * (f1ContactToPhase y 1).2 0 ≠ 0 := by
            have h' := hSec1; rw [hΦ1_eq _ hy1] at h'; dsimp only [f1ConicSector, f1ContactSymplect] at h'; rw [hP2Cy] at h'; simpa [f1ContactToPhase] using h'
          have ht1' : J_rev.unit i₁ j₁ (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) * (f1ContactToPhase y 1).2 0 ≠ 0 := by
            have h' := hSec1; dsimp only [f1ConicSector, opCompPhaseMap] at h'; rw [hP2Cy] at h'; simpa [f1ContactToPhase] using h'
          dsimp only [opCompPhaseMap, f1ContactSymplect] at h; rw [hP2Cy] at h
          rw [s32c1_phaseToContact_contactToPhase _ ht1', s32c1_phaseToContact_contactToPhase _ ht1] at h; exact h.symm
        have hPR : ΦR_c y = atlasCoord Rbar.phiY (J_rev.fInv (j₂, R.phiY j₁ j₂ y)) i₂ := by
          have h := congrArg f1PhaseToContact (hΦR_eq _ hyR)
          have hSecR : opCompPhaseMap Rbar J_rev i₂ j₂ (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) (f1ContactToPhase y 1)) ∈ f1ConicSector := (hRbar.2.2.2.2.1 i₂).1 hyD.2.2.2.2.2.2
          have htR : (cR_c y)⁻¹ * (f1ContactToPhase y 1).2 0 ≠ 0 := by
            have h' := hSecR; rw [hΦR_eq _ hyR] at h'; dsimp only [f1ConicSector, f1ContactSymplect] at h'; rw [hP2Cy] at h'; simpa [f1ContactToPhase] using h'
          have hq'_sec : f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) (f1ContactToPhase y 1) ∈ f1ConicSector := (hR.2.2.2.2.1 j₂).1 ((hR.1.2.1 j₂ j₁).2.2 ((hR.2.2.2.2.2.1 j₁ j₂).2 hyD.1))
          have hq'_pt : f1PhaseToContact (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) (f1ContactToPhase y 1)) = R.phiY j₁ j₂ y := by
            have htq' : (R.cY j₁ j₂ y)⁻¹ * (f1ContactToPhase y 1).2 0 ≠ 0 := by
              have h' := hq'_sec; dsimp only [f1ConicSector, f1ContactSymplect] at h'; rw [hP2Cy] at h'; simpa [f1ContactToPhase] using h'
            dsimp only [f1ContactSymplect]; rw [hP2Cy]; exact s32c1_phaseToContact_contactToPhase _ htq'
          have htR' : J_rev.unit i₂ j₂ (atlasCoord Rbar.phiY (J_rev.fInv (j₂, R.phiY j₁ j₂ y)) i₂) * (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) (f1ContactToPhase y 1)).2 0 ≠ 0 := by
            have h' := hSecR; dsimp only [f1ConicSector, opCompPhaseMap] at h'; rw [hq'_pt] at h'; simpa [f1ContactToPhase] using h'
          dsimp only [opCompPhaseMap] at h; rw [hq'_pt, s32c1_phaseToContact_contactToPhase _ htR'] at h
          dsimp only [f1ContactSymplect] at h; rw [hP2Cy, s32c1_phaseToContact_contactToPhase _ htR] at h; exact h.symm
        dsimp only; rw [hP1, hPR]
        have hy_OY : y ∈ R.OY j₁ j₂ := by have := (hR.2.2.2.2.2.1 j₁ j₂).1 hyD.1; rwa [hP2Cy] at this
        have hSame := hJrev.2.2.2.2.2.2.1.1 (j₁, y) (j₂, R.phiY j₁ j₂ y) (by simpa [hP2Cy] using hyD.2.1) (by simpa [hP2Cy] using hyD.2.2.1) ⟨hy_OY, rfl⟩
        have hI1 : AtlasInChart Rbar.OY (J_rev.fInv (j₁, y)) i₁ := by simpa [hP2Cy] using hyD.2.2.2.1
        have hI2 : AtlasInChart Rbar.OY (J_rev.fInv (j₂, R.phiY j₁ j₂ y)) i₂ := by simpa [hP2Cy] using hyD.2.2.2.2.1
        have hSym1 : atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁ ∈ Rbar.OY i₁ (J_rev.fInv (j₁, y)).1 := hARbar.2.2.2.2.1 _ i₁ hI1
        have hSym2 : Rbar.phiY i₁ (J_rev.fInv (j₁, y)).1 (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) = (J_rev.fInv (j₁, y)).2 := hARbar.2.2.2.2.2.1 _ i₁ _ hI1
        have hSame1 : Rbar.phiY i₁ (J_rev.fInv (j₁, y)).1 (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) ∈ Rbar.OY (J_rev.fInv (j₁, y)).1 (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).1 := by
          rw [hSym2]; exact hSame.1
        have hT12 := hARbar.2.2.2.2.2.2.1 i₁ (J_rev.fInv (j₁, y)).1 (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).1 (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) hSym1 hSame1
        have hE : Rbar.phiY i₁ (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).1 (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) = (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).2 :=
          hT12.2.symm.trans (by dsimp only [opToCalibratedAffine]; rw [hSym2]; exact hSame.2)
        have hI2' : Rbar.phiY i₁ (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).1 (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) ∈ Rbar.OY (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).1 i₂ := by
          rw [hE]; exact hI2
        have hT23 := hARbar.2.2.2.2.2.2.1 i₁ (J_rev.fInv (j₂, R.phiY j₁ j₂ y)).1 i₂ (atlasCoord Rbar.phiY (J_rev.fInv (j₁, y)) i₁) hT12.1 hI2'
        exact hT23.2.symm.trans (by dsimp only [opToCalibratedAffine]; rw [hE]; rfl)
    have hq0_T1 : q0 ∈ h2ConicTube (p9ToH2Pt y0') r1 := by rw [s32c1_h2ConicTube_eq_lift]; exact ⟨hq0_sec, Metric.mem_ball_self hr1⟩
    have hq0_TR : q0 ∈ h2ConicTube (p9ToH2Pt y0') rR := by rw [s32c1_h2ConicTube_eq_lift]; exact ⟨hq0_sec, Metric.mem_ball_self hrR⟩
    have hSec : f1ContactSymplect Φ1_c c1_c q0 ∈ f1ConicSector := by rw [← hΦ1_eq q0 hq0_T1]; exact (hRbar.2.2.2.2.1 i₁).1 ((hRbar.1.2.1 i₁ i₂).2.2 hq0.2.2.2.2.2.1)
    have htne : (c1_c y0')⁻¹ * q0.2 0 ≠ 0 := by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using hSec
    have hΦ1_OY : Φ1_c y0' ∈ Rbar.OY i₁ i₂ := by
      have h := (hRbar.2.2.2.2.2.1 i₁ i₂).1 hq0.2.2.2.2.2.1; rw [hΦ1_eq q0 hq0_T1] at h; rwa [f1ContactSymplect, s32c1_phaseToContact_contactToPhase _ htne] at h
    have hEv0 : Rbar.phiY i₁ i₂ (Φ1_c y0') = ΦR_c y0' := hEv_eq.self_of_nhds
    have hMult : Rbar.cY i₁ i₂ (Φ1_c y0') * c1_c y0' = cR_c y0' := by
      have hfd : fderiv ℂ (fun y => Rbar.phiY i₁ i₂ (Φ1_c y)) y0' (Pi.single 0 1) = fderiv ℂ ΦR_c y0' (Pi.single 0 1) :=
        congrFun (congrArg DFunLike.coe hEv_eq.fderiv_eq) (Pi.single 0 1)
      have hDiffRb : DifferentiableAt ℂ (Rbar.phiY i₁ i₂) (Φ1_c y0') :=
        (hARbar.2.2.2.1 i₁ i₂).differentiableAt ((hARbar.2.1 i₁ i₂).1.mem_nhds hΦ1_OY)
      have hL1 := hΦR_darb y0' (Metric.mem_ball_self hrR) (Pi.single 0 1)
      rw [← hfd, show (fun y => Rbar.phiY i₁ i₂ (Φ1_c y)) = Rbar.phiY i₁ i₂ ∘ Φ1_c from rfl,
        fderiv_comp y0' hDiffRb (hΦ1_an y0' (Metric.mem_ball_self hr1)).differentiableAt,
        ContinuousLinearMap.comp_apply, ← hEv0,
        (hCRbar_darb i₁ i₂ _ hΦ1_OY).2 _, hΦ1_darb y0' (Metric.mem_ball_self hr1) (Pi.single 0 1)] at hL1
      simpa [p81ContactForm, Pi.single_apply, mul_assoc] using hL1
    rw [hΦ1_eq q0 hq0_T1, hΦR_eq q0 hq0_TR]; dsimp only [f1ContactSymplect]
    rw [s32c1_phaseToContact_contactToPhase _ htne, hEv0, ← hMult]
    exact congrArg (f1ContactToPhase (ΦR_c y0')) (by
      change (Rbar.cY i₁ i₂ (Φ1_c y0'))⁻¹ * ((c1_c y0')⁻¹ * q0.2 0) = (Rbar.cY i₁ i₂ (Φ1_c y0') * c1_c y0')⁻¹ * q0.2 0
      rw [mul_inv_rev]; ring)
  have hD3_eq : ∀ i₁ i₂ i₃, opCompD3 Rbar R J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃) =
      {q ∈ R.O3Op (chartSwap i₁) (chartSwap i₂) (chartSwap i₃) | opCompPhaseMap Rbar J_rev i₁ (chartSwap i₁) q ∈ Rbar.O3Op i₁ i₂ i₃} := fun i₁ i₂ i₃ => by
    ext q; refine ⟨fun h => ⟨h.1, h.2.2.2.2.2.2.2⟩, fun ⟨h1, h2⟩ => ?_⟩
    have h12 := (hR.1.2.2.1 (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)).2.2.1 h1
    have h13 := (hR.1.2.2.1 (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)).2.2.2 h1
    have hq1 : q ∈ opCompDtgt Rbar R J_rev i₁ (chartSwap i₁) := by rw [hDtgt i₁]; exact (hR.1.2.1 (chartSwap i₁) (chartSwap i₂)).2.2 h12
    have hq2 : f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)) q ∈ opCompDtgt Rbar R J_rev i₂ (chartSwap i₂) := by
      rw [hDtgt i₂]; exact (hR.1.2.1 (chartSwap i₂) (chartSwap i₁)).2.2 ((hR.2.2.2.2.2.1 (chartSwap i₁) (chartSwap i₂)).2 h12)
    have hq3 : f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₃)) (R.cY (chartSwap i₁) (chartSwap i₃)) q ∈ opCompDtgt Rbar R J_rev i₃ (chartSwap i₃) := by
      rw [hDtgt i₃]; exact (hR.1.2.1 (chartSwap i₃) (chartSwap i₁)).2.2 ((hR.2.2.2.2.2.1 (chartSwap i₁) (chartSwap i₃)).2 h13)
    have hPt2 : f1PhaseToContact (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)) q) = R.phiY (chartSwap i₁) (chartSwap i₂) (f1PhaseToContact q) :=
      s32c1_phaseToContact_contactToPhase _ (by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using (hR.2.2.2.2.1 (chartSwap i₂)).1 ((hR.1.2.1 (chartSwap i₂) (chartSwap i₁)).2.2 ((hR.2.2.2.2.2.1 (chartSwap i₁) (chartSwap i₂)).2 h12)))
    have hPt3 : f1PhaseToContact (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₃)) (R.cY (chartSwap i₁) (chartSwap i₃)) q) = R.phiY (chartSwap i₁) (chartSwap i₃) (f1PhaseToContact q) :=
      s32c1_phaseToContact_contactToPhase _ (by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using (hR.2.2.2.2.1 (chartSwap i₃)).1 ((hR.1.2.1 (chartSwap i₃) (chartSwap i₁)).2.2 ((hR.2.2.2.2.2.1 (chartSwap i₁) (chartSwap i₃)).2 h13)))
    exact ⟨h1, hq1.2.1, hPt2 ▸ hq2.2.1, hPt3 ▸ hq3.2.1, hq1.2.2.1, hPt2 ▸ hq2.2.2.1, hPt3 ▸ hq3.2.2.1, h2⟩
  refine ⟨fun i => ⟨(hLD_J i).1, (hLD_J i).2.1⟩,
    fun i₁ i₂ => ⟨(hDov_oc i₁ i₂).1, (hDov_oc i₁ i₂).2.1, (hDov_oc i₁ i₂).2.2, hCoc i₁ i₂,
      hComp_LD i₁ i₂ _ (hDov_oc i₁ i₂).1 (hDov_oc i₁ i₂).2.1 (fun _ h => h.1)⟩,
    fun i₁ i₂ i₃ => ?_⟩
  have hD3_oc : IsOpen (opCompD3 Rbar R J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)) ∧
      f1IsConic (opCompD3 Rbar R J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)) := by
    rw [hD3_eq i₁ i₂ i₃]
    exact s32c1_conicPreimage_open_conic (hR.1.2.2.1 _ _ _).1 (hR.1.2.2.1 _ _ _).2.1 (hRbar.1.2.2.1 _ _ _).1 (hRbar.1.2.2.1 _ _ _).2.1
      ((hLD_J i₁).1.continuousOn.mono (((hR.1.2.2.1 _ _ _).2.2.1).trans (hR.1.2.1 _ _).2.2))
      (fun q _ c hc => s32c1_opCompPhaseMap_smul Rbar J_rev i₁ (chartSwap i₁) q hc)
  have hD3_12 : opCompD3 Rbar R J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃) ⊆ opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂) := by
    rw [hD3_eq, hDov_eq]; exact fun _ ⟨h1, h2⟩ => ⟨(hR.1.2.2.1 _ _ _).2.2.1 h1, (hRbar.1.2.2.1 _ _ _).2.2.1 h2⟩
  have hD3_13 : opCompD3 Rbar R J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃) ⊆ opCompDov Rbar R J_rev i₁ i₃ (chartSwap i₁) (chartSwap i₃) := by
    rw [hD3_eq, hDov_eq]; exact fun _ ⟨h1, h2⟩ => ⟨(hR.1.2.2.1 _ _ _).2.2.2 h1, (hRbar.1.2.2.1 _ _ _).2.2.2 h2⟩
  have hD3_23 : Set.MapsTo (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)))
      (opCompD3 Rbar R J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)) (opCompDov Rbar R J_rev i₂ i₃ (chartSwap i₂) (chartSwap i₃)) := fun q hq => by
    rw [hDov_eq]; refine ⟨(hR.2.2.2.2.2.2.1 _ _ _ hq.1), ?_⟩
    rw [← hCoc i₁ i₂ q (hD3_12 hq)]; exact hRbar.2.2.2.2.2.2.1 _ _ _ hq.2.2.2.2.2.2.2
  exact ⟨hD3_oc.1, hD3_oc.2, fun _ hq => (hDov_oc i₁ i₂).2.2 (hD3_12 hq), hD3_12, hD3_13, hD3_23,
    hComp_LD i₁ i₃ _ hD3_oc.1 hD3_oc.2 (fun _ hq => (hR.1.2.2.1 _ _ _).2.2.2 hq.1)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
