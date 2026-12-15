module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Small Symbol & Phase-Space Primitives -/

private lemma s34a1b1_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma s34a1b1_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s34a1b1_principal_prod (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact,
    f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma s34a1b1_firstUnit_adj (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 P hP
  refine ⟨hAn.1, fun q hq => ?_⟩
  have hAdj := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1 q hq
  change f1DropAdjoint (f1ToDrop 0 P) 0 q.1 q.2 = 1
  rw [hAdj]; simp [f1ToDrop, hP1.2 q hq]

private lemma s34a1b1_localOpMap_sub {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hL : f1IsLocalOpMap D_src D_tgt φ E) (P Q : F1ZSym) :
    f1ZEqOn D_tgt (φ (f1ZSub P Q)) (f1ZSub (φ P) (φ Q)) := by
  have h1 : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [h1]
  refine s34a1b1_f1ZEqOn_trans (hL.2.2.1 P (f1ZSmul (-1) Q)) fun d q hq => ?_
  dsimp only [f1ZAdd, f1ZSub]; rw [hL.2.2.2.1 (-1) Q d q hq]; simp [f1ZSmul, sub_eq_add_neg]

private lemma s34a1b1_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
        simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
        simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s34a1b1_h2ConicTube_eq_lift (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s34a1b1_p9ToH2_dist]

private lemma s34a1b1_c2p_one (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    (q.1, (q.2 0)⁻¹ • q.2) = f1ContactToPhase (f1PhaseToContact q) 1 :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ hq, div_eq_inv_mul])

private lemma s34a1b1_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s34a1b1_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34a1b1_an_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {U : Set E} {f : E → Fin k → ℂ} (hf : ∀ i : Fin k, AnalyticOnNhd ℂ (fun x => f x i) U) :
    AnalyticOnNhd ℂ f U := by
  have hEq : f = fun x => ∑ i : Fin k, f x i • Pi.single i (1 : ℂ) := funext fun x => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact fun x hx => Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i x hx).smul analyticAt_const

/-! ### Section 2: Symplectic Jacobian & Universal Sheaf-Local Darboux Extraction (Clause 1) -/

private def s34a1b1_coord6 (α : Fin 3 ⊕ Fin 3) (q : F1PhasePt) : ℂ :=
  match α with | Sum.inl i => q.1 i | Sum.inr i => q.2 i

private def s34a1b1_basis6 (α : Fin 3 ⊕ Fin 3) : F1PhasePt :=
  match α with | Sum.inl i => (Pi.single i 1, 0) | Sum.inr i => (0, Pi.single i 1)

private def s34a1b1_symSym (α : Fin 3 ⊕ Fin 3) : F1ZSym :=
  match α with | Sum.inl i => f1ZCoordY i | Sum.inr i => f1ZCoordP i

private def s34a1b1_symOrd (α : Fin 3 ⊕ Fin 3) : ℤ :=
  match α with | Sum.inl _ => 0 | Sum.inr _ => 1

private def s34a1b1_J6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fun α β => match α, β with
  | Sum.inl i, Sum.inr j => if i = j then -1 else 0
  | Sum.inr i, Sum.inl j => if i = j then 1 else 0
  | _, _ => 0

private lemma s34a1b1_J6_mul_neg : s34a1b1_J6 * (-s34a1b1_J6) = 1 := by
  ext α β; simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases α with i | i <;> rcases β with j | j <;>
    (try by_cases h : i = j) <;> simp [s34a1b1_J6, *]

private lemma s34a1b1_neg_J6_mul : (-s34a1b1_J6) * s34a1b1_J6 = 1 := by
  ext α β; simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases α with i | i <;> rcases β with j | j <;>
    (try by_cases h : i = j) <;> simp [s34a1b1_J6, *]

private lemma s34a1b1_phasePt_decomp (v : F1PhasePt) :
    v = ∑ β : Fin 3 ⊕ Fin 3, s34a1b1_coord6 β v • s34a1b1_basis6 β := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [Fintype.sum_sum_type, s34a1b1_coord6, s34a1b1_basis6, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.single_apply]

private lemma s34a1b1_universal_darboux
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hSo : IsOpen D_src) (hSc : f1IsConic D_src) (hSsec : D_src ⊆ f1ConicSector)
    (hTo : IsOpen D_tgt) (hTc : f1IsConic D_tgt) (hTsec : D_tgt ⊆ f1ConicSector)
    (hMap : Set.MapsTo Φ D_tgt D_src)
    (hSm : ∀ q ∈ D_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (hSL : f1IsSheafLocalOpMap D_src D_tgt φ Φ) :
    AnalyticOnNhd ℂ Φ D_tgt ∧
    ∀ q0 ∈ D_tgt,
      let y0' := f1PhaseToContact q0
      ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
        0 < r0 ∧
        AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
        AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
        AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
        c_c y0' ≠ 0 ∧
        (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
          p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
        (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y0') r0 ⊆ D_tgt ∧
        h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ D_src ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q := by
  have hΦ_an : AnalyticOnNhd ℂ Φ D_tgt := hS32c1.1 hSo hSc hTo hTc hMap hSL
  refine ⟨hΦ_an, fun q0 hq0 => ?_⟩
  have hL := hSL D_src D_tgt hSo hSc subset_rfl hTo hTc subset_rfl hMap
  have hPois : ∀ q ∈ D_tgt, ∀ α γ : Fin 3 ⊕ Fin 3,
      f1Poisson (fun x => s34a1b1_coord6 α (Φ x)) (fun x => s34a1b1_coord6 γ (Φ x)) q = s34a1b1_J6 α γ :=
    fun q hq α γ => by
      have hAn : ∀ δ : Fin 3 ⊕ Fin 3, f1ZIsAnalytic (s34a1b1_symOrd δ) D_src (s34a1b1_symSym δ) ∧
          ∀ w, f1Principal (s34a1b1_symOrd δ) (s34a1b1_symSym δ) w = s34a1b1_coord6 δ w := fun δ => by
        rcases δ with i | i
        · exact ⟨(hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.1 i,
            fun w => by simp [s34a1b1_symOrd, s34a1b1_symSym, f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0, s34a1b1_coord6]⟩
        · exact ⟨(hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.2 i,
            fun w => by simp [s34a1b1_symOrd, s34a1b1_symSym, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0, s34a1b1_coord6]⟩
      have hφ1 := hL.2.2.2.2.1 _ _ (hAn α).1; have hφ2 := hL.2.2.2.2.1 _ _ (hAn γ).1
      have hCommEq : f1ZEqOn D_tgt
          (φ (f1ZComm (s34a1b1_symOrd α) (s34a1b1_symOrd γ) (s34a1b1_symSym α) (s34a1b1_symSym γ)))
          (f1ZComm (s34a1b1_symOrd α) (s34a1b1_symOrd γ) (φ (s34a1b1_symSym α)) (φ (s34a1b1_symSym γ))) :=
        s34a1b1_f1ZEqOn_trans (s34a1b1_localOpMap_sub hL _ _) fun d x hx => by
          dsimp only [f1ZSub, f1ZComm]
          rw [hL.2.2.2.2.2.1 _ _ _ _ (hAn α).1 (hAn γ).1 d x hx,
              hL.2.2.2.2.2.1 _ _ _ _ (hAn γ).1 (hAn α).1 d x hx]
      have hCommAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 D_src _ _ _ _ (hAn α).1 (hAn γ).1
      have hPrL : f1Principal (s34a1b1_symOrd α + s34a1b1_symOrd γ - 1)
          (φ (f1ZComm (s34a1b1_symOrd α) (s34a1b1_symOrd γ) (s34a1b1_symSym α) (s34a1b1_symSym γ))) q =
          f1Poisson (s34a1b1_coord6 α) (s34a1b1_coord6 γ) (Φ q) := by
        rw [(hL.2.2.2.2.1 _ _ hCommAn).2 q hq]; dsimp only
        rw [(hF1.2.1 D_src _ _ _ _ _ _ le_rfl le_rfl (hAn α).1 (hAn γ).1).2.2.2 (Φ q) (hMap hq),
          show f1Principal (s34a1b1_symOrd α) (s34a1b1_symSym α) = s34a1b1_coord6 α from funext (hAn α).2,
          show f1Principal (s34a1b1_symOrd γ) (s34a1b1_symSym γ) = s34a1b1_coord6 γ from funext (hAn γ).2]
      have hPrR : f1Principal (s34a1b1_symOrd α + s34a1b1_symOrd γ - 1)
          (f1ZComm (s34a1b1_symOrd α) (s34a1b1_symOrd γ) (φ (s34a1b1_symSym α)) (φ (s34a1b1_symSym γ))) q =
          f1Poisson (fun x => s34a1b1_coord6 α (Φ x)) (fun x => s34a1b1_coord6 γ (Φ x)) q := by
        rw [(hF1.2.1 D_tgt _ _ _ _ _ _ le_rfl le_rfl hφ1.1 hφ2.1).2.2.2 q hq]
        have hEv1 : f1Principal (s34a1b1_symOrd α) (φ (s34a1b1_symSym α)) =ᶠ[𝓝 q]
            (fun x => s34a1b1_coord6 α (Φ x)) :=
          Filter.eventually_of_mem (hTo.mem_nhds hq) fun x hx => by rw [hφ1.2 x hx]; exact (hAn α).2 (Φ x)
        have hEv2 : f1Principal (s34a1b1_symOrd γ) (φ (s34a1b1_symSym γ)) =ᶠ[𝓝 q]
            (fun x => s34a1b1_coord6 γ (Φ x)) :=
          Filter.eventually_of_mem (hTo.mem_nhds hq) fun x hx => by rw [hφ2.2 x hx]; exact (hAn γ).2 (Φ x)
        dsimp only [f1Poisson, f1DP, f1DY]
        exact Finset.sum_congr rfl fun i _ => by rw [hEv1.fderiv_eq, hEv2.fderiv_eq]
      have hJ : f1Poisson (s34a1b1_coord6 α) (s34a1b1_coord6 γ) (Φ q) = s34a1b1_J6 α γ := by
        have hC1 : ∀ i : Fin 3, fderiv ℂ (s34a1b1_coord6 (Sum.inl i)) (Φ q) =
            (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord) :=
          fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.fderiv
        have hC2 : ∀ i : Fin 3, fderiv ℂ (s34a1b1_coord6 (Sum.inr i)) (Φ q) =
            (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord) :=
          fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.fderiv
        rcases α with i | i <;> rcases γ with j | j
        · simp [f1Poisson, f1DP, f1DY, hC1, s34a1b1_J6]
        · by_cases h : i = j <;> simp [f1Poisson, f1DP, f1DY, hC1, hC2, s34a1b1_J6, Pi.single_apply, h]
        · by_cases h : i = j <;> simp [f1Poisson, f1DP, f1DY, hC1, hC2, s34a1b1_J6, Pi.single_apply, h]
        · simp [f1Poisson, f1DP, f1DY, hC2, s34a1b1_J6]
      rw [← hPrR]; dsimp only [f1Principal]; rw [← hCommEq _ q hq]; exact hPrL.trans hJ
  have hLiouv : ∀ q ∈ D_tgt, ∀ w : F1PhasePt,
      ∑ i : Fin 3, (Φ q).2 i * (fderiv ℂ Φ q w).1 i = ∑ i : Fin 3, q.2 i * w.1 i := fun q hq w => by
    let A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
      fun α β => s34a1b1_coord6 α (fderiv ℂ Φ q (s34a1b1_basis6 β))
    have hDΦ : DifferentiableAt ℂ Φ q := (hΦ_an q hq).differentiableAt
    have hCoordCLM : ∀ α, ∃ L : F1PhasePt →L[ℂ] ℂ, ∀ v, L v = s34a1b1_coord6 α v := fun α => by
      rcases α with i | i
      · exact ⟨(ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord), fun _ => rfl⟩
      · exact ⟨(ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord), fun _ => rfl⟩
    have hA_eq : ∀ α β, A α β = fderiv ℂ (fun x => s34a1b1_coord6 α (Φ x)) q (s34a1b1_basis6 β) := fun α β => by
      obtain ⟨L, hL⟩ := hCoordCLM α
      rw [show (fun x => s34a1b1_coord6 α (Φ x)) = L ∘ Φ from funext fun x => (hL (Φ x)).symm,
        fderiv_comp q L.differentiableAt hDΦ, ContinuousLinearMap.fderiv]
      exact (hL _).symm
    have hA_apply : ∀ v α, s34a1b1_coord6 α (fderiv ℂ Φ q v) = ∑ β, A α β * s34a1b1_coord6 β v := fun v α => by
      conv_lhs => rw [s34a1b1_phasePt_decomp v]
      rw [map_sum]; obtain ⟨L, hL⟩ := hCoordCLM α; rw [← hL, map_sum]
      exact Finset.sum_congr rfl fun β _ => by rw [map_smul, map_smul, smul_eq_mul, hL, mul_comm]
    have hSym : A * s34a1b1_J6 * A.transpose = s34a1b1_J6 := by
      ext α γ; rw [← hPois q hq α γ]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, f1Poisson, f1DP, f1DY, hA_eq]
      simp [s34a1b1_J6, s34a1b1_basis6, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]
    let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := s34a1b1_J6 * A.transpose * (-s34a1b1_J6)
    have hAB : A * B = 1 := by
      dsimp only [B]
      calc A * (s34a1b1_J6 * A.transpose * (-s34a1b1_J6))
          = (A * s34a1b1_J6 * A.transpose) * (-s34a1b1_J6) := by simp [Matrix.mul_assoc]
        _ = s34a1b1_J6 * (-s34a1b1_J6) := by rw [hSym]
        _ = 1 := s34a1b1_J6_mul_neg
    have hDet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    have hAinv : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul A (IsUnit.mk0 A.det (left_ne_zero_of_mul_eq_one hDet))
    have hBeq : B = A⁻¹ := by
      calc B = 1 * B := (Matrix.one_mul B).symm
        _ = (A⁻¹ * A) * B := by rw [hAinv]
        _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
        _ = A⁻¹ := by rw [hAB, Matrix.mul_one]
    have hBA : B * A = 1 := hBeq ▸ hAinv
    have hBsym : B * s34a1b1_J6 * B.transpose = s34a1b1_J6 := by
      calc B * s34a1b1_J6 * B.transpose = B * (A * s34a1b1_J6 * A.transpose) * B.transpose := by rw [hSym]
        _ = (B * A) * s34a1b1_J6 * (B * A).transpose := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = s34a1b1_J6 := by rw [hBA, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hSymT : A.transpose * s34a1b1_J6 * A = s34a1b1_J6 := by
      have hP1 : (A.transpose * s34a1b1_J6 * A) * (-s34a1b1_J6) = 1 := by
        have hBn : B * (-s34a1b1_J6) * B.transpose = -s34a1b1_J6 := by rw [Matrix.mul_neg, Matrix.neg_mul, hBsym]
        calc (A.transpose * s34a1b1_J6 * A) * (-s34a1b1_J6)
            = (A.transpose * s34a1b1_J6 * A) * (B * (-s34a1b1_J6) * B.transpose) := by rw [hBn]
          _ = A.transpose * (s34a1b1_J6 * ((A * B) * (-s34a1b1_J6))) * B.transpose := by simp [Matrix.mul_assoc]
          _ = A.transpose * B.transpose := by rw [hAB, Matrix.one_mul, s34a1b1_J6_mul_neg, Matrix.mul_one]
          _ = (B * A).transpose := (Matrix.transpose_mul B A).symm
          _ = 1 := by rw [hBA, Matrix.transpose_one]
      calc A.transpose * s34a1b1_J6 * A
          = ((A.transpose * s34a1b1_J6 * A) * (-s34a1b1_J6)) * s34a1b1_J6 := by
              rw [Matrix.mul_assoc (A.transpose * s34a1b1_J6 * A) (-s34a1b1_J6) s34a1b1_J6,
                s34a1b1_neg_J6_mul, Matrix.mul_one]
        _ = s34a1b1_J6 := by rw [hP1, Matrix.one_mul]
    have hEul : fderiv ℂ Φ q (0, q.2) = (0, (Φ q).2) := by
      have hEq : (fun t : ℂ => ((Φ q).1, t • (Φ q).2)) =ᶠ[𝓝 (1 : ℂ)] (fun t : ℂ => Φ (q.1, t • q.2)) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds one_ne_zero) fun t ht => (hSm q hq t ht).symm
      have h1 : HasFDerivAt (fun t : ℂ => (q.1, t • q.2))
          ((0 : ℂ →L[ℂ] F1Coord).prod ((ContinuousLinearMap.id ℂ ℂ).smulRight q.2)) (1 : ℂ) :=
        (hasFDerivAt_const q.1 (1 : ℂ)).prodMk ((hasFDerivAt_id (1 : ℂ)).smul_const q.2)
      have hDΦ1 : HasFDerivAt Φ (fderiv ℂ Φ q) (q.1, (1 : ℂ) • q.2) := by simpa only [one_smul] using hDΦ.hasFDerivAt
      have h2 := hDΦ1.comp (1 : ℂ) h1
      have h3 : HasFDerivAt (fun t : ℂ => ((Φ q).1, t • (Φ q).2))
          ((0 : ℂ →L[ℂ] F1Coord).prod ((ContinuousLinearMap.id ℂ ℂ).smulRight (Φ q).2)) (1 : ℂ) :=
        (hasFDerivAt_const (Φ q).1 (1 : ℂ)).prodMk ((hasFDerivAt_id (1 : ℂ)).smul_const (Φ q).2)
      simpa using congrArg (fun L : ℂ →L[ℂ] F1PhasePt => L 1) ((h2.congr_of_eventuallyEq hEq).unique h3)
    let u : Fin 3 ⊕ Fin 3 → ℂ := fun α => s34a1b1_coord6 α (0, q.2)
    let v : Fin 3 ⊕ Fin 3 → ℂ := fun α => s34a1b1_coord6 α w
    have hDot : ∀ x y : F1PhasePt, dotProduct (fun α => s34a1b1_coord6 α x)
        (s34a1b1_J6.mulVec (fun α => s34a1b1_coord6 α y)) = ∑ i : Fin 3, (x.2 i * y.1 i - x.1 i * y.2 i) := fun x y => by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, s34a1b1_J6, s34a1b1_coord6]
      simp [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]
    have hLHS : dotProduct (A.mulVec u) (s34a1b1_J6.mulVec (A.mulVec v)) =
        ∑ i : Fin 3, (Φ q).2 i * (fderiv ℂ Φ q w).1 i := by
      rw [show A.mulVec u = fun α => s34a1b1_coord6 α (0, (Φ q).2) from funext fun α => by rw [← hEul, hA_apply]; rfl,
        show A.mulVec v = fun α => s34a1b1_coord6 α (fderiv ℂ Φ q w) from funext fun α => by rw [hA_apply]; rfl, hDot]
      simp
    have hRHS : dotProduct u (s34a1b1_J6.mulVec v) = ∑ i : Fin 3, q.2 i * w.1 i := by rw [hDot]; simp
    have hAdjDot : ∀ x : Fin 3 ⊕ Fin 3 → ℂ, dotProduct (A.mulVec u) x = dotProduct u (A.transpose.mulVec x) := fun x => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← hLHS, ← hRHS]
    calc dotProduct (A.mulVec u) (s34a1b1_J6.mulVec (A.mulVec v))
        = dotProduct u (A.transpose.mulVec (s34a1b1_J6.mulVec (A.mulVec v))) := hAdjDot _
      _ = dotProduct u ((A.transpose * s34a1b1_J6 * A).mulVec v) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u (s34a1b1_J6.mulVec v) := by rw [hSymT]
  let y0' : P9Pt := f1PhaseToContact q0
  let Φ_c : P9Pt → P9Pt := fun y => f1PhaseToContact (Φ (f1ContactToPhase y 1))
  let c_c : P9Pt → ℂ := fun y => ((Φ (f1ContactToPhase y 1)).2 0)⁻¹
  have hq0_sec : q0 ∈ f1ConicSector := hTsec hq0
  have hq_sm : (q0.1, (q0.2 0)⁻¹ • q0.2) = f1ContactToPhase y0' 1 := s34a1b1_c2p_one q0 hq0_sec
  have h1_in_T : f1ContactToPhase y0' 1 ∈ D_tgt := hq_sm ▸ hTc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_sec)
  have hz0_eq : Φ_c y0' = f1PhaseToContact (Φ q0) := by
    dsimp only [Φ_c]; rw [← hq_sm, hSm q0 hq0 _ (inv_ne_zero hq0_sec), s34a1b1_phaseToContact_smul _ (inv_ne_zero hq0_sec)]
  have h1_in_S : f1ContactToPhase (Φ_c y0') 1 ∈ D_src := by
    rw [hz0_eq]
    exact (s34a1b1_c2p_one (Φ q0) (hSsec (hMap hq0))) ▸
      hSc (Φ q0) (hMap hq0) ((Φ q0).2 0)⁻¹ (inv_ne_zero (hSsec (hMap hq0)))
  have hC2P_an : AnalyticOnNhd ℂ (fun y : P9Pt => f1ContactToPhase y 1) Set.univ :=
    (s34a1b1_an_pi fun i => by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticOnNhd Set.univ
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticOnNhd Set.univ
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticOnNhd Set.univ).prod
      (s34a1b1_an_pi fun i => by
        fin_cases i
        · exact analyticOnNhd_const
        · exact analyticOnNhd_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticOnNhd Set.univ)
        · exact analyticOnNhd_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticOnNhd Set.univ))
  have hP2C_an : AnalyticOnNhd ℂ f1PhaseToContact f1ConicSector := s34a1b1_an_pi fun l => by
    fin_cases l
    · exact ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticOnNhd _
    · exact ((ContinuousLinearMap.proj (R := ℂ) 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticOnNhd _
    · exact (((ContinuousLinearMap.proj (R := ℂ) 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _).div
        (((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _) fun _ h => h
    · exact (((ContinuousLinearMap.proj (R := ℂ) 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _).div
        (((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd _) fun _ h => h
    · exact ((ContinuousLinearMap.proj (R := ℂ) 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticOnNhd _
  have hC2P_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    continuous_iff_continuousAt.mpr fun y => (hC2P_an y trivial).continuousAt
  obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp (hTo.preimage hC2P_cont) y0' h1_in_T
  obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp (hSo.preimage hC2P_cont) (Φ_c y0') h1_in_S
  have hΦc_an1 : AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r1) :=
    hP2C_an.comp (hΦ_an.comp (hC2P_an.mono (Set.subset_univ _)) hB1) (fun y hy => hSsec (hMap (hB1 hy)))
  have hc_an1 : AnalyticOnNhd ℂ c_c (Metric.ball y0' r1) :=
    (((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticOnNhd Set.univ |>.comp
      (hΦ_an.comp (hC2P_an.mono (Set.subset_univ _)) hB1) (fun _ _ => trivial)).inv
      (fun y hy => hSsec (hMap (hB1 hy)))
  have hContForm : ∀ y ∈ Metric.ball y0' r1, ∀ v : P9Pt,
      p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v := fun y hy v => by
    let q := f1ContactToPhase y 1; have hqT : q ∈ D_tgt := hB1 hy; have ht0 : (Φ q).2 0 ≠ 0 := hSsec (hMap hqT)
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
        · convert (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).hasFDerivAt (x := y) using 1
          funext u; simp
        · convert (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).hasFDerivAt (x := y) using 1
          funext u; simp
    let w : F1PhasePt := fderiv ℂ (fun u : P9Pt => f1ContactToPhase u 1) y v
    have hw1 : w.1 = ![v 0, v 1, v 4] := by dsimp only [w]; rw [hD_c2p.fderiv]; funext i; fin_cases i <;> rfl
    have hDΦq : DifferentiableAt ℂ Φ q := (hΦ_an q hqT).differentiableAt
    have hComp_an : DifferentiableAt ℂ (fun u : P9Pt => Φ (f1ContactToPhase u 1)) y := hDΦq.comp y hD_c2p.differentiableAt
    have hDΦw : fderiv ℂ (fun u : P9Pt => Φ (f1ContactToPhase u 1)) y v = fderiv ℂ Φ q w := by
      rw [show (fun u : P9Pt => Φ (f1ContactToPhase u 1)) = Φ ∘ fun u => f1ContactToPhase u 1 from rfl,
        fderiv_comp y hDΦq hD_c2p.differentiableAt]; rfl
    have hComp_c : ∀ (i : Fin 3) (j : Fin 5), (∀ u, Φ_c u j = (Φ (f1ContactToPhase u 1)).1 i) →
        fderiv ℂ Φ_c y v j = (fderiv ℂ Φ q w).1 i := fun i j hEq => by
      have hL1 : fderiv ℂ (fun u => Φ_c u j) y v = fderiv ℂ Φ_c y v j := by
        rw [show (fun u => Φ_c u j) = ContinuousLinearMap.proj (R := ℂ) j ∘ Φ_c from rfl,
          fderiv_comp y (ContinuousLinearMap.proj (R := ℂ) j).differentiableAt (hΦc_an1 y hy).differentiableAt,
          ContinuousLinearMap.fderiv]; rfl
      have hL2 : fderiv ℂ (fun u => (Φ (f1ContactToPhase u 1)).1 i) y v = (fderiv ℂ Φ q w).1 i := by
        let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        rw [← hDΦw, show (fun u => (Φ (f1ContactToPhase u 1)).1 i) = L ∘ (fun u => Φ (f1ContactToPhase u 1)) from rfl,
          fderiv_comp y L.differentiableAt hComp_an, ContinuousLinearMap.fderiv]; rfl
      rw [← hL1, ← hL2, show (fun u => Φ_c u j) = (fun u => (Φ (f1ContactToPhase u 1)).1 i) from funext hEq]
    have h0 := hComp_c 0 0 (fun _ => rfl); have h1 := hComp_c 1 1 (fun _ => rfl); have h4 := hComp_c 2 4 (fun _ => rfl)
    have hLv := hLiouv q hqT w
    have hRHS : ∑ i : Fin 3, q.2 i * w.1 i = p81ContactForm y v := by
      rw [Fin.sum_univ_three, hw1]; simp [q, f1ContactToPhase, p81ContactForm]
    have hLHS : ∑ i : Fin 3, (Φ q).2 i * (fderiv ℂ Φ q w).1 i = (Φ q).2 0 * p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) := by
      have ht0' : (Φ (f1ContactToPhase y 1)).2 0 ≠ 0 := ht0
      rw [Fin.sum_univ_three, ← h0, ← h1, ← h4]
      dsimp only [q, p81ContactForm, Φ_c, f1PhaseToContact, Matrix.cons_val]; field_simp [ht0']
    rw [hLHS, hRHS] at hLv; dsimp only [c_c]; rw [← hLv, inv_mul_cancel_left₀ ht0]
  obtain ⟨r_inv, ΦInv_c, hr_inv, hSub_inv, hInv_an, hInv1, hInv2⟩ :=
    hC2a.2.2.1 (Metric.ball y0' r1) y0' Φ_c c_c Metric.isOpen_ball (Metric.mem_ball_self hr1)
      hΦc_an1 hc_an1 (inv_ne_zero (hSsec (hMap h1_in_T))) hContForm
  let r0 : ℝ := min r_inv r2
  have hr0 : 0 < r0 := lt_min hr_inv hr2
  have hBall_sub1 : Metric.ball y0' r0 ⊆ Metric.ball y0' r1 :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hSub_inv
  have hBall_sub2 : Metric.ball (Φ_c y0') r0 ⊆ Metric.ball (Φ_c y0') r2 :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨r0, Φ_c, ΦInv_c, c_c, hr0, hΦc_an1.mono hBall_sub1,
    hInv_an.mono (Metric.ball_subset_ball (min_le_left _ _)), hc_an1.mono hBall_sub1,
    inv_ne_zero (hSsec (hMap h1_in_T)), fun y hy => hContForm y (hBall_sub1 hy), hInv1, hInv2,
    fun q hq => by
      rw [s34a1b1_h2ConicTube_eq_lift] at hq
      exact (s34a1b1_tube_eq hq.1) ▸ hTc _ (hB1 (hBall_sub1 hq.2)) (q.2 0) hq.1,
    fun q hq => by
      rw [s34a1b1_h2ConicTube_eq_lift] at hq
      exact (s34a1b1_tube_eq hq.1) ▸ hSc _ (hB2 (hBall_sub2 hq.2)) (q.2 0) hq.1,
    fun q hq => by
      rw [s34a1b1_h2ConicTube_eq_lift] at hq
      set yc := f1ContactToPhase (f1PhaseToContact q) 1
      have hyc_T : yc ∈ D_tgt := hB1 (hBall_sub1 hq.2)
      have ht0 : (Φ yc).2 0 ≠ 0 := hSsec (hMap hyc_T)
      have hΦq : Φ q = ((Φ yc).1, q.2 0 • (Φ yc).2) := by
        conv_lhs => rw [← s34a1b1_tube_eq hq.1]
        exact hSm yc hyc_T (q.2 0) hq.1
      rw [hΦq]
      change ((Φ yc).1, q.2 0 • (Φ yc).2) =
        f1ContactToPhase (f1PhaseToContact (Φ yc)) (((Φ yc).2 0)⁻¹⁻¹ * q.2 0)
      rw [inv_inv]
      generalize Φ yc = w at ht0 ⊢
      refine Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => ?_)
      fin_cases i
      · simp [f1ContactToPhase, mul_comm]
      · simp [f1ContactToPhase, f1PhaseToContact]; field_simp [ht0]
      · simp [f1ContactToPhase, f1PhaseToContact]; field_simp [ht0]⟩

/-! ### Section 3: Clause (2) — Universal Gluing & Phase-Map Agreement -/

private lemma s34a1b1_universal_gluing
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    {D_src D_tgt : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hSo : IsOpen D_src) (hSc : f1IsConic D_src) (hSsec : D_src ⊆ f1ConicSector)
    (hTo : IsOpen D_tgt) (hTc : f1IsConic D_tgt) (hTsec : D_tgt ⊆ f1ConicSector)
    (hMap : Set.MapsTo Φ D_tgt D_src)
    (hSm : ∀ q ∈ D_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (hSL1 : f1IsSheafLocalOpMap D_src D_tgt φ1 Φ)
    (hSL2 : f1IsSheafLocalOpMap D_src D_tgt φ2 Φ) :
    ∃ P : F1ZSym,
      g5IsNormalizedUnitary D_tgt P ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
        Set.MapsTo Φ V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (φ2 A) (g5Ad P m (φ1 A))) ∧
      (∀ P' : F1ZSym,
        f1ZIsAnalytic 0 D_tgt P' → f1FirstUnitClass D_tgt P' →
        f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P') P') f1ZOne →
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
          Set.MapsTo Φ V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (φ2 A) (g5Ad P' m (φ1 A))) →
        f1ZEqOn D_tgt P' P) := by
  have hDarb := (s34a1b1_universal_darboux hF1 hB2a hC2a hS32c1 hSo hSc hSsec hTo hTc hTsec hMap hSm hSL1).2
  obtain ⟨P, hP_an, hP_fu, hP_u1, hP_u2, hP_eq⟩ :=
    hC2a.2.2.2.2.2 D_src D_tgt Φ φ1 φ2 hSo hSc hSsec hTo hTc hTsec hDarb hSL1 hSL2
  refine ⟨P, ⟨hP_an, hP_fu, hP_u1, hP_u2⟩, hP_eq, fun P' hP'_an hP'_fu hP'_u1 hP'_eq => ?_⟩
  exact s34a1b1_f1ZEqOn_symm (hC2a.2.2.2.2.1 D_src D_tgt Φ φ1 P P'
    hSo hSc hSsec hTo hTc hTsec hDarb hSL1 hP_an hP_fu hP_u1 hP_u2 hP'_an hP'_fu hP'_u1
    fun V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hVmap m A hA =>
      s34a1b1_f1ZEqOn_trans (s34a1b1_f1ZEqOn_symm (hP_eq V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hVmap m A hA))
        (hP'_eq V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hVmap m A hA))

private lemma s34a1b1_phase_agreement
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D_src D_tgt : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym}
    {Φ1 Φ2 : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hSo : IsOpen D_src) (hSc : f1IsConic D_src) (hTo : IsOpen D_tgt) (hTc : f1IsConic D_tgt)
    (hMap1 : Set.MapsTo Φ1 D_tgt D_src) (hMap2 : Set.MapsTo Φ2 D_tgt D_src)
    (hSL1 : f1IsSheafLocalOpMap D_src D_tgt φ1 Φ1)
    (hSL2 : f1IsSheafLocalOpMap D_src D_tgt φ2 Φ2)
    (hP : g5IsNormalizedUnitary D_tgt P)
    (hInt : ∀ m A, f1ZIsAnalytic m D_src A → f1ZEqOn D_tgt (φ2 A) (g5Ad P m (φ1 A))) :
    ∀ q ∈ D_tgt, Φ2 q = Φ1 q := by
  have hL1 := hSL1 D_src D_tgt hSo hSc subset_rfl hTo hTc subset_rfl hMap1
  have hL2 := hSL2 D_src D_tgt hSo hSc subset_rfl hTo hTc subset_rfl hMap2
  have hPa_fu := s34a1b1_firstUnit_adj hF1 hP.1 hP.2.1
  intro q hq
  have hPr_eq : ∀ (m : ℤ) (A : F1ZSym), f1ZIsAnalytic m D_src A →
      f1Principal m A (Φ2 q) = f1Principal m A (Φ1 q) := fun m A hA => by
    have h1 := (hL1.2.2.2.2.1 m A hA).2 q hq
    have h2 := (hL2.2.2.2.2.1 m A hA).2 q hq
    have hEq := hInt m A hA m q hq
    change f1Principal m (φ2 A) q = f1Principal m (g5Ad P m (φ1 A)) q at hEq
    have hAdPr : f1Principal m (g5Ad P m (φ1 A)) q = f1Principal m (φ1 A) q := by
      have hA1 := s34a1b1_principal_prod m 0 (f1ZProd 0 m P (φ1 A)) (f1ZAdjoint 0 P) q
      have hA2 := s34a1b1_principal_prod 0 m P (φ1 A) q
      simp only [add_zero, zero_add] at hA1 hA2
      dsimp only [g5Ad, f1Principal] at hA1 hA2 ⊢
      rw [hA1, hA2, hP.2.1.2 q hq, hPa_fu.2 q hq, one_mul, mul_one]
    dsimp only at h1 h2
    rw [← h2, hEq, hAdPr, h1]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h := hPr_eq 0 (f1ZCoordY i) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.1 i)
    simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using h
  · have h := hPr_eq 1 (f1ZCoordP i) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 D_src hSo hSc).2.2 i)
    simpa [f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] using h

/-! ### Section 4: Top-Level Theorem Assembly -/

theorem S_h_4c2d_lorentz_family_universal_darboux_gluing_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1) :
    T_h_4c2d_lorentz_family_universal_darboux_gluing_v1 :=
  ⟨fun hSo hSc hSsec hTo hTc hTsec hMap hSm hSL =>
     s34a1b1_universal_darboux hF1 hB2a hC2a hS32c1 hSo hSc hSsec hTo hTc hTsec hMap hSm hSL,
   ⟨fun hSo hSc hSsec hTo hTc hTsec hMap hSm hSL1 hSL2 =>
      s34a1b1_universal_gluing hF1 hB2a hC2a hS32c1 hSo hSc hSsec hTo hTc hTsec hMap hSm hSL1 hSL2,
    fun hSo hSc hTo hTc hMap1 hMap2 hSL1 hSL2 hP hInt =>
      s34a1b1_phase_agreement hF1 hB2a hSo hSc hTo hTc hMap1 hMap2 hSL1 hSL2 hP hInt⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
