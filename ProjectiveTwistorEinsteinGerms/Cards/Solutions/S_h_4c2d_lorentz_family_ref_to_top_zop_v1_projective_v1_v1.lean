module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.2 (`S_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1` from `s3-2a`, `s3-2b`, `s3-2c`, `T_f_1`,
`T_f_8`, `T_h_4b2a`, and `T_h_4c2a`:
- **Section 1**: Conjugation, `g5IsNormalizedUnitary`, `f4FamilyIsAnalytic`, and identity local-Darboux helpers;
- **Section 2**: Deterministic `s32_chooseTOp` and one-sided Euler real-square `ZOp` package (`s32_ZOp_one_side`);
- **Section 3**: Real-square coherence `JOp p i (f1ZConj (ZOp_bar pbar i)) = ZOp p (chartSwap i)`;
- **Section 4**: Main theorem assembly with literal self-conjugate equality and verbatim `(R-root)` forwarding. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Conjugation, `g5IsNormalizedUnitary`, and Identity Local-Darboux Helpers -/

private lemma s32_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s32_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma s32_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s32_conjVec_invol p.1) (star_star p.2)
private lemma s32_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) := (s32_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
private lemma s32_conjPhase_cont : Continuous g5ConjPhasePt := (s32_conjVec_cont.comp continuous_fst).prodMk (s32_conjVec_cont.comp continuous_snd)
private lemma s32_conjPhaseSet_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext q; simp only [f1ConjPhaseSet, Set.mem_ofPred_eq, s32_conjVec_invol]
private lemma s32_conjPhaseSet_open {U : Set F1PhasePt} (h : IsOpen U) : IsOpen (f1ConjPhaseSet U) := h.preimage s32_conjPhase_cont
private lemma s32_conjPhaseSet_conic {U : Set F1PhasePt} (h : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  show (conjVec q.1, conjVec (c • q.2)) ∈ U
  rw [show conjVec (c • q.2) = star c • conjVec q.2 from funext fun l => by simp [conjVec]]
  exact h (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
private lemma s32_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, s32_conjVec_invol]
private lemma s32_f1ZConj_one : f1ZConj f1ZOne = f1ZOne := by
  funext d y p; dsimp only [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
private lemma s32_f1ZConj_coordY (c : Fin 3) : f1ZConj (f1ZCoordY c) = f1ZCoordY c := by
  funext d y p; dsimp only [f1ZConj, f1ZCoordY, f1OfDrop, f1DropQ0]; split_ifs <;> simp [conjVec]
private lemma s32_f1ZConj_eqOn {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) := fun d q hq => by
  dsimp only [f1ZConj]; exact congrArg star (h d (conjVec q.1, conjVec q.2) hq)

private lemma s32_c2p_one (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    (q.1, (q.2 0)⁻¹ • q.2) = f1ContactToPhase (f1PhaseToContact q) 1 :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ hq, div_eq_inv_mul])
private lemma s32_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma s32_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]
private lemma s32_h2ConicTube_eq_lift (y₀ : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y₀) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y₀ r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s32_p9ToH2_dist]
private lemma s32_c2p_one_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
  (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).prodMk
    (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_const.mul (continuous_apply 2); exact continuous_const.mul (continuous_apply 3))
private lemma s32_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, t • q.2) = ((opCompPhaseMap O1 h i j q).1, t • (opCompPhaseMap O1 h i j q).2) := by
  have hP : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := funext fun l => by fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [opCompPhaseMap, f1ContactToPhase, hP]) (funext fun l => ?_)
  fin_cases l <;> simp [opCompPhaseMap, f1ContactToPhase, hP] <;> ring
private lemma s32_conjOpCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (w : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    let r := opCompPhaseMap O1 h i j (conjVec w.1, conjVec (c • w.2))
    let r0 := opCompPhaseMap O1 h i j (conjVec w.1, conjVec w.2)
    (conjVec r.1, conjVec r.2) = (conjVec r0.1, c • conjVec r0.2) := by
  dsimp only
  rw [show conjVec (c • w.2) = star c • conjVec w.2 from funext fun l => by simp [conjVec],
    s32_opCompPhaseMap_smul O1 h i j (conjVec w.1, conjVec w.2) (star_ne_zero.mpr hc)]
  exact Prod.ext rfl (funext fun l => by simp [conjVec])
private lemma s32_conicPreimage_open_conic {D V : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) (hVc : f1IsConic V)
    (hC : ContinuousOn Φ D) (hSm : ∀ q ∈ D, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) :
    IsOpen {q ∈ D | Φ q ∈ V} ∧ f1IsConic {q ∈ D | Φ q ∈ V} :=
  ⟨hC.isOpen_inter_preimage hDo hVo, fun q hq c hc => ⟨hDc q hq.1 c hc, by rw [hSm q hq.1 c hc]; exact hVc (Φ q) hq.2 c hc⟩⟩

private lemma s32_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm
private lemma s32_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma s32_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private lemma s32_localOpMap_comp {A B C : Set F1PhasePt} {φ₁ φ₂ : F1ZSym → F1ZSym} {Φ₁ Φ₂ : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap A B φ₁ (fun f q => f (Φ₁ q))) (h2 : f1IsLocalOpMap B C φ₂ (fun f q => f (Φ₂ q)))
    (hMap2 : Set.MapsTo Φ₂ C B) :
    f1IsLocalOpMap A C (fun P => φ₂ (φ₁ P)) (fun f q => f (Φ₁ (Φ₂ q))) :=
  ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
   s32_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
   fun P Q => s32_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
   fun c P => s32_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
   fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq => by
     rw [(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq]; exact (h1.2.2.2.2.1 m P hP).2 (Φ₂ q) (hMap2 hq)⟩,
   fun m n P Q hP hQ => s32_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
     (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1),
   fun m P hP => s32_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
     (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1)⟩

private lemma s32_g5IsNormUnit_conj (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) {U : Set F1PhasePt} {P : F1ZSym} (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj P) := by
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hPc := hC2a.2.1.1 0 U P hP.1; have hPs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U P hP.1
  have hUo := s32_conjPhaseSet_open hP.1.2.1
  have hAdj : f1ZEqOn (f1ConjPhaseSet U) (f1ZAdjoint 0 (f1ZConj P)) (f1ZConj (f1ZAdjoint 0 P)) := s32_f1ZEqOn_symm (hC2a.2.1.2.2.2.1 U 0 P hP.1)
  refine ⟨hPc, hC2a.2.1.2.1 U P hP.2.1, ?_, ?_⟩
  · exact s32_f1ZEqOn_trans (h7.1 _ hUo 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s32_f1ZEqOn_trans (s32_f1ZEqOn_symm (hC2a.2.1.2.2.1 U 0 0 (f1ZAdjoint 0 P) P hPs hP.1))
        (by rw [← s32_f1ZConj_one]; exact s32_f1ZConj_eqOn hP.2.2.1))
  · exact s32_f1ZEqOn_trans (h7.1 _ hUo 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s32_f1ZEqOn_trans (s32_f1ZEqOn_symm (hC2a.2.1.2.2.1 U 0 0 P (f1ZAdjoint 0 P) hP.1 hPs))
        (by rw [← s32_f1ZConj_one]; exact s32_f1ZConj_eqOn hP.2.2.2))

private lemma s32_g5IsNormUnit_map (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hF1 : T_f_1_local_model_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hL : f1IsLocalOpMap D_src D_tgt φ (fun f q => f (Φ q))) (hMap : Set.MapsTo Φ D_tgt D_src)
    {P : F1ZSym} (hP : g5IsNormalizedUnitary D_src P) : g5IsNormalizedUnitary D_tgt (φ P) := by
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hφP := hL.2.2.2.2.1 0 P hP.1; have hPs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 D_src P hP.1
  have hUo := hφP.1.2.1
  have hAdj : f1ZEqOn D_tgt (f1ZAdjoint 0 (φ P)) (φ (f1ZAdjoint 0 P)) := s32_f1ZEqOn_symm (hL.2.2.2.2.2.2 0 P hP.1)
  refine ⟨hφP.1, ⟨hφP.1.1, fun q hq => by have h := hφP.2 q hq; dsimp only [f1Principal] at h; rw [h]; exact hP.2.1.2 (Φ q) (hMap hq)⟩, ?_, ?_⟩
  · exact s32_f1ZEqOn_trans (h7.1 D_tgt hUo 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s32_f1ZEqOn_trans (s32_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 P) P hPs hP.1)) (s32_f1ZEqOn_trans (hL.1 _ _ hP.2.2.1) hL.2.1))
  · exact s32_f1ZEqOn_trans (h7.1 D_tgt hUo 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s32_f1ZEqOn_trans (s32_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 P (f1ZAdjoint 0 P) hP.1 hPs)) (s32_f1ZEqOn_trans (hL.1 _ _ hP.2.2.2) hL.2.1))

private lemma s32_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {m : ℤ} {T T' P P' : F1ZSym} (hT : f1ZEqOn U T T') (hP : f1ZEqOn U P P') : f1ZEqOn U (g5Ad T m P) (g5Ad T' m P') :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _ (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m T T' P P' hT hP)
    (hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc 0 T T' hT)

private lemma s32_localOpMap_g5Ad (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E}
    (hL : f1IsLocalOpMap D_src D_tgt φ E) {m : ℤ} {T P : F1ZSym} (hT : f1ZIsAnalytic 0 D_src T) (hP : f1ZIsAnalytic m D_src P) :
    f1ZEqOn D_tgt (φ (g5Ad T m P)) (g5Ad (φ T) m (φ P)) := by
  have hTP : f1ZIsAnalytic m D_src (f1ZProd 0 m T P) := by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m D_src T P hT hP
  have hTs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 D_src T hT
  have hUo := (hL.2.2.2.2.1 0 T hT).1.2.1
  exact s32_f1ZEqOn_trans (hL.2.2.2.2.2.1 m 0 (f1ZProd 0 m T P) (f1ZAdjoint 0 T) hTP hTs)
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 D_tgt hUo m 0 _ _ _ _ (hL.2.2.2.2.2.1 0 m T P hT hP) (hL.2.2.2.2.2.2 0 T hT))

private lemma s32_f1ZConj_g5Ad (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) {U : Set F1PhasePt} {m : ℤ} {T P : F1ZSym}
    (hT : f1ZIsAnalytic 0 U T) (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (g5Ad T m P)) (g5Ad (f1ZConj T) m (f1ZConj P)) := by
  have hTP : f1ZIsAnalytic m U (f1ZProd 0 m T P) := by simpa using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m U T P hT hP
  have hTs := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U T hT
  exact s32_f1ZEqOn_trans (hC2a.2.1.2.2.1 U m 0 (f1ZProd 0 m T P) (f1ZAdjoint 0 T) hTP hTs)
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 (f1ConjPhaseSet U) (s32_conjPhaseSet_open hT.2.1) m 0 _ _ _ _
      (hC2a.2.1.2.2.1 U 0 m T P hT hP) (hC2a.2.1.2.2.2.1 U 0 T hT))

private lemma s32_f4Family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma s32_f4Family_constCoordY {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma s32_f4Family_const_of_analytic {m : ℤ} {U : Set F1PhasePt} {A : F1ZSym}
    (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m (Set.univ : Set ℂ) U (fun _ => A) := by
  refine ⟨⟨isOpen_univ, hA.2.1, hA.2.2.1, fun _ _ d hd q hq => hA.1 d hd q hq,
    fun r => ⟨(hA.2.2.2.1 r).1.comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticOnNhd (Set.univ ×ˢ U)) (fun _ hx => hx.2),
      fun _ _ q hq t ht => (hA.2.2.2.1 r).2 q hq t ht⟩⟩, fun _ K _ _ hKc hKsub => ?_⟩
  obtain ⟨M, A0, hM0, hA0, hG⟩ := hA.2.2.2.2 K hKc hKsub
  exact ⟨M, A0, hM0, hA0, fun _ _ => ⟨hM0, hA0, hG⟩⟩

private lemma s32_id_localDarboux {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (hUsec : U ⊆ f1ConicSector) :
    ∀ q0 ∈ U, let y0' := f1PhaseToContact q0
      ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
        0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧ AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
        AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧ c_c y0' ≠ 0 ∧
        (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt, p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y0') r0 ⊆ U ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ U ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, id q = f1ContactSymplect Φ_c c_c q := fun q0 hq0 => by
  let y0' := f1PhaseToContact q0; have h1U : f1ContactToPhase y0' 1 ∈ U := (s32_c2p_one q0 (hUsec hq0)) ▸ hUc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero (hUsec hq0))
  obtain ⟨r0, hr0, hB⟩ := Metric.isOpen_iff.mp (hUo.preimage s32_c2p_one_cont) y0' h1U
  have hTube : h2ConicTube (p9ToH2Pt y0') r0 ⊆ U := fun q hq => by
    rw [s32_h2ConicTube_eq_lift] at hq; exact (s32_tube_eq hq.1) ▸ hUc _ (hB hq.2) (q.2 0) hq.1
  refine ⟨r0, id, id, fun _ => 1, hr0, analyticOnNhd_id, analyticOnNhd_id, analyticOnNhd_const, one_ne_zero,
    fun y _ v => by simp [fderiv_id], Filter.Eventually.of_forall fun _ => rfl, Filter.Eventually.of_forall fun _ => rfl,
    hTube, hTube, fun q hq => ?_⟩
  rw [s32_h2ConicTube_eq_lift] at hq
  exact Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq.1])

private lemma s32_id_sheafLocal (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (U : Set F1PhasePt) :
    f1IsSheafLocalOpMap U U id id := fun V1 V2 _ _ _ h2o h2c _ hMap =>
  ⟨fun _ _ h => s32_f1ZEqOn_mono hMap h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun m P hP => ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 m V1 V2 P h2o h2c hMap hP, fun _ _ => rfl⟩,
   fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-! ### Section 2: Deterministic `TOp` and One-Sided Euler Real-Square `ZOp` -/

private def S32TOpPred {n : ℕ} (Rbar R : IndependentOperatorTuple (Fin n)) (J_rev : CalibratedAffineHom (Fin n) (Fin n))
    (k1 k2 : F1ZSym → F1ZSym) (i1 i2 j1 j2 : Fin n) (T : F1ZSym) : Prop :=
  let Dov := opCompDov Rbar R J_rev i1 i2 j1 j2
  g5IsNormalizedUnitary Dov T ∧
  ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
    Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 j2 (f1ContactSymplect (R.phiY j1 j2) (R.cY j1 j2) q)) V_tgt V_src →
    ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k1 (Rbar.phiOp i1 i2 P)) (g5Ad T m (R.phiOp j1 j2 (k2 P)))

private def s32_chooseTOp {n : ℕ} (Rbar R : IndependentOperatorTuple (Fin n)) (J_rev : CalibratedAffineHom (Fin n) (Fin n))
    (k1 k2 : F1ZSym → F1ZSym) (i1 i2 j1 j2 : Fin n) : F1ZSym :=
  if h : ∃ T : F1ZSym, S32TOpPred Rbar R J_rev k1 k2 i1 i2 j1 j2 T then h.choose else f1ZOne

private lemma s32_ZOp_one_side
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hS2c : T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1)
    (hF1 : T_f_1_local_model_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k n : ℕ} {L : GenerationParam k → ℂ → ℂ} {Ω_s : Set (H1PassiveParameterV1 k)}
    {chartSwap chartSwapBar : Fin n → Fin n}
    {R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)}
    {J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)}
    {U_tgt U_tgt_bar U_sq : Fin n → Set F1PhasePt}
    {JOp JOpInv JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym}
    (hΩo : IsOpen Ω_s) (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hFib : ∀ p ∈ Ω_s,
      let pbar := h4ConjParamV1 p; let Rbar := conjOpTuple (R_bar pbar); let J_rev := conjCalibratedAffineHom (J_aff_bar pbar)
      IsIndependentOperatorObjectV2 (L p.1 p.2) (R p) ∧ IsIndependentOperatorObjectV2 (L p.1 p.2) Rbar ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine (R p)) J_rev ∧
      (∀ i, opCompDtgt Rbar (R p) J_rev i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
      (∀ j, opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j = (R p).UOp j))
    (hUsq : ∀ j, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧ U_sq j ⊆ U_tgt (chartSwapBar j) ∧
      ∀ p ∈ Ω_s, U_sq j ⊆ (R p).UOp j ∧ Set.MapsTo (opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) (chartSwapBar j) j) (U_sq j) (f1ConjPhaseSet (U_tgt_bar j)))
    (hUtgtb : ∀ j, IsOpen (U_tgt_bar j) ∧ f1IsConic (U_tgt_bar j) ∧ ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_s, U_tgt_bar j ⊆ (R_bar pbar).UOp (chartSwapBar j))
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
        (∀ w ∈ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i, Φ p (ΦInv p w) = w)) ∧
      (∀ Ω'' V_src V_tgt m P, IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src →
        (∀ p ∈ Ω'', V_src ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i → (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))))
    (hJbar : ∀ j,
      (∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_s,
        f1IsSheafLocalOpMap ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp j) ((R_bar pbar).UOp (chartSwapBar j))
          (JOp_bar pbar j) (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pbar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) j (chartSwapBar j))) ∧
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_s) (U_tgt_bar j) (fun pbar => JOp_bar pbar j (f1ZCoordY c)))) :
    let ψ_sq : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun j p P => JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))
    let ZOp : H1PassiveParameterV1 k → Fin n → F1ZSym := fun p j => f1EulerInnerUnit (f4CoordDiff (ψ_sq j) p)
    (∀ j : Fin n,
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_s (U_sq j) (fun p => f4CoordDiff (ψ_sq j) p c)) ∧
      f4FamilyIsAnalytic 0 Ω_s (U_sq j) (fun p => ZOp p j) ∧
      f4FamilyIsAnalytic 0 Ω_s (U_sq j) (fun p => f1ZAdjoint 0 (ZOp p j)) ∧
      (∀ p ∈ Ω_s, f1ZEqOn (U_sq j) (ZOp p j) (f1EulerInnerUnit (f4CoordDiff (ψ_sq j) p))) ∧
      (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → H1PassiveParameterV1 k),
        0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) → (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_s) →
        f1JetEqOn N (U_sq j) (f4ParamJet N a0 (fun a => ZOp (γ a) j))
          (f4JetEulerInnerUnit N (fun c => f4ParamJet N a0 (fun a => f4CoordDiff (ψ_sq j) (γ a) c))))) ∧
    (∀ p ∈ Ω_s, ∀ j : Fin n,
      let Dsq := opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j
      g5IsNormalizedUnitary Dsq (ZOp p j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ (R p).UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (ψ_sq j p P) (g5Ad (ZOp p j) m P)) := by
  intro ψ_sq ZOp
  -- (1) Joint holomorphy of `f4CoordDiff (ψ_sq j)` on `Ω_s × U_sq j` via Schwarz reflection
  have hDiff_an : ∀ j c, f4FamilyIsAnalytic 0 Ω_s (U_sq j) (fun p => f4CoordDiff (ψ_sq j) p c) := fun j c => by
    have hConj := hS2a.1.1 0 Ω_s (U_tgt_bar j) (fun pbar => JOp_bar pbar j (f1ZCoordY c)) hΩo ((hJbar j).2 c)
    have hMap : ∀ p ∈ Ω_s, Set.MapsTo (opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) (chartSwapBar j) (chartSwap (chartSwapBar j)))
        (U_sq j) (f1ConjPhaseSet (U_tgt_bar j)) := fun p hp => by rw [(hSwap j).1]; exact ((hUsq j).2.2.2.2 p hp).2
    have hJsq := (hJ (chartSwapBar j)).2 Ω_s (f1ConjPhaseSet (U_tgt_bar j)) (U_sq j) 0 _ hΩo subset_rfl
      (s32_conjPhaseSet_open (hUtgtb j).1) (s32_conjPhaseSet_conic (hUtgtb j).2.1)
      (fun p hp w hw => (hUtgtb j).2.2 _ (by simpa [Set.mem_preimage, s32_conjParam_invol] using hp) hw)
      (hUsq j).1 (hUsq j).2.1 (hUsq j).2.2.2.1 hMap hConj
    have hEq : (fun p => f4CoordDiff (ψ_sq j) p c) = fun p => f1ZSub (JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZCoordY c)))) (f1ZCoordY c) :=
      funext fun p => by dsimp only [f4CoordDiff, ψ_sq]; rw [s32_f1ZConj_coordY]
    rw [hEq]; exact s32_f4Family_sub hJsq (s32_f4Family_constCoordY Ω_s (U_sq j) hΩo (hUsq j).1 (hUsq j).2.1 c)
  -- (2) Fiberwise `f1IsLocalOpMap V V (ψ_sq j p) id` on every open conic `V ⊆ (R p).UOp j`
  have hPsi_loc : ∀ p ∈ Ω_s, ∀ j : Fin n, ∀ V ⊆ (R p).UOp j, IsOpen V → f1IsConic V → f1IsLocalOpMap V V (ψ_sq j p) id := fun p hp j V hVsub hVo hVc => by
    let pbar := h4ConjParamV1 p; let i := chartSwapBar j
    have hpbar : pbar ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [pbar, Set.mem_preimage, s32_conjParam_invol] using hp
    have hF := hFib p hp
    have hAn := (hS2c.1 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 (fun a => by
      rw [hF.2.2.2.1 a]; exact ⟨((hJ a).1 p hp).1, ((hJ a).1 p hp).2.1, ((hJ a).1 p hp).2.2.1, ((hJ a).1 p hp).2.2.2.1,
        ((hJ a).1 p hp).2.2.2.2.1, ((hJ a).1 p hp).2.2.2.2.2, fun w _ c hc => s32_conjOpCompPhaseMap_smul _ _ _ _ w hc⟩)).1 i
    let Φ_i := opCompPhaseMap (conjOpTuple (R_bar pbar)) (conjCalibratedAffineHom (J_aff_bar pbar)) i (chartSwap i)
    let ΦInv_i : F1PhasePt → F1PhasePt := fun q =>
      let r := opCompPhaseMap (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p)) (chartSwap i) i (conjVec q.1, conjVec q.2)
      (conjVec r.1, conjVec r.2)
    have hV_Uj : V ⊆ (R p).UOp (chartSwap i) := by rw [(hSwap j).1]; exact hVsub
    let W : Set F1PhasePt := {w ∈ (conjOpTuple (R_bar pbar)).UOp i | ΦInv_i w ∈ V}
    have hW_oc := s32_conicPreimage_open_conic (hF.2.1.1.1 i).1 (hF.2.1.1.1 i).2 hVo hVc hAn.2.continuousOn
      (fun w _ c hc => s32_conjOpCompPhaseMap_smul _ _ _ _ w hc)
    have hV_W : Set.MapsTo Φ_i V W := fun q hq =>
      ⟨((hJ i).1 p hp).2.2.1 (hV_Uj hq), by
        have hInv := ((hJ i).1 p hp).2.2.2.2.1 q (hV_Uj hq); dsimp only [ΦInv_i, Φ_i] at hInv ⊢; rw [hInv]; exact hq⟩
    have hSL_conj := hC2a.2.1.2.2.2.2 _ _ _ _ ((hJbar j).1 pbar hpbar)
    have hL1 : f1IsLocalOpMap V W (fun P => f1ZConj (JOp_bar pbar j (f1ZConj P))) (fun f w => f (ΦInv_i w)) := by
      have h1 : f1ConjPhaseSet ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp j) = (R p).UOp j := by
        dsimp only [conjOpTuple, pbar]; rw [s32_conjParam_invol, s32_conjPhaseSet_invol]
      have h2 : f1ConjPhaseSet ((R_bar pbar).UOp i) = (conjOpTuple (R_bar pbar)).UOp i := rfl
      have h3 : (fun q => (conjVec (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pbar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) j i (conjVec q.1, conjVec q.2)).1,
          conjVec (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pbar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) j i (conjVec q.1, conjVec q.2)).2)) = ΦInv_i :=
        funext fun q => by dsimp only [ΦInv_i, pbar]; rw [s32_conjParam_invol, (hSwap j).1]
      rw [h1, h2, h3] at hSL_conj
      exact hSL_conj V W hVo hVc hVsub hW_oc.1 hW_oc.2 (fun _ h => h.1) (fun _ h => h.2)
    have hL2 := ((hJ i).1 p hp).1 W V hW_oc.1 hW_oc.2 (fun _ h => h.1) hVo hVc hV_Uj hV_W
    have hComp := s32_localOpMap_comp hL1 hL2 hV_W
    exact ⟨hComp.1, hComp.2.1, hComp.2.2.1, hComp.2.2.2.1, fun m P hP => ⟨(hComp.2.2.2.2.1 m P hP).1, fun q hq => by
      have h := (hComp.2.2.2.2.1 m P hP).2 q hq
      have hInv := ((hJ i).1 p hp).2.2.2.2.1 q (hV_Uj hq)
      dsimp only [ΦInv_i, Φ_i] at h hInv ⊢; rwa [hInv] at h⟩,
      hComp.2.2.2.2.2.1, hComp.2.2.2.2.2.2⟩
  refine ⟨fun j => ?_, fun p hp j => ?_⟩
  · have hF8_j := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω_s (U_sq j) (ψ_sq j) hΩo (hUsq j).1 (hUsq j).2.1 (hUsq j).2.2.1
      (fun p hp V hV hVo hVc => hPsi_loc p hp j V (hV.trans ((hUsq j).2.2.2.2 p hp).1) hVo hVc) (hDiff_an j)
    exact ⟨hDiff_an j, hF8_j.1, hF8_j.2.1, fun _ _ _ _ _ => rfl, hF8_j.2.2.2.2⟩
  · have hF := hFib p hp; rw [hF.2.2.2.2 j]
    have hUj_o := (hF.1.1.1 j).1; have hUj_c := (hF.1.1.1 j).2; have hUj_sec := (hF.1.2.2.2.2.1 j).1
    have hDiff_pt : ∀ c : Fin 3, f1ZIsAnalytic 0 ((R p).UOp j) (f4CoordDiff (ψ_sq j) p c) := fun c => by
      have hY := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hUj_o hUj_c).2.1 c
      exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 _ 0 _ _ ((hPsi_loc p hp j _ subset_rfl hUj_o hUj_c).2.2.2.2.1 0 _ hY).1 hY
    have hF8_pt := hF8.2.2.2.2.2.2 ℂ Set.univ ((R p).UOp j) (fun _ => ψ_sq j p) isOpen_univ hUj_o hUj_c hUj_sec
      (fun _ _ W hW hWo hWc => hPsi_loc p hp j W hW hWo hWc) (fun c => s32_f4Family_const_of_analytic (hDiff_pt c))
    have hPt := hF8_pt.2.2.1 0 trivial
    refine ⟨⟨⟨fun d hd q hq => hF8_pt.1.1.2.2.2.1 0 trivial d hd q hq,
        ⟨hUj_o, hUj_c, fun r => ⟨(hF8_pt.1.1.2.2.2.2 r).1.comp ((analyticOnNhd_const (v := (0 : ℂ))).prod analyticOnNhd_id) (fun _ hq => ⟨trivial, hq⟩),
          fun q hq t ht => (hF8_pt.1.1.2.2.2.2 r).2 0 trivial q hq t ht⟩,
         fun K hKc hKsub => by
           obtain ⟨M, A0, _, _, hG⟩ := hF8_pt.1.2 {0} K isCompact_singleton (Set.subset_univ _) hKc hKsub
           exact ⟨M, A0, (hG 0 rfl).1, (hG 0 rfl).2.1, (hG 0 rfl).2.2⟩⟩⟩, hPt.1, hPt.2.1, hPt.2.2.1⟩,
      fun V_src V_tgt hVso hVsc hVs hVto hVtc hVt hVt_s m P hP => ?_⟩
    have hP_Vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 m V_src V_tgt P hVto hVtc hVt_s hP
    exact ((hF8.2.2.2.2.2.2 ℂ Set.univ V_tgt (fun _ => ψ_sq j p) isOpen_univ hVto hVtc (hVt.trans hUj_sec)
      (fun _ _ W hW hWo hWc => hPsi_loc p hp j W (hW.trans hVt) hWo hWc)
      (fun c => s32_f4Family_const_of_analytic (hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ V_tgt _ hVto hVtc hVt (hDiff_pt c)))).2.2.1 0 trivial).2.2.2.2.1 m P hP_Vt

/-! ### Section 3: Real-Square Coherence `JOp p i (f1ZConj (ZOp_bar pbar i)) = ZOp p (chartSwap i)` -/

private lemma s32_ZOp_coherence
    (hS2c : T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1)
    (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {n : ℕ} {Lam : ℂ} {R R_bar : IndependentOperatorTuple (Fin n)}
    {J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n)}
    {chartSwap chartSwapBar : Fin n → Fin n}
    {JOp JOpInv JOp_bar : Fin n → F1ZSym → F1ZSym} {ZOp ZOp_bar : Fin n → F1ZSym}
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hR : IsIndependentOperatorObjectV2 Lam R) (hRbar : IsIndependentOperatorObjectV2 Lam (conjOpTuple R_bar))
    (hJrev : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple R_bar)) (opToCalibratedAffine R) (conjCalibratedAffineHom J_aff_bar))
    (hDtgt : ∀ i, opCompDtgt (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i (chartSwap i) = R.UOp (chartSwap i))
    (hJ : ∀ i,
      let Φ := opCompPhaseMap (conjOpTuple R_bar) (conjCalibratedAffineHom J_aff_bar) i (chartSwap i)
      let ΦInv : F1PhasePt → F1PhasePt := fun q =>
        let r := opCompPhaseMap (conjOpTuple R) (conjCalibratedAffineHom J_aff) (chartSwap i) i (conjVec q.1, conjVec q.2)
        (conjVec r.1, conjVec r.2)
      f1IsSheafLocalOpMap ((conjOpTuple R_bar).UOp i) (R.UOp (chartSwap i)) (JOp i) Φ ∧
      f1IsSheafLocalOpMap (R.UOp (chartSwap i)) ((conjOpTuple R_bar).UOp i) (JOpInv i) ΦInv ∧
      Set.MapsTo Φ (R.UOp (chartSwap i)) ((conjOpTuple R_bar).UOp i) ∧
      Set.MapsTo ΦInv ((conjOpTuple R_bar).UOp i) (R.UOp (chartSwap i)) ∧
      (∀ q ∈ R.UOp (chartSwap i), ΦInv (Φ q) = q) ∧
      (∀ w ∈ (conjOpTuple R_bar).UOp i, Φ (ΦInv w) = w) ∧
      (∀ V_tgt V_rev V_inv, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ R.UOp (chartSwap i) →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (conjOpTuple R_bar).UOp i →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ R.UOp (chartSwap i) → V_inv ⊆ V_tgt →
        Set.MapsTo ΦInv V_rev V_tgt → Set.MapsTo Φ V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp i (JOpInv i P)) P))
    (hJbar : ∀ j, f1IsSheafLocalOpMap ((conjOpTuple R).UOp j) (R_bar.UOp (chartSwapBar j))
      (JOp_bar j) (opCompPhaseMap (conjOpTuple R) (conjCalibratedAffineHom J_aff) j (chartSwapBar j)))
    (i : Fin n)
    (hZ : g5IsNormalizedUnitary (R.UOp (chartSwap i)) (ZOp (chartSwap i)) ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ R.UOp (chartSwap i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ R.UOp (chartSwap i) → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp i (f1ZConj (JOp_bar (chartSwap i) (f1ZConj P)))) (g5Ad (ZOp (chartSwap i)) m P))
    (hZb : g5IsNormalizedUnitary (R_bar.UOp i) (ZOp_bar i) ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ R_bar.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ R_bar.UOp i → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp_bar (chartSwap i) (f1ZConj (JOp i (f1ZConj P)))) (g5Ad (ZOp_bar i) m P)) :
    f1ZEqOn (R.UOp (chartSwap i)) (JOp i (f1ZConj (ZOp_bar i))) (ZOp (chartSwap i)) := by
  let j := chartSwap i
  let Φ := opCompPhaseMap (conjOpTuple R_bar) (conjCalibratedAffineHom J_aff_bar) i j
  let ΦInv : F1PhasePt → F1PhasePt := fun q =>
    let r := opCompPhaseMap (conjOpTuple R) (conjCalibratedAffineHom J_aff) j i (conjVec q.1, conjVec q.2)
    (conjVec r.1, conjVec r.2)
  have hAn := (hS2c.1 hR hRbar hJrev hDtgt (fun a => by
    rw [hDtgt a]; exact ⟨(hJ a).1, (hJ a).2.1, (hJ a).2.2.1, (hJ a).2.2.2.1, (hJ a).2.2.2.2.1, (hJ a).2.2.2.2.2.1,
      fun w _ c hc => s32_conjOpCompPhaseMap_smul _ _ _ _ w hc⟩)).1 i
  have hZb_c : g5IsNormalizedUnitary ((conjOpTuple R_bar).UOp i) (f1ZConj (ZOp_bar i)) := s32_g5IsNormUnit_conj hF1 hB2a hC2a hZb.1
  have hL_u : g5IsNormalizedUnitary (R.UOp j) (JOp i (f1ZConj (ZOp_bar i))) :=
    s32_g5IsNormUnit_map hB2a hF1 ((hJ i).1 _ _ (hRbar.1.1 i).1 (hRbar.1.1 i).2 subset_rfl (hR.1.1 j).1 (hR.1.1 j).2 subset_rfl (hJ i).2.2.1) (hJ i).2.2.1 hZb_c
  refine hC2a.2.2.2.2.1 (R.UOp j) (R.UOp j) id id (JOp i (f1ZConj (ZOp_bar i))) (ZOp j)
    (hR.1.1 j).1 (hR.1.1 j).2 (hR.2.2.2.2.1 j).1 (hR.1.1 j).1 (hR.1.1 j).2 (hR.2.2.2.2.1 j).1
    (s32_id_localDarboux (hR.1.1 j).1 (hR.1.1 j).2 (hR.2.2.2.2.1 j).1) (s32_id_sheafLocal hB2a (R.UOp j))
    hL_u.1 hL_u.2.1 hL_u.2.2.1 hL_u.2.2.2 hZ.1.1 hZ.1.2.1 hZ.1.2.2.1 fun V_src V_tgt hVso hVsc hVs hVto hVtc hVt hMap m A hA => ?_
  have hA_Vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 m V_src V_tgt A hVto hVtc hMap hA
  have hAd_Z := hZ.2 V_src V_tgt hVso hVsc hVs hVto hVtc hVt hMap m A hA
  let W : Set F1PhasePt := {w ∈ (conjOpTuple R_bar).UOp i | ΦInv w ∈ V_tgt}
  have hW_oc := s32_conicPreimage_open_conic (hRbar.1.1 i).1 (hRbar.1.1 i).2 hVto hVtc hAn.2.continuousOn
    (fun w _ c hc => s32_conjOpCompPhaseMap_smul _ _ _ _ w hc)
  have hVt_W : Set.MapsTo Φ V_tgt W := fun q hq =>
    ⟨(hJ i).2.2.1 (hVt hq), by have hInv := (hJ i).2.2.2.2.1 q (hVt hq); dsimp only [ΦInv, Φ] at hInv ⊢; rw [hInv]; exact hq⟩
  have hJInvA : f1ZIsAnalytic m W (JOpInv i A) := ((hJ i).2.1 V_tgt W hVto hVtc hVt hW_oc.1 hW_oc.2 (fun _ h => h.1) (fun _ h => h.2) |>.2.2.2.2.1 m A hA_Vt).1
  have hB_an : f1ZIsAnalytic m (f1ConjPhaseSet W) (f1ZConj (JOpInv i A)) := hC2a.2.1.1 m W _ hJInvA
  have hWc_sub : f1ConjPhaseSet W ⊆ R_bar.UOp i := fun w hw => by simpa [conjOpTuple, f1ConjPhaseSet, s32_conjVec_invol] using hw.1
  have hZb_eq := hZb.2 (f1ConjPhaseSet W) (f1ConjPhaseSet W) (s32_conjPhaseSet_open hW_oc.1) (s32_conjPhaseSet_conic hW_oc.2) hWc_sub
    (s32_conjPhaseSet_open hW_oc.1) (s32_conjPhaseSet_conic hW_oc.2) hWc_sub subset_rfl m _ hB_an
  have hCancel : f1ZEqOn V_tgt (JOp i (JOpInv i A)) A :=
    (hJ i).2.2.2.2.2.2 V_tgt W V_tgt hVto hVtc hVt hW_oc.1 hW_oc.2 (fun _ h => h.1) hVto hVtc hVt subset_rfl (fun _ h => h.2) hVt_W m A hA_Vt
  have hJb_j : f1IsSheafLocalOpMap ((conjOpTuple R).UOp j) (R_bar.UOp i) (JOp_bar j)
      (opCompPhaseMap (conjOpTuple R) (conjCalibratedAffineHom J_aff) j i) := by
    have h := hJbar j; rwa [(hSwap i).2] at h
  have hJb_loc := hJb_j (f1ConjPhaseSet V_tgt) (f1ConjPhaseSet W)
    (s32_conjPhaseSet_open hVto) (s32_conjPhaseSet_conic hVtc) (fun _ h => hVt h)
    (s32_conjPhaseSet_open hW_oc.1) (s32_conjPhaseSet_conic hW_oc.2) hWc_sub (fun w hw => by
      have h := hw.2; dsimp only [ΦInv] at h; simpa [f1ConjPhaseSet, s32_conjVec_invol] using h)
  have hStepW_c : f1ZEqOn (f1ConjPhaseSet W) (JOp_bar j (f1ZConj A)) (g5Ad (ZOp_bar i) m (f1ZConj (JOpInv i A))) :=
    s32_f1ZEqOn_trans (hJb_loc.1 _ _ (s32_f1ZConj_eqOn (s32_f1ZEqOn_symm hCancel))) (by simpa [s32_f1ZConj_invol] using hZb_eq)
  have hStepW : f1ZEqOn W (f1ZConj (JOp_bar j (f1ZConj A))) (g5Ad (f1ZConj (ZOp_bar i)) m (JOpInv i A)) := by
    have h1 := s32_f1ZConj_eqOn hStepW_c; rw [s32_conjPhaseSet_invol] at h1
    have h2 := s32_f1ZConj_g5Ad hF1 hB2a hC2a (hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ _ _ (s32_conjPhaseSet_open hW_oc.1) (s32_conjPhaseSet_conic hW_oc.2) hWc_sub hZb.1.1) hB_an
    rw [s32_conjPhaseSet_invol, s32_f1ZConj_invol] at h2; exact s32_f1ZEqOn_trans h1 h2
  have hJi_loc := (hJ i).1 W V_tgt hW_oc.1 hW_oc.2 (fun _ h => h.1) hVto hVtc hVt hVt_W
  have hStepVt := s32_f1ZEqOn_trans (hJi_loc.1 _ _ hStepW)
    (s32_f1ZEqOn_trans (s32_localOpMap_g5Ad hF1 hB2a hJi_loc (hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ W _ hW_oc.1 hW_oc.2 (fun _ h => h.1) hZb_c.1) hJInvA)
      (s32_g5Ad_congr hF1 hVto hVtc (fun _ _ _ => rfl) hCancel))
  exact s32_f1ZEqOn_trans (s32_f1ZEqOn_symm hStepVt) hAd_Z

/-! ### Section 4: Main Solution Theorem -/

/-- Final solution theorem for S3 Helper S3.3b2b2b. -/
theorem S_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1_v1
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hS2c : T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1)
    (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F
    Ω' n ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar
    U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar JOp JOpInv JOp_bar JOpInv_bar
    Ω'bar Rbar Rbar_bar J_rev J_rev_bar ψ_sq ψ_sq_bar
    hΩ'o hΩ'sub hΩ'bar_sub hSwap h0b h0c hUtgt hUsq hUov hUtgtBar hUsqBar hUovBar hJ2a hJ2b
  let TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym := fun p i1 i2 =>
    s32_chooseTOp (Rbar p) (R p) (J_rev p) (JOp p i1) (JOp p i2) i1 i2 (chartSwap i1) (chartSwap i2)
  let TOp_bar : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym := fun pbar i1 i2 =>
    s32_chooseTOp (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) (JOp_bar pbar i1) (JOp_bar pbar i2) i1 i2 (chartSwapBar i1) (chartSwapBar i2)
  let ZOp : H1PassiveParameterV1 k → Fin n → F1ZSym := fun p j => f1EulerInnerUnit (f4CoordDiff (ψ_sq j) p)
  let ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym := fun pbar j => f1EulerInnerUnit (f4CoordDiff (ψ_sq_bar j) pbar)
  have hΩ'bar_o : IsOpen Ω'bar := hΩ'o.preimage s32_conjParam_cont
  have hΩ'bar_inv : h4ConjParamV1 ⁻¹' Ω'bar = Ω' := by ext p; simp [Ω'bar, s32_conjParam_invol]
  have hTOp_fib : ∀ p ∈ Ω', (∀ i1 i2, S32TOpPred (Rbar p) (R p) (J_rev p) (JOp p i1) (JOp p i2) i1 i2 (chartSwap i1) (chartSwap i2) (TOp p i1 i2)) ∧
      (∀ i1 i2 i3, f1ZEqOn (opCompD3 (Rbar p) (R p) (J_rev p) i1 i2 i3 (chartSwap i1) (chartSwap i2) (chartSwap i3))
        (f1ZProd 0 0 (f1ZProd 0 0 (TOp p i1 i2) ((R p).phiOp (chartSwap i1) (chartSwap i2) (TOp p i2 i3))) ((R p).COp (chartSwap i1) (chartSwap i2) (chartSwap i3)))
        (f1ZProd 0 0 (JOp p i1 ((Rbar p).COp i1 i2 i3)) (TOp p i1 i3))) := fun p hp => by
    have h0 := h0b p hp
    have hPkg := hS2c.1 h0.1 h0.2.1 h0.2.2.2.2.2.1 h0.2.2.2.2.2.2.1 (fun i =>
      ⟨((hJ2a i).1 p hp).1, ((hJ2a i).1 p hp).2.1, ((hJ2a i).1 p hp).2.2.1, ((hJ2a i).1 p hp).2.2.2.1,
       ((hJ2a i).1 p hp).2.2.2.2.1, ((hJ2a i).1 p hp).2.2.2.2.2.1, fun w _ c hc => s32_conjOpCompPhaseMap_smul _ _ _ _ w hc⟩)
    have hT : ∀ i1 i2, S32TOpPred (Rbar p) (R p) (J_rev p) (JOp p i1) (JOp p i2) i1 i2 (chartSwap i1) (chartSwap i2) (TOp p i1 i2) := fun i1 i2 => by
      dsimp only [TOp, s32_chooseTOp]; split_ifs with h
      · exact h.choose_spec
      · exact (h (hPkg.2.1 i1 i2)).elim
    exact ⟨hT, hPkg.2.2 (TOp p) hT⟩
  have hTOpBar_fib : ∀ pbar ∈ Ω'bar, (∀ i1 i2, S32TOpPred (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) (JOp_bar pbar i1) (JOp_bar pbar i2) i1 i2 (chartSwapBar i1) (chartSwapBar i2) (TOp_bar pbar i1 i2)) ∧
      (∀ i1 i2 i3, f1ZEqOn (opCompD3 (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i1 i2 i3 (chartSwapBar i1) (chartSwapBar i2) (chartSwapBar i3))
        (f1ZProd 0 0 (f1ZProd 0 0 (TOp_bar pbar i1 i2) ((R_bar pbar).phiOp (chartSwapBar i1) (chartSwapBar i2) (TOp_bar pbar i2 i3))) ((R_bar pbar).COp (chartSwapBar i1) (chartSwapBar i2) (chartSwapBar i3)))
        (f1ZProd 0 0 (JOp_bar pbar i1 ((Rbar_bar pbar).COp i1 i2 i3)) (TOp_bar pbar i1 i3))) := fun pbar hpbar => by
    have h0 := h0c pbar hpbar
    have hPkg := hS2c.1 h0.1 h0.2.1 h0.2.2.2.2.2.1 h0.2.2.2.2.2.2.1 (fun i =>
      ⟨((hJ2b i).1 pbar hpbar).1, ((hJ2b i).1 pbar hpbar).2.1, ((hJ2b i).1 pbar hpbar).2.2.1, ((hJ2b i).1 pbar hpbar).2.2.2.1,
       ((hJ2b i).1 pbar hpbar).2.2.2.2.1, ((hJ2b i).1 pbar hpbar).2.2.2.2.2.1, fun w _ c hc => s32_conjOpCompPhaseMap_smul _ _ _ _ w hc⟩)
    have hT : ∀ i1 i2, S32TOpPred (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) (JOp_bar pbar i1) (JOp_bar pbar i2) i1 i2 (chartSwapBar i1) (chartSwapBar i2) (TOp_bar pbar i1 i2) := fun i1 i2 => by
      dsimp only [TOp_bar, s32_chooseTOp]; split_ifs with h
      · exact h.choose_spec
      · exact (h (hPkg.2.1 i1 i2)).elim
    exact ⟨hT, hPkg.2.2 (TOp_bar pbar) hT⟩
  have hJ2a_p : ∀ i p, p ∈ Ω' →
      let Φ := opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)
      let ΦInv : F1PhasePt → F1PhasePt := fun q =>
        let r := opCompPhaseMap (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p)) (chartSwap i) i (conjVec q.1, conjVec q.2)
        (conjVec r.1, conjVec r.2)
      f1IsSheafLocalOpMap ((Rbar p).UOp i) ((R p).UOp (chartSwap i)) (JOp p i) Φ ∧
      f1IsSheafLocalOpMap ((R p).UOp (chartSwap i)) ((Rbar p).UOp i) (JOpInv p i) ΦInv ∧
      Set.MapsTo Φ ((R p).UOp (chartSwap i)) ((Rbar p).UOp i) ∧
      Set.MapsTo ΦInv ((Rbar p).UOp i) ((R p).UOp (chartSwap i)) ∧
      (∀ q ∈ (R p).UOp (chartSwap i), ΦInv (Φ q) = q) ∧
      (∀ w ∈ (Rbar p).UOp i, Φ (ΦInv w) = w) ∧
      (∀ V_tgt V_rev V_inv, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ (R p).UOp (chartSwap i) →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar p).UOp i →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ (R p).UOp (chartSwap i) → V_inv ⊆ V_tgt →
        Set.MapsTo ΦInv V_rev V_tgt → Set.MapsTo Φ V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp p i (JOpInv p i P)) P) := fun i p hp => by
    have hD := (h0b p hp).2.2.2.2.2.2.1 i
    have hJi := (hJ2a i).1 p hp; rw [hD] at hJi; simp only [Rbar_bar, J_rev_bar, s32_conjParam_invol] at hJi
    exact ⟨hJi.1, hJi.2.1, hJi.2.2.1, hJi.2.2.2.1, hJi.2.2.2.2.1, hJi.2.2.2.2.2.1, hJi.2.2.2.2.2.2⟩
  have hJ2b_p : ∀ i pbar, pbar ∈ Ω'bar →
      let Φ_bar := opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)
      let ΦInv_bar : F1PhasePt → F1PhasePt := fun q =>
        let r := opCompPhaseMap (conjOpTuple (R_bar pbar)) (conjCalibratedAffineHom (J_aff_bar pbar)) (chartSwapBar i) i (conjVec q.1, conjVec q.2)
        (conjVec r.1, conjVec r.2)
      f1IsSheafLocalOpMap ((Rbar_bar pbar).UOp i) ((R_bar pbar).UOp (chartSwapBar i)) (JOp_bar pbar i) Φ_bar ∧
      f1IsSheafLocalOpMap ((R_bar pbar).UOp (chartSwapBar i)) ((Rbar_bar pbar).UOp i) (JOpInv_bar pbar i) ΦInv_bar ∧
      Set.MapsTo Φ_bar ((R_bar pbar).UOp (chartSwapBar i)) ((Rbar_bar pbar).UOp i) ∧
      Set.MapsTo ΦInv_bar ((Rbar_bar pbar).UOp i) ((R_bar pbar).UOp (chartSwapBar i)) ∧
      (∀ q ∈ (R_bar pbar).UOp (chartSwapBar i), ΦInv_bar (Φ_bar q) = q) ∧
      (∀ w ∈ (Rbar_bar pbar).UOp i, Φ_bar (ΦInv_bar w) = w) ∧
      (∀ V_tgt V_rev V_inv, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ (R_bar pbar).UOp (chartSwapBar i) →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar_bar pbar).UOp i →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ (R_bar pbar).UOp (chartSwapBar i) → V_inv ⊆ V_tgt →
        Set.MapsTo ΦInv_bar V_rev V_tgt → Set.MapsTo Φ_bar V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp_bar pbar i (JOpInv_bar pbar i P)) P) := fun i pbar hpbar => by
    have hD := (h0c pbar hpbar).2.2.2.2.2.2.1 i
    have hJi := (hJ2b i).1 pbar hpbar; rw [hD] at hJi; simp only [Rbar, J_rev, s32_conjParam_invol] at hJi
    exact ⟨hJi.1, hJi.2.1, hJi.2.2.1, hJi.2.2.2.1, hJi.2.2.2.2.1, hJi.2.2.2.2.2.1, hJi.2.2.2.2.2.2⟩
  have hTOp_an : ∀ i1 i2, f4FamilyIsAnalytic 0 Ω' (U_ov i1 i2) (fun p => TOp p i1 i2) ∧ f4FamilyIsAnalytic 0 Ω' (U_ov i1 i2) (fun p => f1ZAdjoint 0 (TOp p i1 i2)) := fun i1 i2 =>
    hS2c.2 (R := R) (R_bar := R_bar) (J_aff := J_aff) (J_aff_bar := J_aff_bar) F hΩ'o hΩ'sub hΩ'bar_sub hSwap
      (fun p hp => let h := h0b p hp; let hb := h0c (h4ConjParamV1 p) (by simpa [Ω'bar, s32_conjParam_invol] using hp)
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hb.2.2.2.2.1, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1, by simpa only [Rbar_bar, J_rev_bar, s32_conjParam_invol] using hb.2.2.2.2.2.2.1⟩)
      (fun i => ⟨(hUtgt i).1, (hUtgt i).2.1, (hUtgt i).2.2.1, fun p hp => (h0b p hp).2.2.2.2.2.2.1 i ▸ (hUtgt i).2.2.2 p hp, (hJ2a i).2.1⟩)
      (fun i => ⟨(hUtgtBar i).1, (hUtgtBar i).2.1, (hUtgtBar i).2.2.1, fun pbar hpbar => (h0c pbar hpbar).2.2.2.2.2.2.1 i ▸ (hUtgtBar i).2.2.2 pbar hpbar, (hJ2b i).2.1⟩)
      (fun i => ⟨hJ2a_p i, (hJ2a i).2.2.1, fun Ω'' V_tgt V_rev m P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        (hJ2a i).2.2.2 Ω'' V_tgt V_rev m P h1 h2 h3 h4 h5 h6 h7 h8 (fun p hp => by simpa only [Rbar_bar, J_rev_bar, s32_conjParam_invol] using h9 p hp) h10⟩)
      (fun i pbar hpbar => by rw [← (h0c pbar hpbar).2.2.2.2.2.2.1 i]; exact ((hJ2b i).1 pbar hpbar).1)
      i1 i2 (hUov i1 i2) (fun p hp => (hTOp_fib p hp).1 i1 i2)
  have hTOpBar_an : ∀ i1 i2, f4FamilyIsAnalytic 0 Ω'bar (U_ov_bar i1 i2) (fun pbar => TOp_bar pbar i1 i2) ∧ f4FamilyIsAnalytic 0 Ω'bar (U_ov_bar i1 i2) (fun pbar => f1ZAdjoint 0 (TOp_bar pbar i1 i2)) := fun i1 i2 =>
    hS2c.2 (R := R_bar) (R_bar := R) (J_aff := J_aff_bar) (J_aff_bar := J_aff) F hΩ'bar_o hΩ'bar_sub (by rw [hΩ'bar_inv]; exact hΩ'sub) (fun i => ⟨(hSwap i).2, (hSwap i).1⟩)
      (fun pbar hpbar => let hb := h0c pbar hpbar; let h := h0b (h4ConjParamV1 pbar) hpbar
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, h.2.2.2.2.1, hb.2.2.2.2.2.1,
         hb.2.2.2.2.2.2.1, by simpa only [Rbar, J_rev, s32_conjParam_invol] using h.2.2.2.2.2.2.1⟩)
      (fun i => ⟨(hUtgtBar i).1, (hUtgtBar i).2.1, (hUtgtBar i).2.2.1, fun pbar hpbar => (h0c pbar hpbar).2.2.2.2.2.2.1 i ▸ (hUtgtBar i).2.2.2 pbar hpbar, (hJ2b i).2.1⟩)
      (fun i => ⟨(hUtgt i).1, (hUtgt i).2.1, (hUtgt i).2.2.1, fun p hp => by rw [hΩ'bar_inv] at hp; exact (h0b p hp).2.2.2.2.2.2.1 i ▸ (hUtgt i).2.2.2 p hp, by rw [hΩ'bar_inv]; exact (hJ2a i).2.1⟩)
      (fun i => ⟨hJ2b_p i, (hJ2b i).2.2.1, fun Ω'' V_tgt V_rev m P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        (hJ2b i).2.2.2 Ω'' V_tgt V_rev m P h1 h2 h3 h4 h5 h6 h7 h8 (fun pbar hpbar => by simpa only [Rbar, J_rev, s32_conjParam_invol] using h9 pbar hpbar) h10⟩)
      (fun i p hp => by rw [hΩ'bar_inv] at hp; rw [← (h0b p hp).2.2.2.2.2.2.1 i]; exact ((hJ2a i).1 p hp).1)
      i1 i2 (by rw [hΩ'bar_inv]; exact hUovBar i1 i2) (fun pbar hpbar => (hTOpBar_fib pbar hpbar).1 i1 i2)
  have hZ_pkg := s32_ZOp_one_side hS2a hS2c hF1 hF8 hB2a hC2a (L := L) (R := R) (R_bar := R_bar) (J_aff := J_aff) (J_aff_bar := J_aff_bar) hΩ'o hSwap
    (fun p hp => let h := h0b p hp; ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (fun j => ⟨(hUsq j).1, (hUsq j).2.1, (hUsq j).2.2.1, (hUsq j).2.2.2.1, fun p hp =>
      ⟨(h0b p hp).2.2.2.2.2.2.2 j ▸ ((hUsq j).2.2.2.2 p hp).1, ((hUsq j).2.2.2.2 p hp).2⟩⟩)
    (fun j => ⟨(hUtgtBar j).1, (hUtgtBar j).2.1, fun pbar hpbar => (h0c pbar hpbar).2.2.2.2.2.2.1 j ▸ (hUtgtBar j).2.2.2 pbar hpbar⟩)
    (fun i => ⟨fun p hp => let h := hJ2a_p i p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, (hJ2a i).2.2.1⟩)
    (fun j => ⟨fun pbar hpbar => by rw [← (h0c pbar hpbar).2.2.2.2.2.2.1 j]; exact ((hJ2b j).1 pbar hpbar).1,
      fun c => ((hJ2b j).2.1 c).1⟩)
  have hZBar_pkg := s32_ZOp_one_side hS2a hS2c hF1 hF8 hB2a hC2a (L := L) (R := R_bar) (R_bar := R) (J_aff := J_aff_bar) (J_aff_bar := J_aff) hΩ'bar_o (fun i => ⟨(hSwap i).2, (hSwap i).1⟩)
    (fun pbar hpbar => let hb := h0c pbar hpbar; ⟨hb.1, hb.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩)
    (fun j => ⟨(hUsqBar j).1, (hUsqBar j).2.1, (hUsqBar j).2.2.1, (hUsqBar j).2.2.2.1, fun pbar hpbar =>
      ⟨(h0c pbar hpbar).2.2.2.2.2.2.2 j ▸ ((hUsqBar j).2.2.2.2 pbar hpbar).1, ((hUsqBar j).2.2.2.2 pbar hpbar).2⟩⟩)
    (fun j => ⟨(hUtgt j).1, (hUtgt j).2.1, fun p hp => by rw [hΩ'bar_inv] at hp; exact (h0b p hp).2.2.2.2.2.2.1 j ▸ (hUtgt j).2.2.2 p hp⟩)
    (fun i => ⟨fun pbar hpbar => let h := hJ2b_p i pbar hpbar; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, (hJ2b i).2.2.1⟩)
    (fun j => ⟨fun p hp => by rw [hΩ'bar_inv] at hp; rw [← (h0b p hp).2.2.2.2.2.2.1 j]; exact ((hJ2a j).1 p hp).1,
      fun c => by rw [hΩ'bar_inv]; exact ((hJ2a j).2.1 c).1⟩)
  refine ⟨TOp, TOp_bar, ZOp, ZOp_bar, ?_, hZ_pkg.1, hTOp_an, hZBar_pkg.1, hTOpBar_an, ?_, ?_⟩
  · intro e2 e3 e6 e10
    refine ⟨?_, ?_⟩
    · dsimp only [TOp_bar, TOp, Rbar_bar, Rbar, J_rev_bar, J_rev]; rw [e2, e3, e6, e10]
    · dsimp only [ZOp_bar, ZOp, ψ_sq_bar, ψ_sq]; rw [e2, e10]
  · intro p hp; let pbar := h4ConjParamV1 p
    have hpbar : pbar ∈ Ω'bar := by simpa [Ω'bar, pbar, Set.mem_preimage, s32_conjParam_invol] using hp
    have h0 := h0b p hp; have h0bar := h0c pbar hpbar
    refine ⟨fun i => ⟨((hJ2a i).1 p hp).1, ?_⟩, hZ_pkg.2 p hp, (hTOp_fib p hp).1, (hTOp_fib p hp).2⟩
    dsimp only; rw [h0.2.2.2.2.2.2.2 (chartSwap i)]
    refine s32_ZOp_coherence hS2c hF1 hB2a hC2a hSwap h0.1 h0.2.1 h0.2.2.2.2.2.1
      h0.2.2.2.2.2.2.1 (fun a => hJ2a_p a p hp)
      (fun j => by rw [← h0bar.2.2.2.2.2.2.1 j]; simpa only [Rbar_bar, J_rev_bar, pbar, s32_conjParam_invol] using ((hJ2b j).1 pbar hpbar).1)
      i ?_ ?_
    · have hZp := hZ_pkg.2 p hp (chartSwap i); dsimp only at hZp
      rw [h0.2.2.2.2.2.2.2 (chartSwap i)] at hZp
      refine ⟨hZp.1, fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP => ?_⟩
      rw [show JOp p i (f1ZConj (JOp_bar pbar (chartSwap i) (f1ZConj P))) = ψ_sq (chartSwap i) p P by dsimp only [ψ_sq, pbar]; rw [(hSwap i).2]]
      exact hZp.2 V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP
    · have hZbp := hZBar_pkg.2 pbar hpbar i; dsimp only at hZbp
      rw [h0bar.2.2.2.2.2.2.2 i] at hZbp
      refine ⟨hZbp.1, fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP => ?_⟩
      rw [show JOp_bar pbar (chartSwap i) (f1ZConj (JOp p i (f1ZConj P))) = ψ_sq_bar i pbar P by dsimp only [ψ_sq_bar, pbar]; rw [s32_conjParam_invol]]
      exact hZbp.2 V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP
  · intro pbar hpbar; let p := h4ConjParamV1 pbar
    have hp : p ∈ Ω' := hpbar
    have h0bar := h0c pbar hpbar; have h0 := h0b p hp
    refine ⟨fun i => ⟨((hJ2b i).1 pbar hpbar).1, ?_⟩, hZBar_pkg.2 pbar hpbar, (hTOpBar_fib pbar hpbar).1, (hTOpBar_fib pbar hpbar).2⟩
    dsimp only; rw [h0bar.2.2.2.2.2.2.2 (chartSwapBar i)]
    refine s32_ZOp_coherence hS2c hF1 hB2a hC2a (fun a => ⟨(hSwap a).2, (hSwap a).1⟩) h0bar.1 h0bar.2.1
      h0bar.2.2.2.2.2.1 h0bar.2.2.2.2.2.2.1 (fun a => hJ2b_p a pbar hpbar)
      (fun j => by rw [← h0.2.2.2.2.2.2.1 j]; simpa only [Rbar, J_rev, p, s32_conjParam_invol] using ((hJ2a j).1 p hp).1)
      i ?_ ?_
    · have hZbp := hZBar_pkg.2 pbar hpbar (chartSwapBar i); dsimp only at hZbp
      rw [h0bar.2.2.2.2.2.2.2 (chartSwapBar i)] at hZbp
      refine ⟨hZbp.1, fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP => ?_⟩
      rw [show JOp_bar pbar i (f1ZConj (JOp p (chartSwapBar i) (f1ZConj P))) = ψ_sq_bar (chartSwapBar i) pbar P by dsimp only [ψ_sq_bar, p]; rw [(hSwap i).1]]
      exact hZbp.2 V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP
    · have hZp := hZ_pkg.2 p hp i; dsimp only at hZp
      rw [h0.2.2.2.2.2.2.2 i] at hZp
      refine ⟨hZp.1, fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP => ?_⟩
      rw [show JOp p (chartSwapBar i) (f1ZConj (JOp_bar pbar i (f1ZConj P))) = ψ_sq i p P by dsimp only [ψ_sq, p]; rw [s32_conjParam_invol]]
      exact hZp.2 V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP

end ProjectiveTwistorEinsteinGerms.Cards

end
