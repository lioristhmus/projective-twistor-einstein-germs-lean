module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4a2a (`S_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1_v1`)

Slim assembly proving `T_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1` from
`S3.4a2a2` (`T_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1`) + `S3.2a` + `T_f_8 (7)`:
builds the exact algebraic jointly holomorphic inverse `JOp2_inv`, applies `T_f_8 (7)` to the
identity-phase automorphism `ψ` to obtain the jointly holomorphic normalized unitary Euler inner
unit `P_loc`, and verifies full intertwining on arbitrary open conic `(V_src, V_tgt)` via `T_h_4b2a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Minimal Operator, Conjugation, and Family-Analytic Helpers -/

private lemma s34g_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34g_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s34g_conjVec_invol p.1) (star_star p.2)

private lemma s34g_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)

private lemma s34g_conjPhase_cont :
    Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_snd))

private lemma s34g_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma s34g_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s34g_f1ConjPhaseSet_invol (U : Set F1PhasePt) :
    f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext ⟨y, p⟩; simp [f1ConjPhaseSet, s34g_conjVec_invol]

private lemma s34g_f1ConjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) := hU.preimage s34g_conjPhase_cont

private lemma s34g_f1ConjPhaseSet_conic {U : Set F1PhasePt} (hUc : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have h1 := hUc (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
  have h2 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => by simp [conjVec]
  change (conjVec q.1, conjVec (c • q.2)) ∈ U; rwa [h2]

private lemma s34g_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, s34g_conjVec_invol]

private lemma s34g_f1ZConj_eqOn {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) := fun d q hq => congrArg star (h d (conjVec q.1, conjVec q.2) hq)

private lemma s34g_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
        simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
        simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s34g_h2ConicTube_eq_lift (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s34g_p9ToH2_dist]

private lemma s34g_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34g_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, mul_assoc])

private lemma s34g_contactSymplect_hom (φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect φ cF (q.1, c • q.2) = ((f1ContactSymplect φ cF q).1, c • (f1ContactSymplect φ cF q).2) := by
  dsimp only [f1ContactSymplect]
  rw [s34g_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34g_contactToPhase_scale]

private lemma s34g_opCompPhaseMap_hom {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  dsimp only [opCompPhaseMap]
  rw [s34g_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34g_contactToPhase_scale]

private lemma s34g_conjPhaseMap_hom {Φ : F1PhasePt → F1PhasePt}
    (hHom : ∀ q, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (r : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    let s := Φ (conjVec r.1, conjVec (c • r.2))
    (conjVec s.1, conjVec s.2) =
      ((conjVec (Φ (conjVec r.1, conjVec r.2)).1), c • conjVec (Φ (conjVec r.1, conjVec r.2)).2) := by
  have h1 : conjVec (c • r.2) = star c • conjVec r.2 := funext fun i => by simp [conjVec]
  have h2 := hHom (conjVec r.1, conjVec r.2) (star c) (star_ne_zero.mpr hc)
  dsimp only at h2 ⊢; rw [h1, h2]
  exact Prod.ext rfl (funext fun i => by simp [conjVec])

private lemma s34g_phaseToContact_contOn :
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

private lemma s34g_h2ConicTube_open (y0 : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34g_h2ConicTube_eq_lift, isOpen_iff_mem_nhds]
  intro q ⟨hqS, hqB⟩
  have hOpenS : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  exact Filter.inter_mem (hOpenS.mem_nhds hqS)
    (((s34g_phaseToContact_contOn q hqS).continuousAt (hOpenS.mem_nhds hqS)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hqB))

private lemma s34g_h2ConicTube_conic (y0 : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34g_h2ConicTube_eq_lift]; intro q ⟨hqS, hqB⟩ c hc
  exact ⟨mul_ne_zero hc hqS, by rwa [s34g_phaseToContact_smul q hc]⟩

private lemma s34g_h2ConicTube_sub_sector (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r ⊆ f1ConicSector := by
  rw [s34g_h2ConicTube_eq_lift]; exact fun _ h => h.1

private lemma s34g_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hKc hKsub => hP.2.2.2.2 K hKc (hKsub.trans hSub)⟩

private lemma s34g_g5Unitary_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hU : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V P :=
  ⟨s34g_f1ZIsAnalytic_mono hVo hVc hSub hU.1,
   ⟨fun d hd q hq => hU.2.1.1 d hd q (hSub hq), fun q hq => hU.2.1.2 q (hSub hq)⟩,
   fun d q hq => hU.2.2.1 d q (hSub hq), fun d q hq => hU.2.2.2 d q (hSub hq)⟩

private lemma s34g_g5Unitary_conj
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hUo : IsOpen U) (hU : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj P) := by
  have hAn := hC2a.2.1.1 0 U P hU.1
  have hFU := hC2a.2.1.2.1 U P hU.2.1
  have hAdj := hC2a.2.1.2.2.2.1 U 0 P hU.1
  have hOne : f1ZConj f1ZOne = f1ZOne := by
    funext d y p; simp only [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
  have hMul1 := hC2a.2.1.2.2.1 U 0 0 (f1ZAdjoint 0 P) P (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U P hU.1) hU.1
  have hMul2 := hC2a.2.1.2.2.1 U 0 0 P (f1ZAdjoint 0 P) hU.1 (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U P hU.1)
  refine ⟨hAn, hFU, ?_, ?_⟩
  · exact s34g_f1ZEqOn_trans
      (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (f1ConjPhaseSet U) 0 0 _ _ _ _ (s34g_f1ConjPhaseSet_open hUo)
        (s34g_f1ZEqOn_symm hAdj) (fun _ _ _ => rfl))
      (s34g_f1ZEqOn_trans (s34g_f1ZEqOn_symm hMul1) (hOne ▸ s34g_f1ZConj_eqOn hU.2.2.1))
  · exact s34g_f1ZEqOn_trans
      (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (f1ConjPhaseSet U) 0 0 _ _ _ _ (s34g_f1ConjPhaseSet_open hUo)
        (fun _ _ _ => rfl) (s34g_f1ZEqOn_symm hAdj))
      (s34g_f1ZEqOn_trans (s34g_f1ZEqOn_symm hMul2) (hOne ▸ s34g_f1ZConj_eqOn hU.2.2.2))

private lemma s34g_g5Unitary_adj
    (hF1 : T_f_1_local_model_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hUo : IsOpen U) (hU : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 P) ∧ f1ZEqOn U (f1ZAdjoint 0 (f1ZAdjoint 0 P)) P := by
  have hAdjAn := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U P hU.1
  have hAdjFU : f1FirstUnitClass U (f1ZAdjoint 0 P) := by
    refine ⟨hAdjAn.1, fun q hq => ?_⟩
    have h0 := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hU.1.2 hU.1.2).2.2.2.2.1 q hq
    change f1DropAdjoint (f1ToDrop 0 P) 0 q.1 q.2 = 1
    rw [h0]; simp [f1ToDrop, hU.2.1.2 q hq]
  have hAdjInvol : f1ZEqOn U (f1ZAdjoint 0 (f1ZAdjoint 0 P)) P := by
    intro d q hq
    by_cases hd : d ≤ 0
    · have h0 := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hU.1.2 hU.1.2).2.2.1 (0 - d).toNat q hq
      have hDrop : f1ToDrop 0 (f1ZAdjoint 0 P) = f1DropAdjoint (f1ToDrop 0 P) := by
        funext k y p; dsimp only [f1ToDrop, f1ZAdjoint, f1OfDrop]
        have hle : (0 : ℤ) - (k : ℤ) ≤ 0 := by omega
        simp only [hle, ↓reduceIte]; congr 1; omega
      change f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 (f1ZAdjoint 0 P))) d q.1 q.2 = P d q.1 q.2
      rw [hDrop]; simp only [f1OfDrop, hd, ↓reduceIte, h0, f1ToDrop]
      congr 1; omega
    · have hd' : 0 < d := by omega
      change f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 (f1ZAdjoint 0 P))) d q.1 q.2 = P d q.1 q.2
      simp only [f1OfDrop, hd, ↓reduceIte]
      exact (hU.1.1 d hd' q hq).symm
  refine ⟨⟨hAdjAn, hAdjFU,
    s34g_f1ZEqOn_trans (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 0 _ _ _ _ hUo hAdjInvol (fun _ _ _ => rfl)) hU.2.2.2,
    s34g_f1ZEqOn_trans (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 0 _ _ _ _ hUo (fun _ _ _ => rfl) hAdjInvol) hU.2.2.1⟩,
    hAdjInvol⟩

private lemma s34g_const_familyIsAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma s34g_familyIsAnalytic_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ' : IsOpen Ω') (hSubΩ : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hSubU : U' ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hP.1.2.2.2.1 p (hSubΩ hp) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun p hp q hq c hc => (hP.1.2.2.2.2 r).2 p (hSubΩ hp) q (hSubU hq) c hc⟩⟩,
   fun S K hSc hSsub hKc hKsub => hP.2 S K hSc (hSsub.trans hSubΩ) hKc (hKsub.trans hSubU)⟩

private lemma s34g_familyIsAnalytic_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ p ∈ Ω, f1ZEqOn U (P p) (Q p)) :
    f4FamilyIsAnalytic m Ω U Q :=
  ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1,
    fun p hp d hd q hq => (hEq p hp d q hq).symm.trans (hP.1.2.2.2.1 p hp d hd q hq),
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).congr
        (Filter.eventuallyEq_of_mem ((hP.1.1.prod hP.1.2.1).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        change Q p (m - r) q.1 (c • q.2) = c ^ (m - r) * Q p (m - r) q.1 q.2
        rw [← hEq p hp _ _ (hP.1.2.2.1 q hq c hc), ← hEq p hp _ _ hq]
        exact (hP.1.2.2.2.2 r).2 p hp q hq c hc⟩⟩,
   fun S K hSc hSsub hKc hKsub => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K hSc hSsub hKc hKsub
     exact ⟨M, A, hM, hA, fun p hp => ⟨hM, hA, fun r q hq => by
       change ‖Q p (m - r) q.1 q.2‖ ≤ _; rw [← hEq p (hSsub hp) _ _ (hKsub hq)]; exact (hG p hp).2.2 r q hq⟩⟩⟩

private lemma s34g_familyIsAnalytic_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hQ : f4FamilyIsAnalytic m Ω U Q) :
    f4FamilyIsAnalytic m Ω U (fun p => f1ZSub (P p) (Q p)) :=
  ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1,
    fun p hp d hd q hq => by dsimp only [f1ZSub]; rw [hP.1.2.2.2.1 p hp d hd q hq, hQ.1.2.2.2.1 p hp d hd q hq, sub_self],
    fun r => ⟨(hP.1.2.2.2.2 r).1.sub (hQ.1.2.2.2.2 r).1, fun p hp q hq c hc => by
      have h1 := (hP.1.2.2.2.2 r).2 p hp q hq c hc
      have h2 := (hQ.1.2.2.2.2 r).2 p hp q hq c hc
      change P p (m - r) q.1 (c • q.2) = c ^ (m - r) * P p (m - r) q.1 q.2 at h1
      change Q p (m - r) q.1 (c • q.2) = c ^ (m - r) * Q p (m - r) q.1 q.2 at h2
      change P p (m - r) q.1 (c • q.2) - Q p (m - r) q.1 (c • q.2) =
        c ^ (m - r) * (P p (m - r) q.1 q.2 - Q p (m - r) q.1 q.2)
      rw [h1, h2]; ring⟩⟩,
   fun S K hSc hSsub hKc hKsub => by
     obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2 S K hSc hSsub hKc hKsub
     obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2 S K hSc hSsub hKc hKsub
     refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
       fun p hp => ⟨add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r q hq => ?_⟩⟩
     change ‖P p (m - r) q.1 q.2 - Q p (m - r) q.1 q.2‖ ≤ _
     calc ‖P p (m - r) q.1 q.2 - Q p (m - r) q.1 q.2‖
         ≤ ‖P p (m - r) q.1 q.2‖ + ‖Q p (m - r) q.1 q.2‖ := norm_sub_le _ _
       _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
           add_le_add ((hG1 p hp).2.2 r q hq) ((hG2 p hp).2.2 r q hq)
       _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
           gcongr; exact le_max_left _ _; exact le_max_right _ _
       _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma s34g_familyIsAnalytic_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {p : E} (hp : p ∈ Ω) : f1ZIsAnalytic m U (P p) :=
  ⟨hP.1.2.2.2.1 p hp, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => ((hP.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 p hp⟩,
   fun K hKc hKsub => by
     obtain ⟨M, A, _, _, hG⟩ := hP.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hKsub
     exact ⟨M, A, hG p rfl⟩⟩

private lemma s34g_sheafLocal_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (h1 : D_src' ⊆ D_src) (h2 : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hVs hTo hTc hVt hMap => hS Vs Vt hSo hSc (hVs.trans h1) hTo hTc (hVt.trans h2) hMap

private lemma s34g_sheafLocal_congr_phase {D_src D_tgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ₁ Φ₂ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ₁) (hEq : ∀ q ∈ D_tgt, Φ₁ q = Φ₂ q) :
    f1IsSheafLocalOpMap D_src D_tgt φ Φ₂ := by
  intro Vs Vt hSo hSc hVs hTo hTc hVt hMap2
  have hL := hS Vs Vt hSo hSc hVs hTo hTc hVt fun q hq => by rw [hEq q (hVt hq)]; exact hMap2 hq
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
    fun q hq => by rw [(hL.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hEq q (hVt hq)]⟩, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩

private lemma s34g_preimage_open_conic {U T : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hTo : IsOpen T) (hTc : f1IsConic T)
    (hCont : ContinuousOn Φ U) (hHom : ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) :
    IsOpen (Φ ⁻¹' T ∩ U) ∧ f1IsConic (Φ ⁻¹' T ∩ U) :=
  ⟨by rw [Set.inter_comm]; exact hCont.isOpen_inter_preimage hUo hTo,
   fun q ⟨hqT, hqU⟩ c hc => ⟨by change Φ (q.1, c • q.2) ∈ T; rw [hHom q hqU c hc]; exact hTc _ hqT c hc, hUc q hqU c hc⟩⟩

private lemma s34g_adUnit_cancel (hF1 : T_f_1_local_model_v1)
    (h4a : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V W : Set F1PhasePt} {Z U X A : F1ZSym} {m : ℤ}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVsec : V ⊆ f1ConicSector)
    (hWo : IsOpen W) (hWc : f1IsConic W) (hWV : W ⊆ V)
    (hZu : g5IsNormalizedUnitary V Z) (hUu : g5IsNormalizedUnitary V U)
    (hUadj1 : f1ZEqOn V (f1ZAdjoint 0 U) Z) (hUadj2 : f1ZEqOn V U (f1ZAdjoint 0 Z))
    (hA : f1ZIsAnalytic m W A)
    (hX : f1ZEqOn W X (f1ZProd m 0 (f1ZProd 0 m Z A) (f1ZAdjoint 0 Z))) :
    f1ZEqOn W (h4AdUnit V U X) A := by
  have hAd_Z := h4a.2.2.1 V Z hVo hVc hVsec hZu.1 hZu.2.1 hZu.2.2.1 hZu.2.2.2
  have hAd_U := h4a.2.2.1 V U hVo hVc hVsec hUu.1 hUu.2.1 hUu.2.2.1 hUu.2.2.2
  have h1 : f1ZEqOn W (h4AdUnit V U X) (h4AdUnit V U (h4AdUnit V Z A)) :=
    (hAd_U.1 W W hWo hWc hWV hWo hWc hWV (Set.mapsTo_id W)).1 _ _
      (s34g_f1ZEqOn_trans hX (s34g_f1ZEqOn_symm (hAd_Z.2 W m A hWo hWc hWV hA).1))
  have hMid_an : f1ZIsAnalytic m W (h4AdUnit V Z A) :=
    ((hAd_Z.1 W W hWo hWc hWV hWo hWc hWV (Set.mapsTo_id W)).2.2.2.2.1 m A hA).1
  have hZadj := s34g_g5Unitary_adj hF1 hB2a hVo hZu
  have hAd_Zadj := (h4a.2.2.1 V (f1ZAdjoint 0 Z) hVo hVc hVsec
    hZadj.1.1 hZadj.1.2.1 hZadj.1.2.2.1 hZadj.1.2.2.2).2 W m _ hWo hWc hWV hMid_an
  have hProd_eq : f1ZEqOn W
      (f1ZProd m 0 (f1ZProd 0 m U (h4AdUnit V Z A)) (f1ZAdjoint 0 U))
      (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 Z) (h4AdUnit V Z A)) (f1ZAdjoint 0 (f1ZAdjoint 0 Z))) :=
    hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W m 0 _ _ _ _ hWo
      (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W 0 m _ _ _ _ hWo
        (fun d q hq => hUadj2 d q (hWV hq)) (fun _ _ _ => rfl))
      (s34g_f1ZEqOn_trans (fun d q hq => hUadj1 d q (hWV hq))
        (s34g_f1ZEqOn_symm (fun d q hq => hZadj.2 d q (hWV hq))))
  have h2 : f1ZEqOn W (h4AdUnit V U (h4AdUnit V Z A)) (h4AdUnit V (f1ZAdjoint 0 Z) (h4AdUnit V Z A)) :=
    s34g_f1ZEqOn_trans (hAd_U.2 W m _ hWo hWc hWV hMid_an).1
      (s34g_f1ZEqOn_trans hProd_eq (s34g_f1ZEqOn_symm hAd_Zadj.1))
  exact s34g_f1ZEqOn_trans h1 (s34g_f1ZEqOn_trans h2 (hAd_Z.2 W m A hWo hWc hWV hA).2.1)

private lemma s34g_psi_eq_g5Ad (hF1 : T_f_1_local_model_v1)
    (h4a : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U_loc V_tgt : Set F1PhasePt} {ψ : F1ZSym → F1ZSym} {P B : F1ZSym} {m : ℤ}
    (hUo : IsOpen U_loc) (hUsec : U_loc ⊆ f1ConicSector)
    (hVto : IsOpen V_tgt) (hVtc : f1IsConic V_tgt) (hVt_sub : V_tgt ⊆ U_loc)
    (hP_unit : g5IsNormalizedUnitary U_loc P)
    (hPsi_sl : f1IsSheafLocalOpMap U_loc U_loc ψ id)
    (hFixY : ∀ c : Fin 3, f1ZEqOn V_tgt (ψ (f1ZCoordY c)) (g5Ad P 0 (f1ZCoordY c)))
    (hB_an : f1ZIsAnalytic m V_tgt B) :
    f1ZEqOn V_tgt (ψ B) (g5Ad P m B) := by
  have hP_adj_u := s34g_g5Unitary_adj hF1 hB2a hUo hP_unit
  have hP_vt : g5IsNormalizedUnitary V_tgt P := s34g_g5Unitary_mono hVto hVtc hVt_sub hP_unit
  have hPadj_vt : g5IsNormalizedUnitary V_tgt (f1ZAdjoint 0 P) := s34g_g5Unitary_mono hVto hVtc hVt_sub hP_adj_u.1
  have hAd_P := h4a.2.2.1 V_tgt P hVto hVtc (hVt_sub.trans hUsec) hP_vt.1 hP_vt.2.1 hP_vt.2.2.1 hP_vt.2.2.2
  have hAd_Padj := h4a.2.2.1 V_tgt (f1ZAdjoint 0 P) hVto hVtc (hVt_sub.trans hUsec)
    hPadj_vt.1 hPadj_vt.2.1 hPadj_vt.2.2.1 hPadj_vt.2.2.2
  have hChi_sl : f1IsSheafLocalOpMap V_tgt V_tgt (fun X => h4AdUnit V_tgt (f1ZAdjoint 0 P) (ψ X)) id :=
    hB2a.2.2.2.2.1 V_tgt V_tgt V_tgt ψ (h4AdUnit V_tgt (f1ZAdjoint 0 P)) id id
      hVto hVtc continuousOn_id (fun _ _ _ _ => rfl) (Set.mapsTo_id V_tgt)
      (s34g_sheafLocal_mono hPsi_sl hVt_sub hVt_sub) hAd_Padj.1
  have hChi_fix : ∀ c : Fin 3, f1ZEqOn V_tgt (h4AdUnit V_tgt (f1ZAdjoint 0 P) (ψ (f1ZCoordY c))) (f1ZCoordY c) := fun c => by
    have hYc_V := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hVto hVtc).2.1 c
    have h1 : f1ZEqOn V_tgt (ψ (f1ZCoordY c)) (h4AdUnit V_tgt P (f1ZCoordY c)) :=
      s34g_f1ZEqOn_trans (hFixY c) (s34g_f1ZEqOn_symm (hAd_P.2 V_tgt 0 (f1ZCoordY c) hVto hVtc subset_rfl hYc_V).1)
    exact s34g_f1ZEqOn_trans ((hAd_Padj.1 V_tgt V_tgt hVto hVtc subset_rfl hVto hVtc subset_rfl (Set.mapsTo_id V_tgt)).1 _ _ h1)
      (hAd_P.2 V_tgt 0 (f1ZCoordY c) hVto hVtc subset_rfl hYc_V).2.1
  have hChi_B := hB2a.2.2.2.2.2.1 V_tgt _ hVto hVtc (hVt_sub.trans hUsec) hChi_sl hChi_fix m _ hB_an
  have hPsiB_an : f1ZIsAnalytic m V_tgt (ψ B) :=
    ((hPsi_sl V_tgt V_tgt hVto hVtc hVt_sub hVto hVtc hVt_sub (Set.mapsTo_id V_tgt)).2.2.2.2.1 m _ hB_an).1
  exact s34g_f1ZEqOn_trans (s34g_f1ZEqOn_symm (hAd_P.2 V_tgt m _ hVto hVtc subset_rfl hPsiB_an).2.2)
    (s34g_f1ZEqOn_trans
      ((hAd_P.1 V_tgt V_tgt hVto hVtc subset_rfl hVto hVtc subset_rfl (Set.mapsTo_id V_tgt)).1 _ _ hChi_B)
      (hAd_P.2 V_tgt m _ hVto hVtc subset_rfl hB_an).1)

private lemma s34g_intertwine_fiber {ι : Type} {n₁ n₂ : ℕ} {Lam : ℂ}
    (hF1 : T_f_1_local_model_v1)
    (h4a : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {O_p Obar_p : IndependentOperatorTuple ι}
    {Rbar₁ : IndependentOperatorTuple (Fin n₁)}
    {R₂_bar Rbar₂ : IndependentOperatorTuple (Fin n₂)}
    {a₁ a₂ b₁ b₂ : ι} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {JOp₁_p JOp₂_p JOp₂b_p phiInv_b1_p JOp2_inv_p ψ_p : F1ZSym → F1ZSym}
    {ZOp₂b_p U_z_p P_loc_p : F1ZSym}
    {Φ_J1_p Φ_b_p ΦInv_b_p Φ_a_p Φ_J2_p Φ_J2inv_p : F1PhasePt → F1PhasePt}
    {U_loc V_1 V_2 V_3 U_sq₂_bar_i2 Dsq_bar_i2 Dt1_p Dt2_p : Set F1PhasePt}
    (hO_p : IsIndependentOperatorObjectV2 Lam O_p)
    (hObar_p : IsIndependentOperatorObjectV2 Lam Obar_p)
    (hUloc_o : IsOpen U_loc) (hUloc_sec : U_loc ⊆ f1ConicSector)
    (hV1_o : IsOpen V_1) (hV1_c : f1IsConic V_1)
    (hV2_o : IsOpen V_2) (hV2_c : f1IsConic V_2) (hV2_sec : V_2 ⊆ f1ConicSector)
    (hV2_sqb : V_2 ⊆ f1ConjPhaseSet U_sq₂_bar_i2)
    (hV3_o : IsOpen V_3) (hV3_c : f1IsConic V_3)
    (hUsq2b_o : IsOpen U_sq₂_bar_i2) (hUsq2b_c : f1IsConic U_sq₂_bar_i2)
    (hUsq2b_dsq : U_sq₂_bar_i2 ⊆ Dsq_bar_i2)
    (hUsq2b_uop : U_sq₂_bar_i2 ⊆ R₂_bar.UOp i₂)
    (hDt1_sub : U_loc ⊆ Dt1_p) (hOOp1_sub : U_loc ⊆ O_p.OOp b₁ b₂)
    (hV1_U1 : V_1 ⊆ Rbar₁.UOp i₁) (hV1_Oa : V_1 ⊆ Obar_p.OOp a₁ a₂)
    (hV2_Ua : V_2 ⊆ Obar_p.UOp a₂) (hV3_Ub2 : V_3 ⊆ O_p.UOp b₂) (hV3_Dt2 : V_3 ⊆ Dt2_p)
    (hMap_b : Set.MapsTo Φ_b_p U_loc V_3) (hMap_J1 : Set.MapsTo Φ_J1_p U_loc V_1)
    (hMap_a : Set.MapsTo Φ_a_p V_1 V_2)
    (hΦInv_b_cont : ContinuousOn ΦInv_b_p V_3)
    (hΦInv_b_hom : ∀ q ∈ V_3, ∀ c : ℂ, c ≠ 0 → ΦInv_b_p (q.1, c • q.2) = ((ΦInv_b_p q).1, c • (ΦInv_b_p q).2))
    (hΦJ2i_cont : ContinuousOn Φ_J2inv_p V_2)
    (hΦJ2i_hom : ∀ q ∈ V_2, ∀ c : ℂ, c ≠ 0 → Φ_J2inv_p (q.1, c • q.2) = ((Φ_J2inv_p q).1, c • (Φ_J2inv_p q).2))
    (hΦa_cont : ContinuousOn Φ_a_p V_1)
    (hΦa_hom : ∀ q ∈ V_1, ∀ c : ℂ, c ≠ 0 → Φ_a_p (q.1, c • q.2) = ((Φ_a_p q).1, c • (Φ_a_p q).2))
    (hLeft_b : ∀ q ∈ U_loc, ΦInv_b_p (Φ_b_p q) = q)
    (hRight_b : ∀ z ∈ V_3, Φ_b_p (ΦInv_b_p z) = z)
    (hLeft_J2 : ∀ z ∈ V_3, Φ_J2inv_p (Φ_J2_p z) = z)
    (hRight_J2 : ∀ r ∈ V_2, Φ_J2_p (Φ_J2inv_p r) = r)
    (hPhaseEq_p : ∀ q ∈ U_loc, Φ_a_p (Φ_J1_p q) = Φ_J2_p (Φ_b_p q))
    (hSL_J1 : f1IsSheafLocalOpMap (Rbar₁.UOp i₁) Dt1_p JOp₁_p Φ_J1_p)
    (hSL_J2 : f1IsSheafLocalOpMap (Rbar₂.UOp i₂) Dt2_p JOp₂_p Φ_J2_p)
    (hSL_J2inv : f1IsSheafLocalOpMap V_3 V_2 JOp2_inv_p Φ_J2inv_p)
    (hSL_psi : f1IsSheafLocalOpMap U_loc U_loc ψ_p id)
    (hΦb_eq : Φ_b_p = f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂))
    (hΦa_eq : Φ_a_p = f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂))
    (hPsi_def : ∀ A, ψ_p A = JOp₁_p (Obar_p.phiOp a₁ a₂ (JOp2_inv_p (phiInv_b1_p A))))
    (hJ2inv_def : ∀ B, JOp2_inv_p B = h4AdUnit V_2 U_z_p (f1ZConj (JOp₂b_p (f1ZConj B))))
    (hInv_b_law : ∀ W_3 V_tgt, IsOpen W_3 → f1IsConic W_3 → W_3 ⊆ V_3 →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_loc →
      Set.MapsTo Φ_b_p V_tgt W_3 → Set.MapsTo ΦInv_b_p W_3 V_tgt →
      ∀ m B, f1ZIsAnalytic m W_3 B → f1ZEqOn W_3 (phiInv_b1_p (O_p.phiOp b₁ b₂ B)) B)
    (hZ_u_big : g5IsNormalizedUnitary Dsq_bar_i2 ZOp₂b_p)
    (hZ_sq_law : ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ R₂_bar.UOp i₂ →
      IsOpen Vt → f1IsConic Vt → Vt ⊆ Dsq_bar_i2 → Vt ⊆ Vs →
      ∀ m B, f1ZIsAnalytic m Vs B → f1ZEqOn Vt (JOp₂b_p (f1ZConj (JOp₂_p (f1ZConj B)))) (g5Ad ZOp₂b_p m B))
    (hUz_u : g5IsNormalizedUnitary V_2 U_z_p)
    (hUz_adj1 : f1ZEqOn V_2 (f1ZAdjoint 0 U_z_p) (f1ZConj ZOp₂b_p))
    (hUz_adj2 : f1ZEqOn V_2 U_z_p (f1ZAdjoint 0 (f1ZConj ZOp₂b_p)))
    (hP_unit : g5IsNormalizedUnitary U_loc P_loc_p)
    (hP_coord : ∀ c : Fin 3, f1ZEqOn U_loc (ψ_p (f1ZCoordY c)) (g5Ad P_loc_p 0 (f1ZCoordY c)))
    (V_src V_tgt : Set F1PhasePt)
    (hVso : IsOpen V_src) (hVsc : f1IsConic V_src) (hVs_sub : V_src ⊆ Rbar₂.UOp i₂)
    (hVto : IsOpen V_tgt) (hVtc : f1IsConic V_tgt) (hVt_sub : V_tgt ⊆ U_loc)
    (hMap_R : Set.MapsTo (fun q => Φ_J2_p (Φ_b_p q)) V_tgt V_src)
    (m : ℤ) (A : F1ZSym) (hA : f1ZIsAnalytic m V_src A) :
    f1ZEqOn V_tgt (JOp₁_p (Obar_p.phiOp a₁ a₂ A)) (g5Ad P_loc_p m (O_p.phiOp b₁ b₂ (JOp₂_p A))) := by
  let W_3 : Set F1PhasePt := ΦInv_b_p ⁻¹' V_tgt ∩ V_3
  have ⟨hW3_o, hW3_c⟩ := s34g_preimage_open_conic hV3_o hV3_c hVto hVtc hΦInv_b_cont hΦInv_b_hom
  have hMap_b_W3 : Set.MapsTo Φ_b_p V_tgt W_3 := fun q hq =>
    ⟨by change ΦInv_b_p (Φ_b_p q) ∈ V_tgt; rwa [hLeft_b q (hVt_sub hq)], hMap_b (hVt_sub hq)⟩
  have hMap_J2_W3 : Set.MapsTo Φ_J2_p W_3 V_src := fun z hz => by
    have h1 := hMap_R hz.1; dsimp only at h1; rwa [hRight_b z hz.2] at h1
  let W_2 : Set F1PhasePt := Φ_J2inv_p ⁻¹' W_3 ∩ V_2
  have ⟨hW2_o, hW2_c⟩ := s34g_preimage_open_conic hV2_o hV2_c hW3_o hW3_c hΦJ2i_cont hΦJ2i_hom
  have hW2_sub_Vs : W_2 ⊆ V_src := fun r hr => by
    have h1 := hMap_J2_W3 hr.1; rwa [hRight_J2 r hr.2] at h1
  let W_1 : Set F1PhasePt := Φ_a_p ⁻¹' W_2 ∩ V_1
  have ⟨hW1_o, hW1_c⟩ := s34g_preimage_open_conic hV1_o hV1_c hW2_o hW2_c hΦa_cont hΦa_hom
  have hMap_J1_W1 : Set.MapsTo Φ_J1_p V_tgt W_1 := fun q hq => by
    refine ⟨⟨?_, hMap_a (hMap_J1 (hVt_sub hq))⟩, hMap_J1 (hVt_sub hq)⟩
    change Φ_J2inv_p (Φ_a_p (Φ_J1_p q)) ∈ W_3
    rw [hPhaseEq_p q (hVt_sub hq), hLeft_J2 (Φ_b_p q) (hMap_b (hVt_sub hq))]
    exact hMap_b_W3 hq
  have hJ2A_an : f1ZIsAnalytic m W_3 (JOp₂_p A) :=
    ((hSL_J2 V_src W_3 hVso hVsc hVs_sub hW3_o hW3_c (Set.inter_subset_right.trans hV3_Dt2) hMap_J2_W3).2.2.2.2.1 m A hA).1
  have hB_an : f1ZIsAnalytic m V_tgt (O_p.phiOp b₁ b₂ (JOp₂_p A)) :=
    ((hO_p.2.1 b₁ b₂ W_3 V_tgt hW3_o hW3_c (Set.inter_subset_right.trans hV3_Ub2)
      hVto hVtc (hVt_sub.trans hOOp1_sub) (hΦb_eq ▸ hMap_b_W3)).2.2.2.2.1 m _ hJ2A_an).1
  have hInv_b : f1ZEqOn W_3 (phiInv_b1_p (O_p.phiOp b₁ b₂ (JOp₂_p A))) (JOp₂_p A) :=
    hInv_b_law W_3 V_tgt hW3_o hW3_c Set.inter_subset_right hVto hVtc hVt_sub hMap_b_W3 (fun _ h => h.1) m _ hJ2A_an
  have hInv_J2 : f1ZEqOn W_2 (JOp2_inv_p (JOp₂_p A)) A := by
    have hA_W2 : f1ZIsAnalytic m W_2 A := s34g_f1ZIsAnalytic_mono hW2_o hW2_c hW2_sub_Vs hA
    have hW2b_sq : f1ConjPhaseSet W_2 ⊆ U_sq₂_bar_i2 := fun _ hq => by
      have h := hV2_sqb hq.2
      change (conjVec (conjVec _), conjVec (conjVec _)) ∈ U_sq₂_bar_i2 at h
      rwa [s34g_conjVec_invol, s34g_conjVec_invol] at h
    have hSq_b := hZ_sq_law (f1ConjPhaseSet W_2) (f1ConjPhaseSet W_2)
      (s34g_f1ConjPhaseSet_open hW2_o) (s34g_f1ConjPhaseSet_conic hW2_c) (hW2b_sq.trans hUsq2b_uop)
      (s34g_f1ConjPhaseSet_open hW2_o) (s34g_f1ConjPhaseSet_conic hW2_c) (hW2b_sq.trans hUsq2b_dsq)
      subset_rfl m (f1ZConj A) (hC2a.2.1.1 m W_2 A hA_W2)
    have hConj_sq : f1ZEqOn W_2 (f1ZConj (JOp₂b_p (f1ZConj (JOp₂_p A))))
        (f1ZProd m 0 (f1ZProd 0 m (f1ZConj ZOp₂b_p) A) (f1ZAdjoint 0 (f1ZConj ZOp₂b_p))) := by
      have hC1 : f1ZEqOn W_2 (f1ZConj (JOp₂b_p (f1ZConj (JOp₂_p A)))) (f1ZConj (g5Ad ZOp₂b_p m (f1ZConj A))) := by
        have h := s34g_f1ZConj_eqOn hSq_b; rw [s34g_f1ConjPhaseSet_invol] at h
        simpa only [s34g_f1ZConj_invol] using h
      have hZ_an_W2b : f1ZIsAnalytic 0 (f1ConjPhaseSet W_2) ZOp₂b_p :=
        s34g_f1ZIsAnalytic_mono (s34g_f1ConjPhaseSet_open hW2_o) (s34g_f1ConjPhaseSet_conic hW2_c)
          (hW2b_sq.trans hUsq2b_dsq) hZ_u_big.1
      have hZ_adj_an := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (f1ConjPhaseSet W_2) _ hZ_an_W2b
      have hProd1 := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m (f1ConjPhaseSet W_2) _ _ hZ_an_W2b (hC2a.2.1.1 m W_2 A hA_W2)
      have hC2 := hC2a.2.1.2.2.1 (f1ConjPhaseSet W_2) m 0 _ _ (zero_add m ▸ hProd1) hZ_adj_an
      have hC3 := hC2a.2.1.2.2.1 (f1ConjPhaseSet W_2) 0 m _ _ hZ_an_W2b (hC2a.2.1.1 m W_2 A hA_W2)
      have hC4 := hC2a.2.1.2.2.2.1 (f1ConjPhaseSet W_2) 0 _ hZ_an_W2b
      rw [s34g_f1ConjPhaseSet_invol] at hC2 hC3 hC4; rw [s34g_f1ZConj_invol] at hC3
      exact s34g_f1ZEqOn_trans hC1 (s34g_f1ZEqOn_trans hC2
        (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_2 m 0 _ _ _ _ hW2_o hC3 hC4))
    have hZbar_u : g5IsNormalizedUnitary V_2 (f1ZConj ZOp₂b_p) :=
      s34g_g5Unitary_mono hV2_o hV2_c hV2_sqb
        (s34g_g5Unitary_conj hB2a hC2a hUsq2b_o (s34g_g5Unitary_mono hUsq2b_o hUsq2b_c hUsq2b_dsq hZ_u_big))
    rw [hJ2inv_def]
    exact s34g_adUnit_cancel hF1 h4a hB2a hV2_o hV2_c hV2_sec hW2_o hW2_c Set.inter_subset_right
      hZbar_u hUz_u hUz_adj1 hUz_adj2 hA_W2 hConj_sq
  have hChain_2 : f1ZEqOn W_2 (JOp2_inv_p (phiInv_b1_p (O_p.phiOp b₁ b₂ (JOp₂_p A)))) A :=
    s34g_f1ZEqOn_trans
      ((hSL_J2inv W_3 W_2 hW3_o hW3_c Set.inter_subset_right hW2_o hW2_c Set.inter_subset_right
        (fun _ hr => hr.1)).1 _ _ hInv_b) hInv_J2
  have hChain_1 : f1ZEqOn W_1
      (Obar_p.phiOp a₁ a₂ (JOp2_inv_p (phiInv_b1_p (O_p.phiOp b₁ b₂ (JOp₂_p A))))) (Obar_p.phiOp a₁ a₂ A) :=
    (hObar_p.2.1 a₁ a₂ W_2 W_1 hW2_o hW2_c (Set.inter_subset_right.trans hV2_Ua)
      hW1_o hW1_c (Set.inter_subset_right.trans hV1_Oa) (fun _ hs => by rw [← hΦa_eq]; exact hs.1)).1 _ _ hChain_2
  have hChain_0 : f1ZEqOn V_tgt (ψ_p (O_p.phiOp b₁ b₂ (JOp₂_p A))) (JOp₁_p (Obar_p.phiOp a₁ a₂ A)) := by
    rw [hPsi_def]
    exact (hSL_J1 W_1 V_tgt hW1_o hW1_c (Set.inter_subset_right.trans hV1_U1)
      hVto hVtc (hVt_sub.trans hDt1_sub) hMap_J1_W1).1 _ _ hChain_1
  have hPsi_eq_Ad : f1ZEqOn V_tgt (ψ_p (O_p.phiOp b₁ b₂ (JOp₂_p A))) (g5Ad P_loc_p m (O_p.phiOp b₁ b₂ (JOp₂_p A))) :=
    s34g_psi_eq_g5Ad hF1 h4a hB2a hUloc_o hUloc_sec hVto hVtc hVt_sub hP_unit hSL_psi
      (fun c d q hq => hP_coord c d q (hVt_sub hq)) hB_an
  exact s34g_f1ZEqOn_trans (s34g_f1ZEqOn_symm hChain_0) hPsi_eq_Ad

private lemma s34g_build_P_loc {k : ℕ} {ι : Type} {n₁ n₂ : ℕ}
    (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (h4a : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Rbar₁ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁)}
    {R₂_bar Rbar₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂)}
    {J_rev₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym}
    {JOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym}
    {ZOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym}
    {phiInv_b1 : H1PassiveParameterV1 k → F1ZSym → F1ZSym}
    {a₁ a₂ : ι} {i₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {Ω_loc : Set (H1PassiveParameterV1 k)}
    {U_loc V_1 V_2 V_3 U_sq₂_bar_i2 : Set F1PhasePt}
    {Dt1 Dsq2b : H1PassiveParameterV1 k → Set F1PhasePt}
    {Φ_J1 Φ_b ΦInv_b Φ_a Φ_J2 Φ_J2_bar Φ_J2inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    (hΩloc_o : IsOpen Ω_loc)
    (hUloc_o : IsOpen U_loc) (hUloc_c : f1IsConic U_loc) (hUloc_sec : U_loc ⊆ f1ConicSector)
    (hV1_o : IsOpen V_1) (hV1_c : f1IsConic V_1)
    (hV2_o : IsOpen V_2) (hV2_c : f1IsConic V_2) (hV2_sqb : V_2 ⊆ f1ConjPhaseSet U_sq₂_bar_i2) (hV2_sec : V_2 ⊆ f1ConicSector)
    (hV3_o : IsOpen V_3) (hV3_c : f1IsConic V_3)
    (hUsq2b_o : IsOpen U_sq₂_bar_i2) (hUsq2b_c : f1IsConic U_sq₂_bar_i2)
    (hΦa_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_a x.1 x.2) (Ω_loc ×ˢ V_1))
    (hΦJ2inv_cont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J2inv x.1 x.2) (Ω_loc ×ˢ V_2))
    (hΦInv_b_hom : ∀ p q (c : ℂ), c ≠ 0 → ΦInv_b p (q.1, c • q.2) = ((ΦInv_b p q).1, c • (ΦInv_b p q).2))
    (hΦa_hom : ∀ p q (c : ℂ), c ≠ 0 → Φ_a p (q.1, c • q.2) = ((Φ_a p q).1, c • (Φ_a p q).2))
    (hΦJ2inv_hom : ∀ p q (c : ℂ), c ≠ 0 → Φ_J2inv p (q.1, c • q.2) = ((Φ_J2inv p q).1, c • (Φ_J2inv p q).2))
    (hΦJ2inv_eq : ∀ p r, Φ_J2inv p r =
      let s := Φ_J2_bar (h4ConjParamV1 p) (conjVec r.1, conjVec r.2); (conjVec s.1, conjVec s.2))
    (hΦa_eq : ∀ p, Φ_a p = f1ContactSymplect ((h4ConjParamOpV1 O p).phiY a₁ a₂) ((h4ConjParamOpV1 O p).cY a₁ a₂))
    (hPhiInv_an : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_loc V_3 (fun p => phiInv_b1 p (f1ZCoordY c)))
    (hJOp2b_fam : ∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_3) P →
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) (fun pb => JOp₂_bar pb j₂ (P pb)))
    (hObar_fam : ∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) P →
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_1) (fun pb => (O pb.1 pb.2).phiOp a₁ a₂ (P pb)))
    (hJOp1_fam : ∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 Ω_loc V_1 P →
      f4FamilyIsAnalytic 0 Ω_loc U_loc (fun p => JOp₁ p i₁ (P p)))
    (hZ_an : f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) U_sq₂_bar_i2 (fun pb => ZOp₂_bar pb i₂))
    (hZ_adj_an : f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) U_sq₂_bar_i2 (fun pb => f1ZAdjoint 0 (ZOp₂_bar pb i₂)))
    (hPerP : ∀ p ∈ Ω_loc,
      IsIndependentOperatorObjectV2 (L p.1 p.2) (h4ConjParamOpV1 O p) ∧
      U_sq₂_bar_i2 ⊆ Dsq2b (h4ConjParamV1 p) ∧
      g5IsNormalizedUnitary (Dsq2b (h4ConjParamV1 p)) (ZOp₂_bar (h4ConjParamV1 p) i₂) ∧
      f1IsSheafLocalOpMap ((Rbar₂_bar (h4ConjParamV1 p)).UOp j₂)
        (opCompDtgt (Rbar₂_bar (h4ConjParamV1 p)) (R₂_bar (h4ConjParamV1 p)) (J_rev₂_bar (h4ConjParamV1 p)) j₂ i₂)
        (JOp₂_bar (h4ConjParamV1 p) j₂) (Φ_J2_bar (h4ConjParamV1 p)) ∧
      V_3 ⊆ f1ConjPhaseSet ((Rbar₂_bar (h4ConjParamV1 p)).UOp j₂) ∧
      V_2 ⊆ f1ConjPhaseSet (opCompDtgt (Rbar₂_bar (h4ConjParamV1 p)) (R₂_bar (h4ConjParamV1 p)) (J_rev₂_bar (h4ConjParamV1 p)) j₂ i₂) ∧
      f1IsSheafLocalOpMap ((Rbar₁ p).UOp i₁) (Dt1 p) (JOp₁ p i₁) (Φ_J1 p) ∧
      U_loc ⊆ Dt1 p ∧ V_1 ⊆ (Rbar₁ p).UOp i₁ ∧ V_1 ⊆ (h4ConjParamOpV1 O p).OOp a₁ a₂ ∧
      V_2 ⊆ (h4ConjParamOpV1 O p).UOp a₂ ∧
      Set.MapsTo (Φ_b p) U_loc V_3 ∧ Set.MapsTo (Φ_J1 p) U_loc V_1 ∧ Set.MapsTo (Φ_a p) V_1 V_2 ∧
      ContinuousOn (ΦInv_b p) V_3 ∧ f1IsSheafLocalOpMap U_loc V_3 (phiInv_b1 p) (ΦInv_b p) ∧
      (∀ q ∈ U_loc, ΦInv_b p (Φ_b p q) = q) ∧ (∀ z ∈ V_3, Φ_J2inv p (Φ_J2 p z) = z) ∧
      (∀ q ∈ U_loc, Φ_a p (Φ_J1 p q) = Φ_J2 p (Φ_b p q))) :
    let U_z : H1PassiveParameterV1 k → F1ZSym := fun p => f1ZConj (f1ZAdjoint 0 (ZOp₂_bar (h4ConjParamV1 p) i₂))
    let JOp2_inv : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p B =>
      h4AdUnit V_2 (U_z p) (f1ZConj (JOp₂_bar (h4ConjParamV1 p) j₂ (f1ZConj B)))
    let ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p A =>
      JOp₁ p i₁ ((h4ConjParamOpV1 O p).phiOp a₁ a₂ (JOp2_inv p (phiInv_b1 p A)))
    let P_loc : H1PassiveParameterV1 k → F1ZSym := fun p => f1EulerInnerUnit (f4CoordDiff ψ p)
    f4FamilyIsAnalytic 0 Ω_loc U_loc P_loc ∧
    f4FamilyIsAnalytic 0 Ω_loc U_loc (fun p => f1ZAdjoint 0 (P_loc p)) ∧
    ∀ p ∈ Ω_loc,
      g5IsNormalizedUnitary V_2 (U_z p) ∧
      f1ZEqOn V_2 (f1ZAdjoint 0 (U_z p)) (f1ZConj (ZOp₂_bar (h4ConjParamV1 p) i₂)) ∧
      f1ZEqOn V_2 (U_z p) (f1ZAdjoint 0 (f1ZConj (ZOp₂_bar (h4ConjParamV1 p) i₂))) ∧
      f1IsSheafLocalOpMap V_3 V_2 (JOp2_inv p) (Φ_J2inv p) ∧
      f1IsSheafLocalOpMap U_loc U_loc (ψ p) id ∧
      g5IsNormalizedUnitary U_loc (P_loc p) ∧
      (∀ c : Fin 3, f1ZEqOn U_loc (ψ p (f1ZCoordY c)) (g5Ad (P_loc p) 0 (f1ZCoordY c))) := by
  intro U_z JOp2_inv ψ P_loc
  have hUz_unit : ∀ p ∈ Ω_loc, g5IsNormalizedUnitary V_2 (U_z p) ∧
      f1ZEqOn V_2 (f1ZAdjoint 0 (U_z p)) (f1ZConj (ZOp₂_bar (h4ConjParamV1 p) i₂)) ∧
      f1ZEqOn V_2 (U_z p) (f1ZAdjoint 0 (f1ZConj (ZOp₂_bar (h4ConjParamV1 p) i₂))) := fun p hp => by
    obtain ⟨_, hSub, hZ_u_big, _⟩ := hPerP p hp
    have hZ_u : g5IsNormalizedUnitary U_sq₂_bar_i2 (ZOp₂_bar (h4ConjParamV1 p) i₂) :=
      s34g_g5Unitary_mono hUsq2b_o hUsq2b_c hSub hZ_u_big
    have hZ_adj := s34g_g5Unitary_adj hF1 hB2a hUsq2b_o hZ_u
    have hUz_u_big := s34g_g5Unitary_conj hB2a hC2a hUsq2b_o hZ_adj.1
    have hAdj1 : f1ZEqOn (f1ConjPhaseSet U_sq₂_bar_i2) (f1ZAdjoint 0 (U_z p)) (f1ZConj (ZOp₂_bar (h4ConjParamV1 p) i₂)) :=
      s34g_f1ZEqOn_trans (s34g_f1ZEqOn_symm (hC2a.2.1.2.2.2.1 U_sq₂_bar_i2 0 _ hZ_adj.1.1))
        (s34g_f1ZConj_eqOn hZ_adj.2)
    have hAdj2 : f1ZEqOn (f1ConjPhaseSet U_sq₂_bar_i2) (U_z p) (f1ZAdjoint 0 (f1ZConj (ZOp₂_bar (h4ConjParamV1 p) i₂))) :=
      hC2a.2.1.2.2.2.1 U_sq₂_bar_i2 0 _ hZ_u.1
    exact ⟨s34g_g5Unitary_mono hV2_o hV2_c hV2_sqb hUz_u_big,
      fun d q hq => hAdj1 d q (hV2_sqb hq), fun d q hq => hAdj2 d q (hV2_sqb hq)⟩
  have hJOp2inv_sl : ∀ p ∈ Ω_loc, f1IsSheafLocalOpMap V_3 V_2 (JOp2_inv p) (Φ_J2inv p) := fun p hp => by
    obtain ⟨_, _, _, hJ2b_sl, hV3_in_src, hV2_in_tgt, _⟩ := hPerP p hp
    have hConj_sl := hC2a.2.1.2.2.2.2 ((Rbar₂_bar (h4ConjParamV1 p)).UOp j₂)
      (opCompDtgt (Rbar₂_bar (h4ConjParamV1 p)) (R₂_bar (h4ConjParamV1 p)) (J_rev₂_bar (h4ConjParamV1 p)) j₂ i₂)
      (JOp₂_bar (h4ConjParamV1 p) j₂) (Φ_J2_bar (h4ConjParamV1 p)) hJ2b_sl
    have hAd_sl := (h4a.2.2.1 V_2 (U_z p) hV2_o hV2_c hV2_sec
      (hUz_unit p hp).1.1 (hUz_unit p hp).1.2.1 (hUz_unit p hp).1.2.2.1 (hUz_unit p hp).1.2.2.2).1
    have hRaw := hB2a.2.2.2.2.1 V_3 V_2 V_2 _ _ (Φ_J2inv p) id hV2_o hV2_c
      (hΦJ2inv_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp, hq⟩))
      (fun q _ c hc => hΦJ2inv_hom p q c hc)
      (Set.mapsTo_id V_2)
      (s34g_sheafLocal_congr_phase (s34g_sheafLocal_mono hConj_sl hV3_in_src hV2_in_tgt)
        (fun r _ => (hΦJ2inv_eq p r).symm))
      hAd_sl
    exact hRaw
  have hPsi_sl : ∀ p ∈ Ω_loc, f1IsSheafLocalOpMap U_loc U_loc (ψ p) id := fun p hp => by
    obtain ⟨hObar_p, _, _, _, _, _, hJ1_sl, hDt1_sub, hV1_U1, hV1_Oa, hV2_Ua,
      hMap_b, hMap_J1, hMap_a, hΦInv_b_cont, hPhiInv_sl, hLeft_b, hLeft_J2, hPhaseEq_p⟩ := hPerP p hp
    let V_3p : Set F1PhasePt := (ΦInv_b p) ⁻¹' U_loc ∩ V_3
    have ⟨hV3p_o, hV3p_c⟩ := s34g_preimage_open_conic hV3_o hV3_c hUloc_o hUloc_c hΦInv_b_cont
      (fun q _ c hc => hΦInv_b_hom p q c hc)
    let V_2p : Set F1PhasePt := (Φ_J2inv p) ⁻¹' V_3p ∩ V_2
    have hΦJ2i_cont_p : ContinuousOn (Φ_J2inv p) V_2 :=
      hΦJ2inv_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp, hq⟩)
    have ⟨hV2p_o, hV2p_c⟩ := s34g_preimage_open_conic hV2_o hV2_c hV3p_o hV3p_c hΦJ2i_cont_p
      (fun q _ c hc => hΦJ2inv_hom p q c hc)
    let V_1p : Set F1PhasePt := (Φ_a p) ⁻¹' V_2p ∩ V_1
    have hΦa_cont_p : ContinuousOn (Φ_a p) V_1 :=
      hΦa_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp, hq⟩)
    have ⟨hV1p_o, hV1p_c⟩ := s34g_preimage_open_conic hV1_o hV1_c hV2p_o hV2p_c hΦa_cont_p
      (fun q _ c hc => hΦa_hom p q c hc)
    have hJ1_maps_1p : Set.MapsTo (Φ_J1 p) U_loc V_1p := fun q hq => by
      refine ⟨⟨?_, hMap_a (hMap_J1 hq)⟩, hMap_J1 hq⟩
      change Φ_J2inv p (Φ_a p (Φ_J1 p q)) ∈ V_3p
      rw [hPhaseEq_p q hq, hLeft_J2 (Φ_b p q) (hMap_b hq)]
      exact ⟨by change ΦInv_b p (Φ_b p q) ∈ U_loc; rwa [hLeft_b q hq], hMap_b hq⟩
    have hS1 : f1IsSheafLocalOpMap U_loc V_2p (fun A => JOp2_inv p (phiInv_b1 p A)) (fun r => ΦInv_b p (Φ_J2inv p r)) :=
      hB2a.2.2.2.2.1 U_loc V_3p V_2p (phiInv_b1 p) (JOp2_inv p) (ΦInv_b p) (Φ_J2inv p)
        hV3p_o hV3p_c (hΦInv_b_cont.mono Set.inter_subset_right)
        (fun q _ c hc => hΦInv_b_hom p q c hc) (fun _ hr => hr.1)
        (s34g_sheafLocal_mono hPhiInv_sl subset_rfl Set.inter_subset_right)
        (s34g_sheafLocal_mono (hJOp2inv_sl p hp) Set.inter_subset_right Set.inter_subset_right)
    have hObar_sl : f1IsSheafLocalOpMap V_2p V_1p ((h4ConjParamOpV1 O p).phiOp a₁ a₂) (Φ_a p) := by
      rw [hΦa_eq p]
      exact s34g_sheafLocal_mono (hObar_p.2.1 a₁ a₂) (Set.inter_subset_right.trans hV2_Ua) (Set.inter_subset_right.trans hV1_Oa)
    have hS2 : f1IsSheafLocalOpMap U_loc V_1p
        (fun A => (h4ConjParamOpV1 O p).phiOp a₁ a₂ (JOp2_inv p (phiInv_b1 p A)))
        (fun s => ΦInv_b p (Φ_J2inv p (Φ_a p s))) :=
      hB2a.2.2.2.2.1 U_loc V_2p V_1p _ ((h4ConjParamOpV1 O p).phiOp a₁ a₂)
        (fun r => ΦInv_b p (Φ_J2inv p r)) (Φ_a p) hV2p_o hV2p_c
        ((hΦInv_b_cont.mono Set.inter_subset_right).comp (hΦJ2i_cont_p.mono Set.inter_subset_right) (fun _ hr => hr.1))
        (fun q _ c hc => by rw [hΦJ2inv_hom p q c hc, hΦInv_b_hom p _ c hc])
        (fun _ hs => hs.1) hS1 hObar_sl
    have hS3 : f1IsSheafLocalOpMap U_loc U_loc (ψ p) (fun q => ΦInv_b p (Φ_J2inv p (Φ_a p (Φ_J1 p q)))) :=
      hB2a.2.2.2.2.1 U_loc V_1p U_loc _ (JOp₁ p i₁)
        (fun s => ΦInv_b p (Φ_J2inv p (Φ_a p s))) (Φ_J1 p) hV1p_o hV1p_c
        (((hΦInv_b_cont.mono Set.inter_subset_right).comp (hΦJ2i_cont_p.mono Set.inter_subset_right) (fun _ hr => hr.1)).comp
          (hΦa_cont_p.mono Set.inter_subset_right) (fun _ hs => hs.1))
        (fun q _ c hc => by rw [hΦa_hom p q c hc, hΦJ2inv_hom p _ c hc, hΦInv_b_hom p _ c hc])
        hJ1_maps_1p hS2 (s34g_sheafLocal_mono hJ1_sl (Set.inter_subset_right.trans hV1_U1) hDt1_sub)
    exact s34g_sheafLocal_congr_phase hS3 fun q hq => by
      rw [hPhaseEq_p q hq, hLeft_J2 (Φ_b p q) (hMap_b hq), hLeft_b q hq]; rfl
  have hDiff_an : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_loc U_loc (fun p => f4CoordDiff ψ p c) := fun c => by
    let Ω_loc_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_loc
    have hΩlb_o : IsOpen Ω_loc_bar := hΩloc_o.preimage s34g_h4ConjParam_cont
    have hEq_invol : h4ConjParamV1 ⁻¹' Ω_loc_bar = Ω_loc := by ext p; simp [Ω_loc_bar, s34g_h4ConjParam_invol]
    have hA3c : f4FamilyIsAnalytic 0 Ω_loc_bar (f1ConjPhaseSet V_3)
        (fun pb => f1ZConj (phiInv_b1 (h4ConjParamV1 pb) (f1ZCoordY c))) :=
      hS32a.1.1 0 Ω_loc_bar V_3 _ hΩlb_o (by rw [hEq_invol]; exact hPhiInv_an c)
    have hA2_raw : f4FamilyIsAnalytic 0 Ω_loc V_2
        (fun p => f1ZConj (JOp₂_bar (h4ConjParamV1 p) j₂ (f1ZConj (phiInv_b1 p (f1ZCoordY c))))) := by
      have h1 := hS32a.1.1 0 Ω_loc (f1ConjPhaseSet V_2) _ hΩloc_o (hJOp2b_fam _ hA3c)
      rw [s34g_f1ConjPhaseSet_invol] at h1
      simpa only [s34g_h4ConjParam_invol] using h1
    have hUz_an : f4FamilyIsAnalytic 0 Ω_loc V_2 U_z :=
      s34g_familyIsAnalytic_mono hΩloc_o subset_rfl hV2_o hV2_c hV2_sqb
        (hS32a.1.1 0 Ω_loc U_sq₂_bar_i2 (fun pb => f1ZAdjoint 0 (ZOp₂_bar pb i₂)) hΩloc_o hZ_adj_an)
    have hUz_adj_an : f4FamilyIsAnalytic 0 Ω_loc V_2 (fun p => f1ZAdjoint 0 (U_z p)) :=
      s34g_familyIsAnalytic_congr
        (s34g_familyIsAnalytic_mono hΩloc_o subset_rfl hV2_o hV2_c hV2_sqb
          (hS32a.1.1 0 Ω_loc U_sq₂_bar_i2 (fun pb => ZOp₂_bar pb i₂) hΩloc_o hZ_an))
        (fun p hp => s34g_f1ZEqOn_symm (hUz_unit p hp).2.1)
    have hA2 : f4FamilyIsAnalytic 0 Ω_loc V_2 (fun p => JOp2_inv p (phiInv_b1 p (f1ZCoordY c))) :=
      hS32a.2.2.1 Ω_loc V_2 U_z hΩloc_o hV2_o hV2_c hV2_sec hUz_an hUz_adj_an
        (fun p hp => (hUz_unit p hp).1) 0 _ hA2_raw
    have hA2c : f4FamilyIsAnalytic 0 Ω_loc_bar (f1ConjPhaseSet V_2)
        (fun pb => f1ZConj (JOp2_inv (h4ConjParamV1 pb) (phiInv_b1 (h4ConjParamV1 pb) (f1ZCoordY c)))) :=
      hS32a.1.1 0 Ω_loc_bar V_2 _ hΩlb_o (by rwa [hEq_invol])
    have hA1 : f4FamilyIsAnalytic 0 Ω_loc V_1
        (fun p => (h4ConjParamOpV1 O p).phiOp a₁ a₂ (JOp2_inv p (phiInv_b1 p (f1ZCoordY c)))) := by
      have h1 := hS32a.1.1 0 Ω_loc (f1ConjPhaseSet V_1) _ hΩloc_o (hObar_fam _ hA2c)
      rw [s34g_f1ConjPhaseSet_invol] at h1
      simpa only [h4ConjParamOpV1, conjOpTuple, s34g_h4ConjParam_invol] using h1
    exact s34g_familyIsAnalytic_sub (hJOp1_fam _ hA1)
      (s34g_const_familyIsAnalytic hΩloc_o ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_loc hUloc_o hUloc_c).2.1 c))
  have hF8_res := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω_loc U_loc ψ hΩloc_o hUloc_o hUloc_c hUloc_sec
    (fun p hp V hVsub hVo hVc => hPsi_sl p hp V V hVo hVc hVsub hVo hVc hVsub (Set.mapsTo_id V)) hDiff_an
  refine ⟨hF8_res.1, hF8_res.2.1, fun p hp => ?_⟩
  exact ⟨(hUz_unit p hp).1, (hUz_unit p hp).2.1, (hUz_unit p hp).2.2,
    hJOp2inv_sl p hp, hPsi_sl p hp,
    ⟨s34g_familyIsAnalytic_at hF8_res.1 hp, (hF8_res.2.2.1 p hp).1,
      (hF8_res.2.2.1 p hp).2.1, (hF8_res.2.2.1 p hp).2.2.1⟩,
    fun c => (hF8_res.2.2.1 p hp).2.2.2.2.1 0 (f1ZCoordY c)
      ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_loc hUloc_o hUloc_c).2.1 c)⟩

/-! ### Section 2: Main Proof (`S_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1_v1`) -/

set_option maxHeartbeats 1200000 in
theorem S_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (h4a : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hPhase : T_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1) :
    T_h_4c2d_lorentz_family_local_gluing_holo_v1_projective_v1 := by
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
    Ωbar₁ Ωbar₂ Rbar₁ Rbar₂ J_rev₁ J_rev₂ j₁ j₂ a₁ a₂ b₁ b₂ p₀bar y₁₀ y₂₀ q₁ q₂ qbar₁ qbar₂
    hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hp₀ hIn1_0 hIn2_0 hq1_sq hq2_sq hqb1_sq hqb2_sq
    hβ1_i hβ1_j hβ1_p hβ1_q hβ2_i hβ2_j hβ2_p hβ2_q
  let Rbar₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) := fun pb => conjOpTuple (R₂ (h4ConjParamV1 pb))
  let J_rev₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) := fun pb => conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
  let Φ_J1 : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁
  let Φ_J2 : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
  let Φ_J2_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pb => opCompPhaseMap (Rbar₂_bar pb) (J_rev₂_bar pb) j₂ i₂
  let Φ_J2inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p r =>
    let s := Φ_J2_bar (h4ConjParamV1 p) (conjVec r.1, conjVec r.2); (conjVec s.1, conjVec s.2)
  let Φ_b : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect ((O p.1 p.2).phiY b₁ b₂) ((O p.1 p.2).cY b₁ b₂)
  let ΦInv_b : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect ((O p.1 p.2).phiY b₂ b₁) ((O p.1 p.2).cY b₂ b₁)
  let Φ_a : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect ((h4ConjParamOpV1 O p).phiY a₁ a₂) ((h4ConjParamOpV1 O p).cY a₁ a₂)
  have hSw2i : chartSwap₂_bar j₂ = i₂ := (hCh2.2.2.2.1 i₂).2
  have hUtgt2 := hCh2.2.2.2.2.2.2.2.2.1 i₂; have hUsq2 := hCh2.2.2.2.2.2.2.2.2.2.1 j₂
  have hUtgt2b := hCh2b.2.2.2.2.2.2.2.2.1 j₂; have hUsq2b := hCh2b.2.2.2.2.2.2.2.2.2.1 i₂
  have hCh1_3 := hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCh2_3 := hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCh2b_2Z := hCh2b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₂
  have hCh2b_3 := hCh2b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Ω_loc, r, V_1, V_2, V_3, phiInv_b1, hPh⟩ :=
    hPhase F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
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
      p₀ i₁ i₂ ab1 ab2 z₀ β₁ β₂
      hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hp₀ hIn1_0 hIn2_0 hq1_sq hq2_sq hqb1_sq hqb2_sq
      hβ1_i hβ1_j hβ1_p hβ1_q hβ2_i hβ2_j hβ2_p hβ2_q
  have hΩloc_o := hPh.1; have hp₀_Ωloc := hPh.2.1; have hΩloc_sub12 := hPh.2.2.1
  have hr := hPh.2.2.2.1; have hUloc_sq1 := hPh.2.2.2.2.1
  have hPhV := hPh.2.2.2.2.2
  have hV1_o := hPhV.1; have hV1_c := hPhV.2.1
  have hV2_o := hPhV.2.2.1; have hV2_c := hPhV.2.2.2.1
  have hV2_sqb := hPhV.2.2.2.2.1; have hV2_sec := hPhV.2.2.2.2.2.1
  have hPh3 := hPhV.2.2.2.2.2.2
  have hV3_o := hPh3.1; have hV3_c := hPh3.2.1; have hV3_sq2 := hPh3.2.2.1
  have hΦJ1_cont := hPh3.2.2.2.1; have hΦb_cont := hPh3.2.2.2.2.1
  have hΦa_cont := hPh3.2.2.2.2.2.1; have hΦJ2inv_cont := hPh3.2.2.2.2.2.2.1
  have hPhF := hPh3.2.2.2.2.2.2.2
  have hPhiInv_an := hPhF.1; have hJOp2b_fam := hPhF.2.1
  have hObar_fam := hPhF.2.2.1; have hJOp1_fam := hPhF.2.2.2.1; have hFib := hPhF.2.2.2.2
  let U_loc : Set F1PhasePt := h2ConicTube (p9ToH2Pt y₁₀) r
  have hUloc_o : IsOpen U_loc := s34g_h2ConicTube_open y₁₀ r
  have hUloc_c : f1IsConic U_loc := s34g_h2ConicTube_conic y₁₀ r
  have hUloc_sec : U_loc ⊆ f1ConicSector := s34g_h2ConicTube_sub_sector y₁₀ r
  have hΩlb_o : IsOpen (h4ConjParamV1 ⁻¹' Ω_loc) := hΩloc_o.preimage s34g_h4ConjParam_cont
  have hΩlb_sub2 : h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ωbar₂ := fun pb hpb => by
    change h4ConjParamV1 pb ∈ Ω₂; exact (hΩloc_sub12 hpb).2
  have hBuild := s34g_build_P_loc (L := L) (O := O) (Rbar₁ := Rbar₁) (R₂_bar := R₂_bar)
    (Rbar₂_bar := Rbar₂_bar) (J_rev₂_bar := J_rev₂_bar)
    (JOp₁ := JOp₁) (JOp₂_bar := JOp₂_bar) (ZOp₂_bar := ZOp₂_bar) (phiInv_b1 := phiInv_b1)
    (a₁ := a₁) (a₂ := a₂) (i₁ := i₁) (i₂ := i₂) (j₂ := j₂)
    (Dt1 := fun p => opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁)
    (Dsq2b := fun pb => opPairedRealDsqV1 (R₂_bar pb) (R₂ (h4ConjParamV1 pb))
      (J_aff₂_bar pb) (J_aff₂ (h4ConjParamV1 pb)) chartSwap₂ i₂)
    (Φ_J1 := Φ_J1) (Φ_b := Φ_b) (ΦInv_b := ΦInv_b) (Φ_a := Φ_a)
    (Φ_J2 := Φ_J2) (Φ_J2_bar := Φ_J2_bar) (Φ_J2inv := Φ_J2inv)
    hF1 hF8 h4a hB2a hC2a hS32a
    hΩloc_o hUloc_o hUloc_c hUloc_sec hV1_o hV1_c hV2_o hV2_c hV2_sqb hV2_sec hV3_o hV3_c
    hUsq2b.1 hUsq2b.2.1 hΦa_cont hΦJ2inv_cont
    (fun p q c hc => s34g_contactSymplect_hom _ _ q hc)
    (fun p q c hc => s34g_contactSymplect_hom _ _ q hc)
    (fun p q c hc => s34g_conjPhaseMap_hom (fun r c' hc' => s34g_opCompPhaseMap_hom _ _ _ _ r hc') q hc)
    (fun _ _ => rfl) (fun _ => rfl)
    hPhiInv_an hJOp2b_fam hObar_fam hJOp1_fam
    (s34g_familyIsAnalytic_mono hΩlb_o hΩlb_sub2 hUsq2b.1 hUsq2b.2.1 subset_rfl hCh2b_2Z.2.1)
    (s34g_familyIsAnalytic_mono hΩlb_o hΩlb_sub2 hUsq2b.1 hUsq2b.2.1 subset_rfl hCh2b_2Z.2.2.1)
    (fun p hp => by
      have h12 := hΩloc_sub12 hp
      have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34g_h4ConjParam_invol]; exact h12.2
      have hFp := hFib p hp; have hFp2 := hFp.2.2.2.2.2.2.2.2.2; have hFp3 := hFp2.2.2.2.2.2
      refine ⟨hFp.2.1, hUsq2b.2.2.2.2 _ hpb2, ((hCh2b_3 _ hpb2).2.1 i₂).1,
        by simpa only [hSw2i] using ((hCh2b_3 _ hpb2).1 j₂).1,
        fun q hq => ?_, fun q hq => ?_,
        ((hCh1_3 p h12.1).1 i₁).1, hFp.2.2.1, hFp.2.2.2.2.1, hFp.2.2.2.2.2.1, hFp.2.2.2.2.2.2.1,
        hFp2.1, hFp2.2.1, hFp2.2.2.1, hFp2.2.2.2.2.1, hFp3.1, hFp3.2.1, hFp3.2.2.2.1, hFp3.2.2.2.2.2.2⟩
      · have h := hUtgt2.2.2.2 p h12.2 (by have h' := hUsq2.2.2.2.1 (hV3_sq2 hq); rwa [hSw2i] at h')
        change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ (R₂ (h4ConjParamV1 (h4ConjParamV1 p))).UOp j₂
        rw [s34g_h4ConjParam_invol, s34g_conjVec_invol, s34g_conjVec_invol]; exact h.1
      · have h := hUtgt2b.2.2.2 _ hpb2 (hUsq2b.2.2.2.1 (hV2_sqb hq)); rwa [hSw2i] at h)
  dsimp only at hBuild
  let U_z : H1PassiveParameterV1 k → F1ZSym := fun p => f1ZConj (f1ZAdjoint 0 (ZOp₂_bar (h4ConjParamV1 p) i₂))
  let JOp2_inv : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p B =>
    h4AdUnit V_2 (U_z p) (f1ZConj (JOp₂_bar (h4ConjParamV1 p) j₂ (f1ZConj B)))
  let ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p A =>
    JOp₁ p i₁ ((h4ConjParamOpV1 O p).phiOp a₁ a₂ (JOp2_inv p (phiInv_b1 p A)))
  let P_loc : H1PassiveParameterV1 k → F1ZSym := fun p => f1EulerInnerUnit (f4CoordDiff ψ p)
  refine ⟨Ω_loc, r, P_loc, hΩloc_o, hp₀_Ωloc, hΩloc_sub12, hr, hUloc_sq1,
    hBuild.1, hBuild.2.1, hΦJ1_cont, hΦb_cont, fun p hp => ?_⟩
  have h12 := hΩloc_sub12 hp
  have hFp := hFib p hp; have hFp2 := hFp.2.2.2.2.2.2.2.2.2; have hFp3 := hFp2.2.2.2.2.2
  have hBp := hBuild.2.2 p hp
  refine ⟨hFp.2.2.1, hFp.2.2.2.1, fun q hq => hV3_sq2 (hFp2.1 hq), fun q hq => hFp.2.2.2.2.2.1 (hFp2.2.1 hq),
    hFp3.2.2.2.2.2.2, hBp.2.2.2.2.2.1, ?_⟩
  intro V_src V_tgt hVso hVsc hVs_sub hVto hVtc hVt_sub hMap_R m A hA
  have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34g_h4ConjParam_invol]; exact h12.2
  exact s34g_intertwine_fiber (Rbar₁ := Rbar₁ p) (R₂_bar := R₂_bar (h4ConjParamV1 p))
    (Rbar₂ := Rbar₂ p) (i₁ := i₁) (i₂ := i₂)
    hF1 h4a hB2a hC2a hFp.1 hFp.2.1 hUloc_o hUloc_sec hV1_o hV1_c hV2_o hV2_c hV2_sec hV2_sqb
    hV3_o hV3_c hUsq2b.1 hUsq2b.2.1 (hUsq2b.2.2.2.2 _ hpb2)
    (fun q hq => by have h := hUtgt2b.2.2.2 _ hpb2 (hUsq2b.2.2.2.1 hq); rw [hSw2i] at h; exact h.1)
    hFp.2.2.1 hFp.2.2.2.1 hFp.2.2.2.2.1 hFp.2.2.2.2.2.1 hFp.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.1
    hFp2.1 hFp2.2.1 hFp2.2.2.1
    hFp2.2.2.2.2.1 (fun q _ c hc => s34g_contactSymplect_hom _ _ q hc)
    (hΦJ2inv_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp, hq⟩))
    (fun q _ c hc => s34g_conjPhaseMap_hom (fun r c' hc' => s34g_opCompPhaseMap_hom _ _ _ _ r hc') q hc)
    (hΦa_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp, hq⟩))
    (fun q _ c hc => s34g_contactSymplect_hom _ _ q hc)
    hFp3.2.1 hFp3.2.2.1 hFp3.2.2.2.1 hFp3.2.2.2.2.1 hFp3.2.2.2.2.2.2
    ((hCh1_3 p h12.1).1 i₁).1 ((hCh2_3 p h12.2).1 i₂).1 hBp.2.2.2.1 hBp.2.2.2.2.1
    rfl rfl (fun _ => rfl) (fun _ => rfl) hFp3.2.2.2.2.2.1
    ((hCh2b_3 _ hpb2).2.1 i₂).1
    (fun Vs Vt h1 h2 h3 h4 h5 h6 h7 m' B hB => by
      have h := ((hCh2b_3 _ hpb2).2.1 i₂).2 Vs Vt h1 h2 h3 h4 h5 h6 h7 m' B hB
      simpa only [s34g_h4ConjParam_invol] using h)
    hBp.1 hBp.2.1 hBp.2.2.1 hBp.2.2.2.2.2.1 hBp.2.2.2.2.2.2
    V_src V_tgt hVso hVsc hVs_sub hVto hVtc hVt_sub hMap_R m A hA

end ProjectiveTwistorEinsteinGerms.Cards

end
