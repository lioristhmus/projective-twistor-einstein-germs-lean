module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

/-! # Proof of S3.4a2a1 (`S_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1_v1`) -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix
private lemma s34a2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := funext fun i => star_star (v i)
private lemma s34a2_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s34a2_conjVec_invol p.1) (star_star p.2)

private lemma s34a2_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk (continuous_star.comp continuous_snd)
private lemma s34a2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm
private lemma s34a2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma s34a2_f1ConjPhaseSet_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext ⟨y, p⟩; simp [f1ConjPhaseSet, s34a2_conjVec_invol]
private lemma s34a2_conjPhase_cont : Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_snd))
private lemma s34a2_f1ConjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (f1ConjPhaseSet U) := hU.preimage s34a2_conjPhase_cont
private lemma s34a2_f1ConjPhaseSet_conic {U : Set F1PhasePt} (hUc : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have h1 := hUc (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
  have h2 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => by simp [conjVec]
  change (conjVec q.1, conjVec (c • q.2)) ∈ U; rwa [h2]
private lemma s34a2_f1ConjPhaseSet_sector {U : Set F1PhasePt} (hUs : U ⊆ f1ConicSector) :
    f1ConjPhaseSet U ⊆ f1ConicSector := fun _q hq => star_ne_zero.mp (hUs hq)
private lemma s34a2_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s34a2_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩
private lemma s34a2_p1p1Same_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ} (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' := by
  have hf : ∀ {a b : Bool} {u v : ℂ}, P1Same a u b v → (a ≠ b → u ≠ 0) ∧ p1FactorCoord a b u = v := fun {a b u v} huv => by
    rcases huv with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact ⟨fun h => absurd rfl h, by simp [p1FactorCoord]⟩
    · exact ⟨fun _ => hu, by simp only [p1FactorCoord, hne, ↓reduceIte, hinv]⟩
  exact ⟨(hf h.1).1, (hf h.2).1, Prod.ext (hf h.1).2 (hf h.2).2⟩
private lemma s34a2_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  have hf : ∀ {a b : Bool} {u : ℂ}, (a ≠ b → u ≠ 0) → P1Same a u b (p1FactorCoord a b u) := fun {a b u} hu => by
    by_cases h : a = b
    · subst h; exact Or.inl ⟨rfl, by simp [p1FactorCoord]⟩
    · exact Or.inr ⟨h, hu h, by simp [p1FactorCoord, h]⟩
  exact ⟨hf h1, hf h2⟩
private lemma s34a2_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]
private lemma s34a2_h2ConicTube_eq_lift (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s34a2_p9ToH2_dist]
private lemma s34a2_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma s34a2_contactToPhase_scale (y : P9Pt) (t c : ℂ) : f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, mul_assoc])
private lemma s34a2_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma s34a2_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma s34a2_phaseToContact_conj (q : F1PhasePt) : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]
private lemma s34a2_contactToPhase_conj (y : P9Pt) :
    (conjVec (f1ContactToPhase y 1).1, conjVec (f1ContactToPhase y 1).2) = f1ContactToPhase (conjVec y) 1 :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, conjVec])
private lemma s34a2_opCompPhaseMap_hom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : opCompPhaseMap O1 h i j (q.1, c • q.2) = ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  dsimp only [opCompPhaseMap]; rw [s34a2_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34a2_contactToPhase_scale]

private lemma s34a2_conjPhaseMap_hom {Φ : F1PhasePt → F1PhasePt}
    (hHom : ∀ q, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (r : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    let s := Φ (conjVec r.1, conjVec (c • r.2))
    (conjVec s.1, conjVec s.2) =
      ((conjVec (Φ (conjVec r.1, conjVec r.2)).1), c • conjVec (Φ (conjVec r.1, conjVec r.2)).2) := by
  have h1 : conjVec (c • r.2) = star c • conjVec r.2 := funext fun i => by simp [conjVec]
  have h2 := hHom (conjVec r.1, conjVec r.2) (star c) (star_ne_zero.mpr hc)
  dsimp only at h2 ⊢; rw [h1, h2]
  refine Prod.ext rfl (funext fun i => by simp [conjVec])

private lemma s34a2_contactToPhase_cont :
    Continuous (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 0) from (continuous_apply 0).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 1) from (continuous_apply 1).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 4) from (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.2) from continuous_snd
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 2) from continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 3) from continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma s34a2_phaseToContact_contOn :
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

private lemma s34a2_an_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {U : Set E} {f : E → Fin k → ℂ} (hf : ∀ i : Fin k, AnalyticOnNhd ℂ (fun x => f x i) U) :
    AnalyticOnNhd ℂ f U := by
  have hEq : f = fun x => ∑ i : Fin k, f x i • Pi.single i (1 : ℂ) := funext fun x => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact fun x hx => Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i x hx).smul analyticAt_const

private lemma s34a2_an_apply {k : ℕ} (i : Fin k) :
    AnalyticOnNhd ℂ (fun v : Fin k → ℂ => v i) Set.univ :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt _

private lemma s34a2_contactToPhase1_an :
    AnalyticOnNhd ℂ (fun y : P9Pt => f1ContactToPhase y 1) Set.univ := by
  have h1 : AnalyticOnNhd ℂ (fun y : P9Pt => (f1ContactToPhase y 1).1) Set.univ :=
    s34a2_an_pi fun i => by
      fin_cases i
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => y 0) Set.univ from s34a2_an_apply 0
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => y 1) Set.univ from s34a2_an_apply 1
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => y 4) Set.univ from s34a2_an_apply 4
  have h2 : AnalyticOnNhd ℂ (fun y : P9Pt => (f1ContactToPhase y 1).2) Set.univ :=
    s34a2_an_pi fun i => by
      fin_cases i
      · exact show AnalyticOnNhd ℂ (fun _ : P9Pt => (1 : ℂ)) Set.univ from fun _ _ => analyticAt_const
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => 1 * y 2) Set.univ from fun x _ => analyticAt_const.mul (s34a2_an_apply 2 x trivial)
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => 1 * y 3) Set.univ from fun x _ => analyticAt_const.mul (s34a2_an_apply 3 x trivial)
  exact fun y hy => (h1 y hy).prod (h2 y hy)

private lemma s34a2_phaseToContact_an :
    AnalyticOnNhd ℂ f1PhaseToContact f1ConicSector :=
  s34a2_an_pi fun i q hq => by
    fin_cases i
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.1 0) q from (s34a2_an_apply 0 q.1 trivial).comp analyticAt_fst
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.1 1) q from (s34a2_an_apply 1 q.1 trivial).comp analyticAt_fst
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.2 1 / z.2 0) q from
        ((s34a2_an_apply 1 q.2 trivial).comp analyticAt_snd).div ((s34a2_an_apply 0 q.2 trivial).comp analyticAt_snd) hq
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.2 2 / z.2 0) q from
        ((s34a2_an_apply 2 q.2 trivial).comp analyticAt_snd).div ((s34a2_an_apply 0 q.2 trivial).comp analyticAt_snd) hq
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.1 2) q from (s34a2_an_apply 2 q.1 trivial).comp analyticAt_fst

private lemma s34a2_h2ConicTube_open (y0 : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34a2_h2ConicTube_eq_lift, isOpen_iff_mem_nhds]
  intro q ⟨hqS, hqB⟩
  have hOpenS : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  exact Filter.inter_mem (hOpenS.mem_nhds hqS)
    (((s34a2_phaseToContact_contOn q hqS).continuousAt (hOpenS.mem_nhds hqS)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hqB))

private lemma s34a2_h2ConicTube_conic (y0 : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34a2_h2ConicTube_eq_lift]; intro q ⟨hqS, hqB⟩ c hc
  exact ⟨mul_ne_zero hc hqS, by rwa [s34a2_phaseToContact_smul q hc]⟩

private lemma s34a2_h2ConicTube_mono {y0 : P9Pt} {r1 r2 : ℝ} (h : r1 ≤ r2) :
    h2ConicTube (p9ToH2Pt y0) r1 ⊆ h2ConicTube (p9ToH2Pt y0) r2 := by
  rw [s34a2_h2ConicTube_eq_lift, s34a2_h2ConicTube_eq_lift]
  exact fun _ ⟨h1, h2⟩ => ⟨h1, Metric.ball_subset_ball h h2⟩

private lemma s34a2_conic_tube_sub {S : Set F1PhasePt} {y0 : P9Pt}
    (hSo : IsOpen S) (hSc : f1IsConic S) (hMem : f1ContactToPhase y0 1 ∈ S) :
    ∃ r : ℝ, 0 < r ∧ h2ConicTube (p9ToH2Pt y0) r ⊆ S := by
  have hCont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    s34a2_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hSo.preimage hCont).mem_nhds hMem)
  refine ⟨r, hr, fun q hq => ?_⟩
  rw [s34a2_h2ConicTube_eq_lift] at hq
  have h2 := hSc _ (hBall hq.2) (q.2 0) hq.1
  rwa [s34a2_tube_eq hq.1] at h2

private lemma s34a2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hKc hKsub => hP.2.2.2.2 K hKc (hKsub.trans hSub)⟩

private lemma s34a2_g5Unitary_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hU : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V P :=
  ⟨s34a2_f1ZIsAnalytic_mono hVo hVc hSub hU.1,
   ⟨fun d hd q hq => hU.2.1.1 d hd q (hSub hq), fun q hq => hU.2.1.2 q (hSub hq)⟩,
   fun d q hq => hU.2.2.1 d q (hSub hq), fun d q hq => hU.2.2.2 d q (hSub hq)⟩

private lemma s34a2_sheafLocalOpMap_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (hS : D_src' ⊆ D_src) (hT : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hSs hTo hTc hTs hM => h Vs Vt hSo hSc (hSs.trans hS) hTo hTc (hTs.trans hT) hM

private lemma s34a2_sheafLocalOpMap_id (D_src D_tgt : Set F1PhasePt) :
    f1IsSheafLocalOpMap D_src D_tgt id id := fun _ _ _ _ _ hTo hTc _ hMap =>
  ⟨fun _ _ h d q hq => h d q (hMap hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ hA => ⟨s34a2_f1ZIsAnalytic_mono hTo hTc hMap hA, fun _ _ => rfl⟩,
   fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma s34a2_const_familyIsAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) :
    f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma s34a2_familyIsAnalytic_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ' : IsOpen Ω') (hSubΩ : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hSubU : U' ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hP.1.2.2.2.1 p (hSubΩ hp) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun p hp q hq c hc => (hP.1.2.2.2.2 r).2 p (hSubΩ hp) q (hSubU hq) c hc⟩⟩,
   fun S K hSc hSsub hKc hKsub => hP.2 S K hSc (hSsub.trans hSubΩ) hKc (hKsub.trans hSubU)⟩

private lemma s34a2_familyIsAnalytic_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma s34a2_familyIsAnalytic_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma s34a2_familyIsAnalytic_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {p : E} (hp : p ∈ Ω) : f1ZIsAnalytic m U (P p) :=
  ⟨hP.1.2.2.2.1 p hp, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => ((hP.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 p hp⟩,
   fun K hKc hKsub => by
     obtain ⟨M, A, _, _, hG⟩ := hP.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hKsub
     exact ⟨M, A, hG p rfl⟩⟩

private lemma s34a2_phaseMap_an_of_sl
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt}
    {D_src D_tgt : E → Set F1PhasePt}
    {φ : E → F1ZSym → F1ZSym} {Φ : E → F1PhasePt → F1PhasePt}
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U)
    (hSL : ∀ p ∈ Ω, IsOpen (D_src p) ∧ f1IsConic (D_src p) ∧ U ⊆ D_tgt p ∧
      Set.MapsTo (Φ p) U (D_src p) ∧ f1IsSheafLocalOpMap (D_src p) (D_tgt p) (φ p) (Φ p))
    (hY : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun p => φ p (f1ZCoordY c)))
    (hP : ∀ c : Fin 3, f4FamilyIsAnalytic 1 Ω U (fun p => φ p (f1ZCoordP c))) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => Φ x.1 x.2) (Ω ×ˢ U) := by
  have h1 : ∀ c : Fin 3, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (Φ x.1 x.2).1 c) (Ω ×ˢ U) := fun c x hx => by
    have hAn := ((hY c).1.2.2.2.2 0).1 x hx
    refine hAn.congr (Filter.eventuallyEq_of_mem ((hΩo.prod hUo).mem_nhds hx) fun z hz => ?_)
    obtain ⟨hSo, hSc, hUsub, hMap, hS⟩ := hSL z.1 hz.1
    have hL := hS (D_src z.1) U hSo hSc subset_rfl hUo hUc hUsub hMap
    have hYc := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 (D_src z.1) hSo hSc).2.1 c
    have hPr := (hL.2.2.2.2.1 0 (f1ZCoordY c) hYc).2 z.2 hz.2
    simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using hPr
  have h2 : ∀ c : Fin 3, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (Φ x.1 x.2).2 c) (Ω ×ˢ U) := fun c x hx => by
    have hAn := ((hP c).1.2.2.2.2 0).1 x hx
    refine hAn.congr (Filter.eventuallyEq_of_mem ((hΩo.prod hUo).mem_nhds hx) fun z hz => ?_)
    obtain ⟨hSo, hSc, hUsub, hMap, hS⟩ := hSL z.1 hz.1
    have hL := hS (D_src z.1) U hSo hSc subset_rfl hUo hUc hUsub hMap
    have hPc := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 (D_src z.1) hSo hSc).2.2 c
    have hPr := (hL.2.2.2.2.1 1 (f1ZCoordP c) hPc).2 z.2 hz.2
    simpa [f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] using hPr
  exact fun x hx => (s34a2_an_pi h1 x hx).prod (s34a2_an_pi h2 x hx)

/-! ### Section 2: Clause (1) — Sky-Point `(p, z)` Continuity (under B8) -/

private lemma s34a2_sky_pt_cont
    (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
    (h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
    (U_ov : Fin n → Fin n → Set F1PhasePt)
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (V_mod V_mod_bar V_mid V_mid_bar V_sq : Fin n → Set H3ModQ)
    (q0 : Fin n → ℂ × ℂ) (rZ rTh : ℝ)
    (phi_st : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
    (straight : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (iso isoInv isoInv_bar τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (p₀ : H1PassiveParameterV1 k) (ab1 ab2 : Bool) (z₀ : ℂ × ℂ) (j₁ : Fin n)
    (U_open : Set F1PhasePt)
    (hCh : IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n ref refBar chartSwap chartSwapBar R R_bar
      h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
      jMod jMod_bar comp V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh
      phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar)
    (hB8 : ∀ p ∈ Ω_m, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
      y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j)
    (hp₀ : p₀ ∈ Ω_m)
    (hIn0 : AtlasInChart (R p₀).OY ((R p₀).Q 0 ab1 ab2 z₀) j₁)
    (hUo : IsOpen U_open) (hUc : f1IsConic U_open) (hUsub : U_open ⊆ U_tgt (chartSwapBar j₁))
    (hMem0 : f1ContactToPhase (atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z₀) j₁) 1 ∈ U_open) :
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (W_z : Set (ℂ × ℂ)),
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_m ∧
      IsOpen W_z ∧ z₀ ∈ W_z ∧
      ∀ p ∈ Ω', ∀ z ∈ W_z,
        AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j₁ ∧
        ∀ t : ℂ, t ≠ 0 →
          f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j₁) t ∈ U_open := by
  have hΩo : IsOpen Ω_m := hCh.1
  have hΩsub : Ω_m ⊆ F.param := hCh.2.1
  have hSw := hCh.2.2.2.1
  have hCh0 := hCh.2.2.2.2.2.2.2.1
  have hUtgt_sub := fun p hp => (hCh.2.2.2.2.2.2.2.2.1 (chartSwapBar j₁)).2.2.2 p hp
  have hCh4 := hCh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCh4_cov := hCh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCh5 := hCh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨j', w₀, hP0, hw₀_sq⟩ := hCh4_cov p₀ hp₀ ab1 ab2 z₀
  have hw₀_mod : w₀ ∈ V_mod j' := (hCh4 j').2.2.2.1 ((hCh4 j').2.2.2.2.2.1 hw₀_sq)
  have hw₀_dom : ((w₀ 0, w₀ 1), (1 : ℂ)) ∈ (R p₀).modDom 0 j' :=
    ((hCh4 j').2.2.2.2.2.2.2.2.1 p₀ hp₀).1.2.2.2.2.2.1 w₀ hw₀_mod 1 one_ne_zero
  obtain ⟨K_ep, _, γ, _, _, _, C_p, _, old_p, _, hKeep, _, _, _, hOld, hSame, _⟩ := hCh5 p₀ hp₀
  obtain ⟨_, _, hKeepV, _⟩ := hKeep
  obtain ⟨c_γ, hc_idx, _, hw₀_C⟩ := C_p.cover 0 j' w₀ hw₀_dom
  let c₀ : α := old_p c_γ
  have hi₀_eq : F.base.rootAtlas.index c₀ = ref j' := by rw [← hc_idx]; exact (hOld c_γ).1
  have hp₀_X : (p₀, (0 : MPt)) ∈ F.base.rootAtlas.X c₀ := (hOld c_γ).2
  have hw₀_V : w₀ ∈ F.base.rootAtlas.V c₀ := hKeepV c₀ ▸ (hSame.1 c_γ).2 hw₀_C
  have hRO := (hReadout a Tin Rrad D L O sites F.base).2 c₀
  have hDen_an := hRO.2.1.1
  have hDen_ne := fun s w hs hw => (hRO.2.1.2 (s, w) ⟨hs, hw⟩).1
  have hRatio := fun s w hs hw l => (hRO.2.1.2 (s, w) ⟨hs, hw⟩).2 l
  have hOld_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ =>
      atlasCoord (O x.1.1 x.1.2).phiY
        ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch (ref j')).1 ((O x.1.1 x.1.2).modPatch (ref j')).2 (x.2 0, x.2 1))
        (ref j'))
      (((fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c₀) ×ˢ F.base.rootAtlas.V c₀) := by
    refine s34a2_an_pi fun l x hx => ?_
    have hg : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2)) x :=
      (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    have hNum : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
        h1CoordSymbolActionReadV2 F.base c₀ l ((y.1, 0), y.2)) x :=
      AnalyticAt.comp (g := h1CoordSymbolActionReadV2 F.base c₀ l)
        (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
        (F.coord_action_an c₀ l ((x.1, 0), x.2) ⟨hx.1, hx.2⟩) hg
    have hDen : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
        opModPrincipal 0 (F.base.rootAtlas.standard c₀ (y.1, 0) (F.base.localGenerator c₀ (y.1, 0))) (y.2 0, y.2 1) 1) x :=
      AnalyticAt.comp
        (g := fun z : H1PassivePointV1 k × H3ModQ =>
          opModPrincipal 0 (F.base.rootAtlas.standard c₀ z.1 (F.base.localGenerator c₀ z.1)) (z.2 0, z.2 1) 1)
        (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
        (hDen_an ((x.1, 0), x.2) ⟨hx.1, hx.2⟩) hg
    have hDiv := hNum.div hDen (hDen_ne (x.1, 0) x.2 hx.1 hx.2)
    have hOpenX : IsOpen (((fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c₀) ×ˢ F.base.rootAtlas.V c₀) :=
      ((F.base.rootAtlas.open_base c₀).preimage (continuous_id.prodMk continuous_const)).prod (F.base.rootAtlas.open_angle c₀)
    refine hDiv.congr (Filter.eventuallyEq_of_mem (hOpenX.mem_nhds hx) fun y hy => ?_)
    have hr := hRatio (y.1, 0) y.2 hy.1 hy.2 l
    simpa only [Pi.div_apply, h1CoordSymbolActionReadV2, hi₀_eq] using hr
  let σ₀ := (O p₀.1 p₀.2).modPatch (ref j')
  have hMP_p0 : (R p₀).modPatch j' = σ₀ := ((hCh0 p₀ hp₀).2.2.1.1 j').1
  have hC0 := s34a2_p1p1Same_coord (σ := (ab1, ab2)) (τ := σ₀) (hMP_p0 ▸ hP0)
  have hMP_ev : ∀ᶠ p in 𝓝 p₀, (O p.1 p.2).modPatch (ref j') = σ₀ := by
    have hEv := F.modPatch_locally_constant c₀ (p₀, 0) hp₀_X
    have hMap : ContinuousAt (fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) p₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (hMap.eventually hEv).mono fun p hp => by simpa only [hi₀_eq] using hp
  let wMap : ℂ × ℂ → H3ModQ := fun z => let q := p1p1Coord (ab1, ab2) σ₀ z; ![q.1, q.2]
  have hwMap_at : wMap z₀ = w₀ := by
    dsimp only [wMap]; rw [hC0.2.2]; exact funext fun l => by fin_cases l <;> rfl
  have hwMap_cont : ContinuousAt wMap z₀ := by
    have hf : ∀ (a b : Bool) (proj : ℂ × ℂ → ℂ), Continuous proj → (a ≠ b → proj z₀ ≠ 0) →
        ContinuousAt (fun z => p1FactorCoord a b (proj z)) z₀ := fun a b proj hP hnz => by
      by_cases hab : a = b
      · subst hab; simpa [p1FactorCoord] using hP.continuousAt
      · rw [show (fun z => p1FactorCoord a b (proj z)) = proj⁻¹ from funext fun z => by simp [p1FactorCoord, hab]]
        exact hP.continuousAt.inv₀ (hnz hab)
    exact continuousAt_pi.mpr fun l => by
      fin_cases l
      · exact hf ab1 σ₀.1 Prod.fst continuous_fst hC0.1
      · exact hf ab2 σ₀.2 Prod.snd continuous_snd hC0.2.1
  let yj' : H1PassiveParameterV1 k × (ℂ × ℂ) → P9Pt := fun x =>
    atlasCoord (O x.1.1 x.1.2).phiY
      ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch (ref j')).1 ((O x.1.1 x.1.2).modPatch (ref j')).2
        (wMap x.2 0, wMap x.2 1)) (ref j')
  have hyj'_cont : ContinuousAt yj' (p₀, z₀) := by
    have hAt : ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
        atlasCoord (O x.1.1 x.1.2).phiY
          ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch (ref j')).1 ((O x.1.1 x.1.2).modPatch (ref j')).2 (x.2 0, x.2 1))
          (ref j')) (p₀, wMap z₀) := by
      rw [hwMap_at]; exact (hOld_an (p₀, w₀) ⟨hp₀_X, hw₀_V⟩).continuousAt
    have hg : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, wMap x.2)) (p₀, z₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := wMap) (f := Prod.snd) hwMap_cont continuousAt_snd)
    exact ContinuousAt.comp
      (g := fun x : H1PassiveParameterV1 k × H3ModQ =>
        atlasCoord (O x.1.1 x.1.2).phiY
          ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch (ref j')).1 ((O x.1.1 x.1.2).modPatch (ref j')).2 (x.2 0, x.2 1))
          (ref j'))
      (f := fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, wMap x.2)) hAt hg
  have hOp0 : IsIndependentOperatorObjectV2 (L p₀.1 p₀.2) (O p₀.1 p₀.2) :=
    F.base.fibre p₀ (F.param_subset (hΩsub hp₀))
  have hAO0 : IsHoloAtlas 5 (O p₀.1 p₀.2).UY (O p₀.1 p₀.2).OY (O p₀.1 p₀.2).phiY :=
    hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hIn_j'0 : AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z₀) (ref j') ∧
      yj' (p₀, z₀) = atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z₀) (ref j') := by
    have hR0 := (hCh0 p₀ hp₀).1
    have hRef0 := (hCh0 p₀ hp₀).2.2.1
    have hInR' : AtlasInChart (R p₀).OY ((R p₀).Q 0 σ₀.1 σ₀.2 (w₀ 0, w₀ 1)) j' := by
      have hM := hR0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
        (mem_of_mem_nhds hR0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
      rw [← hMP_p0]; exact ((hM.2.1 j' (w₀ 0, w₀ 1) 1).mp hw₀_dom).2
    have hS_j' := ((hRef0.2.2.2.2.1.self_of_nhds σ₀.1 σ₀.2 (w₀ 0, w₀ 1)).2 j' hInR').1
    have hQeq := hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z₀ σ₀.1 σ₀.2 (w₀ 0, w₀ 1) (hMP_p0 ▸ hP0)
    have hS := s34a2_atlas_trans hAO0 hQeq (s34a2_atlas_symm hAO0 hS_j')
    refine ⟨hS.1, ?_⟩
    dsimp only [yj']; rw [hwMap_at]
    exact ((s34a2_atlas_symm hAO0 hS_j').2).trans hS.2.symm
  have hSj0 : AtlasSame (O p₀.1 p₀.2).OY (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z₀) (ref j', yj' (p₀, z₀)) :=
    ⟨hIn_j'0.1, hIn_j'0.2.symm⟩
  have hRelOv0 : (p₀, yj' (p₀, z₀)) ∈
      h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2)) (ref j') (ref j₁) := by
    have hS1 := (((hCh0 p₀ hp₀).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z₀).2 j₁ hIn0).1
    have hS := s34a2_atlas_trans hAO0 (s34a2_atlas_symm hAO0 hSj0) (s34a2_atlas_symm hAO0 hS1)
    exact ⟨hΩsub hp₀, hS.1⟩
  obtain ⟨t_tor, ht_tor, hTor0⟩ := F.torsorParent_covers (ref j') (ref j₁) (p₀, yj' (p₀, z₀)) hRelOv0
  have hPhi_eq0 : (O p₀.1 p₀.2).phiY (ref j') (ref j₁) (yj' (p₀, z₀)) =
      atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z₀) j₁ := by
    have hS1 := (((hCh0 p₀ hp₀).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z₀).2 j₁ hIn0).1
    exact (s34a2_atlas_trans hAO0 (s34a2_atlas_symm hAO0 hSj0) (s34a2_atlas_symm hAO0 hS1)).2
  let yj1 : H1PassiveParameterV1 k × (ℂ × ℂ) → P9Pt := fun x =>
    (O x.1.1 x.1.2).phiY (ref j') (ref j₁) (yj' x)
  have hyj1_cont : ContinuousAt yj1 (p₀, z₀) := by
    have hg : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, yj' x)) (p₀, z₀) :=
      continuousAt_fst.prodMk hyj'_cont
    exact ContinuousAt.comp
      (g := fun z : H1PassiveParameterV1 k × P9Pt => (O z.1.1 z.1.2).phiY (ref j') (ref j₁) z.2)
      (f := fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, yj' x))
      ((F.transition_an (ref j') (ref j₁) (p₀, yj' (p₀, z₀)) hRelOv0).continuousAt) hg
  have hEv_all : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀),
      x.1 ∈ Ω_m ∧ (O x.1.1 x.1.2).modPatch (ref j') = σ₀ ∧
      (ab1 ≠ σ₀.1 → x.2.1 ≠ 0) ∧ (ab2 ≠ σ₀.2 → x.2.2 ≠ 0) ∧
      wMap x.2 ∈ V_mod j' ∧
      (x.1, f1ContactToPhase (yj' x) t_tor) ∈ F.torsorParent (ref j') (ref j₁) ∧
      f1ContactToPhase (yj1 x) 1 ∈ U_open := by
    have h1 : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀), x.1 ∈ Ω_m :=
      (continuousAt_fst (p := (p₀, z₀))).eventually (hΩo.mem_nhds hp₀)
    have h3 : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀), (O x.1.1 x.1.2).modPatch (ref j') = σ₀ :=
      (continuousAt_fst (p := (p₀, z₀))).eventually hMP_ev
    have h4a : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀), ab1 ≠ σ₀.1 → x.2.1 ≠ 0 := by
      by_cases h : ab1 = σ₀.1
      · exact Eventually.of_forall fun _ hne => absurd h hne
      · exact (((continuous_fst.comp continuous_snd).continuousAt (x := (p₀, z₀))).eventually
          (isOpen_ne.mem_nhds (hC0.1 h))).mono fun _ hw _ => hw
    have h4b : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀), ab2 ≠ σ₀.2 → x.2.2 ≠ 0 := by
      by_cases h : ab2 = σ₀.2
      · exact Eventually.of_forall fun _ hne => absurd h hne
      · exact (((continuous_snd.comp continuous_snd).continuousAt (x := (p₀, z₀))).eventually
          (isOpen_ne.mem_nhds (hC0.2.1 h))).mono fun _ hw _ => hw
    have h5 : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀), wMap x.2 ∈ V_mod j' :=
      (ContinuousAt.comp (g := wMap) (f := Prod.snd) hwMap_cont (continuousAt_snd (p := (p₀, z₀)))).eventually
        ((hCh4 j').1.mem_nhds (by change wMap z₀ ∈ V_mod j'; rw [hwMap_at]; exact hw₀_mod))
    have h6 : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀),
        (x.1, f1ContactToPhase (yj' x) t_tor) ∈ F.torsorParent (ref j') (ref j₁) := by
      have hC : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, f1ContactToPhase (yj' x) t_tor)) (p₀, z₀) :=
        continuousAt_fst.prodMk ((s34a2_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.comp hyj'_cont)
      exact hC.eventually ((F.torsorParent_open (ref j') (ref j₁)).mem_nhds hTor0)
    have h7 : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀), f1ContactToPhase (yj1 x) 1 ∈ U_open := by
      have hC : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => f1ContactToPhase (yj1 x) 1) (p₀, z₀) :=
        (s34a2_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.comp hyj1_cont
      exact hC.eventually (hUo.mem_nhds (by change f1ContactToPhase (yj1 (p₀, z₀)) 1 ∈ U_open; rwa [show yj1 (p₀, z₀) = _ from hPhi_eq0]))
    filter_upwards [h1, h3, h4a, h4b, h5, h6, h7] with x a1 a3 a4a a4b a5 a6 a7
    exact ⟨a1, a3, a4a, a4b, a5, a6, a7⟩
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hEv_all
  rcases hEv_all with ⟨A, hA, B, hB, hAB⟩
  obtain ⟨Ω', hΩ'_sub, hΩ'o, hp₀_Ω'⟩ := _root_.mem_nhds_iff.mp hA
  obtain ⟨W_z, hWz_sub, hWzo, hz₀_Wz⟩ := _root_.mem_nhds_iff.mp hB
  refine ⟨Ω' ∩ Ω_m, W_z, hΩ'o.inter hΩo, ⟨hp₀_Ω', hp₀⟩, Set.inter_subset_right, hWzo, hz₀_Wz, fun p ⟨hp', hpΩ⟩ z hz => ?_⟩
  obtain ⟨_, hMP_p, hnz1, hnz2, hw_mod, hTor_p, hInU⟩ :=
    hAB (show (p, z) ∈ A ×ˢ B from ⟨hΩ'_sub hp', hWz_sub hz⟩)
  have hRefp := (hCh0 p hpΩ).2.2.1
  have hRp := (hCh0 p hpΩ).1
  have hOp_p : IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) :=
    F.base.fibre p (F.param_subset (hΩsub hpΩ))
  have hAOp : IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY := hOp_p.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hOOp_p : f1ContactToPhase (yj' (p, z)) t_tor ∈ (O p.1 p.2).OOp (ref j') (ref j₁) :=
    (F.torsorParent_actual (ref j') (ref j₁) _ hTor_p).2
  have hOY_p : yj' (p, z) ∈ (O p.1 p.2).OY (ref j') (ref j₁) := by
    have h := (hOp_p.2.2.2.2.2.1 (ref j') (ref j₁)).1 hOOp_p
    rwa [s34a2_phaseToContact_contactToPhase _ ht_tor] at h
  have hw_dom : ((wMap z 0, wMap z 1), (1 : ℂ)) ∈ (R p).modDom 0 j' :=
    ((hCh4 j').2.2.2.2.2.2.2.2.1 p hpΩ).1.2.2.2.2.2.1 (wMap z) hw_mod 1 one_ne_zero
  have hInR' : AtlasInChart (R p).OY ((R p).Q 0 ((R p).modPatch j').1 ((R p).modPatch j').2 (wMap z 0, wMap z 1)) j' := by
    have hM := hRp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
      (mem_of_mem_nhds hRp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
    exact ((hM.2.1 j' (wMap z 0, wMap z 1) 1).mp hw_dom).2
  have hS_R' := ((hRefp.2.2.2.2.1.self_of_nhds _ _ _).2 j' hInR').1
  have hPz : P1P1Same ab1 ab2 z ((O p.1 p.2).modPatch (ref j')).1 ((O p.1 p.2).modPatch (ref j')).2 (wMap z 0, wMap z 1) := by
    rw [hMP_p]; exact s34a2_p1p1Same_of_coord (σ := (ab1, ab2)) (τ := σ₀) hnz1 hnz2
  have hQeq := hOp_p.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z _ _ (wMap z 0, wMap z 1) hPz
  have hS_y1 : AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁, yj1 (p, z)) := by
    have hInO' : AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch (ref j')).1 ((O p.1 p.2).modPatch (ref j')).2 (wMap z 0, wMap z 1)) (ref j') := by
      have h1 := hS_R'; rw [(hRefp.1 j').1] at h1; exact (s34a2_atlas_symm hAOp h1).1
    exact s34a2_atlas_trans hAOp hQeq
      (s34a2_atlas_trans hAOp (q := (ref j', yj' (p, z))) ⟨hInO', rfl⟩ ⟨hOY_p, rfl⟩)
  have hInUOp : f1ContactToPhase (yj1 (p, z)) 1 ∈ (R p).UOp j₁ := by
    have hDt := hUtgt_sub p hpΩ (hUsub hInU); rw [(hSw j₁).1] at hDt; exact hDt.1
  have hInUY : yj1 (p, z) ∈ (R p).UY j₁ := by
    have h := (hRp.2.2.2.2.1 j₁).2 hInUOp
    rwa [s34a2_phaseToContact_contactToPhase _ one_ne_zero] at h
  -- Apply B8 induced sky-chart membership and identify the chart coordinate!
  have hInR1 : AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j₁ := hB8 p hpΩ ab1 ab2 z j₁ (yj1 (p, z)) hS_y1 hInUY
  have hCoord_eq : atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j₁ = yj1 (p, z) := by
    have hS1 := ((hRefp.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hInR1).1
    have hSelf := s34a2_atlas_trans hAOp hS1 hS_y1
    have hInU : atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j₁ ∈ (O p.1 p.2).UY (ref j₁) :=
      (hAOp.2.1 (ref j₁) (ref j₁)).2 hSelf.1
    exact (hAOp.2.2.1 (ref j₁)).2 _ hInU |>.symm.trans hSelf.2
  refine ⟨hInR1, fun t ht => ?_⟩
  rw [hCoord_eq]
  have h1 := hUc _ hInU t ht
  rwa [← s34a2_contactToPhase_scale, mul_one] at h1

/-! ### Section 3: Clause (2) — Local `Ω''`-Subchart `JOp` Factorization -/

theorem S_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1_v1
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (h4a : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1) :
    T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1 := by
  refine ⟨fun F f₁ Ω_m ρ_base n ref refBar chartSwap chartSwapBar R R_bar
      h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
      jMod jMod_bar comp V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh
      phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar p₀ ab1 ab2 z₀ j₁ U_open
      hCh hB8 hp₀ hIn0 hUo hUc hUsub hMem0 =>
    s34a2_sky_pt_cont hReadout F f₁ Ω_m ρ_base n ref refBar chartSwap chartSwapBar R R_bar
      h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
      jMod jMod_bar comp V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh
      phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar p₀ ab1 ab2 z₀ j₁ U_open
      hCh hB8 hp₀ hIn0 hUo hUc hUsub hMem0, ?_⟩
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω_m ρ_base ρ_bar
    n ref refBar chartSwap chartSwapBar R R_bar h_to h_to_bar h_from h_from_bar
    J_aff_orig J_aff_orig_bar J_aff J_aff_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar
    JOp JOp_bar TOp TOp_bar ZOp ZOp_bar jMod jMod_bar comp comp_bar
    V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar q0 q0_bar rZ rTh rZ_bar rTh_bar
    phi_st phi_st_bar straight straight_bar iso isoInv iso_bar isoInv_bar τ_J τ_J_bar
    p₀ i q₀
  dsimp only
  intro hCh hCh_bar hp₀ hq₀ hqb₀
  let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
  let j : Fin n := chartSwap i
  let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
    fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
  let Rbar_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
    fun pb => conjOpTuple (R (h4ConjParamV1 pb))
  let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
    fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
  let J_rev_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
    fun pb => conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb))
  let Φ_J : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p => opCompPhaseMap (Rbar p) (J_rev p) i j
  let Φ_J_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun pb => opCompPhaseMap (Rbar_bar pb) (J_rev_bar pb) j i
  let Φ_J_inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p r =>
      let s := Φ_J_bar (h4ConjParamV1 p) (conjVec r.1, conjVec r.2)
      (conjVec s.1, conjVec s.2)
  -- Unpack `hCh` and `hCh_bar`.
  have hΩo : IsOpen Ω_m := hCh.1
  have hΩbo : IsOpen Ωbar_m := hCh_bar.1
  have hSw := hCh.2.2.2.1
  have hSwi : chartSwapBar j = i := (hSw i).2
  have hCh0 := hCh.2.2.2.2.2.2.2.1
  have hChb0 := hCh_bar.2.2.2.2.2.2.2.1
  have hUtgt := hCh.2.2.2.2.2.2.2.2.1 i
  have hUsq := hCh.2.2.2.2.2.2.2.2.2.1 j
  have hUtgt_b := hCh_bar.2.2.2.2.2.2.2.2.1 j
  have hUsq_b := hCh_bar.2.2.2.2.2.2.2.2.2.1 i
  have hCh2 := hCh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i
  have hChb2 := hCh_bar.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
  have hCh3 := hCh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hChb3 := hCh_bar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUsq_sub_tgt : U_sq j ⊆ U_tgt i := by simpa only [hSwi] using hUsq.2.2.2.1
  have hUsqb_sub_tgt : U_sq_bar i ⊆ U_tgt_bar j := by simpa only [j] using hUsq_b.2.2.2.1
  -- Step 1: Joint holomorphy of `Φ_J` on `Ω_m ×ˢ U_tgt i` and `Φ_J_bar` on `Ωbar_m ×ˢ U_tgt_bar j`.
  have hΦ_J_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J x.1 x.2) (Ω_m ×ˢ U_tgt i) :=
    s34a2_phaseMap_an_of_sl hB2a hΩo hUtgt.1 hUtgt.2.1
      (fun p hp => ⟨((hCh0 p hp).2.1.1.1 i).1, ((hCh0 p hp).2.1.1.1 i).2,
        hUtgt.2.2.2 p hp, fun q hq => (hUtgt.2.2.2 p hp hq).2.2.2, ((hCh3 p hp).1 i).1⟩)
      (fun c => (hCh2.1 c).1) (fun c => (hCh2.1 c).2)
  have hΦ_Jb_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J_bar x.1 x.2)
      (Ωbar_m ×ˢ U_tgt_bar j) :=
    s34a2_phaseMap_an_of_sl hB2a hΩbo hUtgt_b.1 hUtgt_b.2.1
      (fun pb hpb => ⟨((hChb0 pb hpb).2.1.1.1 j).1, ((hChb0 pb hpb).2.1.1.1 j).2,
        by simpa only [hSwi] using hUtgt_b.2.2.2 pb hpb,
        fun q hq => by have h := hUtgt_b.2.2.2 pb hpb hq; rw [hSwi] at h; exact h.2.2.2,
        by simpa only [hSwi] using ((hChb3 pb hpb).1 j).1⟩)
      (fun c => (hChb2.1 c).1) (fun c => (hChb2.1 c).2)
  -- Step 2: Mutual-inverse identities `Φ_J_inv p (Φ_J p q) = q` and `Φ_J p (Φ_J_inv p r) = r`.
  have hΦ_inv_left : ∀ p ∈ Ω_m, ∀ q ∈ U_sq j,
      Φ_J p q ∈ f1ConjPhaseSet (U_tgt_bar j) → Φ_J_inv p (Φ_J p q) = q := by
    intro p hp q hq hq_mid
    let pbar := h4ConjParamV1 p
    have hpb : pbar ∈ Ωbar_m := by change h4ConjParamV1 pbar ∈ Ω_m; rwa [s34a2_h4ConjParam_invol]
    let D_mid : Set F1PhasePt := f1ConjPhaseSet (U_tgt_bar j)
    have hDm_o : IsOpen D_mid := s34a2_f1ConjPhaseSet_open hUtgt_b.1
    have hDm_c : f1IsConic D_mid := s34a2_f1ConjPhaseSet_conic hUtgt_b.2.1
    have hDm_sub_Rbar : D_mid ⊆ (Rbar p).UOp i := fun r hr => by
      have h1 := hUtgt_b.2.2.2 pbar hpb hr; rw [hSwi] at h1
      exact h1.1
    have hΦ_p_cont : ContinuousOn (Φ_J p) (U_tgt i) :=
      fun z hz => ((hΦ_J_an (p, z) ⟨hp, hz⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hΦb_p_cont : ContinuousOn (Φ_J_bar pbar) (U_tgt_bar j) :=
      fun z hz => ((hΦ_Jb_an (pbar, z) ⟨hpb, hz⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hΦinv_cont : ContinuousOn (Φ_J_inv p) D_mid :=
      s34a2_conjPhase_cont.comp_continuousOn (hΦb_p_cont.comp s34a2_conjPhase_cont.continuousOn fun _ h => h)
    let U_dom : Set F1PhasePt := U_sq j ∩ (Φ_J p) ⁻¹' D_mid
    have hUdom_o : IsOpen U_dom := by
      have h1 := hΦ_p_cont.isOpen_inter_preimage hUtgt.1 hDm_o
      have hEq : U_dom = U_sq j ∩ (U_tgt i ∩ (Φ_J p) ⁻¹' D_mid) := by
        ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hUsq_sub_tgt h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [hEq]; exact hUsq.1.inter h1
    have hUdom_c : f1IsConic U_dom := fun z ⟨h1, h2⟩ c hc =>
      ⟨hUsq.2.1 z h1 c hc, by
        change Φ_J p (z.1, c • z.2) ∈ D_mid; dsimp only [Φ_J]; rw [s34a2_opCompPhaseMap_hom _ _ _ _ z hc]
        exact hDm_c _ h2 c hc⟩
    have hUdom_sub_R : U_dom ⊆ (R p).UOp j := fun z hz => (hUtgt.2.2.2 p hp (hUsq_sub_tgt hz.1)).1
    have hSL_Jb_conj : f1IsSheafLocalOpMap ((R p).UOp j) D_mid
        (fun A => f1ZConj (JOp_bar pbar j (f1ZConj A))) (Φ_J_inv p) := by
      have h1 := hC2a.2.1.2.2.2.2 _ _ _ _ (by simpa only [hSwi] using ((hChb3 pbar hpb).1 j).1)
      have hSrc : f1ConjPhaseSet ((Rbar_bar pbar).UOp j) = (R p).UOp j := by
        dsimp only [Rbar_bar, pbar]; rw [s34a2_h4ConjParam_invol]
        change f1ConjPhaseSet (f1ConjPhaseSet ((R p).UOp j)) = (R p).UOp j
        exact s34a2_f1ConjPhaseSet_invol _
      rw [hSrc] at h1
      exact s34a2_sheafLocalOpMap_mono h1 subset_rfl fun r hr => by
        have h := hUtgt_b.2.2.2 pbar hpb hr; rwa [hSwi] at h
    have hSL_psi : f1IsSheafLocalOpMap ((R p).UOp j) U_dom
        (fun A => JOp p i (f1ZConj (JOp_bar pbar j (f1ZConj A)))) (fun z => Φ_J_inv p (Φ_J p z)) :=
      hB2a.2.2.2.2.1 ((R p).UOp j) D_mid U_dom _ _ (Φ_J_inv p) (Φ_J p) hDm_o hDm_c hΦinv_cont
        (fun r _ c hc => s34a2_conjPhaseMap_hom (fun z c' hc' => s34a2_opCompPhaseMap_hom _ _ _ _ z hc') r hc)
        (fun _ h => h.2) hSL_Jb_conj
        (s34a2_sheafLocalOpMap_mono ((hCh3 p hp).1 i).1 hDm_sub_Rbar fun z hz => hUtgt.2.2.2 p hp (hUsq_sub_tgt hz.1))
    have hMaps_psi : Set.MapsTo (fun z => Φ_J_inv p (Φ_J p z)) U_dom ((R p).UOp j) := fun z hz => by
      have h1 := hUtgt_b.2.2.2 pbar hpb hz.2; rw [hSwi] at h1
      have h2 : Φ_J_bar pbar (conjVec (Φ_J p z).1, conjVec (Φ_J p z).2) ∈ (Rbar_bar pbar).UOp j := h1.2.2.2
      dsimp only [Rbar_bar, pbar] at h2; rw [s34a2_h4ConjParam_invol] at h2
      have h3 : (conjVec (Φ_J_bar pbar (conjVec (Φ_J p z).1, conjVec (Φ_J p z).2)).1,
          conjVec (Φ_J_bar pbar (conjVec (Φ_J p z).1, conjVec (Φ_J p z).2)).2) ∈ (R p).UOp j := by
        change (conjVec _, conjVec _) ∈ (R p).UOp j at h2; exact h2
      exact h3
    have hZ_u : g5IsNormalizedUnitary U_dom (ZOp p j) :=
      s34a2_g5Unitary_mono hUdom_o hUdom_c (fun z hz => hUsq.2.2.2.2 p hp hz.1) ((hCh3 p hp).2.1 j).1
    have hEq_psi : ∀ m A, f1ZIsAnalytic m ((R p).UOp j) A →
        f1ZEqOn U_dom (JOp p i (f1ZConj (JOp_bar pbar j (f1ZConj A)))) (g5Ad (ZOp p j) m A) := fun m A hA => by
      have h := ((hCh3 p hp).2.1 j).2 ((R p).UOp j) U_dom ((hCh0 p hp).1.1.1 j).1 ((hCh0 p hp).1.1.1 j).2
        subset_rfl hUdom_o hUdom_c (fun z hz => hUsq.2.2.2.2 p hp hz.1) hUdom_sub_R m A hA
      simpa only [hSwi] using h
    exact hDarb.2.2 ((hCh0 p hp).1.1.1 j).1 ((hCh0 p hp).1.1.1 j).2 hUdom_o hUdom_c
      hUdom_sub_R hMaps_psi (s34a2_sheafLocalOpMap_id _ _) hSL_psi hZ_u hEq_psi q ⟨hq, hq_mid⟩
  have hΦ_inv_right : ∀ p ∈ Ω_m, ∀ r ∈ f1ConjPhaseSet (U_sq_bar i),
      Φ_J_inv p r ∈ U_tgt i → Φ_J p (Φ_J_inv p r) = r := by
    intro p hp r hr hr_tgt
    let pbar := h4ConjParamV1 p
    have hpb : pbar ∈ Ωbar_m := by change h4ConjParamV1 pbar ∈ Ω_m; rwa [s34a2_h4ConjParam_invol]
    let D_mid : Set F1PhasePt := f1ConjPhaseSet (U_tgt i)
    have hDm_o : IsOpen D_mid := s34a2_f1ConjPhaseSet_open hUtgt.1
    have hDm_c : f1IsConic D_mid := s34a2_f1ConjPhaseSet_conic hUtgt.2.1
    have hDm_sub_Rbb : D_mid ⊆ (Rbar_bar pbar).UOp j := fun s hs => by
      have h1 := hUtgt.2.2.2 p hp hs
      dsimp only [Rbar_bar, pbar]; rw [s34a2_h4ConjParam_invol]; exact h1.1
    have hΦb_p_cont : ContinuousOn (Φ_J_bar pbar) (U_tgt_bar j) :=
      fun z hz => ((hΦ_Jb_an (pbar, z) ⟨hpb, hz⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hΦ_p_cont : ContinuousOn (Φ_J p) (U_tgt i) :=
      fun z hz => ((hΦ_J_an (p, z) ⟨hp, hz⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    let Φ_Jb_inv : F1PhasePt → F1PhasePt := fun z =>
      let s := Φ_J p (conjVec z.1, conjVec z.2); (conjVec s.1, conjVec s.2)
    have hΦbinv_cont : ContinuousOn Φ_Jb_inv D_mid :=
      s34a2_conjPhase_cont.comp_continuousOn (hΦ_p_cont.comp s34a2_conjPhase_cont.continuousOn fun _ h => h)
    let U_dom : Set F1PhasePt := U_sq_bar i ∩ (Φ_J_bar pbar) ⁻¹' D_mid
    have hUdom_o : IsOpen U_dom := by
      have h1 := hΦb_p_cont.isOpen_inter_preimage hUtgt_b.1 hDm_o
      have hEq : U_dom = U_sq_bar i ∩ (U_tgt_bar j ∩ (Φ_J_bar pbar) ⁻¹' D_mid) := by
        ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hUsqb_sub_tgt h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [hEq]; exact hUsq_b.1.inter h1
    have hUdom_c : f1IsConic U_dom := fun z ⟨h1, h2⟩ c hc =>
      ⟨hUsq_b.2.1 z h1 c hc, by
        change Φ_J_bar pbar (z.1, c • z.2) ∈ D_mid; dsimp only [Φ_J_bar]; rw [s34a2_opCompPhaseMap_hom _ _ _ _ z hc]
        exact hDm_c _ h2 c hc⟩
    have hUdom_sub_Rb : U_dom ⊆ (R_bar pbar).UOp i := fun z hz => by
      have h := hUtgt_b.2.2.2 pbar hpb (hUsqb_sub_tgt hz.1); rw [hSwi] at h; exact h.1
    have hSL_J_conj : f1IsSheafLocalOpMap ((R_bar pbar).UOp i) D_mid
        (fun A => f1ZConj (JOp p i (f1ZConj A))) Φ_Jb_inv := by
      have h1 := hC2a.2.1.2.2.2.2 _ _ _ _ ((hCh3 p hp).1 i).1
      have hSrc : f1ConjPhaseSet ((Rbar p).UOp i) = (R_bar pbar).UOp i :=
        s34a2_f1ConjPhaseSet_invol ((R_bar pbar).UOp i)
      rw [hSrc] at h1
      exact s34a2_sheafLocalOpMap_mono h1 subset_rfl fun s hs => hUtgt.2.2.2 p hp hs
    have hSL_psib : f1IsSheafLocalOpMap ((R_bar pbar).UOp i) U_dom
        (fun A => JOp_bar pbar j (f1ZConj (JOp p i (f1ZConj A)))) (fun z => Φ_Jb_inv (Φ_J_bar pbar z)) :=
      hB2a.2.2.2.2.1 ((R_bar pbar).UOp i) D_mid U_dom _ _ Φ_Jb_inv (Φ_J_bar pbar) hDm_o hDm_c hΦbinv_cont
        (fun z _ c hc => s34a2_conjPhaseMap_hom (fun w c' hc' => s34a2_opCompPhaseMap_hom _ _ _ _ w hc') z hc)
        (fun _ h => h.2) hSL_J_conj
        (s34a2_sheafLocalOpMap_mono (by simpa only [hSwi] using ((hChb3 pbar hpb).1 j).1) hDm_sub_Rbb
          fun z hz => by have h := hUtgt_b.2.2.2 pbar hpb (hUsqb_sub_tgt hz.1); rwa [hSwi] at h)
    have hMaps_psib : Set.MapsTo (fun z => Φ_Jb_inv (Φ_J_bar pbar z)) U_dom ((R_bar pbar).UOp i) := fun z hz => by
      have h1 : Φ_J p (conjVec (Φ_J_bar pbar z).1, conjVec (Φ_J_bar pbar z).2) ∈ (Rbar p).UOp i :=
        (hUtgt.2.2.2 p hp hz.2).2.2.2
      exact h1
    have hZb_u : g5IsNormalizedUnitary U_dom (ZOp_bar pbar i) :=
      s34a2_g5Unitary_mono hUdom_o hUdom_c (fun z hz => hUsq_b.2.2.2.2 pbar hpb hz.1) ((hChb3 pbar hpb).2.1 i).1
    have hEq_psib : ∀ m A, f1ZIsAnalytic m ((R_bar pbar).UOp i) A →
        f1ZEqOn U_dom (JOp_bar pbar j (f1ZConj (JOp p i (f1ZConj A)))) (g5Ad (ZOp_bar pbar i) m A) := fun m A hA => by
      have h := ((hChb3 pbar hpb).2.1 i).2 ((R_bar pbar).UOp i) U_dom
        ((hChb0 pbar hpb).1.1.1 i).1 ((hChb0 pbar hpb).1.1.1 i).2 subset_rfl
        hUdom_o hUdom_c (fun z hz => hUsq_b.2.2.2.2 pbar hpb hz.1) hUdom_sub_Rb m A hA
      simpa only [j, pbar, s34a2_h4ConjParam_invol] using h
    have hFixed := hDarb.2.2 ((hChb0 pbar hpb).1.1.1 i).1 ((hChb0 pbar hpb).1.1.1 i).2 hUdom_o hUdom_c
      hUdom_sub_Rb hMaps_psib (s34a2_sheafLocalOpMap_id _ _) hSL_psib hZb_u hEq_psib
      (conjVec r.1, conjVec r.2) ⟨hr, hr_tgt⟩
    have hC := congrArg (fun z : F1PhasePt => (conjVec z.1, conjVec z.2)) hFixed
    dsimp only [Φ_Jb_inv, Φ_J_inv] at hC ⊢
    simpa only [s34a2_conjVec_invol] using hC
  -- Step 3: Extract jointly analytic `(Φ_c, ΦInv_c, c_c)` around `(p₀, y₀')` and invoke `S3.2a (1d)`.
  let y₀' : P9Pt := f1PhaseToContact q₀
  have hq₀_sec : q₀ ∈ f1ConicSector := hUsq.2.2.1 hq₀
  have hq₀_unit : f1ContactToPhase y₀' 1 ∈ U_sq j := by
    have h := hUsq.2.1 q₀ hq₀ (q₀.2 0)⁻¹ (inv_ne_zero hq₀_sec)
    have hEq : (q₀.1, (q₀.2 0)⁻¹ • q₀.2) = f1ContactToPhase y₀' 1 := by
      have h1 := congrArg (fun z : F1PhasePt => (z.1, (q₀.2 0)⁻¹ • z.2)) (s34a2_tube_eq hq₀_sec).symm
      dsimp only at h1; rwa [smul_smul, inv_mul_cancel₀ hq₀_sec, one_smul] at h1
    rwa [hEq] at h
  have hqb₀_unit : Φ_J p₀ (f1ContactToPhase y₀' 1) ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) := by
    have hConicI : f1IsConic (U_sq_bar i ∩ U_tgt_bar j) := fun z hz c hc => ⟨hUsq_b.2.1 z hz.1 c hc, hUtgt_b.2.1 z hz.2 c hc⟩
    have h1 := s34a2_f1ConjPhaseSet_conic hConicI (Φ_J p₀ q₀) hqb₀ (q₀.2 0)⁻¹ (inv_ne_zero hq₀_sec)
    rw [← s34a2_opCompPhaseMap_hom _ _ _ _ q₀ (inv_ne_zero hq₀_sec)] at h1
    have hEq : (q₀.1, (q₀.2 0)⁻¹ • q₀.2) = f1ContactToPhase y₀' 1 := by
      have h2 := congrArg (fun z : F1PhasePt => (z.1, (q₀.2 0)⁻¹ • z.2)) (s34a2_tube_eq hq₀_sec).symm
      dsimp only at h2; rwa [smul_smul, inv_mul_cancel₀ hq₀_sec, one_smul] at h2
    rwa [hEq] at h1
  let Φ_c : H1PassiveParameterV1 k → P9Pt → P9Pt :=
    fun p y => f1PhaseToContact (Φ_J p (f1ContactToPhase y 1))
  let ΦInv_c : H1PassiveParameterV1 k → P9Pt → P9Pt :=
    fun p z => f1PhaseToContact (Φ_J_inv p (f1ContactToPhase z 1))
  let c_c : H1PassiveParameterV1 k → P9Pt → ℂ :=
    fun p y => ((Φ_J p (f1ContactToPhase y 1)).2 0)⁻¹
  have hΦ_sec : ∀ p ∈ Ω_m, ∀ q ∈ U_tgt i, Φ_J p q ∈ f1ConicSector := fun p hp q hq =>
    ((hCh0 p hp).2.1.2.2.2.2.1 i).1 (hUtgt.2.2.2 p hp hq).2.2.2
  have hΦb_sec : ∀ pb ∈ Ωbar_m, ∀ q ∈ U_tgt_bar j, Φ_J_bar pb q ∈ f1ConicSector := fun pb hpb q hq => by
    have h := hUtgt_b.2.2.2 pb hpb hq; rw [hSwi] at h
    exact ((hChb0 pb hpb).2.1.2.2.2.2.1 j).1 h.2.2.2
  have hΦinv_sec : ∀ p ∈ Ω_m, ∀ r ∈ f1ConjPhaseSet (U_tgt_bar j), Φ_J_inv p r ∈ f1ConicSector := fun p hp r hr => by
    have hpb : h4ConjParamV1 p ∈ Ωbar_m := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_m; rwa [s34a2_h4ConjParam_invol]
    exact star_ne_zero.mpr (hΦb_sec _ hpb _ hr)
  have hSrcSet_o : IsOpen (f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j)) :=
    s34a2_f1ConjPhaseSet_open (hUsq_b.1.inter hUtgt_b.1)
  have hSrcSet_c : f1IsConic (f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j)) :=
    s34a2_f1ConjPhaseSet_conic (fun z hz c hc => ⟨hUsq_b.2.1 z hz.1 c hc, hUtgt_b.2.1 z hz.2 c hc⟩)
  have hqb₀_c1 : f1ContactToPhase (Φ_c p₀ y₀') 1 ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) := by
    have hs := hΦ_sec p₀ hp₀ _ (hUsq_sub_tgt hq₀_unit)
    have h1 := hSrcSet_c _ hqb₀_unit ((Φ_J p₀ (f1ContactToPhase y₀' 1)).2 0)⁻¹ (inv_ne_zero hs)
    have hEq : ((Φ_J p₀ (f1ContactToPhase y₀' 1)).1, ((Φ_J p₀ (f1ContactToPhase y₀' 1)).2 0)⁻¹ • (Φ_J p₀ (f1ContactToPhase y₀' 1)).2) =
        f1ContactToPhase (Φ_c p₀ y₀') 1 := by
      have h2 := congrArg (fun z : F1PhasePt => (z.1, ((Φ_J p₀ (f1ContactToPhase y₀' 1)).2 0)⁻¹ • z.2)) (s34a2_tube_eq hs).symm
      dsimp only at h2; rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h2
    rwa [hEq] at h1
  obtain ⟨r1, hr1, hr1_sub⟩ := s34a2_conic_tube_sub hUsq.1 hUsq.2.1 hq₀_unit
  obtain ⟨r2, hr2, hr2_sub⟩ := s34a2_conic_tube_sub hSrcSet_o hSrcSet_c hqb₀_c1
  let r₀ : ℝ := min r1 r2
  have hr₀ : 0 < r₀ := lt_min hr1 hr2
  have hr0_tgt : h2ConicTube (p9ToH2Pt y₀') r₀ ⊆ U_sq j := (s34a2_h2ConicTube_mono (min_le_left r1 r2)).trans hr1_sub
  have hr0_src : h2ConicTube (p9ToH2Pt (Φ_c p₀ y₀')) r₀ ⊆ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) :=
    (s34a2_h2ConicTube_mono (min_le_right r1 r2)).trans hr2_sub
  have hBall_tgt : ∀ y ∈ Metric.ball y₀' r₀, f1ContactToPhase y 1 ∈ U_sq j := fun y hy =>
    hr0_tgt (by rw [s34a2_h2ConicTube_eq_lift]; exact ⟨one_ne_zero, by rwa [s34a2_phaseToContact_contactToPhase _ one_ne_zero]⟩)
  have hBall_src : ∀ z ∈ Metric.ball (Φ_c p₀ y₀') r₀, f1ContactToPhase z 1 ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) := fun z hz =>
    hr0_src (by rw [s34a2_h2ConicTube_eq_lift]; exact ⟨one_ne_zero, by rwa [s34a2_phaseToContact_contactToPhase _ one_ne_zero]⟩)
  have hΦ_lift_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ_J x.1 (f1ContactToPhase x.2 1))
      (Ω_m ×ˢ Metric.ball y₀' r₀) := fun x hx =>
    AnalyticAt.comp (g := fun z : H1PassiveParameterV1 k × F1PhasePt => Φ_J z.1 z.2)
      (f := fun z : H1PassiveParameterV1 k × P9Pt => (z.1, f1ContactToPhase z.2 1))
      (hΦ_J_an (x.1, f1ContactToPhase x.2 1) ⟨hx.1, hUsq_sub_tgt (hBall_tgt x.2 hx.2)⟩)
      (analyticAt_fst.prod ((s34a2_contactToPhase1_an x.2 trivial).comp analyticAt_snd))
  have hΦ_c_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ_c x.1 x.2) (Ω_m ×ˢ Metric.ball y₀' r₀) :=
    fun x hx => AnalyticAt.comp (g := f1PhaseToContact) (f := fun z : H1PassiveParameterV1 k × P9Pt => Φ_J z.1 (f1ContactToPhase z.2 1))
      (s34a2_phaseToContact_an _ (hΦ_sec x.1 hx.1 _ (hUsq_sub_tgt (hBall_tgt x.2 hx.2)))) (hΦ_lift_an x hx)
  have hc_c_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c_c x.1 x.2) (Ω_m ×ˢ Metric.ball y₀' r₀) :=
    fun x hx =>
      (((s34a2_an_apply 0 _ trivial).comp (analyticAt_snd.comp (hΦ_lift_an x hx)))).inv
        (hΦ_sec x.1 hx.1 _ (hUsq_sub_tgt (hBall_tgt x.2 hx.2)))
  have hc_c_ne0 : c_c p₀ y₀' ≠ 0 := inv_ne_zero (hΦ_sec p₀ hp₀ _ (hUsq_sub_tgt hq₀_unit))
  have hΦInv_c_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => ΦInv_c x.1 x.2)
      (Ω_m ×ˢ Metric.ball (Φ_c p₀ y₀') r₀) := by
    have hPre : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt =>
        f1PhaseToContact (Φ_J_bar x.1 (f1ContactToPhase x.2 1)))
        ((fun z : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 z.1, conjVec z.2)) ⁻¹' (Ω_m ×ˢ Metric.ball (Φ_c p₀ y₀') r₀)) := by
      intro x hx
      have hpb : x.1 ∈ Ωbar_m := hx.1
      have hIn : f1ContactToPhase x.2 1 ∈ U_tgt_bar j := by
        have h1 := (hBall_src (conjVec x.2) hx.2).2
        change (conjVec (f1ContactToPhase (conjVec x.2) 1).1, conjVec (f1ContactToPhase (conjVec x.2) 1).2) ∈ U_tgt_bar j at h1
        rwa [s34a2_contactToPhase_conj, s34a2_conjVec_invol] at h1
      have hLift : AnalyticAt ℂ (fun w : H1PassiveParameterV1 k × P9Pt => Φ_J_bar w.1 (f1ContactToPhase w.2 1)) x :=
        AnalyticAt.comp (g := fun z : H1PassiveParameterV1 k × F1PhasePt => Φ_J_bar z.1 z.2)
          (f := fun w : H1PassiveParameterV1 k × P9Pt => (w.1, f1ContactToPhase w.2 1))
          (hΦ_Jb_an (x.1, f1ContactToPhase x.2 1) ⟨hpb, hIn⟩)
          (analyticAt_fst.prod ((s34a2_contactToPhase1_an x.2 trivial).comp analyticAt_snd))
      exact AnalyticAt.comp (g := f1PhaseToContact) (f := fun w : H1PassiveParameterV1 k × P9Pt => Φ_J_bar w.1 (f1ContactToPhase w.2 1))
        (s34a2_phaseToContact_an _ (hΦb_sec x.1 hpb _ hIn)) hLift
    have hSwz := hS32a.1.2.2 (Ω_m ×ˢ Metric.ball (Φ_c p₀ y₀') r₀) _ hPre
    have hEq : (fun x : H1PassiveParameterV1 k × P9Pt => ΦInv_c x.1 x.2) =
        (fun z : H1PassiveParameterV1 k × P9Pt => conjVec (f1PhaseToContact (Φ_J_bar (h4ConjParamV1 z.1) (f1ContactToPhase (conjVec z.2) 1)))) :=
      funext fun z => by
        dsimp only [ΦInv_c, Φ_J_inv]
        rw [s34a2_phaseToContact_conj, s34a2_contactToPhase_conj]
    rwa [hEq]
  have hΦ_sym_eq : ∀ p ∈ Ω_m, ∀ q ∈ h2ConicTube (p9ToH2Pt y₀') r₀,
      Φ_J p q = f1ContactSymplect (Φ_c p) (c_c p) q := fun p hp q hq => by
    rw [s34a2_h2ConicTube_eq_lift] at hq
    have h1 := s34a2_opCompPhaseMap_hom (Rbar p) (J_rev p) i j (f1ContactToPhase (f1PhaseToContact q) 1) hq.1
    rw [s34a2_tube_eq hq.1] at h1
    have hs := hΦ_sec p hp _ (hUsq_sub_tgt (hBall_tgt _ hq.2))
    dsimp only [Φ_J, f1ContactSymplect, Φ_c, c_c]; rw [h1, inv_inv, mul_comm, s34a2_contactToPhase_scale]
    have hsc : f1ContactToPhase (f1PhaseToContact (opCompPhaseMap (Rbar p) (J_rev p) i j (f1ContactToPhase (f1PhaseToContact q) 1)))
        ((opCompPhaseMap (Rbar p) (J_rev p) i j (f1ContactToPhase (f1PhaseToContact q) 1)).2 0) =
        opCompPhaseMap (Rbar p) (J_rev p) i j (f1ContactToPhase (f1PhaseToContact q) 1) := by
      have h := s34a2_contactToPhase_scale (f1PhaseToContact (opCompPhaseMap (Rbar p) (J_rev p) i j (f1ContactToPhase (f1PhaseToContact q) 1)))
        1 ((opCompPhaseMap (Rbar p) (J_rev p) i j (f1ContactToPhase (f1PhaseToContact q) 1)).2 0)
      rw [mul_one] at h; exact h.trans (s34a2_tube_eq hs)
    rw [hsc]
  have hContact : ∀ p ∈ Ω_m, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
      p81ContactForm (Φ_c p y) (fderiv ℂ (Φ_c p) y v) = c_c p y * p81ContactForm y v := by
    intro p hp y hy v
    have hSL_p := s34a2_sheafLocalOpMap_mono ((hCh3 p hp).1 i).1 subset_rfl (hUtgt.2.2.2 p hp)
    have hD1 := (hDarb.1 ((hCh0 p hp).2.1.1.1 i).1 ((hCh0 p hp).2.1.1.1 i).2 ((hCh0 p hp).2.1.2.2.2.2.1 i).1
      hUtgt.1 hUtgt.2.1 hUtgt.2.2.1 (fun z hz => (hUtgt.2.2.2 p hp hz).2.2.2)
      (fun z _ c hc => s34a2_opCompPhaseMap_hom _ _ _ _ z hc) hSL_p).2
      (f1ContactToPhase y 1) (hUsq_sub_tgt (hBall_tgt y hy))
    rw [s34a2_phaseToContact_contactToPhase y one_ne_zero] at hD1
    obtain ⟨r_d, Φ1, _, c1, hr_d, _, _, _, hc1_ne, hC1, _, _, _, _, hEq1⟩ := hD1
    have hEv : Φ_c p =ᶠ[𝓝 y] Φ1 := Filter.eventuallyEq_of_mem
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy) (Metric.ball_mem_nhds y hr_d)) fun z ⟨hz1, hz2⟩ => by
      have hzT : f1ContactToPhase z 1 ∈ h2ConicTube (p9ToH2Pt y) r_d := by
        rw [s34a2_h2ConicTube_eq_lift]; exact ⟨one_ne_zero, by rwa [s34a2_phaseToContact_contactToPhase _ one_ne_zero]⟩
      have hEqz : Φ_J p (f1ContactToPhase z 1) = f1ContactSymplect Φ1 c1 (f1ContactToPhase z 1) := hEq1 _ hzT
      dsimp only [Φ_c]; rw [hEqz]; dsimp only [f1ContactSymplect]
      rw [s34a2_phaseToContact_contactToPhase z one_ne_zero]
      have hc1z : c1 z ≠ 0 := by
        have hsec := hΦ_sec p hp _ (hUsq_sub_tgt (hBall_tgt z hz1))
        rw [hEqz] at hsec; dsimp only [f1ContactSymplect] at hsec
        rw [s34a2_phaseToContact_contactToPhase z one_ne_zero] at hsec
        change (c1 z)⁻¹ * 1 ≠ 0 at hsec; rw [mul_one] at hsec; exact fun h0 => hsec (by rw [h0, inv_zero])
      exact s34a2_phaseToContact_contactToPhase (Φ1 z) (mul_ne_zero (inv_ne_zero hc1z) one_ne_zero)
    have hEq_c : c_c p y = c1 y := by
      have hyT : f1ContactToPhase y 1 ∈ h2ConicTube (p9ToH2Pt y) r_d := by
        rw [s34a2_h2ConicTube_eq_lift]; exact ⟨one_ne_zero, by rw [s34a2_phaseToContact_contactToPhase _ one_ne_zero]; exact Metric.mem_ball_self hr_d⟩
      have hEqy : Φ_J p (f1ContactToPhase y 1) = f1ContactSymplect Φ1 c1 (f1ContactToPhase y 1) := hEq1 _ hyT
      dsimp only [c_c]; rw [hEqy]; dsimp only [f1ContactSymplect]
      rw [s34a2_phaseToContact_contactToPhase y one_ne_zero]
      change ((c1 y)⁻¹ * 1)⁻¹ = c1 y; rw [mul_one, inv_inv]
    rw [hEv.fderiv_eq, hEv.eq_of_nhds, hEq_c]
    exact hC1 y (Metric.mem_ball_self hr_d) v
  have hInv_ev1 : ∀ᶠ x : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y₀'), ΦInv_c x.1 (Φ_c x.1 x.2) = x.2 := by
    have h1 : ∀ᶠ x : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y₀'),
        x ∈ Ω_m ×ˢ Metric.ball y₀' r₀ ∧ Φ_J x.1 (f1ContactToPhase x.2 1) ∈ f1ConjPhaseSet (U_tgt_bar j) :=
      Filter.inter_mem ((hΩo.prod Metric.isOpen_ball).mem_nhds ⟨hp₀, Metric.mem_ball_self hr₀⟩)
        (((hΦ_lift_an (p₀, y₀') ⟨hp₀, Metric.mem_ball_self hr₀⟩).continuousAt).eventually
          ((s34a2_f1ConjPhaseSet_open hUtgt_b.1).mem_nhds hqb₀_unit.2))
    exact h1.mono fun x ⟨hx, hMid⟩ => by
      have hs := hΦ_sec x.1 hx.1 _ (hUsq_sub_tgt (hBall_tgt x.2 hx.2))
      have h2 := hΦ_inv_left x.1 hx.1 (f1ContactToPhase x.2 1) (hBall_tgt x.2 hx.2) hMid
      have hSc : Φ_J x.1 (f1ContactToPhase x.2 1) =
          ((f1ContactToPhase (Φ_c x.1 x.2) 1).1, (Φ_J x.1 (f1ContactToPhase x.2 1)).2 0 • (f1ContactToPhase (Φ_c x.1 x.2) 1).2) :=
        (s34a2_tube_eq hs).symm
      rw [hSc] at h2
      have hHom := s34a2_conjPhaseMap_hom (fun z c' hc' => s34a2_opCompPhaseMap_hom (Rbar_bar (h4ConjParamV1 x.1)) (J_rev_bar (h4ConjParamV1 x.1)) j i z hc')
        (f1ContactToPhase (Φ_c x.1 x.2) 1) hs
      have h3 : ((Φ_J_inv x.1 (f1ContactToPhase (Φ_c x.1 x.2) 1)).1,
          (Φ_J x.1 (f1ContactToPhase x.2 1)).2 0 • (Φ_J_inv x.1 (f1ContactToPhase (Φ_c x.1 x.2) 1)).2) = f1ContactToPhase x.2 1 :=
        hHom.symm.trans h2
      have h4 := congrArg f1PhaseToContact h3
      rw [s34a2_phaseToContact_smul _ hs, s34a2_phaseToContact_contactToPhase _ one_ne_zero] at h4
      exact h4
  have hInv_ev2 : ∀ᶠ x : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, Φ_c p₀ y₀'), Φ_c x.1 (ΦInv_c x.1 x.2) = x.2 := by
    have hContInv : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => Φ_J_inv x.1 (f1ContactToPhase x.2 1)) (p₀, Φ_c p₀ y₀') := by
      have hMap : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt =>
          (h4ConjParamV1 x.1, (conjVec (f1ContactToPhase x.2 1).1, conjVec (f1ContactToPhase x.2 1).2))) (p₀, Φ_c p₀ y₀') :=
        (s34a2_h4ConjParam_cont.continuousAt.comp continuousAt_fst).prodMk
          (s34a2_conjPhase_cont.continuousAt.comp
            ((s34a2_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.comp continuousAt_snd))
      have hpb0 : h4ConjParamV1 p₀ ∈ Ωbar_m := by change h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω_m; rwa [s34a2_h4ConjParam_invol]
      have hInB := (hΦ_Jb_an (h4ConjParamV1 p₀, (conjVec (f1ContactToPhase (Φ_c p₀ y₀') 1).1, conjVec (f1ContactToPhase (Φ_c p₀ y₀') 1).2))
        ⟨hpb0, hqb₀_c1.2⟩).continuousAt
      exact s34a2_conjPhase_cont.continuousAt.comp
        (ContinuousAt.comp (g := fun z : H1PassiveParameterV1 k × F1PhasePt => Φ_J_bar z.1 z.2)
          (f := fun x : H1PassiveParameterV1 k × P9Pt =>
            (h4ConjParamV1 x.1, (conjVec (f1ContactToPhase x.2 1).1, conjVec (f1ContactToPhase x.2 1).2))) hInB hMap)
    have hAt0 : Φ_J_inv p₀ (f1ContactToPhase (Φ_c p₀ y₀') 1) ∈ U_tgt i := by
      have hs := hΦ_sec p₀ hp₀ _ (hUsq_sub_tgt hq₀_unit)
      have h2 := hΦ_inv_left p₀ hp₀ (f1ContactToPhase y₀' 1) hq₀_unit hqb₀_unit.2
      have hSc : Φ_J p₀ (f1ContactToPhase y₀' 1) =
          ((f1ContactToPhase (Φ_c p₀ y₀') 1).1, (Φ_J p₀ (f1ContactToPhase y₀' 1)).2 0 • (f1ContactToPhase (Φ_c p₀ y₀') 1).2) :=
        (s34a2_tube_eq hs).symm
      rw [hSc] at h2
      have hHom := s34a2_conjPhaseMap_hom (fun z c' hc' => s34a2_opCompPhaseMap_hom (Rbar_bar (h4ConjParamV1 p₀)) (J_rev_bar (h4ConjParamV1 p₀)) j i z hc')
        (f1ContactToPhase (Φ_c p₀ y₀') 1) hs
      have h3 : ((Φ_J_inv p₀ (f1ContactToPhase (Φ_c p₀ y₀') 1)).1,
          (Φ_J p₀ (f1ContactToPhase y₀' 1)).2 0 • (Φ_J_inv p₀ (f1ContactToPhase (Φ_c p₀ y₀') 1)).2) = f1ContactToPhase y₀' 1 :=
        hHom.symm.trans h2
      have h4 := hUtgt.2.1 _ (h3 ▸ hUsq_sub_tgt hq₀_unit) ((Φ_J p₀ (f1ContactToPhase y₀' 1)).2 0)⁻¹ (inv_ne_zero hs)
      dsimp only at h4
      rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h4
    have h1 : ∀ᶠ x : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, Φ_c p₀ y₀'),
        x ∈ Ω_m ×ˢ Metric.ball (Φ_c p₀ y₀') r₀ ∧ Φ_J_inv x.1 (f1ContactToPhase x.2 1) ∈ U_tgt i :=
      Filter.inter_mem ((hΩo.prod Metric.isOpen_ball).mem_nhds ⟨hp₀, Metric.mem_ball_self hr₀⟩)
        (hContInv.eventually (hUtgt.1.mem_nhds hAt0))
    exact h1.mono fun x ⟨hx, hTgt⟩ => by
      have hs := hΦinv_sec x.1 hx.1 _ (hBall_src x.2 hx.2).2
      have h2 := hΦ_inv_right x.1 hx.1 (f1ContactToPhase x.2 1) (hBall_src x.2 hx.2).1 hTgt
      have hSc : Φ_J_inv x.1 (f1ContactToPhase x.2 1) =
          ((f1ContactToPhase (ΦInv_c x.1 x.2) 1).1, (Φ_J_inv x.1 (f1ContactToPhase x.2 1)).2 0 • (f1ContactToPhase (ΦInv_c x.1 x.2) 1).2) :=
        (s34a2_tube_eq hs).symm
      rw [hSc] at h2; dsimp only [Φ_J] at h2
      rw [s34a2_opCompPhaseMap_hom _ _ _ _ _ hs] at h2
      have h4 := congrArg f1PhaseToContact h2
      rw [s34a2_phaseToContact_smul _ hs, s34a2_phaseToContact_contactToPhase _ one_ne_zero] at h4
      exact h4
  -- Invoke `S3.2a (1d)`!
  obtain ⟨Ω_1, r_in, _, U_src, U_tgt_1, U_rev, U_inv, kQ, kInv,
    hΩ1o, hp₀_1, hΩ1_sub, hr_in, _, _, _,
    hUsrc_o, hUsrc_c, hUsrc_sub, hUtgt1_o, hUtgt1_c, hUtgt1_sub,
    hUrev_o, hUrev_c, _, hUrev_sub, hUinv_o, hUinv_c, hUinv_tube, hUinv_sub,
    hMap_sym, hMap_inv, hMap_uinv, hLeft_sym, hRight_sym, hSL_kQ, hSL_kInv,
    _, hComp_kQ_kInv, hkQ_fam, hkInv_fam⟩ :=
    hS32a.2.2.2.1 Ω_m p₀ y₀' r₀ Φ_c ΦInv_c c_c hΩo hp₀ hr₀ hΦ_c_an hΦInv_c_an hc_c_an hc_c_ne0 hContact hInv_ev1 hInv_ev2
  have hUsrc_in : U_src ⊆ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) := hUsrc_sub.trans hr0_src
  have hUtgt1_in : U_tgt_1 ⊆ U_sq j := hUtgt1_sub.trans hr0_tgt
  have hUrev_in : U_rev ⊆ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) := hUrev_sub.trans hUsrc_in
  have hUinv_in : U_inv ⊆ U_sq j := hUinv_sub.trans hUtgt1_in
  have hUrev_sec : U_rev ⊆ f1ConicSector := hUrev_in.trans (s34a2_f1ConjPhaseSet_sector fun _ h => hUtgt_b.2.2.1 h.2)
  have hSym_eq : ∀ p ∈ Ω_1, ∀ q ∈ U_tgt_1, f1ContactSymplect (Φ_c p) (c_c p) q = Φ_J p q :=
    fun p hp q hq => (hΦ_sym_eq p (hΩ1_sub hp) q (hUtgt1_sub hq)).symm
  -- Step 4: Apply `T_f_8 (7)` to `ψ_cmp p A := kInv p (JOp p i A)` on `(Ω_1, U_rev)`.
  let ψ_cmp : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p A => kInv p (JOp p i A)
  have hSL_cmp : ∀ p ∈ Ω_1, ∀ V : Set F1PhasePt, V ⊆ U_rev → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (ψ_cmp p) id := by
    intro p hp V hVsub hVo hVc
    have hΦ_p_cont : ContinuousOn (Φ_J p) U_tgt_1 :=
      fun z hz => ((hΦ_J_an (p, z) ⟨hΩ1_sub hp, hUsq_sub_tgt (hUtgt1_in hz)⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    let V' : Set F1PhasePt := U_tgt_1 ∩ (Φ_J p) ⁻¹' V
    have hV'o : IsOpen V' := hΦ_p_cont.isOpen_inter_preimage hUtgt1_o hVo
    have hV'c : f1IsConic V' := fun z ⟨h1, h2⟩ c hc =>
      ⟨hUtgt1_c z h1 c hc, by change Φ_J p (z.1, c • z.2) ∈ V; dsimp only [Φ_J]; rw [s34a2_opCompPhaseMap_hom _ _ _ _ z hc]; exact hVc _ h2 c hc⟩
    have hV_sub_Rbar : V ⊆ (Rbar p).UOp i := fun r hr => by
      have hpb : h4ConjParamV1 p ∈ Ωbar_m := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_m; rw [s34a2_h4ConjParam_invol]; exact hΩ1_sub hp
      have h1 := hUtgt_b.2.2.2 _ hpb (hUrev_in (hVsub hr)).2; rw [hSwi] at h1; exact h1.1
    have hMap_invV : Set.MapsTo (f1ContactSymplect (ΦInv_c p) (fun z => (c_c p (ΦInv_c p z))⁻¹)) V V' := fun z hz =>
      ⟨hMap_inv p hp (hVsub hz), by
        change Φ_J p _ ∈ V
        have hR := hRight_sym p hp z (hVsub hz); dsimp only at hR
        rw [← hSym_eq p hp _ (hMap_inv p hp (hVsub hz)), hR]; exact hz⟩
    have hMap_fwdV : Set.MapsTo (Φ_J p) V' V := fun _ h => h.2
    have hL1 := ((hCh3 p (hΩ1_sub hp)).1 i).1 V V' hVo hVc hV_sub_Rbar hV'o hV'c
      (fun z hz => hUtgt.2.2.2 p (hΩ1_sub hp) (hUsq_sub_tgt (hUtgt1_in hz.1))) hMap_fwdV
    have hL2 := hSL_kInv p hp V' V hV'o hV'c (fun _ h => h.1) hVo hVc (hVsub.trans hUrev_sub |> fun h => hVsub) hMap_invV
    have hIdEq : ∀ z ∈ V, Φ_J p (f1ContactSymplect (ΦInv_c p) (fun w => (c_c p (ΦInv_c p w))⁻¹) z) = z := fun z hz => by
      have hR := hRight_sym p hp z (hVsub hz); dsimp only at hR
      rw [← hSym_eq p hp _ (hMap_inv p hp (hVsub hz)), hR]
    refine ⟨fun P Q hPQ => hL2.1 _ _ (hL1.1 P Q hPQ),
      s34a2_f1ZEqOn_trans (hL2.1 _ _ hL1.2.1) hL2.2.1,
      fun P Q => s34a2_f1ZEqOn_trans (hL2.1 _ _ (hL1.2.2.1 P Q)) (hL2.2.2.1 _ _),
      fun c P => s34a2_f1ZEqOn_trans (hL2.1 _ _ (hL1.2.2.2.1 c P)) (hL2.2.2.2.1 _ _),
      fun m P hP => ⟨(hL2.2.2.2.2.1 m _ (hL1.2.2.2.2.1 m P hP).1).1, fun z hz => by
        rw [(hL2.2.2.2.2.1 m _ (hL1.2.2.2.2.1 m P hP).1).2 z hz]
        dsimp only
        rw [(hL1.2.2.2.2.1 m P hP).2 _ (hMap_invV hz)]
        dsimp only [Φ_J] at hIdEq ⊢
        rw [hIdEq z hz]; rfl⟩,
      fun m1 m2 P Q hP hQ => s34a2_f1ZEqOn_trans (hL2.1 _ _ (hL1.2.2.2.2.2.1 m1 m2 P Q hP hQ))
        (hL2.2.2.2.2.2.1 m1 m2 _ _ (hL1.2.2.2.2.1 m1 P hP).1 (hL1.2.2.2.2.1 m2 Q hQ).1),
      fun m P hP => s34a2_f1ZEqOn_trans (hL2.1 _ _ (hL1.2.2.2.2.2.2 m P hP))
        (hL2.2.2.2.2.2.2 m _ (hL1.2.2.2.2.1 m P hP).1)⟩
  have hDiff_an : ∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_1 U_rev (fun p => f4CoordDiff ψ_cmp p c) := fun c => by
    have hY_an : f4FamilyIsAnalytic 0 Ω_1 U_tgt_1 (fun p => JOp p i (f1ZCoordY c)) :=
      s34a2_familyIsAnalytic_mono hΩ1o hΩ1_sub hUtgt1_o hUtgt1_c (hUtgt1_in.trans hUsq_sub_tgt) (hCh2.1 c).1
    have hK_an : f4FamilyIsAnalytic 0 Ω_1 U_rev (fun p => ψ_cmp p (f1ZCoordY c)) :=
      hkInv_fam Ω_1 U_tgt_1 U_rev 0 _ hΩ1o subset_rfl hUtgt1_o hUtgt1_c subset_rfl hUrev_o hUrev_c subset_rfl hMap_inv hY_an
    exact s34a2_familyIsAnalytic_sub hK_an
      (s34a2_const_familyIsAnalytic hΩ1o ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_rev hUrev_o hUrev_c).2.1 c))
  have hF8_res := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω_1 U_rev ψ_cmp hΩ1o hUrev_o hUrev_c hUrev_sec hSL_cmp hDiff_an
  let U_cmp : H1PassiveParameterV1 k → F1ZSym := fun p => f1EulerInnerUnit (f4CoordDiff ψ_cmp p)
  -- Step 5: Assemble the final result on `(Ω_1, r_in, U_rev, U_inv)`.
  refine ⟨Ω_1, r_in, U_rev, U_inv, hΩ1o, hp₀_1, hΩ1_sub, hr_in,
    hUrev_o, hUrev_c, hUrev_in, hUinv_o, hUinv_c, hUinv_tube, hUinv_in,
    hΦ_J_an.mono (Set.prod_mono hΩ1_sub (hUinv_in.trans hUsq_sub_tgt)),
    fun p hp q hq => by change Φ_J p q ∈ U_rev; rw [← hSym_eq p hp q (hUinv_sub hq)]; exact hMap_uinv p hp hq,
    fun p hp q hq => hΦ_inv_left p (hΩ1_sub hp) q (hUinv_in hq) (hUrev_in (by rw [← hSym_eq p hp q (hUinv_sub hq)]; exact hMap_uinv p hp hq)).2,
    fun p hp r hr => hΦ_inv_right p (hΩ1_sub hp) r (hUrev_in hr).1 (by
      have h2 := hMap_inv p hp hr
      have hEq : Φ_J_inv p r = f1ContactSymplect (ΦInv_c p) (fun z => (c_c p (ΦInv_c p z))⁻¹) r := by
        have h3 := hRight_sym p hp r hr
        dsimp only at h3
        rw [hSym_eq p hp _ h2] at h3
        have h4 := hΦ_inv_left p (hΩ1_sub hp) _ (hUtgt1_in h2) (h3.symm ▸ (hUrev_in hr).2)
        rw [h3] at h4; exact h4
      rw [hEq]; exact hUsq_sub_tgt (hUtgt1_in h2)),
    fun Ω'' W_src W_tgt m P hΩ''o hΩ''sub hWso hWsc hWssub hWto hWtc hWtsub hMapW hP_an => ?_⟩
  -- For any open `Ω'' ⊆ Ω_1`, `W_src ⊆ U_rev`, `W_tgt ⊆ U_inv`, factor `JOp p i (P p) = kQ p (h4AdUnit W_src (U_cmp p) (P p))`!
  have hUcmp_an : f4FamilyIsAnalytic 0 Ω'' W_src U_cmp :=
    s34a2_familyIsAnalytic_mono hΩ''o hΩ''sub hWso hWsc hWssub hF8_res.1
  have hUcmp_adj : f4FamilyIsAnalytic 0 Ω'' W_src (fun p => f1ZAdjoint 0 (U_cmp p)) :=
    s34a2_familyIsAnalytic_mono hΩ''o hΩ''sub hWso hWsc hWssub hF8_res.2.1
  have hUcmp_u : ∀ p ∈ Ω'', g5IsNormalizedUnitary W_src (U_cmp p) := fun p hp =>
    let h := hF8_res.2.2.1 p (hΩ''sub hp)
    s34a2_g5Unitary_mono hWso hWsc hWssub ⟨s34a2_familyIsAnalytic_at hF8_res.1 (hΩ''sub hp), h.1, h.2.1, h.2.2.1⟩
  have hAd_an : f4FamilyIsAnalytic m Ω'' W_src (fun p => h4AdUnit W_src (U_cmp p) (P p)) :=
    hS32a.2.2.1 Ω'' W_src U_cmp hΩ''o hWso hWsc (hWssub.trans hUrev_sec) hUcmp_an hUcmp_adj hUcmp_u m P hP_an
  have hkQ_an : f4FamilyIsAnalytic m Ω'' W_tgt (fun p => kQ p (h4AdUnit W_src (U_cmp p) (P p))) :=
    hkQ_fam Ω'' W_src W_tgt m _ hΩ''o hΩ''sub hWso hWsc (hWssub.trans hUrev_sub)
      hWto hWtc (hWtsub.trans hUinv_sub) (fun p hp q hq => by dsimp only; rw [hSym_eq p (hΩ''sub hp) q (hUinv_sub (hWtsub hq))]; exact hMapW p hp hq) hAd_an
  refine s34a2_familyIsAnalytic_congr hkQ_an fun p hp => ?_
  have hp1 := hΩ''sub hp
  have hP_p : f1ZIsAnalytic m W_src (P p) := s34a2_familyIsAnalytic_at hP_an hp
  -- First show `f1ZEqOn W_src (h4AdUnit W_src (U_cmp p) (P p)) (kInv p (JOp p i (P p)))` via `T_f_8 (7)` on `W_src`.
  have hF8_W := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω'' W_src ψ_cmp hΩ''o hWso hWsc (hWssub.trans hUrev_sec)
    (fun p' hp' V hVsub hVo hVc => hSL_cmp p' (hΩ''sub hp') V (hVsub.trans hWssub) hVo hVc)
    (fun c => s34a2_familyIsAnalytic_mono hΩ''o hΩ''sub hWso hWsc hWssub (hDiff_an c))
  have hAd_eq1 := ((h4a.2.2.1 W_src (U_cmp p) hWso hWsc (hWssub.trans hUrev_sec)
    (hUcmp_u p hp).1 (hUcmp_u p hp).2.1 (hUcmp_u p hp).2.2.1 (hUcmp_u p hp).2.2.2).2 W_src m (P p) hWso hWsc subset_rfl hP_p).1
  have hPsi_eq : f1ZEqOn W_src (h4AdUnit W_src (U_cmp p) (P p)) (kInv p (JOp p i (P p))) :=
    s34a2_f1ZEqOn_trans hAd_eq1 (s34a2_f1ZEqOn_symm ((hF8_W.2.2.1 p hp).2.2.2.2.1 m (P p) hP_p))
  -- Apply `kQ p` and cancel `kQ p (kInv p _) = _` on `W_tgt ⊆ U_inv`!
  have hΦ_p_cont : ContinuousOn (Φ_J p) U_tgt_1 :=
    fun z hz => ((hΦ_J_an (p, z) ⟨hΩ1_sub hp1, hUsq_sub_tgt (hUtgt1_in hz)⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let V_mid : Set F1PhasePt := U_tgt_1 ∩ (Φ_J p) ⁻¹' W_src
  have hVmo : IsOpen V_mid := hΦ_p_cont.isOpen_inter_preimage hUtgt1_o hWso
  have hVmc : f1IsConic V_mid := fun z ⟨h1, h2⟩ c hc =>
    ⟨hUtgt1_c z h1 c hc, by change Φ_J p (z.1, c • z.2) ∈ W_src; dsimp only [Φ_J]; rw [s34a2_opCompPhaseMap_hom _ _ _ _ z hc]; exact hWsc _ h2 c hc⟩
  have hW_sub_Rbar : W_src ⊆ (Rbar p).UOp i := fun r hr => by
    have hpb : h4ConjParamV1 p ∈ Ωbar_m := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_m; rw [s34a2_h4ConjParam_invol]; exact hΩ1_sub hp1
    have h1 := hUtgt_b.2.2.2 _ hpb (hUrev_in (hWssub hr)).2; rw [hSwi] at h1; exact h1.1
  have hJP_an : f1ZIsAnalytic m V_mid (JOp p i (P p)) :=
    ((((hCh3 p (hΩ1_sub hp1)).1 i).1 W_src V_mid hWso hWsc hW_sub_Rbar hVmo hVmc
      (fun z hz => hUtgt.2.2.2 p (hΩ1_sub hp1) (hUsq_sub_tgt (hUtgt1_in hz.1))) (fun _ h => h.2)).2.2.2.2.1 m (P p) hP_p).1
  have hkQ_congr := (hSL_kQ p hp1 W_src W_tgt hWso hWsc (hWssub.trans hUrev_sub)
    hWto hWtc (hWtsub.trans hUinv_sub)
    (fun q hq => by dsimp only; rw [hSym_eq p hp1 q (hUinv_sub (hWtsub hq))]; exact hMapW p hp hq)).1 _ _ hPsi_eq
  have hkQ_cancel := hComp_kQ_kInv p hp1 V_mid W_src W_tgt hVmo hVmc (fun _ h => h.1)
    hWso hWsc hWssub hWto hWtc hWtsub (fun q hq => ⟨hUinv_sub (hWtsub hq), hMapW p hp hq⟩)
    (fun z hz => ⟨hMap_inv p hp1 (hWssub hz), by
      have hR := hRight_sym p hp1 z (hWssub hz)
      change Φ_J p _ ∈ W_src; dsimp only at hR ⊢
      rw [← hSym_eq p hp1 _ (hMap_inv p hp1 (hWssub hz)), hR]; exact hz⟩)
    (fun q hq => by dsimp only; rw [hSym_eq p hp1 q (hUinv_sub (hWtsub hq))]; exact hMapW p hp hq)
    m (JOp p i (P p)) hJP_an
  exact s34a2_f1ZEqOn_trans hkQ_congr hkQ_cancel

end ProjectiveTwistorEinsteinGerms.Cards

end
