module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_local_overlap_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two local agreement and semilinearity steps used in the same H.4 module descent. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private theorem h4c2_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private theorem h4c2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private theorem h4c2_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (heq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  have hU : IsOpen U := hP.2.1
  refine ⟨fun d hd q hq => by rw [← heq d q hq]; exact hP.1 d hd q hq,
    hU, hP.2.2.1, ?_, ?_⟩
  · intro r
    refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
    · refine (hP.2.2.2.1 r).1 q hq |>.congr ?_
      filter_upwards [hU.mem_nhds hq] with z hz
      exact heq (m - r) z hz
    · change Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2
      rw [← heq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← heq (m - r) q hq]
      exact (hP.2.2.2.1 r).2 q hq c hc
  · intro K hKc hKU
    obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hKc hKU
    refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
    change ‖Q (m - r) q.1 q.2‖ ≤ _
    rw [← heq (m - r) q (hKU hq)]
    exact hbd r q hq

private theorem h4c2_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private theorem h4c2_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private theorem h4c2_p9ToH2_linear :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2
      right_inv := h4c2_p9ToH2_h2ToP9
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private theorem h4c2_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private theorem h4c2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h4c2_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private theorem h4c2_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private theorem h4c2_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private theorem h4c2_an_fst (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private theorem h4c2_an_snd (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private theorem h4c2_an_pair_fst (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private theorem h4c2_an_pair_snd (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private theorem h4c2_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd 1 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd 2 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst 2 q

private theorem h4c2_analyticAt_c2p (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 3 p)

private theorem h4c2_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 :=
  fun d pt hpt => (h d pt hpt).symm

private theorem h4c2_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h12 : opModEqOn W m1 m2) (h23 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d pt hpt => (h12 d pt hpt).trans (h23 d pt hpt)

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private theorem h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private theorem h4c2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem h4c2_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hsame2) hj

private theorem h4c2_isOpen_atlasInChart_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {D : Set E} {g : E → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) (hDo : IsOpen D) (hHol : IsAtlasHolOn O phi D g) (j : ι) :
    IsOpen {x ∈ D | AtlasInChart O (g x) j} ∧
      DifferentiableOn ℂ (fun x => atlasCoord phi (g x) j) {x ∈ D | AtlasInChart O (g x) j} := by
  have hloc : ∀ x ∈ D, AtlasInChart O (g x) j →
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ N ⊆ D ∧
        (∀ y ∈ N, AtlasInChart O (g y) j) ∧
        DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
    intro x hxD hxj
    obtain ⟨k, hk_ev, hk_diff⟩ := hHol x hxD
    have hk_x : AtlasInChart O (g x) k := hk_ev.self_of_nhds
    have hkx_in : atlasCoord phi (g x) k ∈ O k j :=
      (h4c2_atlasInChart_of_same hAt (h4c2_atlasSame_coord hk_x) hxj).1
    have hcont_k : ContinuousAt (fun y => atlasCoord phi (g y) k) x := hk_diff.continuousAt
    have hev_in : ∀ᶠ y in 𝓝 x, atlasCoord phi (g y) k ∈ O k j :=
      hcont_k.eventually ((hAt.2.1 k j).1.mem_nhds hkx_in)
    have hev_all : ∀ᶠ y in 𝓝 x, y ∈ D ∧ AtlasInChart O (g y) k ∧ atlasCoord phi (g y) k ∈ O k j :=
      (show ∀ᶠ y in 𝓝 x, y ∈ D from hDo.mem_nhds hxD).and (hk_ev.and hev_in)
    obtain ⟨N, hN_sub, hNo, hxN⟩ := mem_nhds_iff.mp hev_all
    have hN_j : ∀ y ∈ N, AtlasInChart O (g y) j ∧
        atlasCoord phi (g y) j = phi k j (atlasCoord phi (g y) k) := by
      intro y hy
      have ⟨_, hyk, hykj⟩ := hN_sub hy
      have h3 := hAt.2.2.2.2.2.2.1 (g y).1 k j (g y).2 hyk hykj
      exact ⟨h3.1, h3.2.symm⟩
    have hdiff_j : DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
      have hcomp : DifferentiableAt ℂ (fun y => phi k j (atlasCoord phi (g y) k)) x :=
        ((hAt.2.2.2.1 k j).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkx_in)).comp x hk_diff
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hNo.mem_nhds hxN] with y hy
      exact (hN_j y hy).2
    exact ⟨N, hNo, hxN, fun y hy => (hN_sub hy).1, fun y hy => (hN_j y hy).1, hdiff_j⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun x ⟨hxD, hxj⟩ => ?_, fun x ⟨hxD, hxj⟩ => ?_⟩
  · obtain ⟨N, hNo, hxN, hND, hNj, _⟩ := hloc x hxD hxj
    exact Filter.mem_of_superset (hNo.mem_nhds hxN) fun y hy => ⟨hND hy, hNj y hy⟩
  · obtain ⟨_, _, _, _, _, hdiff⟩ := hloc x hxD hxj
    exact hdiff.differentiableWithinAt

private theorem h4c2_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private theorem h4c2_f1ContactSymplect_analytic (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk hΦ_an ht_an)

private def opCompDgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private theorem h4c2_opComp_good_props
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1o : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i))
    (hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    (i : ι) (j : κ) :
    let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
    let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
    let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
    IsOpen (opCompDgood O1 O2 h i j) ∧
    f1IsConic (opCompDgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood O1 O2 h i j →
      ∀ q1 ∈ W,
        let y1 := f1PhaseToContact q1
        ∃ (r1 : ℝ), 0 < r1 ∧
          AnalyticOnNhd ℂ Φ_c (Metric.ball y1 r1) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y1) r1) ∧
          AnalyticOnNhd ℂ c_c (Metric.ball y1 r1) ∧
          c_c y1 ≠ 0 ∧
          (∀ y ∈ Metric.ball y1 r1, ∀ v : P9Pt,
            p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y1, ΦInv_c (Φ_c y) = y) ∧
          (∀ᶠ z in 𝓝 (Φ_c y1), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y1) r1 ⊆ W ∧
          h2ConicTube (p9ToH2Pt (Φ_c y1)) r1 ⊆ O1.UOp i ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y1) r1,
            opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q) := by
  intro Φ_c ΦInv_c c_c
  have hDomInv := h4c2_isOpen_atlasInChart_hol (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i, Φ_c y') i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      (by simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)]; exact hyV)
      (show AtlasInChart O2.OY (j, y') j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      hmFwd
    simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV),
      (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hyV, hcoord.1⟩, by dsimp only [ΦInv_c, atlasCoord]; rw [hcoord.2]; exact hy'V⟩⟩
  have hBs_inv : ∀ y ∈ B_s,
      AtlasInChart O1.OY (h.fInv (j, ΦInv_c y)) i ∧ Φ_c (ΦInv_c y) = y ∧ ΦInv_c y ∈ B_t := by
    intro y ⟨⟨hyV, hyIn⟩, hy'V⟩
    have hmFwd : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (i, y) (j, ΦInv_c y) :=
      ⟨(i, y), h4c2_atlasSame_refl hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv
      (show AtlasInChart O2.OY (j, ΦInv_c y) j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      (by simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)]; exact hy'V)
      (show AtlasInChart O1.OY (i, y) i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      hmInv
    simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V),
      (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hy'V, hcoord.1⟩, by dsimp only [Φ_c, atlasCoord]; rw [hcoord.2]; exact hyV⟩⟩
  have hΦ_an : AnalyticOnNhd ℂ Φ_c B_t :=
    hC2a.1.2.1 _ _ _ _ hBto (hDomInv.2.mono fun _ h => h.1)
  have hΦInv_an : AnalyticOnNhd ℂ ΦInv_c B_s :=
    hC2a.1.2.1 _ _ _ _ hBso (hDomFwd.2.mono fun _ h => h.1)
  have hunit_an : AnalyticOnNhd ℂ (h.unit i j) B_s :=
    hC2a.1.1 _ _ _ hBso ((hunit_d i j).mono fun _ h => h.1)
  have hc_ne : ∀ y' ∈ B_t, c_c y' ≠ 0 := fun y' hy' =>
    inv_ne_zero (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hc_an : AnalyticOnNhd ℂ c_c B_t := fun y' hy' =>
    ((hunit_an _ (hBt_fwd y' hy').2.2).comp (f := Φ_c) (hΦ_an y' hy')).inv
      (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hΦ_cont_eq : ∀ y' ∈ B_t, ∀ v : P9Pt,
      p81ContactForm (Φ_c y') (fderiv ℂ Φ_c y' v) = c_c y' * p81ContactForm y' v := by
    intro y' hy' v
    have ⟨hIn, hlr, hmem_s⟩ := hBt_fwd y' hy'
    have ⟨hu_ne, hu_c⟩ := hunit_c i (Φ_c y') j hy'.2 hIn
    have hcomp_id : ∀ᶠ w in 𝓝 y', ΦInv_c (Φ_c w) = w := by
      filter_upwards [hBto.mem_nhds hy'] with w hw
      exact (hBt_fwd w hw).2.1
    have hfd_comp : fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v) = v := by
      have h1 : HasFDerivAt (ΦInv_c ∘ Φ_c)
          ((fderiv ℂ ΦInv_c (Φ_c y')).comp (fderiv ℂ Φ_c y')) y' :=
        (hΦInv_an _ hmem_s).differentiableAt.hasFDerivAt.comp y'
          (hΦ_an y' hy').differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (ΦInv_c ∘ Φ_c) (ContinuousLinearMap.id ℂ P9Pt) y' :=
        (hasFDerivAt_id y').congr_of_eventuallyEq hcomp_id
      exact congrFun (congrArg DFunLike.coe (h1.unique h2)) v
    have h2 := hu_c (fderiv ℂ Φ_c y' v)
    change O2.alphaY j (ΦInv_c (Φ_c y')) (fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v)) =
      h.unit i j (Φ_c y') * O1.alphaY i (Φ_c y') (fderiv ℂ Φ_c y' v) at h2
    rw [hlr, hfd_comp, hDarb2 j y' ((hVtgt j).2 hy'.1.1),
      hDarb1 i (Φ_c y') ((hVsrc i).2 hy'.2)] at h2
    dsimp only [c_c]
    rw [h2]; field_simp [hu_ne]
  have hOp_eq : ∀ q : F1PhasePt, opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := fun q => by
    simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
  have hQ_sub : {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ⊆
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ B_t} := fun q hq => ⟨(hUOp2o j).2.2 hq.1, hq.2⟩
  have hOp_cont_Bt : ContinuousOn (opCompPhaseMap O1 h i j) {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} := by
    have h1 := (h4c2_f1ContactSymplect_analytic hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul _ _ q hc, ← hOp_eq],
    fun q hq => by
      have hbt : f1PhaseToContact q ∈ B_t := ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩
      exact ⟨(hBt_fwd _ hbt).1, (hBt_fwd _ hbt).2.1,
        (hunit_c i _ j hbt.2 (hBt_fwd _ hbt).1).1⟩,
    fun W hWo hWc hWs q1 hq1 => ?_⟩
  have hq1g := hWs hq1
  have hy1_bt : f1PhaseToContact q1 ∈ B_t := ⟨⟨hq1g.1.2.1, hq1g.1.2.2.1⟩, hq1g.2⟩
  have hy1_bs : Φ_c (f1PhaseToContact q1) ∈ B_s := (hBt_fwd _ hy1_bt).2.2
  obtain ⟨r_bt, hr_bt, hr_bt_sub⟩ := Metric.isOpen_iff.mp hBto _ hy1_bt
  obtain ⟨r_bs, hr_bs, hr_bs_sub⟩ := Metric.isOpen_iff.mp hBso _ hy1_bs
  have hq1_0 : q1.2 0 ≠ 0 := (hUOp2o j).2.2 hq1g.1.1
  have hW_emb : f1ContactToPhase (f1PhaseToContact q1) 1 ∈ W := by
    have hsc := hWc _ hq1 (q1.2 0)⁻¹ (inv_ne_zero hq1_0)
    have h1 := h4c2_f1ContactToPhase_smul (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact hq1_0, inv_mul_cancel₀ hq1_0] at h1
    rw [h1] at hsc; exact hsc
  have hU1_emb : f1ContactToPhase (Φ_c (f1PhaseToContact q1)) 1 ∈ O1.UOp i := by
    have hmem := hq1g.1.2.2.2
    have hne : h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0 ≠ 0 :=
      mul_ne_zero (hunit_c i _ j hy1_bt.2 (hBt_fwd _ hy1_bt).1).1 hq1_0
    have hsc := (hUOp1o i).2 _ hmem (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ (inv_ne_zero hne)
    change ((f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).1,
      (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ •
        (f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).2) ∈
      O1.UOp i at hsc
    rw [h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc

private theorem h4c2_opModIsAnalytic_drop {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hm : opModIsAnalytic 0 W m) (h0 : ∀ pt ∈ W, m 0 pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W m := by
  refine ⟨fun d hd pt hpt => ?_, hm.2.1, hm.2.2.1, hm.2.2.2.1, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0; exact h0 pt hpt
    · exact hm.1 d (by omega) pt hpt
  · intro r
    have heq : h3ModPiece (opModToH3Form (-1) m) r = h3ModPiece (opModToH3Form 0 m) (r + 1) := by
      funext qt; simp only [h3ModPiece, opModToH3Form]; congr 1; omega
    have hdeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [heq, hdeg]
    exact hm.2.2.2.2.1 (r + 1)
  · intro K hKc hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hm.2.2.2.2.2 K hKc hKsub
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r qt hqt => ?_⟩
    have heq : opModToH3Form (-1) m r qt.1 qt.2 = opModToH3Form 0 m (r + 1) qt.1 qt.2 := by
      simp only [opModToH3Form]; congr 1; omega
    rw [heq]
    have h1 := hG (r + 1) qt hqt
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have : r + 1 ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    calc ‖opModToH3Form 0 m (r + 1) qt.1 qt.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by
          gcongr
      _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [pow_succ, pow_succ, mul_pow]; ring

private theorem h4c2_invert_straight
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hUOp : ∀ i, O.UOp i ⊆ f1ConicSector)
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (i : ι) (q0 : ℂ × ℂ) (hq0 : (q0, (1 : ℂ)) ∈ O.modDom x i) :
    ∃ (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt)
      (phi_st phiInv_st : F1PhasePt → F1PhasePt)
      (straight straightInv : F1ZSym → F1ZSym)
      (iso isoInv : OpModSec → OpModSec),
      IsOpen V' ∧ IsPreconnected V' ∧ (![q0.1, q0.2] : H3ModQ) ∈ V' ∧
      0 < rZ' ∧ 0 < rTh' ∧
      (∀ q ∈ V', ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) ∧
      IsOpen U_s ∧ f1IsConic U_s ∧ U_s ⊆ O.UOp i ∧
      OpModDomLiftsInto O x i U_s {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V' ∧ pt.2 ≠ 0} ∧
      AnalyticOnNhd ℂ phi_st (h3Tube V' rZ' rTh') ∧
      AnalyticOnNhd ℂ phiInv_st U_s ∧
      Set.MapsTo phi_st (h3Tube V' rZ' rTh') U_s ∧
      Set.MapsTo phiInv_st U_s (h3Tube V' rZ' rTh') ∧
      (∀ q ∈ h3Tube V' rZ' rTh', phiInv_st (phi_st q) = q) ∧
      (∀ z ∈ U_s, phi_st (phiInv_st z) = z) ∧
      (∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 →
        phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2)) ∧
      (∀ z ∈ U_s, ∀ c : ℂ, c ≠ 0 →
        phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2)) ∧
      (∀ q ∈ h3Tube V' rZ' rTh', ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
      (∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧
          phi_st q = f1ContactToPhase
            (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') ∧
      f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') straight phi_st ∧
      f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') U_s straightInv phiInv_st ∧
      (∀ V1, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_s →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P) ∧
      (∀ V2, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V' rZ' rTh' →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) ∧
      (∀ (V'' : Set H3ModQ), IsOpen V'' → V'' ⊆ V' →
        let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
          opModEqOn W'' m1 m2 →
          opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
          opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
          opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
          opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
          opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
        (∀ d v, opModIsAnalytic d W'' v →
          opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
        (∀ d v, opModIsAnalytic d W'' v →
          opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
        (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ),
          0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
          IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s →
          Set.MapsTo phi_st (h3Tube V'' rZ'' rTh'') U'' →
          ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
            opModEqOn W'' (iso (O.modAct x i P v)) (opStdModAct m d (straight P) (iso v)))) :=
  hC2b1.1.1 ι O x i q0 hUOp hStd hq0

private theorem h4c2_end_mod0_const
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {V_s V_t : Set H3ModQ} {rZ rTh : ℝ} {psi : F1ZSym → F1ZSym}
    {F1 F2 F1Inv : OpModSec → OpModSec}
    (hVso : IsOpen V_s) (hVsc : IsPreconnected V_s) (hVsne : V_s.Nonempty)
    (hVto : IsOpen V_t) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hF1 : h4IsOpModSemiOn (h3Tube V_s rZ rTh)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct psi F1)
    (hF2 : h4IsOpModSemiOn (h3Tube V_s rZ rTh)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct psi F2)
    (hInv_l : ∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} (F1Inv (F1 v)) v)
    (hInv_r : ∀ d w, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} w →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} (F1Inv w) ∧
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} (F1 (F1Inv w)) w)
    (hInv_c : ∀ d m1 m2, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} m1 →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} m1 m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} (F1Inv m1) (F1Inv m2))
    (hInv_sm : ∀ d (c : ℂ) w, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} w →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
        (F1Inv (opModSmul c w)) (opModSmul c (F1Inv w)))
    (hpt0 : ∃ pt0 ∈ {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0},
      opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2 ≠ 0) :
    ∃ c : ℂ, ∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} (F2 v) (opModSmul c (F1 v)) :=
  hC2b1.1.2.1 V_s V_t rZ rTh psi F1 F2 F1Inv hVso hVsc hVsne hVto hrZ hrTh hF1 hF2 hInv_l hInv_r hInv_c hInv_sm hpt0

private theorem h4c2_same_chart_eq
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {kOp : ι → κ → F1ZSym → F1ZSym}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0) (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    {i : ι} {j : κ}
    (hkOp_ij : f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j)
      (opCompPhaseMap O1 h i j))
    {V_s1 V_t1 V_s2 V_t2 : Set H3ModQ}
    {F1 F1Inv F2 : OpModSec → OpModSec}
    {χ1 χInv1 χ2 : H3ModQ → H3ModQ}
    (hVs1_o : IsOpen V_s1) (hVt1_o : IsOpen V_t1) (hVs2_o : IsOpen V_s2) (hVt2_o : IsOpen V_t2)
    (hWs1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s1 ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i j)
    (hWt1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i j)
    (hχ1_an : AnalyticOnNhd ℂ χ1 V_t1) (hχInv1_an : AnalyticOnNhd ℂ χInv1 V_s1)
    (hχ1_p : ∀ q ∈ V_t1, χ1 q ∈ V_s1 ∧ χInv1 (χ1 q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ1 q 0, χ1 q 1))
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)))
    (hχInv1_p : ∀ q ∈ V_s1, χInv1 q ∈ V_t1 ∧ χ1 (χInv1 q) = q)
    (hχ2_p : ∀ q ∈ V_t2, χ2 q ∈ V_s2 ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ2 q 0, χ2 q 1))
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)))
    (hF1_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χ1 V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (F1 m1) (F1 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (F1 (opModAdd m1 m2)) (opModAdd (F1 m1) (F1 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (F1 (opModSmul c v)) (opModSmul c (F1 v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F1 v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 (h.base 0) j U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F1 (O1.modAct 0 i P v)) (O2.modAct (h.base 0) j (kOp i j P) (F1 v))))
    (hF1Inv_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χInv1 V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W2 m1 m2 → opModEqOn W1 (F1Inv m1) (F1Inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W1 (F1Inv (opModAdd m1 m2)) (opModAdd (F1Inv m1) (F1Inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W2 v →
        opModEqOn W1 (F1Inv (opModSmul c v)) (opModSmul c (F1Inv v))) ∧
      (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (F1Inv v)))
    (hInv1_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χ1 V2 V1 → Set.MapsTo χInv1 V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (F1Inv (F1 v)) v) ∧
      (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F1 (F1Inv w)) w))
    (hF2_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s2 → IsOpen V2 → V2 ⊆ V_t2 →
      Set.MapsTo χ2 V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (F2 m1) (F2 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (F2 (opModAdd m1 m2)) (opModAdd (F2 m1) (F2 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (F2 (opModSmul c v)) (opModSmul c (F2 v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F2 v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 (h.base 0) j U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F2 (O1.modAct 0 i P v)) (O2.modAct (h.base 0) j (kOp i j P) (F2 v))))
    {u0' : H3ModQ} (hu0'1 : u0' ∈ V_t1) (hu0'2 : u0' ∈ V_t2)
    (hprinc_ne : opModPrincipal 0 (F1 opModGen0) (u0' 0, u0' 1) 1 ≠ 0)
    (hprinc_eq : opModPrincipal 0 (F2 opModGen0) (u0' 0, u0' 1) 1 =
      opModPrincipal 0 (F1 opModGen0) (u0' 0, u0' 1) 1) :
    ∃ (B_s B_t : Set H3ModQ),
      IsOpen B_s ∧ IsOpen B_t ∧ χ1 u0' ∈ B_s ∧ u0' ∈ B_t ∧
      B_s ⊆ V_s1 ∩ V_s2 ∧ B_t ⊆ V_t1 ∩ V_t2 ∧
      Set.MapsTo χ1 B_t B_s ∧ Set.MapsTo χInv1 B_s B_t ∧
      ∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} v →
        opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (F2 v) (F1 v) := by
  let x2 : MPt := h.base 0
  have hχ_eq : ∀ q ∈ V_t1 ∩ V_t2, χ2 q = χ1 q := fun q ⟨hq1, hq2⟩ => by
    have hm1 := (hbij _ _).mp (hχ1_p q hq1).2.2
    have hm2 := (hbij _ _).mp (hχ2_p q hq2).2
    rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩
    rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
    have hs := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp2)
      (h4c2_atlasSame_trans hAt1 (hfInv.1 p2 p1 hp2V hp1V
        (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp2s) hp1s)) hfp1)
    have hp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs)).2.2
    simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hp
    funext k; fin_cases k
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  let u0 : H3ModQ := χ1 u0'
  have hu0_s1 : u0 ∈ V_s1 := (hχ1_p u0' hu0'1).1
  have hu0_s2 : u0 ∈ V_s2 := by change χ1 u0' ∈ V_s2; rw [← hχ_eq u0' ⟨hu0'1, hu0'2⟩]; exact (hχ2_p u0' hu0'2).1
  have hgood := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2
    (fun a => ⟨(hUOp1 a).1, (hUOp1 a).2.1⟩) (fun b => ⟨(hUOp2 b).1, (hUOp2 b).2.1, (hUOp2 b).2.2.1⟩)
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i j
  -- Invert straightenings at u0 (O1, 0, i) and u0' (O2, x2, j)
  obtain ⟨V1_st, rZ1, rTh1, U1_st, phi1, phi1Inv, st1, st1Inv, iso1, iso1Inv,
    hV1o, _, hu0_V1, hrZ1, hrTh1, _, hU1o, hU1c, hU1_sub, _,
    hphi1_an, hphi1Inv_an, hphi1_maps, _, hphi1_l, hphi1_r, hphi1_hom, hphi1Inv_hom, _, hphi1_lam,
    hst1_sl, hst1Inv_sl, _, hst1_inv_r, hiso1⟩ :=
    h4c2_invert_straight hC2b1 (fun a => (hUOp1 a).2.2.1) hStd1 i (u0 0, u0 1)
      (hWs1_sub ⟨by rwa [h4c2_vec2_eta], one_ne_zero⟩).1.1
  obtain ⟨V2_st, rZ2, rTh2, U2_st, phi2, phi2Inv, st2, st2Inv, iso2, iso2Inv,
    hV2o, _, hu0'_V2, hrZ2, hrTh2, _, hU2o, hU2c, hU2_sub, _,
    hphi2_an, hphi2Inv_an, hphi2_maps, _, hphi2_l, hphi2_r, hphi2_hom, hphi2Inv_hom, _, hphi2_lam,
    hst2_sl, _, _, _, hiso2⟩ :=
    h4c2_invert_straight hC2b1 (fun b => (hUOp2 b).2.2.1) hStd2 j (u0' 0, u0' 1)
      (hWt1_sub ⟨by rwa [h4c2_vec2_eta], one_ne_zero⟩).1.1
  -- Pick convex ball B_s ⊆ V_s1 ∩ V_s2 ∩ V1_st with χInv1(B_s) ⊆ V_t1 ∩ V_t2 ∩ V2_st
  have hVt_int_o : IsOpen (V_t1 ∩ V_t2 ∩ V2_st) := (hVt1_o.inter hVt2_o).inter hV2o
  have hu0'_int : u0' ∈ V_t1 ∩ V_t2 ∩ V2_st := ⟨⟨hu0'1, hu0'2⟩, by rwa [h4c2_vec2_eta] at hu0'_V2⟩
  have hVs_int_o : IsOpen (V_s1 ∩ V_s2 ∩ V1_st) := (hVs1_o.inter hVs2_o).inter hV1o
  have hB_open : IsOpen ({q ∈ V_s1 ∩ V_s2 ∩ V1_st | χInv1 q ∈ V_t1 ∩ V_t2 ∩ V2_st}) :=
    (hχInv1_an.continuousOn.mono fun _ hq => hq.1.1).isOpen_inter_preimage hVs_int_o hVt_int_o
  obtain ⟨r_s, hr_s, hBs_sub⟩ := Metric.isOpen_iff.mp hB_open u0
    ⟨⟨⟨hu0_s1, hu0_s2⟩, by rwa [h4c2_vec2_eta] at hu0_V1⟩, by rw [(hχ1_p u0' hu0'1).2.1]; exact hu0'_int⟩
  let B_s : Set H3ModQ := Metric.ball u0 r_s
  let B_t : Set H3ModQ := {q ∈ V_t1 ∩ V_t2 ∩ V2_st | χ1 q ∈ B_s}
  have hBto : IsOpen B_t :=
    (hχ1_an.continuousOn.mono fun _ hq => hq.1.1).isOpen_inter_preimage hVt_int_o Metric.isOpen_ball
  have hχ1_Bt : Set.MapsTo χ1 B_t B_s := fun _ hq => hq.2
  have hχInv1_Bs : Set.MapsTo χInv1 B_s B_t := fun q hq =>
    ⟨(hBs_sub hq).2, by rw [(hχInv1_p q (hBs_sub hq).1.1.1).2]; exact hq⟩
  have hχ2_Bt : Set.MapsTo χ2 B_t B_s := fun q hq => by
    rw [hχ_eq q hq.1.1]; exact hq.2
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
  let G1 : OpModSec → OpModSec := fun v => iso2 (F1 (iso1Inv v))
  let G2 : OpModSec → OpModSec := fun v => iso2 (F2 (iso1Inv v))
  let G1Inv : OpModSec → OpModSec := fun w => iso1 (F1Inv (iso2Inv w))
  let ψ_std : F1ZSym → F1ZSym := fun P => st2 (kOp i j (st1Inv P))
  have hi1 := hiso1 B_s Metric.isOpen_ball (fun _ hq => (hBs_sub hq).1.2)
  have hi2 := hiso2 B_t hBto (fun _ hq => hq.1.2)
  have hF1_B := hF1_p B_s B_t Metric.isOpen_ball (fun _ hq => (hBs_sub hq).1.1.1) hBto (fun _ hq => hq.1.1.1) hχ1_Bt
  have hF1I_B := hF1Inv_p B_s B_t Metric.isOpen_ball (fun _ hq => (hBs_sub hq).1.1.1) hBto (fun _ hq => hq.1.1.1) hχInv1_Bs
  have hInv_B := hInv1_p B_s B_t Metric.isOpen_ball (fun _ hq => (hBs_sub hq).1.1.1) hBto (fun _ hq => hq.1.1.1) hχ1_Bt hχInv1_Bs
  have hF2_B := hF2_p B_s B_t Metric.isOpen_ball (fun _ hq => (hBs_sub hq).1.1.2) hBto (fun _ hq => hq.1.1.2) hχ2_Bt
  -- Helper: show G1 and G2 satisfy h4IsOpModSemiOn (h3Tube B_s rZ1 rTh1) W_s W_t
  let U_s_tube : Set F1PhasePt := {z ∈ U1_st | phi1Inv z ∈ h3Tube B_s rZ1 rTh1}
  have hUst_o : IsOpen U_s_tube :=
    hphi1Inv_an.continuousOn.isOpen_inter_preimage hU1o (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ1 rTh1)
  have hUst_c : f1IsConic U_s_tube := fun z hz c hc =>
    ⟨hU1c z hz.1 c hc, by
      rw [hphi1Inv_hom z hz.1 c hc]; exact h4c2_isConic_h3Tube B_s rZ1 rTh1 _ hz.2 c hc⟩
  have hLs_tube : OpModDomLiftsInto O1 0 i U_s_tube W_s :=
    ⟨hUst_o, hUst_c, Set.inter_subset_left.trans hU1_sub, h4c2_isOpen_opCone Metric.isOpen_ball,
     fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
     fun pt hpt => (hWs1_sub ⟨(hBs_sub hpt.1).1.1.1, hpt.2⟩).1.1,
     fun pt hpt => by
       have hT : (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) ∈ h3Tube B_s rZ1 rTh1 :=
         ⟨one_ne_zero, hpt.1, by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩
       have hT1 : ((![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V1_st rZ1 rTh1 :=
         ⟨one_ne_zero, (hBs_sub hpt.1).1.2, by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩
       obtain ⟨t1, ht1, hp1⟩ := hphi1_lam ((![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
         ⟨hT1, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
       have hmem : phi1 (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) ∈ U_s_tube :=
         ⟨hphi1_maps hT1, by rw [hphi1_l _ hT1]; exact hT⟩
       have hp1' : phi1 (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) =
           f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i) t1 := hp1
       rw [hp1'] at hmem
       have hmem2 := hUst_c _ hmem (pt.2 * t1⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht1))
       rw [h4c2_f1ContactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht1, mul_one] at hmem2
       exact ⟨(hWs1_sub ⟨(hBs_sub hpt.1).1.1.1, hpt.2⟩).1.2.1, hmem2⟩⟩
  let U_t_all : Set F1PhasePt := {z ∈ U2_st ∩ opCompDgood O1 O2 h i j | opCompPhaseMap O1 h i j z ∈ U_s_tube}
  have hUta_o : IsOpen U_t_all :=
    (hgood.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage (hU2o.inter hgood.1) hUst_o
  have hUta_c : f1IsConic U_t_all := fun z hz c hc =>
    ⟨⟨hU2c z hz.1.1 c hc, hgood.2.1 z hz.1.2 c hc⟩, by
      rw [hgood.2.2.2.1 z hz.1.2 c hc]; exact hUst_c _ hz.2 c hc⟩
  have hLt_all : OpModDomLiftsInto O2 x2 j U_t_all W_t := by
    refine ⟨hUta_o, hUta_c, fun _ hz => hU2_sub hz.1.1, h4c2_isOpen_opCone hBto,
      fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
      fun pt hpt => (hWt1_sub ⟨hpt.1.1.1.1, hpt.2⟩).1.1, fun pt hpt => ?_⟩
    have hd := hWt1_sub ⟨hpt.1.1.1.1, hpt.2⟩
    have hT2 : ((![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V2_st rZ2 rTh2 :=
      ⟨one_ne_zero, hpt.1.1.2, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩
    obtain ⟨t2, ht2, hp2⟩ := hphi2_lam ((![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hT2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp2' : phi2 (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 pt.1) j) t2 := hp2
    have hmem_U2 : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 pt.1) j) pt.2 ∈ U2_st := by
      have h1 := hU2c _ (hp2' ▸ hphi2_maps hT2) (pt.2 * t2⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht2))
      rwa [h4c2_f1ContactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht2, mul_one] at h1
    have hq1_p := hχ1_p ![pt.1.1, pt.1.2] hpt.1.1.1.1
    have hws_q1 := hWs1_sub (show ((χ1 ![pt.1.1, pt.1.2] 0, χ1 ![pt.1.1, pt.1.2] 1), (1 : ℂ)) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s1 ∧ pt.2 ≠ 0} from
      ⟨by change ![χ1 ![pt.1.1, pt.1.2] 0, χ1 ![pt.1.1, pt.1.2] 1] ∈ V_s1; rw [h4c2_vec2_eta]; exact hq1_p.1, one_ne_zero⟩)
    have hy2_V : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 pt.1) j ∈ h.Vtgt j := by
      have hh := hd.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ hpt.2] at hh
    have hci := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hd.1.2.1 hy2_V hws_q1.1.2.1 ((hbij _ _).mp hq1_p.2.2)
    have hcf := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws_q1.1.2.1 hws_q1.1.2.2.1 hd.1.2.1 hq1_p.2.2
    have hune := (hunit_c i _ j hws_q1.1.2.2.1 hcf.1).1
    refine ⟨hd.1.2.1, ⟨hmem_U2, ⟨hd.1.2.2.1, hd.1.2.2.2.1, hd.1.2.2.2.2.1, hd.1.2.2.2.2.2⟩,
      by rw [h4c2_f1PhaseToContact_contactToPhase _ hpt.2, hci.2]; exact hws_q1.1.2.2.1⟩, ?_⟩
    dsimp only [x2, opCompPhaseMap]
    rw [h4c2_f1PhaseToContact_contactToPhase _ hpt.2, hci.2]
    change f1ContactToPhase _ (_ * pt.2) ∈ U_s_tube
    exact (hLs_tube.2.2.2.2.2.2 ((χ1 ![pt.1.1, pt.1.2] 0, χ1 ![pt.1.1, pt.1.2] 1),
      h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2
        (χ1 ![pt.1.1, pt.1.2] 0, χ1 ![pt.1.1, pt.1.2] 1)) i) * pt.2)
      ⟨by change ![χ1 ![pt.1.1, pt.1.2] 0, χ1 ![pt.1.1, pt.1.2] 1] ∈ B_s; rw [h4c2_vec2_eta]; exact hpt.1.2,
       mul_ne_zero hune hpt.2⟩).2
  have hG_semi : ∀ (F_k : OpModSec → OpModSec),
      (∀ d m1 m2, opModIsAnalytic d W_s m1 → opModIsAnalytic d W_s m2 →
        opModEqOn W_s m1 m2 → opModEqOn W_t (F_k m1) (F_k m2)) →
      (∀ d m1 m2, opModIsAnalytic d W_s m1 → opModIsAnalytic d W_s m2 →
        opModEqOn W_t (F_k (opModAdd m1 m2)) (opModAdd (F_k m1) (F_k m2))) →
      (∀ d (c : ℂ) v, opModIsAnalytic d W_s v →
        opModEqOn W_t (F_k (opModSmul c v)) (opModSmul c (F_k v))) →
      (∀ d v, opModIsAnalytic d W_s v → opModIsAnalytic d W_t (F_k v)) →
      (∀ m d P v, f1ZIsAnalytic m U_s_tube P → opModIsAnalytic d W_s v →
        opModEqOn W_t (F_k (O1.modAct 0 i P v)) (O2.modAct x2 j (kOp i j P) (F_k v))) →
      h4IsOpModSemiOn (h3Tube B_s rZ1 rTh1) W_s W_t h4GermStdModAct h4GermStdModAct ψ_std
        (fun v => iso2 (F_k (iso1Inv v))) := by
    intro F_k hFc hFa hFs hFan hFsem
    refine ⟨fun d m1 m2 h1 h2 heq =>
        (hi2.1 d _ _ (hFan d _ (hi1.2.2.2.1 d m1 h1).2) (hFan d _ (hi1.2.2.2.1 d m2 h2).2)
          (hFc d _ _ (hi1.2.2.2.1 d m1 h1).2 (hi1.2.2.2.1 d m2 h2).2 (hi1.1 d m1 m2 h1 h2 heq).2)).1,
      fun d m1 m2 h1 h2 =>
        h4c2_opModEqOn_trans
          ((hi2.1 d _ _ (hFan d _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).2)
            (h4c2_opModIsAnalytic_add (hFan d _ (hi1.2.2.2.1 d m1 h1).2) (hFan d _ (hi1.2.2.2.1 d m2 h2).2))
            (h4c2_opModEqOn_trans
              (hFc d _ _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).2
                (h4c2_opModIsAnalytic_add (hi1.2.2.2.1 d m1 h1).2 (hi1.2.2.2.1 d m2 h2).2) (hi1.2.1 d m1 m2 h1 h2).2)
              (hFa d _ _ (hi1.2.2.2.1 d m1 h1).2 (hi1.2.2.2.1 d m2 h2).2))).1)
          (hi2.2.1 d _ _ (hFan d _ (hi1.2.2.2.1 d m1 h1).2) (hFan d _ (hi1.2.2.2.1 d m2 h2).2)).1,
      fun d c v hv =>
        h4c2_opModEqOn_trans
          ((hi2.1 d _ _ (hFan d _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)).2)
            (h4c2_opModIsAnalytic_smul c (hFan d _ (hi1.2.2.2.1 d v hv).2))
            (h4c2_opModEqOn_trans
              (hFc d _ _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)).2
                (h4c2_opModIsAnalytic_smul c (hi1.2.2.2.1 d v hv).2) (hi1.2.2.1 d c v hv).2)
              (hFs d c _ (hi1.2.2.2.1 d v hv).2))).1)
          (hi2.2.2.1 d c _ (hFan d _ (hi1.2.2.2.1 d v hv).2)).1,
      fun d v hv => (hi2.2.2.2.1 d _ (hFan d _ (hi1.2.2.2.1 d v hv).2)).1,
      fun m d P v hP hv k pt hpt => ?_⟩
    have hP0_an : f1ZIsAnalytic m U_s_tube (st1Inv P) :=
      ((hst1Inv_sl (h3Tube B_s rZ1 rTh1) U_s_tube (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ1 rTh1)
        (h4c2_isConic_h3Tube _ _ _) (fun z hz => ⟨hz.1, (hBs_sub hz.2.1).1.2, hz.2.2⟩)
        hUst_o hUst_c Set.inter_subset_left (fun _ hz => hz.2)).2.2.2.2.1 m P hP).1
    have hst1_eq : f1ZEqOn (h3Tube B_s rZ1 rTh1) (st1 (st1Inv P)) P :=
      hst1_inv_r (h3Tube B_s rZ1 rTh1) (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ1 rTh1)
        (h4c2_isConic_h3Tube _ _ _) (fun z hz => ⟨hz.1, (hBs_sub hz.2.1).1.2, hz.2.2⟩) m P hP
    have hst1P0_an : f1ZIsAnalytic m (h3Tube B_s rZ1 rTh1) (st1 (st1Inv P)) :=
      h4c2_f1ZIsAnalytic_congr hP (h4c2_f1ZEqOn_symm hst1_eq)
    have hphi1_Ust : Set.MapsTo phi1 (h3Tube B_s rZ1 rTh1) U_s_tube := fun z hz =>
      ⟨hphi1_maps ⟨hz.1, (hBs_sub hz.2.1).1.2, hz.2.2⟩,
       by rw [hphi1_l z ⟨hz.1, (hBs_sub hz.2.1).1.2, hz.2.2⟩]; exact hz⟩
    have hi1v := (hi1.2.2.2.1 d v hv).2
    have hact1_an : opModIsAnalytic (m + d) W_s (O1.modAct 0 i (st1Inv P) (iso1Inv v)) :=
      hStd1.2.2.2.2.2.1 i U_s_tube W_s m d (st1Inv P) (iso1Inv v) hLs_tube hP0_an hi1v
    have hgerm_eq : opModEqOn W_s (h4GermStdModAct P v) (iso1 (O1.modAct 0 i (st1Inv P) (iso1Inv v))) := by
      have h1 := hH4b2.1.2.2 B_s rZ1 rTh1 W_s m d P v Metric.isOpen_ball hrZ1 hrTh1
        (h4c2_isOpen_opCone Metric.isOpen_ball) (fun p hp => ⟨hp.2, hp.1⟩) hP hv
      have h2 := hi1.2.2.2.2.2 U_s_tube rZ1 rTh1 hrZ1 le_rfl hrTh1 le_rfl hUst_o hUst_c
        Set.inter_subset_left hphi1_Ust m d (st1Inv P) (iso1Inv v) hP0_an hi1v
      have h3 : opModEqOn W_s (opStdModAct m d P v) (opStdModAct m d (st1 (st1Inv P)) (iso1 (iso1Inv v))) := by
        have hact := (hG1.2.2.2.1 B_s rZ1 rTh1 Metric.isOpen_ball hrZ1 hrTh1).2.1
          m P (st1 (st1Inv P)) (opModToH3Form d v) (opModToH3Form d (iso1 (iso1Inv v)))
          (h4c2_f1ZEqOn_symm hst1_eq)
          (fun r qt hqt => by
            have h2p := (hi1.2.2.2.2.1 d v hv).2 (d - r) ((qt.1 0, qt.1 1), qt.2)
              ⟨by change ![qt.1 0, qt.1 1] ∈ B_s; rw [h4c2_vec2_eta]; exact hqt.1, hqt.2⟩
            simpa [opModToH3Form] using h2p.symm)
        intro k0 p hp
        by_cases hk0 : k0 ≤ m + d
        · simp only [opStdModAct, opModOfH3Form, hk0, ↓reduceIte, h4c2_h3Act_eq_g1Act]
          exact hact (m + d - k0).toNat (![p.1.1, p.1.2], p.2) hp
        · simp only [opStdModAct, opModOfH3Form, hk0, ↓reduceIte]
      exact h4c2_opModEqOn_trans h1 (h4c2_opModEqOn_trans h3 (h4c2_opModEqOn_symm h2))
    have hstep1 : opModEqOn W_s (iso1Inv (h4GermStdModAct P v)) (O1.modAct 0 i (st1Inv P) (iso1Inv v)) :=
      h4c2_opModEqOn_trans
        ((hi1.1 (m + d) _ _ (h4c2_opModIsAnalytic_congr (hi1.2.2.2.1 (m + d) _ hact1_an).1
            (h4c2_opModEqOn_symm hgerm_eq))
          (hi1.2.2.2.1 (m + d) _ hact1_an).1 hgerm_eq).2)
        (hi1.2.2.2.2.1 (m + d) _ hact1_an).1
    have hstep2 : opModEqOn W_t (F_k (iso1Inv (h4GermStdModAct P v)))
        (O2.modAct x2 j (kOp i j (st1Inv P)) (F_k (iso1Inv v))) :=
      h4c2_opModEqOn_trans
        (hFc (m + d) _ _ (hi1.2.2.2.1 (m + d) _
          (h4c2_opModIsAnalytic_congr (hi1.2.2.2.1 (m + d) _ hact1_an).1 (h4c2_opModEqOn_symm hgerm_eq))).2
          hact1_an hstep1)
        (hFsem m d (st1Inv P) (iso1Inv v) hP0_an hi1v)
    -- Shrink local ball around ![pt.1.1, pt.1.2] inside B_t so phi2 maps tube into U_t_all
    let w' : H3ModQ := ![pt.1.1, pt.1.2]
    have hphi2_w' : phi2 (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) ∈ U_t_all := by
      have hT2 : ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V2_st rZ2 rTh2 :=
        ⟨one_ne_zero, hpt.1.1.2, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩
      obtain ⟨t2, ht2, hp2⟩ := hphi2_lam ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt)
        ⟨hT2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
      have hp2' : phi2 (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) =
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (w' 0, w' 1)) j) t2 := hp2
      rw [hp2']; exact (hLt_all.2.2.2.2.2.2 ((w' 0, w' 1), t2)
        ⟨by change ![w' 0, w' 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hpt.1, ht2⟩).2
    have hc_p2 : ContinuousAt phi2 (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) :=
      (hphi2_an (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0])
        ⟨one_ne_zero, by change ![w' 0, w' 1] ∈ V2_st; rw [h4c2_vec2_eta]; exact hpt.1.1.2,
          by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩).continuousAt
    obtain ⟨δp, hδp, hδp_sub⟩ := Metric.mem_nhds_iff.mp (hc_p2 (hUta_o.mem_nhds hphi2_w'))
    obtain ⟨δv, hδv, hδv_sub⟩ := Metric.isOpen_iff.mp hBto w' hpt.1
    let r_w := min δv (δp / 2)
    let rZ_w := min rZ2 (δp / 2)
    let rTh_w := min rTh2 (δp / 2)
    have hr_w : 0 < r_w := lt_min hδv (half_pos hδp)
    have hrZ_w : 0 < rZ_w := lt_min hrZ2 (half_pos hδp)
    have hrTh_w : 0 < rTh_w := lt_min hrTh2 (half_pos hδp)
    let B_w : Set H3ModQ := Metric.ball w' r_w
    let W_w : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_w ∧ p.2 ≠ 0}
    have hBw_sub : B_w ⊆ B_t := (Metric.ball_subset_ball (min_le_left _ _)).trans hδv_sub
    have hphi2_Bw : Set.MapsTo phi2 (h3Tube B_w rZ_w rTh_w) U_t_all := fun z hz => by
      have hz_T2 : z ∈ h3Tube V2_st rZ2 rTh2 :=
        ⟨hz.1, (hBw_sub hz.2.1).1.2, lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
         lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩
      have hsc : (z.1, (z.2 0)⁻¹ • z.2) ∈ Metric.ball (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) δp := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm, pi_norm_lt_iff hδp]
          intro a; fin_cases a
          · simpa using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (by linarith))
          · have hb : ‖h3BaseQ z - w'‖ < r_w := by simpa [B_w, dist_eq_norm] using hz.2.1
            exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w') 0)
              (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
          · have hb : ‖h3BaseQ z - w'‖ < r_w := by simpa [B_w, dist_eq_norm] using hz.2.1
            exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w') 1)
              (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
        · rw [dist_eq_norm, pi_norm_lt_iff hδp]
          intro a; fin_cases a
          · simp [inv_mul_cancel₀ hz.1, hδp]
          · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.1 ((min_le_right _ _).trans (by linarith))
          · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.2 ((min_le_right _ _).trans (by linarith))
      have hmem := hUta_c _ (hδp_sub hsc) (z.2 0) hz.1
      rw [← hphi2_hom _ (h4c2_isConic_h3Tube V2_st rZ2 rTh2 z hz_T2 (z.2 0)⁻¹ (inv_ne_zero hz.1)) (z.2 0) hz.1,
        smul_smul, mul_inv_cancel₀ hz.1, one_smul] at hmem
      exact hmem
    have hkP0_an : f1ZIsAnalytic m U_t_all (kOp i j (st1Inv P)) :=
      ((hkOp_ij U_s_tube U_t_all hUst_o hUst_c (Set.inter_subset_left.trans hU1_sub)
        hUta_o hUta_c (fun _ hz => hz.1.2.1) (fun _ hz => hz.2)).2.2.2.2.1 m _ hP0_an).1
    have hψP_an : f1ZIsAnalytic m (h3Tube B_w rZ_w rTh_w) (ψ_std P) :=
      ((hst2_sl U_t_all (h3Tube B_w rZ_w rTh_w) hUta_o hUta_c (fun _ hz => hz.1.1)
        (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w rTh_w) (h4c2_isConic_h3Tube _ _ _)
        (fun z hz => ⟨hz.1, (hBw_sub hz.2.1).1.2, lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
          lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩)
        hphi2_Bw).2.2.2.2.1 m _ hkP0_an).1
    have hi2_w := hiso2 B_w Metric.isOpen_ball (hBw_sub.trans fun _ h => h.1.2)
    have hFk_an_w : opModIsAnalytic d W_w (F_k (iso1Inv v)) :=
      h4c2_opModIsAnalytic_mono (B := B_w) (W2 := W_t) (h4c2_isOpen_opCone Metric.isOpen_ball) (fun p hp => ⟨hBw_sub hp.1, hp.2⟩) (hFan d _ hi1v)
    have hact2_an : opModIsAnalytic (m + d) W_t (O2.modAct x2 j (kOp i j (st1Inv P)) (F_k (iso1Inv v))) :=
      hStd2.2.2.2.2.2.1 j U_t_all W_t m d _ _ hLt_all hkP0_an (hFan d _ hi1v)
    have hstep3 := (hi2.1 (m + d) _ _
      (hFan (m + d) _ (hi1.2.2.2.1 (m + d) _
        (h4c2_opModIsAnalytic_congr (hi1.2.2.2.1 (m + d) _ hact1_an).1 (h4c2_opModEqOn_symm hgerm_eq))).2)
      hact2_an hstep2).1 k pt hpt
    have hstep4 := hi2_w.2.2.2.2.2 U_t_all rZ_w rTh_w hrZ_w (min_le_left _ _) hrTh_w (min_le_left _ _)
      hUta_o hUta_c (fun _ hz => hz.1.1) hphi2_Bw m d (kOp i j (st1Inv P)) (F_k (iso1Inv v))
      hkP0_an hFk_an_w k pt ⟨Metric.mem_ball_self hr_w, hpt.2⟩
    have hstep5 := (hH4b2.1.2.2 B_w rZ_w rTh_w W_w m d (ψ_std P) (iso2 (F_k (iso1Inv v)))
      Metric.isOpen_ball hrZ_w hrTh_w (h4c2_isOpen_opCone Metric.isOpen_ball)
      (fun p hp => ⟨hp.2, hp.1⟩) hψP_an (hi2_w.2.2.2.1 d _ hFk_an_w).1 k pt ⟨Metric.mem_ball_self hr_w, hpt.2⟩).symm
    exact hstep3.trans (hstep4.trans hstep5)
  have hG1_semi := hG_semi F1 hF1_B.1 hF1_B.2.1 hF1_B.2.2.1 hF1_B.2.2.2.1
    (fun m d P v hP hv => hF1_B.2.2.2.2 U_s_tube U_t_all hLs_tube hLt_all (fun _ hz => hz.1.2.1) (fun _ hz => hz.2) m d P v hP hv)
  have hG2_semi := hG_semi F2 hF2_B.1 hF2_B.2.1 hF2_B.2.2.1 hF2_B.2.2.2.1
    (fun m d P v hP hv => hF2_B.2.2.2.2 U_s_tube U_t_all hLs_tube hLt_all (fun _ hz => hz.1.2.1) (fun _ hz => hz.2) m d P v hP hv)
  -- G1Inv properties on (W_s, W_t)
  have hG1Inv_r : ∀ d w, opModIsAnalytic d W_t w →
      opModIsAnalytic d W_s (G1Inv w) ∧ opModEqOn W_t (G1 (G1Inv w)) w := fun d w hw => by
    have h1 := (hi2.2.2.2.1 d w hw).2
    have h2 := hF1I_B.2.2.2 d _ h1
    refine ⟨(hi1.2.2.2.1 d _ h2).1, ?_⟩
    have hstep1 : opModEqOn W_s (iso1Inv (G1Inv w)) (F1Inv (iso2Inv w)) := (hi1.2.2.2.2.1 d _ h2).1
    have hstep2 : opModEqOn W_t (F1 (iso1Inv (G1Inv w))) (iso2Inv w) :=
      h4c2_opModEqOn_trans (hF1_B.1 d _ _ (hi1.2.2.2.1 d _ (hi1.2.2.2.1 d _ h2).1).2 h2 hstep1)
        (hInv_B.2 d _ h1)
    exact h4c2_opModEqOn_trans
      ((hi2.1 d _ _ (hF1_B.2.2.2.1 d _ (hi1.2.2.2.1 d _ (hi1.2.2.2.1 d _ h2).1).2) h1 hstep2).1)
      (hi2.2.2.2.2.1 d w hw).2
  have hG1Inv_l : ∀ d v, opModIsAnalytic d W_s v → opModEqOn W_s (G1Inv (G1 v)) v := fun d v hv => by
    have h1 := (hi1.2.2.2.1 d v hv).2
    have h2 := hF1_B.2.2.2.1 d _ h1
    have hstep1 : opModEqOn W_t (iso2Inv (G1 v)) (F1 (iso1Inv v)) := (hi2.2.2.2.2.1 d _ h2).1
    have hstep2 : opModEqOn W_s (F1Inv (iso2Inv (G1 v))) (iso1Inv v) :=
      h4c2_opModEqOn_trans (hF1I_B.1 d _ _ (hi2.2.2.2.1 d _ (hi2.2.2.2.1 d _ h2).1).2 h2 hstep1)
        (hInv_B.1 d _ h1)
    exact h4c2_opModEqOn_trans
      ((hi1.1 d _ _ (hF1I_B.2.2.2 d _ (hi2.2.2.2.1 d _ (hi2.2.2.2.1 d _ h2).1).2) h1 hstep2).1)
      (hi1.2.2.2.2.1 d v hv).2
  have hG1Inv_c : ∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 →
      opModEqOn W_t m1 m2 → opModEqOn W_s (G1Inv m1) (G1Inv m2) := fun d m1 m2 h1 h2 heq =>
    (hi1.1 d _ _ (hF1I_B.2.2.2 d _ (hi2.2.2.2.1 d m1 h1).2) (hF1I_B.2.2.2 d _ (hi2.2.2.2.1 d m2 h2).2)
      (hF1I_B.1 d _ _ (hi2.2.2.2.1 d m1 h1).2 (hi2.2.2.2.1 d m2 h2).2 (hi2.1 d m1 m2 h1 h2 heq).2)).1
  have hG1Inv_sm : ∀ d (c : ℂ) w, opModIsAnalytic d W_t w →
      opModEqOn W_s (G1Inv (opModSmul c w)) (opModSmul c (G1Inv w)) := fun d c w hw =>
    h4c2_opModEqOn_trans
      ((hi1.1 d _ _ (hF1I_B.2.2.2 d _ (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hw)).2)
        (h4c2_opModIsAnalytic_smul c (hF1I_B.2.2.2 d _ (hi2.2.2.2.1 d w hw).2))
        (h4c2_opModEqOn_trans
          (hF1I_B.1 d _ _ (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hw)).2
            (h4c2_opModIsAnalytic_smul c (hi2.2.2.2.1 d w hw).2) (hi2.2.2.1 d c w hw).2)
          (hF1I_B.2.2.1 d c _ (hi2.2.2.2.1 d w hw).2))).1)
      (hi1.2.2.1 d c _ (hF1I_B.2.2.2 d _ (hi2.2.2.2.1 d w hw).2)).1
  -- Nonvanishing of G1 opModGen0 via opModIsAnalytic_drop contradiction
  have hG1_ne : ∃ pt0 ∈ W_t, opModPrincipal 0 (G1 opModGen0) pt0.1 pt0.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hgen0 : opModIsAnalytic 0 W_s opModGen0 :=
      h4c2_opModGen0_analytic (h4c2_isOpen_opCone Metric.isOpen_ball)
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hdrop : opModIsAnalytic (-1) W_t (G1 opModGen0) :=
      h4c2_opModIsAnalytic_drop (hG1_semi.2.2.2.1 0 opModGen0 hgen0) hall
    have hinv_m1 := (hG1Inv_r (-1) _ hdrop).1
    have h0_val : G1Inv (G1 opModGen0) 0 (u0 0, u0 1) 1 = 0 :=
      hinv_m1.1 0 (by omega) ((u0 0, u0 1), 1)
        ⟨by change ![u0 0, u0 1] ∈ B_s; rw [h4c2_vec2_eta]; exact Metric.mem_ball_self hr_s, one_ne_zero⟩
    have h1_val := hG1Inv_l 0 opModGen0 hgen0 0 ((u0 0, u0 1), 1)
      ⟨by change ![u0 0, u0 1] ∈ B_s; rw [h4c2_vec2_eta]; exact Metric.mem_ball_self hr_s, one_ne_zero⟩
    rw [h0_val] at h1_val
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [opModGen0] using h1_val.symm)
  obtain ⟨c_sc, hc_sc⟩ := h4c2_end_mod0_const hC2b1 Metric.isOpen_ball
    (convex_ball u0 r_s).isPreconnected ⟨u0, Metric.mem_ball_self hr_s⟩
    hBto hrZ1 hrTh1 hG1_semi hG2_semi hG1Inv_l hG1Inv_r hG1Inv_c hG1Inv_sm hG1_ne
  -- Unconjugate to F2 v = c_sc • F1 v on W_t
  have hF2_eq_cF1 : ∀ d v, opModIsAnalytic d W_s v → opModEqOn W_t (F2 v) (opModSmul c_sc (F1 v)) := by
    intro d v hv
    have hu := (hi1.2.2.2.1 d v hv).1
    have hsc := hc_sc d (iso1 v) hu
    have h1 : opModEqOn W_t (G2 (iso1 v)) (iso2 (F2 v)) :=
      (hi2.1 d _ _ (hF2_B.2.2.2.1 d _ (hi1.2.2.2.1 d _ hu).2) (hF2_B.2.2.2.1 d v hv)
        (hF2_B.1 d _ _ (hi1.2.2.2.1 d _ hu).2 hv (hi1.2.2.2.2.1 d v hv).1)).1
    have h2 : opModEqOn W_t (G1 (iso1 v)) (iso2 (F1 v)) :=
      (hi2.1 d _ _ (hF1_B.2.2.2.1 d _ (hi1.2.2.2.1 d _ hu).2) (hF1_B.2.2.2.1 d v hv)
        (hF1_B.1 d _ _ (hi1.2.2.2.1 d _ hu).2 hv (hi1.2.2.2.2.1 d v hv).1)).1
    have h3 : opModEqOn W_t (iso2 (F2 v)) (iso2 (opModSmul c_sc (F1 v))) :=
      h4c2_opModEqOn_trans (h4c2_opModEqOn_symm h1)
        (h4c2_opModEqOn_trans hsc
          (h4c2_opModEqOn_trans (fun k p hp => by simp only [opModSmul]; exact congrArg (c_sc * ·) (h2 k p hp))
            (h4c2_opModEqOn_symm (hi2.2.2.1 d c_sc (F1 v) (hF1_B.2.2.2.1 d v hv)).1)))
    exact h4c2_opModEqOn_trans (h4c2_opModEqOn_symm (hi2.2.2.2.2.1 d _ (hF2_B.2.2.2.1 d v hv)).1)
      (h4c2_opModEqOn_trans
        ((hi2.1 d _ _ (hi2.2.2.2.1 d _ (hF2_B.2.2.2.1 d v hv)).1
          (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c_sc (hF1_B.2.2.2.1 d v hv))).1 h3).2)
        (hi2.2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c_sc (hF1_B.2.2.2.1 d v hv))).1)
  -- Evaluate at opModGen0 at (u0', 1) to prove c_sc = 1
  have hc_one : c_sc = 1 := by
    have hgen0 : opModIsAnalytic 0 W_s opModGen0 :=
      h4c2_opModGen0_analytic (h4c2_isOpen_opCone Metric.isOpen_ball)
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hu0'_Bt : u0' ∈ B_t := ⟨hu0'_int, Metric.mem_ball_self hr_s⟩
    have h0 := hF2_eq_cF1 0 opModGen0 hgen0 0 ((u0' 0, u0' 1), 1)
      ⟨by change ![u0' 0, u0' 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hu0'_Bt, one_ne_zero⟩
    change opModPrincipal 0 (F2 opModGen0) (u0' 0, u0' 1) 1 =
      c_sc * opModPrincipal 0 (F1 opModGen0) (u0' 0, u0' 1) 1 at h0
    rw [hprinc_eq] at h0
    have : (1 - c_sc) * opModPrincipal 0 (F1 opModGen0) (u0' 0, u0' 1) 1 = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h1 | h2
    · linear_combination -h1
    · exact absurd h2 hprinc_ne
  refine ⟨B_s, B_t, Metric.isOpen_ball, hBto, Metric.mem_ball_self hr_s, ⟨hu0'_int, Metric.mem_ball_self hr_s⟩,
    fun _ hq => (hBs_sub hq).1.1, fun _ hq => hq.1.1, hχ1_Bt, hχInv1_Bs, fun d v hv k pt hpt => ?_⟩
  have h1 := hF2_eq_cF1 d v hv k pt hpt
  rw [hc_one] at h1; simpa [opModSmul] using h1

private theorem h4c2_local_overlap_G_semi
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {kOp : ι → κ → F1ZSym → F1ZSym}
    (i1 i2 : ι) (j1 : κ)
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (hOOp1_sub : O1.OOp i1 i2 ⊆ O1.UOp i1)
    (hphiOp1 : f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (hkOp1 : f1IsSheafLocalOpMap (O1.UOp i1) (opCompDtgt O1 O2 h i1 j1) (kOp i1 j1) (opCompPhaseMap O1 h i1 j1))
    {V_st_s V_st_t B_s2 B_t : Set H3ModQ} {rZ_s rTh_s rZ_t rTh_t : ℝ}
    {U_st_s U_st_t U_s2_tube U_s1_ov U_t_ov : Set F1PhasePt}
    {phi_s phiInv_s phi_t : F1PhasePt → F1PhasePt}
    {st_s stInv_s st_t : F1ZSym → F1ZSym}
    {iso_s isoInv_s iso_t isoInv_t : OpModSec → OpModSec}
    (hBs2_o : IsOpen B_s2) (hBs2_sub : B_s2 ⊆ V_st_s)
    (hBto : IsOpen B_t) (hBt_sub : B_t ⊆ V_st_t)
    (hrZ_s : 0 < rZ_s) (hrTh_s : 0 < rTh_s) (hrZ_t : 0 < rZ_t) (hrTh_t : 0 < rTh_t)
    (hUss_sub : U_st_s ⊆ O1.UOp i2)
    (hUs2t_o : IsOpen U_s2_tube) (hUs2t_c : f1IsConic U_s2_tube) (hUs2t_sub : U_s2_tube ⊆ U_st_s)
    (hUs2t_phiInv : Set.MapsTo phiInv_s U_s2_tube (h3Tube B_s2 rZ_s rTh_s))
    (hUs1_o : IsOpen U_s1_ov) (hUs1_c : f1IsConic U_s1_ov) (hUs1_OOp : U_s1_ov ⊆ O1.OOp i1 i2)
    (hUs1_cs : Set.MapsTo (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) U_s1_ov U_s2_tube)
    (hUtov_o : IsOpen U_t_ov) (hUtov_c : f1IsConic U_t_ov)
    (hUtov_dtgt : U_t_ov ⊆ opCompDtgt O1 O2 h i1 j1) (hUtov_Ust : U_t_ov ⊆ U_st_t)
    (hUtov_to_Us1 : Set.MapsTo (opCompPhaseMap O1 h i1 j1) U_t_ov U_s1_ov)
    (hphi_Us2 : Set.MapsTo phi_s (h3Tube B_s2 rZ_s rTh_s) U_s2_tube)
    (hphit_an : AnalyticOnNhd ℂ phi_t (h3Tube V_st_t rZ_t rTh_t))
    (hphit_hom : ∀ q ∈ h3Tube V_st_t rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
      phi_t (q.1, c • q.2) = ((phi_t q).1, c • (phi_t q).2))
    (hphit_lam : ∀ q ∈ h3Tube V_st_t rZ_t rTh_t ∩ h3Lambda0Set,
      let q2 := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧ phi_t q =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1) t')
    (hstInvs_sl : f1IsSheafLocalOpMap (h3Tube V_st_s rZ_s rTh_s) U_st_s stInv_s phiInv_s)
    (hsts_inv_r : ∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_st_s rZ_s rTh_s →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st_s (stInv_s Q)) Q)
    (hstt_sl : f1IsSheafLocalOpMap U_st_t (h3Tube V_st_t rZ_t rTh_t) st_t phi_t)
    (hiso_s : ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V_st_s →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' m1 m2 → opModEqOn W'' (iso_s m1) (iso_s m2) ∧ opModEqOn W'' (isoInv_s m1) (isoInv_s m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' (iso_s (opModAdd m1 m2)) (opModAdd (iso_s m1) (iso_s m2)) ∧
        opModEqOn W'' (isoInv_s (opModAdd m1 m2)) (opModAdd (isoInv_s m1) (isoInv_s m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
        opModEqOn W'' (iso_s (opModSmul c v)) (opModSmul c (iso_s v)) ∧
        opModEqOn W'' (isoInv_s (opModSmul c v)) (opModSmul c (isoInv_s v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso_s v) ∧ opModIsAnalytic d W'' (isoInv_s v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv_s (iso_s v)) v ∧ opModEqOn W'' (iso_s (isoInv_s v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ_s → 0 < rTh'' → rTh'' ≤ rTh_s →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U_st_s → Set.MapsTo phi_s (h3Tube V'' rZ'' rTh'') U'' →
        ∀ m d P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
          opModEqOn W'' (iso_s (O1.modAct 0 i2 P v)) (opStdModAct m d (st_s P) (iso_s v))))
    (hiso_t : ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V_st_t →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' m1 m2 → opModEqOn W'' (iso_t m1) (iso_t m2) ∧ opModEqOn W'' (isoInv_t m1) (isoInv_t m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' (iso_t (opModAdd m1 m2)) (opModAdd (iso_t m1) (iso_t m2)) ∧
        opModEqOn W'' (isoInv_t (opModAdd m1 m2)) (opModAdd (isoInv_t m1) (isoInv_t m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
        opModEqOn W'' (iso_t (opModSmul c v)) (opModSmul c (iso_t v)) ∧
        opModEqOn W'' (isoInv_t (opModSmul c v)) (opModSmul c (isoInv_t v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso_t v) ∧ opModIsAnalytic d W'' (isoInv_t v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv_t (iso_t v)) v ∧ opModEqOn W'' (iso_t (isoInv_t v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ_t → 0 < rTh'' → rTh'' ≤ rTh_t →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U_st_t → Set.MapsTo phi_t (h3Tube V'' rZ'' rTh'') U'' →
        ∀ m d P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
          opModEqOn W'' (iso_t (O2.modAct (h.base 0) j1 P v)) (opStdModAct m d (st_t P) (iso_t v))))
    (hLs2_tube : OpModDomLiftsInto O1 0 i2 U_s2_tube {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0})
    (hLt_ov : OpModDomLiftsInto O2 (h.base 0) j1 U_t_ov {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0})
    (M : OpModSec → OpModSec)
    (hMc : ∀ d m1 m2,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m1 →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m1 m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M m1) (M m2))
    (hMa : ∀ d m1 m2,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m1 →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M (opModAdd m1 m2)) (opModAdd (M m1) (M m2)))
    (hMs : ∀ d (c : ℂ) v,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M (opModSmul c v)) (opModSmul c (M v)))
    (hMan : ∀ d v,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M v))
    (hMsem : ∀ m d P v, f1ZIsAnalytic m U_s2_tube P →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
        (M (O1.modAct 0 i2 P v)) (O2.modAct (h.base 0) j1 (kOp i1 j1 (O1.phiOp i1 i2 P)) (M v))) :
    h4IsOpModSemiOn (h3Tube B_s2 rZ_s rTh_s)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct
      (fun P => st_t (kOp i1 j1 (O1.phiOp i1 i2 (stInv_s P))))
      (fun v => iso_t (M (isoInv_s v))) := by
  let x2 := h.base 0
  let τ1 := O2.modPatch j1
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
  let ψ_std : F1ZSym → F1ZSym := fun P => st_t (kOp i1 j1 (O1.phiOp i1 i2 (stInv_s P)))
  have hi_s := hiso_s B_s2 hBs2_o hBs2_sub
  have hi_t := hiso_t B_t hBto hBt_sub
  refine ⟨fun d m1 m2 h1 h2 heq =>
      (hi_t.1 d _ _ (hMan d _ (hi_s.2.2.2.1 d m1 h1).2) (hMan d _ (hi_s.2.2.2.1 d m2 h2).2)
        (hMc d _ _ (hi_s.2.2.2.1 d m1 h1).2 (hi_s.2.2.2.1 d m2 h2).2 (hi_s.1 d m1 m2 h1 h2 heq).2)).1,
    fun d m1 m2 h1 h2 =>
      h4c2_opModEqOn_trans
        ((hi_t.1 d _ _ (hMan d _ (hi_s.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).2)
          (h4c2_opModIsAnalytic_add (hMan d _ (hi_s.2.2.2.1 d m1 h1).2) (hMan d _ (hi_s.2.2.2.1 d m2 h2).2))
          (h4c2_opModEqOn_trans
            (hMc d _ _ (hi_s.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).2
              (h4c2_opModIsAnalytic_add (hi_s.2.2.2.1 d m1 h1).2 (hi_s.2.2.2.1 d m2 h2).2) (hi_s.2.1 d m1 m2 h1 h2).2)
            (hMa d _ _ (hi_s.2.2.2.1 d m1 h1).2 (hi_s.2.2.2.1 d m2 h2).2))).1)
        (hi_t.2.1 d _ _ (hMan d _ (hi_s.2.2.2.1 d m1 h1).2) (hMan d _ (hi_s.2.2.2.1 d m2 h2).2)).1,
    fun d c v hv =>
      h4c2_opModEqOn_trans
        ((hi_t.1 d _ _ (hMan d _ (hi_s.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)).2)
          (h4c2_opModIsAnalytic_smul c (hMan d _ (hi_s.2.2.2.1 d v hv).2))
          (h4c2_opModEqOn_trans
            (hMc d _ _ (hi_s.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)).2
              (h4c2_opModIsAnalytic_smul c (hi_s.2.2.2.1 d v hv).2) (hi_s.2.2.1 d c v hv).2)
            (hMs d c _ (hi_s.2.2.2.1 d v hv).2))).1)
        (hi_t.2.2.1 d c _ (hMan d _ (hi_s.2.2.2.1 d v hv).2)).1,
    fun d v hv => (hi_t.2.2.2.1 d _ (hMan d _ (hi_s.2.2.2.1 d v hv).2)).1,
    fun m d P v hP hv k pt hpt => ?_⟩
  have hP0_an : f1ZIsAnalytic m U_s2_tube (stInv_s P) :=
    ((hstInvs_sl (h3Tube B_s2 rZ_s rTh_s) U_s2_tube (h4c2_isOpen_h3Tube hBs2_o rZ_s rTh_s)
      (h4c2_isConic_h3Tube _ _ _) (fun z hz => ⟨hz.1, hBs2_sub hz.2.1, hz.2.2⟩)
      hUs2t_o hUs2t_c hUs2t_sub hUs2t_phiInv).2.2.2.2.1 m P hP).1
  have hst_eq : f1ZEqOn (h3Tube B_s2 rZ_s rTh_s) (st_s (stInv_s P)) P :=
    hsts_inv_r (h3Tube B_s2 rZ_s rTh_s) (h4c2_isOpen_h3Tube hBs2_o rZ_s rTh_s)
      (h4c2_isConic_h3Tube _ _ _) (fun z hz => ⟨hz.1, hBs2_sub hz.2.1, hz.2.2⟩) m P hP
  have hisv := (hi_s.2.2.2.1 d v hv).2
  have hact1_an := hStd1.2.2.2.2.2.1 i2 U_s2_tube W_s2 m d (stInv_s P) (isoInv_s v) hLs2_tube hP0_an hisv
  have hgerm_eq : opModEqOn W_s2 (h4GermStdModAct P v) (iso_s (O1.modAct 0 i2 (stInv_s P) (isoInv_s v))) := by
    have h1 := hH4b2.1.2.2 B_s2 rZ_s rTh_s W_s2 m d P v hBs2_o hrZ_s hrTh_s
      (h4c2_isOpen_opCone hBs2_o) (fun p hp => ⟨hp.2, hp.1⟩) hP hv
    have h2 := hi_s.2.2.2.2.2 U_s2_tube rZ_s rTh_s hrZ_s le_rfl hrTh_s le_rfl hUs2t_o hUs2t_c
      hUs2t_sub hphi_Us2 m d (stInv_s P) (isoInv_s v) hP0_an hisv
    have h3 : opModEqOn W_s2 (opStdModAct m d P v) (opStdModAct m d (st_s (stInv_s P)) (iso_s (isoInv_s v))) := by
      have hact := (hG1.2.2.2.1 B_s2 rZ_s rTh_s hBs2_o hrZ_s hrTh_s).2.1
        m P (st_s (stInv_s P)) (opModToH3Form d v) (opModToH3Form d (iso_s (isoInv_s v)))
        (h4c2_f1ZEqOn_symm hst_eq)
        (fun r qt hqt => by
          have h2p := (hi_s.2.2.2.2.1 d v hv).2 (d - r) ((qt.1 0, qt.1 1), qt.2)
            ⟨by change ![qt.1 0, qt.1 1] ∈ B_s2; rw [h4c2_vec2_eta]; exact hqt.1, hqt.2⟩
          simpa [opModToH3Form] using h2p.symm)
      intro k0 p hp
      by_cases hk0 : k0 ≤ m + d
      · simp only [opStdModAct, opModOfH3Form, hk0, ↓reduceIte, h4c2_h3Act_eq_g1Act]
        exact hact (m + d - k0).toNat (![p.1.1, p.1.2], p.2) hp
      · simp only [opStdModAct, opModOfH3Form, hk0, ↓reduceIte]
    exact h4c2_opModEqOn_trans h1 (h4c2_opModEqOn_trans h3 (h4c2_opModEqOn_symm h2))
  have hstep1 : opModEqOn W_s2 (isoInv_s (h4GermStdModAct P v)) (O1.modAct 0 i2 (stInv_s P) (isoInv_s v)) :=
    h4c2_opModEqOn_trans
      ((hi_s.1 (m + d) _ _ (h4c2_opModIsAnalytic_congr (hi_s.2.2.2.1 (m + d) _ hact1_an).1
          (h4c2_opModEqOn_symm hgerm_eq)) (hi_s.2.2.2.1 (m + d) _ hact1_an).1 hgerm_eq).2)
      (hi_s.2.2.2.2.1 (m + d) _ hact1_an).1
  have hstep2 : opModEqOn W_t (M (isoInv_s (h4GermStdModAct P v)))
      (O2.modAct x2 j1 (kOp i1 j1 (O1.phiOp i1 i2 (stInv_s P))) (M (isoInv_s v))) :=
    h4c2_opModEqOn_trans
      (hMc (m + d) _ _ (hi_s.2.2.2.1 (m + d) _
        (h4c2_opModIsAnalytic_congr (hi_s.2.2.2.1 (m + d) _ hact1_an).1 (h4c2_opModEqOn_symm hgerm_eq))).2
        hact1_an hstep1)
      (hMsem m d (stInv_s P) (isoInv_s v) hP0_an hisv)
  let w' : H3ModQ := ![pt.1.1, pt.1.2]
  have hphit_w' : phi_t (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) ∈ U_t_ov := by
    have hT2 : ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V_st_t rZ_t rTh_t :=
      ⟨one_ne_zero, hBt_sub hpt.1, by simp [hrZ_t], by simp [hrTh_t], by simp [hrTh_t]⟩
    obtain ⟨t2, ht2, hp2⟩ := hphit_lam ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hT2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp2' : phi_t (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (w' 0, w' 1)) j1) t2 := hp2
    rw [hp2']; exact (hLt_ov.2.2.2.2.2.2 ((w' 0, w' 1), t2)
      ⟨by change ![w' 0, w' 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hpt.1, ht2⟩).2
  have hc_pt : ContinuousAt phi_t (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) :=
    (hphit_an (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0])
      ⟨one_ne_zero, by change ![w' 0, w' 1] ∈ V_st_t; rw [h4c2_vec2_eta]; exact hBt_sub hpt.1,
        by simp [hrZ_t], by simp [hrTh_t], by simp [hrTh_t]⟩).continuousAt
  obtain ⟨δp, hδp, hδp_sub⟩ := Metric.mem_nhds_iff.mp (hc_pt (hUtov_o.mem_nhds hphit_w'))
  obtain ⟨δv, hδv, hδv_sub⟩ := Metric.isOpen_iff.mp hBto w' hpt.1
  let r_w := min δv (δp / 2); let rZ_w := min rZ_t (δp / 2); let rTh_w := min rTh_t (δp / 2)
  have hr_w : 0 < r_w := lt_min hδv (half_pos hδp)
  have hrZ_w : 0 < rZ_w := lt_min hrZ_t (half_pos hδp)
  have hrTh_w : 0 < rTh_w := lt_min hrTh_t (half_pos hδp)
  let B_w : Set H3ModQ := Metric.ball w' r_w
  let W_w : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_w ∧ p.2 ≠ 0}
  have hBw_sub : B_w ⊆ B_t := (Metric.ball_subset_ball (min_le_left _ _)).trans hδv_sub
  have hphit_Bw : Set.MapsTo phi_t (h3Tube B_w rZ_w rTh_w) U_t_ov := fun z hz => by
    have hz_T2 : z ∈ h3Tube V_st_t rZ_t rTh_t :=
      ⟨hz.1, hBt_sub (hBw_sub hz.2.1), lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
       lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩
    have hsc : (z.1, (z.2 0)⁻¹ • z.2) ∈ Metric.ball (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) δp := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hδp]
        intro a; fin_cases a
        · simpa using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (by linarith))
        · have hb : ‖h3BaseQ z - w'‖ < r_w := by simpa [B_w, dist_eq_norm] using hz.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w') 0)
            (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
        · have hb : ‖h3BaseQ z - w'‖ < r_w := by simpa [B_w, dist_eq_norm] using hz.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w') 1)
            (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · rw [dist_eq_norm, pi_norm_lt_iff hδp]
        intro a; fin_cases a
        · simp [inv_mul_cancel₀ hz.1, hδp]
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.1 ((min_le_right _ _).trans (by linarith))
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.2 ((min_le_right _ _).trans (by linarith))
    have hmem := hUtov_c _ (hδp_sub hsc) (z.2 0) hz.1
    rw [← hphit_hom _ (h4c2_isConic_h3Tube V_st_t rZ_t rTh_t z hz_T2 (z.2 0)⁻¹ (inv_ne_zero hz.1)) (z.2 0) hz.1,
      smul_smul, mul_inv_cancel₀ hz.1, one_smul] at hmem
    exact hmem
  have hphiP0_an : f1ZIsAnalytic m U_s1_ov (O1.phiOp i1 i2 (stInv_s P)) :=
    ((hphiOp1 U_s2_tube U_s1_ov hUs2t_o hUs2t_c (hUs2t_sub.trans hUss_sub)
      hUs1_o hUs1_c hUs1_OOp hUs1_cs).2.2.2.2.1 m _ hP0_an).1
  have hkphiP0_an : f1ZIsAnalytic m U_t_ov (kOp i1 j1 (O1.phiOp i1 i2 (stInv_s P))) :=
    ((hkOp1 U_s1_ov U_t_ov hUs1_o hUs1_c (hUs1_OOp.trans hOOp1_sub)
      hUtov_o hUtov_c hUtov_dtgt hUtov_to_Us1).2.2.2.2.1 m _ hphiP0_an).1
  have hψP_an : f1ZIsAnalytic m (h3Tube B_w rZ_w rTh_w) (ψ_std P) :=
    ((hstt_sl U_t_ov (h3Tube B_w rZ_w rTh_w) hUtov_o hUtov_c hUtov_Ust
      (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w rTh_w) (h4c2_isConic_h3Tube _ _ _)
      (fun z hz => ⟨hz.1, hBt_sub (hBw_sub hz.2.1), lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩)
      hphit_Bw).2.2.2.2.1 m _ hkphiP0_an).1
  have hi_tw := hiso_t B_w Metric.isOpen_ball (hBw_sub.trans hBt_sub)
  have hM_an_w : opModIsAnalytic d W_w (M (isoInv_s v)) :=
    h4c2_opModIsAnalytic_mono (B := B_w) (W2 := W_t) (h4c2_isOpen_opCone Metric.isOpen_ball)
      (fun p hp => ⟨hBw_sub hp.1, hp.2⟩) (hMan d _ hisv)
  have hact2_an := hStd2.2.2.2.2.2.1 j1 U_t_ov W_t m d _ _ hLt_ov hkphiP0_an (hMan d _ hisv)
  have hstep3 := (hi_t.1 (m + d) _ _
    (hMan (m + d) _ (hi_s.2.2.2.1 (m + d) _
      (h4c2_opModIsAnalytic_congr (hi_s.2.2.2.1 (m + d) _ hact1_an).1 (h4c2_opModEqOn_symm hgerm_eq))).2)
    hact2_an hstep2).1 k pt hpt
  have hstep4 := hi_tw.2.2.2.2.2 U_t_ov rZ_w rTh_w hrZ_w (min_le_left _ _) hrTh_w (min_le_left _ _)
    hUtov_o hUtov_c hUtov_Ust hphit_Bw m d _ (M (isoInv_s v)) hkphiP0_an hM_an_w k pt
    ⟨Metric.mem_ball_self hr_w, hpt.2⟩
  have hstep5 := (hH4b2.1.2.2 B_w rZ_w rTh_w W_w m d (ψ_std P) (iso_t (M (isoInv_s v)))
    Metric.isOpen_ball hrZ_w hrTh_w (h4c2_isOpen_opCone Metric.isOpen_ball)
    (fun p hp => ⟨hp.2, hp.1⟩) hψP_an (hi_tw.2.2.2.1 d _ hM_an_w).1 k pt ⟨Metric.mem_ball_self hr_w, hpt.2⟩).symm
  exact hstep3.trans (hstep4.trans hstep5)

theorem S_h_4c2b_local_overlap_comparison_v1_v1
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1) : T_h_4c2b_local_overlap_comparison_v1 :=
  ⟨h4c2_same_chart_eq hG1 hH4b2 hC2a hC2b1,
   h4c2_local_overlap_G_semi hG1 hH4b2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
