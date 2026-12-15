module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2a_leading_and_conj_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of Stage-2a of Appendix G.2 (`S_g_2a_leading_and_conj_v1_v1`)

Constructive Stage-2a proof of `T_g_2a_leading_and_conj_v1` (leading half-form Lie transport `L_0`,
factorial budgets, Taylor conjugation law, and `g2ConjDerivCoeff` Cauchy bound).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private lemma sg2Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp


private def sg2DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)


private def sg2DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)


private def sg2DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)


private def sg2DirT : G1ModPt := (0, 1)


private def sg2DirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℂ f x v


private lemma sg2DY_eq (i : Fin 3) : f1DY i = sg2DirD (sg2DirY i) := rfl


private lemma sg2DP_eq (i : Fin 3) : f1DP i = sg2DirD (sg2DirP i) := rfl


private lemma sg2ModDq_eq (i : Fin 2) : g1ModDq i = sg2DirD (sg2DirQ i) := rfl


private lemma sg2ModDt_eq : g1ModDt = sg2DirD sg2DirT := rfl


private lemma sg2DirD_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    ∀ ⦃x⦄, x ∈ U → sg2DirD v f x = sg2DirD v g x := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hfg⟩
  simp only [sg2DirD, hev.fderiv_eq]


private lemma sg2DirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[k] f x = (sg2DirD v)^[k] g x := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg2DirD_congr v hU (fun y hy => ih hy) hx


private lemma sg2DirD_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (c : ℂ) (x : E) : sg2DirD v (fun _ => c) x = 0 := by
  simp [sg2DirD]


private lemma sg2DirD_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (sg2DirD v f) x := by
  have h1 : AnalyticAt ℂ (fderiv ℂ f) x := hf.fderiv
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h1

private lemma sg2DirD_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (sg2DirD v f) U :=
  fun x hx => sg2DirD_analyticAt v (hf x hx)


private lemma sg2DirD_iter_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((sg2DirD v)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact sg2DirD_analyticOnNhd v ih


private lemma sg2DirD_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    sg2DirD v (fun y => f y + g y) x = sg2DirD v f x + sg2DirD v g x := by
  simp [sg2DirD, fderiv_fun_add hf hg]


private lemma sg2DirD_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (c : ℂ) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    sg2DirD v (fun y => c * f y) x = c * sg2DirD v f x := by
  simp [sg2DirD, fderiv_const_mul hf]


private lemma sg2DirD_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    sg2DirD v (fun y => f y * g y) x = sg2DirD v f x * g x + f x * sg2DirD v g x := by
  have h := congrArg (fun L : E →L[ℂ] ℂ => L v) (fderiv_fun_mul hf hg)
  simpa [sg2DirD, mul_comm, add_comm] using h

private lemma sg2DirD_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (s : Finset ι) (F : ι → E → ℂ) {x : E}
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) x) :
    sg2DirD v (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, sg2DirD v (F i) x := by
  simp [sg2DirD, fderiv_fun_sum hF]


private lemma sg2DirD_iter_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[k] (fun y => f y + g y) x =
      (sg2DirD v)^[k] f x + (sg2DirD v)^[k] g x := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg2DirD_congr v hU (fun y hy => ih hy) hx]
    exact sg2DirD_add v
      (sg2DirD_iter_analyticOnNhd v k hf x hx).differentiableAt
      (sg2DirD_iter_analyticOnNhd v k hg x hx).differentiableAt


private lemma sg2DirD_iter_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) (c : ℂ) {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[k] (fun y => c * f y) x = c * (sg2DirD v)^[k] f x := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg2DirD_congr v hU (fun y hy => ih hy) hx]
    exact sg2DirD_smul v c (sg2DirD_iter_analyticOnNhd v k hf x hx).differentiableAt


private lemma sg2DirD_iter_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} (hU : IsOpen U) (s : Finset ι) (F : ι → E → ℂ)
    (hF : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[k] (fun y => ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, (sg2DirD v)^[k] (F i) x := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    rw [sg2DirD_congr v hU (fun y hy => ih hy) hx]
    rw [sg2DirD_finset_sum v s (fun i => (sg2DirD v)^[k] (F i))
      (fun i hi => (sg2DirD_iter_analyticOnNhd v k (hF i hi) x hx).differentiableAt)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply']


private lemma sg2DirD_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    sg2DirD v (sg2DirD w f) x = sg2DirD w (sg2DirD v f) x := by
  have hcont : ContDiffAt ℂ 2 f x := hf.contDiffAt.of_le le_top
  have hfd : fderiv ℂ (sg2DirD w f) x = (fderiv ℂ (fderiv ℂ f) x).flip w := by
    have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ ℂ w) (fderiv ℂ f y))
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt).comp x hf.fderiv.differentiableAt.hasFDerivAt
    exact h1.fderiv
  have hfd2 : fderiv ℂ (sg2DirD v f) x = (fderiv ℂ (fderiv ℂ f) x).flip v := by
    have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ f y))
        ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt).comp x hf.fderiv.differentiableAt.hasFDerivAt
    exact h1.fderiv
  simp only [sg2DirD, hfd, hfd2, ContinuousLinearMap.flip_apply]
  exact hcont.isSymmSndFDerivAt (by simp) v w


private lemma sg2DirD_iter_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) (a b : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[a] ((sg2DirD w)^[b] f) x = (sg2DirD w)^[b] ((sg2DirD v)^[a] f) x := by
  have h1 : ∀ k : ℕ, ∀ g : E → ℂ, AnalyticOnNhd ℂ g U →
      Set.EqOn (sg2DirD v ((sg2DirD w)^[k] g)) ((sg2DirD w)^[k] (sg2DirD v g)) U := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [sg2DirD_comm v w (sg2DirD_iter_analyticOnNhd w k hg x hx)]
      exact sg2DirD_congr w hU (ih g hg) hx
  induction a with
  | zero => intro _ _; rfl
  | succ a ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg2DirD_congr v hU (fun y hy => ih hy) hx]
    exact h1 b _ (sg2DirD_iter_analyticOnNhd v a hf) hx

private lemma sg2Deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {g : ℂ → E} {w0 : ℂ} {x v : E}
    (hg0 : g w0 = x) (hf : DifferentiableAt ℂ f x) (hg : HasDerivAt g v w0) :
    deriv (fun w => f (g w)) w0 = fderiv ℂ f x v := by
  subst hg0
  exact (hf.hasFDerivAt.comp_hasDerivAt w0 hg).deriv


private lemma sg2DirD_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    sg2DirD v f x = deriv (fun w : ℂ => f (x + w • v)) 0 := by
  let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
  have hL : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add x).hasDerivAt
    have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
    have hM1 : M 1 = v := by simp [M]
    rwa [hMeq, hM1] at hM
  exact (sg2Deriv_comp (by simp) hf hL).symm


private lemma sg2DirD_iter_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[k] f x = iteratedDeriv k (fun w : ℂ => f (x + w • v)) 0 := by
  induction k generalizing f with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun w : ℂ => sg2DirD v f (x + w • v)) =ᶠ[𝓝 (0 : ℂ)]
        deriv (fun w : ℂ => f (x + w • v)) := by
      have hcont : Continuous (fun w : ℂ => x + w • v) := by fun_prop
      have hmem : (fun w : ℂ => x + w • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
      filter_upwards [hmem] with w hw
      have hL : HasDerivAt (fun z : ℂ => x + z • v) v w := by
        let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun z : ℂ => x + M z) (M 1) w :=
          ((M.hasFDerivAt (x := w)).const_add x).hasDerivAt
        have hMeq : (fun z : ℂ => x + M z) = fun z : ℂ => x + z • v := funext fun z => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      exact (sg2Deriv_comp rfl (hf _ hw).differentiableAt hL).symm
    rw [ih (sg2DirD_analyticOnNhd v hf) hx]
    exact hev.iteratedDeriv_eq k


private def sg2BaseQCLM (i : Fin 2) : G1Q →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i


private def sg2CoordYCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)


private def sg2CoordPCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)


private lemma sg2ConeDom_isOpen {V : Set G1Q} (hV : IsOpen V) : IsOpen (g1ConeDom V) :=
  hV.prod isOpen_ne


private lemma sg2Tube_isOpen {V : Set G1Q} (hV : IsOpen V) {rZ rTheta : ℝ} :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hbase : Continuous g1BaseQ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 2).comp continuous_fst
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := hV.preimage hbase
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_Iio.preimage (((continuous_apply 0).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} := by
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have hcont : ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt :=
      (((continuous_apply 1).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hpt.1).norm
    exact Filter.inter_mem (h1.mem_nhds hpt.1) (hcont.preimage_mem_nhds (Iio_mem_nhds hpt.2))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} := by
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have hcont : ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt :=
      (((continuous_apply 2).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hpt.1).norm
    exact Filter.inter_mem (h1.mem_nhds hpt.1) (hcont.preimage_mem_nhds (Iio_mem_nhds hpt.2))
  have heq : g1Tube V rZ rTheta =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | g1BaseQ pt ∈ V}) ∩
      ({pt : F1PhasePt | ‖pt.1 0‖ < rZ} ∩
       ({pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} ∩
        {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt
    constructor
    · rintro ⟨h1', h2', h3', h4', h5'⟩
      exact ⟨⟨h1', h2'⟩, ⟨h3', ⟨⟨h1', h4'⟩, ⟨h1', h5'⟩⟩⟩⟩
    · rintro ⟨⟨h1', h2'⟩, ⟨h3', ⟨⟨_, h4'⟩, ⟨_, h5'⟩⟩⟩⟩
      exact ⟨h1', h2', h3', h4', h5'⟩
  rw [heq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma sg2Embed_mem_tube {V : Set G1Q} {rZ rTheta : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {q : G1Q} (hq : q ∈ V) : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta := by
  have hqeq : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; rcases sg2Fin2_cases i with rfl | rfl <;> rfl
  exact ⟨one_ne_zero, by rw [hqeq]; exact hq, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩

private lemma sg2Embed_mem_lambda0 (q : G1Q) :
    (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Lambda0Set := by
  refine ⟨by simp, by simp, by simp, by simp⟩


private lemma sg2Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hpos : 1 ≤ Nat.choose (a + b) a := Nat.choose_pos (Nat.le_add_right a b)
  calc a.factorial * b.factorial
      = 1 * (a.factorial * b.factorial) := by ring
    _ ≤ Nat.choose (a + b) a * (a.factorial * b.factorial) :=
        Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by
        simpa [Nat.add_sub_cancel_left, mul_assoc] using h1


private lemma sg2Fact_prod_le {n : ℕ} (f : Fin n → ℕ) :
    ∏ k : Fin n, (f k).factorial ≤ (∑ k : Fin n, f k).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    calc (f 0).factorial * ∏ k : Fin n, (f k.succ).factorial
        ≤ (f 0).factorial * (∑ k : Fin n, f k.succ).factorial :=
          Nat.mul_le_mul_left _ (ih (fun k => f k.succ))
      _ ≤ (f 0 + ∑ k : Fin n, f k.succ).factorial := sg2Fact_mul_le _ _


private lemma sg2ModIterQ_congr {W : Set G1ModPt} (hW : IsOpen W) (β : Fin 2 → ℕ)
    {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    ∀ ⦃qt⦄, qt ∈ W → g1ModIterQ β f qt = g1ModIterQ β g qt := by
  intro qt hqt
  unfold g1ModIterQ
  exact sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW
    (fun x hx => sg2DirD_iter_congr (sg2DirQ 0) (β 0) hW hfg hx) hqt


private lemma sg2ModIterT_congr {W : Set G1ModPt} (hW : IsOpen W) (a : ℕ)
    {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    ∀ ⦃qt⦄, qt ∈ W → g1ModIterT a f qt = g1ModIterT a g qt :=
  sg2DirD_iter_congr sg2DirT a hW hfg


private lemma sg2ModIterQT_analyticOnNhd {W : Set G1ModPt} (β : Fin 2 → ℕ) (a : ℕ)
    {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    AnalyticOnNhd ℂ (g1ModIterQ β (g1ModIterT a f)) W :=
  sg2DirD_iter_analyticOnNhd (sg2DirQ 1) (β 1)
    (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0)
      (sg2DirD_iter_analyticOnNhd sg2DirT a hf))


private lemma sg2DP0_of_homog1 {U : Set F1PhasePt} (_hU : IsOpen U) {g : F1PhasePt → ℂ}
    (hgA : AnalyticOnNhd ℂ g U) (hgH : f1IsHomog 1 U g)
    {y : F1Coord} (hpt : (y, ![1, 0, 0]) ∈ U) :
    f1DP 0 g (y, ![1, 0, 0]) = g (y, ![1, 0, 0]) := by
  have hL : HasDerivAt (fun w : ℂ => (y, (1 + w) • (![1, 0, 0] : F1Coord))) (sg2DirP 0) 0 := by
    let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg2DirP 0)
    have hM : HasDerivAt (fun w : ℂ => (y, ![1, 0, 0]) + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add (y, ![1, 0, 0])).hasDerivAt
    have hMeq : (fun w : ℂ => (y, ![1, 0, 0]) + M w) =
        fun w : ℂ => (y, (1 + w) • (![1, 0, 0] : F1Coord)) := by
      ext w j
      · simp [M, sg2DirP]
      · fin_cases j <;> simp [M, sg2DirP, Matrix.vecHead, Matrix.vecTail]
    have hM1 : M 1 = sg2DirP 0 := by simp [M]
    rwa [hMeq, hM1] at hM
  have h1 := sg2Deriv_comp (by simp) (hgA _ hpt).differentiableAt hL
  have hev : (fun w : ℂ => g (y, (1 + w) • (![1, 0, 0] : F1Coord))) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => (1 + w) * g (y, ![1, 0, 0]) := by
    have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [hmem] with w hw
    have hne : 1 + w ≠ 0 := by
      intro h0
      have hwn : ‖w‖ = 1 := by
        have : w = -1 := by linear_combination h0
        simp [this]
      rw [Metric.mem_ball, dist_zero_right] at hw
      linarith
    have := hgH (y, ![1, 0, 0]) hpt (1 + w) hne
    simpa [zpow_one] using this
  have h2 : deriv (fun w : ℂ => g (y, (1 + w) • (![1, 0, 0] : F1Coord))) 0 =
      g (y, ![1, 0, 0]) := by
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun w : ℂ => (1 + w) * g (y, ![1, 0, 0])) (1 * g (y, ![1, 0, 0])) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add 1).mul_const _
    simp [hd.deriv]
  exact h1.symm.trans h2


private lemma sg2DY_homog {U : Set F1PhasePt} (hU : IsOpen U) (hUcon : f1IsConic U)
    (k : ℤ) (i : Fin 3) {g : F1PhasePt → ℂ} (hgA : AnalyticOnNhd ℂ g U) (hgH : f1IsHomog k U g) :
    f1IsHomog k U (f1DY i g) := by
  intro pt hpt c hc
  have hptc : (pt.1, c • pt.2) ∈ U := hUcon pt hpt c hc
  rw [sg2DY_eq, sg2DirD_eq_deriv (sg2DirY i) (hgA _ hptc).differentiableAt,
    sg2DirD_eq_deriv (sg2DirY i) (hgA _ hpt).differentiableAt]
  have hev : (fun w : ℂ => g ((pt.1, c • pt.2) + w • sg2DirY i)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => c ^ k * g (pt + w • sg2DirY i) := by
    have hcont : Continuous (fun w : ℂ => pt + w • sg2DirY i) := by fun_prop
    have hmem : (fun w : ℂ => pt + w • sg2DirY i) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hpt)
    filter_upwards [hmem] with w hw
    have hpteq : (pt.1, c • pt.2) + w • sg2DirY i = ((pt + w • sg2DirY i).1, c • (pt + w • sg2DirY i).2) := by
      ext j <;> simp [sg2DirY]
    rw [hpteq]
    exact hgH _ hw c hc
  rw [hev.deriv_eq, deriv_const_mul_field]


private lemma sg2ModDq_coeffV_eq {V : Set G1Q} {rZ rTheta : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : F1ZSym} (hB : f1ZIsAnalytic 1 (g1Tube V rZ rTheta) B) (j : Fin 2) {q : G1Q} (hq : q ∈ V) :
    g1ModDq j (fun qt => g2CoeffV B j qt.1) (q, 1) =
      f1DY j.succ (f1DP j.succ (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) := by
  let U := g1Tube V rZ rTheta
  have hmem := sg2Embed_mem_tube hrZ hrTheta hq
  have hB1eq : f1Piece (f1ToDrop 1 B) 0 = f1ZPiece B 1 := funext fun pt => by simp [f1Piece, f1ToDrop, f1ZPiece]
  have hB1A : AnalyticOnNhd ℂ (f1ZPiece B 1) U := by rw [← hB1eq]; exact (hB.2.2.2.1 0).1
  have hGA : AnalyticOnNhd ℂ (f1DP j.succ (f1ZPiece B 1)) U := sg2DirD_analyticOnNhd (sg2DirP j.succ) hB1A
  have hcoeff : ∀ q' : G1Q, g2CoeffV B j q' =
      f1DP j.succ (f1ZPiece B 1) (![0, q' 0, q' 1], ![1, 0, 0]) := by
    intro q'
    unfold g2CoeffV g1SymTaylorCoeff
    rcases sg2Fin2_cases j with rfl | rfl <;>
      simp
  have hL : HasDerivAt (fun w : ℂ => (![0, ((q, (1 : ℂ)) + w • sg2DirQ j).1 0,
      ((q, (1 : ℂ)) + w • sg2DirQ j).1 1], ![1, 0, 0])) (sg2DirY j.succ) 0 := by
    let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg2DirY j.succ)
    have hM : HasDerivAt (fun w : ℂ => (![0, q 0, q 1], ![1, 0, 0]) + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add (![0, q 0, q 1], ![1, 0, 0])).hasDerivAt
    have hMeq : (fun w : ℂ => (![0, q 0, q 1], ![1, 0, 0]) + M w) =
        fun w : ℂ => (![0, ((q, (1 : ℂ)) + w • sg2DirQ j).1 0,
          ((q, (1 : ℂ)) + w • sg2DirQ j).1 1], ![1, 0, 0]) := by
      ext w k
      · rcases sg2Fin2_cases j with rfl | rfl <;> fin_cases k <;> simp [M, sg2DirY, sg2DirQ, Matrix.vecHead, Matrix.vecTail]
      · rcases sg2Fin2_cases j with rfl | rfl <;> fin_cases k <;> simp [M, sg2DirY]
    have hM1 : M 1 = sg2DirY j.succ := by simp [M]
    rwa [hMeq, hM1] at hM
  have h1 := sg2Deriv_comp (by simp) (hGA _ hmem).differentiableAt hL
  have hVana : AnalyticAt ℂ (fun qt : G1ModPt => g2CoeffV B j qt.1) (q, 1) := by
    have hemb : AnalyticAt ℂ (fun qt : G1ModPt => (![0, qt.1 0, qt.1 1], ![1, 0, 0]) : G1ModPt → F1PhasePt) (q, 1) := by
      refine AnalyticAt.prod (AnalyticAt.pi fun k => ?_) analyticAt_const
      fin_cases k
      · change AnalyticAt ℂ (fun _ : G1ModPt => (0 : ℂ)) (q, 1); exact analyticAt_const
      · change AnalyticAt ℂ (fun qt : G1ModPt => qt.1 0) (q, 1)
        exact AnalyticAt.comp (g := sg2BaseQCLM 0) (f := Prod.fst) ((sg2BaseQCLM 0).analyticAt q) analyticAt_fst
      · change AnalyticAt ℂ (fun qt : G1ModPt => qt.1 1) (q, 1)
        exact AnalyticAt.comp (g := sg2BaseQCLM 1) (f := Prod.fst) ((sg2BaseQCLM 1).analyticAt q) analyticAt_fst
    have hfn : (fun qt : G1ModPt => g2CoeffV B j qt.1) =
        fun qt => f1DP j.succ (f1ZPiece B 1) (![0, qt.1 0, qt.1 1], ![1, 0, 0]) :=
      funext fun qt => hcoeff qt.1
    rw [hfn]
    exact AnalyticAt.comp (g := f1DP j.succ (f1ZPiece B 1)) (f := fun qt : G1ModPt => (![0, qt.1 0, qt.1 1], ![1, 0, 0]))
      (hGA _ hmem) hemb
  rw [sg2ModDq_eq, sg2DirD_eq_deriv (sg2DirQ j) hVana.differentiableAt]
  have hfn2 : (fun w : ℂ => g2CoeffV B j ((q, (1 : ℂ)) + w • sg2DirQ j).1) =
      fun w => f1DP j.succ (f1ZPiece B 1)
        (![0, ((q, (1 : ℂ)) + w • sg2DirQ j).1 0, ((q, (1 : ℂ)) + w • sg2DirQ j).1 1], ![1, 0, 0]) :=
    funext fun w => hcoeff _
  rw [hfn2, h1]
  rfl


private lemma sg2Part1_B0 {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V)
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) {B : F1ZSym}
    (hB : g2IsTangentSkewOp (g1Tube V rZ rTheta) B) :
    ∀ q ∈ V, f1ZPiece B 0 (![0, q 0, q 1], ![1, 0, 0]) = (g2CoeffB B q + g2DivV B q) / 2 := by
  intro q hq
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg2Tube_isOpen hV
  have hUcon : f1IsConic U := hB.1.2.2.1
  have hmem := sg2Embed_mem_tube hrZ hrTheta hq
  have hB1eq : f1Piece (f1ToDrop 1 B) 0 = f1ZPiece B 1 := funext fun pt => by simp [f1Piece, f1ToDrop, f1ZPiece]
  have hB0eq : f1Piece (f1ToDrop 1 B) 1 = f1ZPiece B 0 := funext fun pt => by simp [f1Piece, f1ToDrop, f1ZPiece]
  have hHA : AnalyticOnNhd ℂ (f1ZPiece B 1) U := by rw [← hB1eq]; exact (hB.1.2.2.2.1 0).1
  have hHH : f1IsHomog 1 U (f1ZPiece B 1) := by rw [← hB1eq]; simpa using (hB.1.2.2.2.1 0).2
  have hB0A : AnalyticOnNhd ℂ (f1ZPiece B 0) U := by rw [← hB0eq]; exact (hB.1.2.2.2.1 1).1
  have hB0H : f1IsHomog 0 U (f1ZPiece B 0) := by rw [← hB0eq]; simpa using (hB.1.2.2.2.1 1).2
  have hskew0 := hB.2.1 0 (![0, q 0, q 1], ![1, 0, 0]) hmem
  -- Unfold f1ZAdjoint 1 B 0 = f1DropAdjoint (f1ToDrop 1 B) 1
  have hadj0 : f1ZAdjoint 1 B 0 (![0, q 0, q 1]) (![1, 0, 0]) =
      f1DropAdjoint (f1ToDrop 1 B) 1 (![0, q 0, q 1]) (![1, 0, 0]) := by
    simp [f1ZAdjoint, f1OfDrop]
  have hneg1 : Set.EqOn (f1NegMom (f1Piece (f1ToDrop 1 B) 0))
      (fun x => (-1 : ℂ) * f1ZPiece B 1 x) U := by
    intro x hx
    have := hHH x hx (-1) (by norm_num)
    simpa [f1NegMom, f1Piece, f1ToDrop, f1ZPiece] using this
  have hneg0 : Set.EqOn (f1NegMom (f1Piece (f1ToDrop 1 B) 1)) (f1ZPiece B 0) U := by
    intro x hx
    have := hB0H x hx (-1) (by norm_num)
    simpa [f1NegMom, f1Piece, f1ToDrop, f1ZPiece] using this
  have hexp : f1DropAdjoint (f1ToDrop 1 B) 1 (![0, q 0, q 1]) (![1, 0, 0]) =
      f1ZPiece B 0 (![0, q 0, q 1], ![1, 0, 0]) -
        (f1DP 0 (f1DY 0 (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) +
         f1DP 1 (f1DY 1 (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) +
         f1DP 2 (f1DY 2 (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0])) := by
    unfold f1DropAdjoint f1MultiSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
      Nat.sub_zero, Nat.add_sub_cancel_left]
    -- simplify multi-sums of length 1 and 0
    have hstep : ∀ i : Fin 3,
        f1DP i (f1DY i (f1NegMom (f1Piece (f1ToDrop 1 B) 0))) (![0, q 0, q 1], ![1, 0, 0]) =
          -f1DP i (f1DY i (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) := by
      intro i
      rw [sg2DP_eq, sg2DY_eq]
      have h1 : Set.EqOn (sg2DirD (sg2DirY i) (f1NegMom (f1Piece (f1ToDrop 1 B) 0)))
          (fun x => (-1 : ℂ) * sg2DirD (sg2DirY i) (f1ZPiece B 1) x) U := by
        intro x hx
        rw [sg2DirD_congr (sg2DirY i) hU hneg1 hx,
          sg2DirD_smul (sg2DirY i) (-1) (hHA x hx).differentiableAt]
      rw [sg2DirD_congr (sg2DirP i) hU h1 hmem,
        sg2DirD_smul (sg2DirP i) (-1) (sg2DirD_analyticOnNhd (sg2DirY i) hHA _ hmem).differentiableAt]
      ring
    simp only [f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.iterate_zero, id_eq,
      Function.iterate_one, Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one,
      inv_one, hstep 0, hstep 1, hstep 2, hneg0 hmem]
    ring
  rw [hadj0, hexp] at hskew0
  simp only [f1ZSmul] at hskew0
  have hterm0 : f1DP 0 (f1DY 0 (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) = g2CoeffB B q := by
    rw [sg2DP0_of_homog1 hU (by rw [sg2DY_eq]; exact sg2DirD_analyticOnNhd (sg2DirY 0) hHA)
      (sg2DY_homog hU hUcon 1 0 hHA hHH) hmem]
    simp [g2CoeffB, g1SymTaylorCoeff]
  have hterm1 : f1DP 1 (f1DY 1 (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) =
      g1ModDq 0 (fun qt => g2CoeffV B 0 qt.1) (q, 1) := by
    rw [sg2ModDq_coeffV_eq hrZ hrTheta hB.1 0 hq]
    exact sg2DirD_comm (sg2DirP 1) (sg2DirY 1) (hHA _ hmem)
  have hterm2 : f1DP 2 (f1DY 2 (f1ZPiece B 1)) (![0, q 0, q 1], ![1, 0, 0]) =
      g1ModDq 1 (fun qt => g2CoeffV B 1 qt.1) (q, 1) := by
    rw [sg2ModDq_coeffV_eq hrZ hrTheta hB.1 1 hq]
    exact sg2DirD_comm (sg2DirP 2) (sg2DirY 2) (hHA _ hmem)
  rw [hterm0, hterm1, hterm2] at hskew0
  have h2eq : 2 * f1ZPiece B 0 (![0, q 0, q 1], ![1, 0, 0]) = g2CoeffB B q + g2DivV B q := by
    unfold g2DivV f1ZPiece at *
    linear_combination hskew0
  linear_combination h2eq / 2


private lemma sg2Part1 (hG1 : T_g_1_local_model_v1) :
    ∀ (V : Set G1Q) (rZ rTheta : ℝ) (B : F1ZSym),
      IsOpen V → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      g2IsTangentSkewOp U B →
      (∀ q ∈ V,
        f1ZPiece B 0 (![0, q 0, q 1], ![1, 0, 0]) = (g2CoeffB B q + g2DivV B q) / 2) ∧
      (∀ (d : ℤ) (f : G1ModForm), g1ModIsAnalytic d W f →
        (∀ qt ∈ W, g1Act 1 B f 0 qt.1 qt.2 = 0) ∧
        g1ModIsAnalytic d W (g1TangentAct B f) ∧
        (∀ r : ℕ, ∀ qt ∈ W,
          g1TangentAct B f r qt.1 qt.2 =
            g2LeadingL0 B (g1ModPiece f r) qt +
              ∑ dIdx ∈ Finset.range r,
                g2HigherDropOp B (dIdx + 1) (g1ModPiece f (r - 1 - dIdx)) qt) ∧
        (∀ qt ∈ W, g1TangentAct B f 0 qt.1 qt.2 = g2LeadingL0 B (g1ModPiece f 0) qt)) ∧
      (∀ (g : G1ModPt → ℂ), AnalyticOnNhd ℂ g W → ∀ qt ∈ W,
        g2LeadingL0 B g qt =
          g1HalfFormLie (fun x => ![g2CoeffV B 0 x.1, g2CoeffV B 1 x.1])
            (fun x => -g2CoeffB B x.1 * x.2) g qt) := by
  intro V rZ rTheta B hV hrZ hrTheta U W hB
  have hB0 := sg2Part1_B0 hV hrZ hrTheta hB
  have hH0 : ∀ q ∈ V, g1SymTaylorCoeff 1 B 0 0 ![0, 0] q = 0 := by
    intro q hq
    have hmemU := sg2Embed_mem_tube hrZ hrTheta hq
    have hmemL := sg2Embed_mem_lambda0 q
    have h0 := hB.2.2 (![0, q 0, q 1], ![1, 0, 0]) ⟨hmemU, hmemL⟩
    simpa [g1SymTaylorCoeff, f1Principal, f1ZPiece] using h0
  refine ⟨hB0, ?_, ?_⟩
  · intro d f hf
    have hActA : g1ModIsAnalytic (1 + d) W (g1Act 1 B f) :=
      (hG1.2.2.2.1 V rZ rTheta hV hrZ hrTheta).1 1 d B f hB.1 hf
    have hdrop0 : ∀ qt ∈ W, g1Act 1 B f 0 qt.1 qt.2 = 0 := by
      intro qt hqt
      simp only [g1Act, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
        hH0 qt.1 hqt.1, zero_mul]
    have hTangA : g1ModIsAnalytic d W (g1TangentAct B f) := by
      refine ⟨hActA.1, hActA.2.1, hActA.2.2.1, ?_, ?_⟩
      · intro r
        have hr := hActA.2.2.2.1 (r + 1)
        have hdeg : (1 + d) - ((r + 1 : ℕ) : ℤ) = d - (r : ℤ) := by push_cast; ring
        rw [hdeg] at hr
        exact hr
      · intro K hK hKW
        obtain ⟨M, A, hM, hA, hGev⟩ := hActA.2.2.2.2 K hK hKW
        refine ⟨M * A, 2 * A, by positivity, by positivity, fun r qt hqt => ?_⟩
        have h1 := hGev (r + 1) qt hqt
        have hrf : ((r + 1).factorial : ℝ) ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) * 1 := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_one]
          have hle : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
            have hnat : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => by
              induction k with
              | zero => simp
              | succ k ihk => have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
            exact_mod_cast hnat r
          nlinarith [Nat.cast_nonneg (α := ℝ) r.factorial]
        have hpow : (2 * A) ^ r = (2 : ℝ) ^ r * A ^ r := mul_pow 2 A r
        change ‖g1Act 1 B f (r + 1) qt.1 qt.2‖ ≤ _
        calc ‖g1Act 1 B f (r + 1) qt.1 qt.2‖
            ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
          _ = M * A * A ^ r * ((r + 1).factorial : ℝ) := by rw [pow_succ']; ring
          _ ≤ M * A * A ^ r * ((2 : ℝ) ^ r * (r.factorial : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left hrf (by positivity)
          _ = M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [hpow]; ring
    have hdecomp : ∀ r : ℕ, ∀ qt ∈ W,
        g1TangentAct B f r qt.1 qt.2 =
          g2LeadingL0 B (g1ModPiece f r) qt +
            ∑ dIdx ∈ Finset.range r,
              g2HigherDropOp B (dIdx + 1) (g1ModPiece f (r - 1 - dIdx)) qt := by
      intro r qt hqt
      change g1Act 1 B f (r + 1) qt.1 qt.2 = _
      unfold g1Act
      rw [Finset.sum_range_succ]
      have htop : ∑ l ∈ Finset.range (r + 1 + 1 - (r + 1)),
          ∑ h ∈ Finset.range (r + 1 + 1 - (r + 1) - l),
            ∑ b0 ∈ Finset.range (r + 1 + 1 - (r + 1) - l - h),
              g1SymTaylorCoeff 1 B l h ![b0, r + 1 - (r + 1) - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (1 - (l : ℤ) -
                  ((b0 + (r + 1 - (r + 1) - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r + 1 - (r + 1) - l - h - b0] (g1ModPiece f (r + 1)) x)) qt = 0 := by
        have h1 : r + 1 + 1 - (r + 1) = 1 := by omega
        have h2 : r + 1 - (r + 1) = 0 := by omega
        simp only [h1, h2, Finset.sum_range_one, Nat.sub_zero, hH0 qt.1 hqt.1, zero_mul]
      rw [htop, add_zero, Finset.sum_range_succ, add_comm]
      congr 1
      · -- r0 = r gives g2LeadingL0 B (g1ModPiece f r) qt
        have hsub1 : r + 1 + 1 - r = 2 := by omega
        have hsub2 : r + 1 - r = 1 := by omega
        rw [hsub1, hsub2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
          Nat.sub_self, Nat.reduceSub, Function.iterate_zero, id_eq, Function.iterate_one,
          sub_zero, sub_self, Nat.cast_zero, Nat.cast_one, add_zero, zpow_zero, zpow_one, one_mul]
        have hZtf : g1WeylZ (fun x => x.2 * g1ModPiece f r x) qt =
            -qt.2 * g1ModDt (g1ModPiece f r) qt - (1 / 2 : ℂ) * g1ModPiece f r qt := by
          unfold g1WeylZ
          have h1 : DifferentiableAt ℂ (fun x : G1ModPt => x.2) qt := analyticAt_snd.differentiableAt
          have h2 : DifferentiableAt ℂ (g1ModPiece f r) qt := (hf.2.2.2.1 r).1 qt hqt |>.differentiableAt
          have hdt : g1ModDt (fun x => x.2 * g1ModPiece f r x) qt =
              1 * g1ModPiece f r qt + qt.2 * g1ModDt (g1ModPiece f r) qt := by
            rw [sg2ModDt_eq, sg2DirD_mul sg2DirT h1 h2]
            have ht1 : sg2DirD sg2DirT (fun x : G1ModPt => x.2) qt = 1 := by
              rw [sg2DirD_eq_deriv sg2DirT h1]
              have hfn : (fun w : ℂ => (qt + w • sg2DirT).2) = fun w => qt.2 + w :=
                funext fun w => by simp [sg2DirT]
              rw [hfn]; simp
            rw [ht1]
          rw [hdt]
          have htne : qt.2 ≠ 0 := hqt.2
          field_simp [htne]
          ring
        have h10 : g1SymTaylorCoeff 1 B 1 0 ![0, 0] qt.1 = (g2CoeffB B qt.1 + g2DivV B qt.1) / 2 := by
          simpa [g1SymTaylorCoeff] using hB0 qt.1 hqt.1
        have h01 : g1SymTaylorCoeff 1 B 0 1 ![0, 0] qt.1 = g2CoeffB B qt.1 := rfl
        have h0010 : g1SymTaylorCoeff 1 B 0 0 ![1, 0] qt.1 = g2CoeffV B 0 qt.1 := by
          unfold g2CoeffV; congr 1; ext i; rcases sg2Fin2_cases i with rfl | rfl <;> simp
        have h0001 : g1SymTaylorCoeff 1 B 0 0 ![0, 1] qt.1 = g2CoeffV B 1 qt.1 := by
          unfold g2CoeffV; congr 1; ext i; rcases sg2Fin2_cases i with rfl | rfl <;> simp
        have hq0 : g1ModIterQ ![0, 0] (g1ModPiece f r) = g1ModPiece f r := by
          ext x; simp [g1ModIterQ]
        have hq10 : g1ModIterQ ![1, 0] (g1ModPiece f r) qt = g1ModDq 0 (g1ModPiece f r) qt := by
          simp [g1ModIterQ]
        have hq01 : g1ModIterQ ![0, 1] (g1ModPiece f r) qt = g1ModDq 1 (g1ModPiece f r) qt := by
          simp [g1ModIterQ]
        rw [hq0, hq10, hq01, hZtf, h10, h01, h0010, h0001]
        unfold g2LeadingL0
        ring
      · -- r0 < r: reverse sum index dIdx = r - 1 - r0
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun dIdx hdIdx => ?_
        have hle : dIdx < r := Finset.mem_range.mp hdIdx
        have h1 : r + 1 + 1 - (r - 1 - dIdx) = (dIdx + 1) + 2 := by omega
        have h2 : r + 1 - (r - 1 - dIdx) = (dIdx + 1) + 1 := by omega
        unfold g2HigherDropOp
        simp_rw [h1, h2]
    refine ⟨hdrop0, hTangA, hdecomp, fun qt hqt => ?_⟩
    simpa using hdecomp 0 qt hqt
  · -- g2LeadingL0 = g1HalfFormLie
    intro g _ qt hqt
    unfold g2LeadingL0 g1HalfFormLie g1VolDiv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hDq_indep : ∀ (j : Fin 2) (F : G1Q → ℂ),
        AnalyticAt ℂ F qt.1 →
        g1ModDq j (fun y : G1ModPt => F y.1) qt = g1ModDq j (fun y : G1ModPt => F y.1) (qt.1, 1) := by
      intro j F hF
      have hF1 : AnalyticAt ℂ (fun y : G1ModPt => F y.1) qt :=
        AnalyticAt.comp (g := F) (f := Prod.fst) hF analyticAt_fst
      have hF2 : AnalyticAt ℂ (fun y : G1ModPt => F y.1) (qt.1, 1) :=
        AnalyticAt.comp (g := F) (f := Prod.fst) hF (analyticAt_fst (p := (qt.1, (1 : ℂ))))
      rw [sg2ModDq_eq,
        sg2DirD_eq_deriv (sg2DirQ j) hF1.differentiableAt,
        sg2DirD_eq_deriv (sg2DirQ j) hF2.differentiableAt]
      rfl
    have hB1eq : f1Piece (f1ToDrop 1 B) 0 = f1ZPiece B 1 := funext fun pt => by simp [f1Piece, f1ToDrop, f1ZPiece]
    have hB1A : AnalyticOnNhd ℂ (f1ZPiece B 1) U := by rw [← hB1eq]; exact (hB.1.2.2.2.1 0).1
    have hemb : AnalyticAt ℂ (fun q'' : G1Q => (![0, q'' 0, q'' 1], ![1, 0, 0]) : G1Q → F1PhasePt) qt.1 := by
      refine AnalyticAt.prod (AnalyticAt.pi fun k => ?_) analyticAt_const
      fin_cases k
      · exact analyticAt_const
      · exact (sg2BaseQCLM 0).analyticAt qt.1
      · exact (sg2BaseQCLM 1).analyticAt qt.1
    have hA_V : ∀ j : Fin 2, AnalyticAt ℂ (g2CoeffV B j) qt.1 := by
      intro j
      have hmem := sg2Embed_mem_tube hrZ hrTheta hqt.1
      have hGA : AnalyticOnNhd ℂ (f1DP j.succ (f1ZPiece B 1)) U := sg2DirD_analyticOnNhd (sg2DirP j.succ) hB1A
      have hfn : g2CoeffV B j =
          fun q'' => f1DP j.succ (f1ZPiece B 1) (![0, q'' 0, q'' 1], ![1, 0, 0]) := funext fun q'' => by
        unfold g2CoeffV g1SymTaylorCoeff
        rcases sg2Fin2_cases j with rfl | rfl <;> simp
      rw [hfn]
      exact AnalyticAt.comp (g := f1DP j.succ (f1ZPiece B 1))
        (f := fun q'' : G1Q => (![0, q'' 0, q'' 1], ![1, 0, 0])) (hGA _ hmem) hemb
    have hA_B : AnalyticAt ℂ (g2CoeffB B) qt.1 := by
      have hmem := sg2Embed_mem_tube hrZ hrTheta hqt.1
      have hGA : AnalyticOnNhd ℂ (f1DY 0 (f1ZPiece B 1)) U := sg2DirD_analyticOnNhd (sg2DirY 0) hB1A
      have hfn : g2CoeffB B =
          fun q'' => f1DY 0 (f1ZPiece B 1) (![0, q'' 0, q'' 1], ![1, 0, 0]) := funext fun q'' => by
        unfold g2CoeffB g1SymTaylorCoeff; simp
      rw [hfn]
      exact AnalyticAt.comp (g := f1DY 0 (f1ZPiece B 1))
        (f := fun q'' : G1Q => (![0, q'' 0, q'' 1], ![1, 0, 0])) (hGA _ hmem) hemb
    have hdtW : g1ModDt (fun x : G1ModPt => -g2CoeffB B x.1 * x.2) qt = -g2CoeffB B qt.1 := by
      have hD : DifferentiableAt ℂ (fun x : G1ModPt => -g2CoeffB B x.1 * x.2) qt :=
        ((hA_B.comp analyticAt_fst).neg.mul analyticAt_snd).differentiableAt
      rw [sg2ModDt_eq, sg2DirD_eq_deriv sg2DirT hD]
      have hfn : (fun w : ℂ => -g2CoeffB B (qt + w • sg2DirT).1 * (qt + w • sg2DirT).2) =
          fun w => -g2CoeffB B qt.1 * (qt.2 + w) := funext fun w => by simp [sg2DirT]
      rw [hfn]
      simp
    rw [hDq_indep 0 _ (hA_V 0), hDq_indep 1 _ (hA_V 1), hdtW]
    have htne : qt.2 ≠ 0 := hqt.2
    unfold g2DivV
    field_simp [htne]
    ring


private lemma sg2Part2_fact1 (Δ j i : ℕ) (_hΔ : 1 ≤ Δ) (hij : i ≤ j) (hj : j ≤ Δ + 1) :
    (((Δ + 1 - j).factorial : ℝ) * (j.factorial : ℝ) / (i.factorial : ℝ)) ≤
      (2 : ℝ) ^ j * ((Δ + 1 - i).factorial : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : Nat.choose j i * i.factorial * (j - i).factorial = j.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hij
    linarith
  have h2 : Nat.choose j i ≤ 2 ^ j := by
    calc Nat.choose j i ≤ ∑ k ∈ Finset.range (j + 1), Nat.choose j k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ j := Nat.sum_range_choose j
  have h3 : (Δ + 1 - j).factorial * (j - i).factorial ≤ (Δ + 1 - i).factorial := by
    have hsum : (Δ + 1 - j) + (j - i) = Δ + 1 - i := by omega
    simpa [hsum] using sg2Fact_mul_le (Δ + 1 - j) (j - i)
  have hnat : (Δ + 1 - j).factorial * j.factorial ≤ 2 ^ j * (Δ + 1 - i).factorial * i.factorial := by
    calc (Δ + 1 - j).factorial * j.factorial
        = (Δ + 1 - j).factorial * (Nat.choose j i * i.factorial * (j - i).factorial) := by rw [h1]
      _ = Nat.choose j i * ((Δ + 1 - j).factorial * (j - i).factorial) * i.factorial := by ring
      _ ≤ 2 ^ j * (Δ + 1 - i).factorial * i.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3)
  exact_mod_cast hnat


private lemma sg2Part2_fact2 (r0 r n : ℕ) (Δ j : Fin n → ℕ)
    (_hΔ : ∀ k, 1 ≤ Δ k) (hj : ∀ k, j k ≤ Δ k + 1) (hr : r0 + ∑ k, Δ k = r) :
    (r0.factorial : ℝ) * (∏ k, ((Δ k + 1 - j k).factorial : ℝ)) *
        ((∑ k, j k).factorial : ℝ) ≤ ((r + n).factorial : ℝ) ∧
    ((r + n).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 : ℝ) ^ (r + n) * (r.factorial : ℝ) := by
  constructor
  · have hsum : r0 + (∑ k : Fin n, (Δ k + 1 - j k)) + (∑ k : Fin n, j k) = r + n := by
      have h1 : (∑ k : Fin n, (Δ k + 1 - j k)) + (∑ k : Fin n, j k) = ∑ k : Fin n, (Δ k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := hj k; omega
      have h2 : ∑ k : Fin n, (Δ k + 1) = (∑ k : Fin n, Δ k) + n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hnat : r0.factorial * (∏ k : Fin n, (Δ k + 1 - j k).factorial) * (∑ k : Fin n, j k).factorial ≤
        (r + n).factorial := by
      calc r0.factorial * (∏ k : Fin n, (Δ k + 1 - j k).factorial) * (∑ k : Fin n, j k).factorial
          ≤ r0.factorial * (∑ k : Fin n, (Δ k + 1 - j k)).factorial * (∑ k : Fin n, j k).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sg2Fact_prod_le _))
        _ ≤ (r0 + ∑ k : Fin n, (Δ k + 1 - j k)).factorial * (∑ k : Fin n, j k).factorial :=
            Nat.mul_le_mul_right _ (sg2Fact_mul_le _ _)
        _ ≤ (r0 + (∑ k : Fin n, (Δ k + 1 - j k)) + (∑ k : Fin n, j k)).factorial :=
            sg2Fact_mul_le _ _
        _ = (r + n).factorial := by rw [hsum]
    exact_mod_cast hnat
  · rw [div_le_iff₀ (by positivity)]
    have h1 : Nat.choose (r + n) n * n.factorial * r.factorial = (r + n).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n r)
    have h2 : Nat.choose (r + n) n ≤ 2 ^ (r + n) := by
      calc Nat.choose (r + n) n ≤ ∑ k ∈ Finset.range (r + n + 1), Nat.choose (r + n) k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (r + n) := Nat.sum_range_choose (r + n)
    have hnat : (r + n).factorial ≤ 2 ^ (r + n) * r.factorial * n.factorial := by
      calc (r + n).factorial = Nat.choose (r + n) n * n.factorial * r.factorial := h1.symm
        _ = Nat.choose (r + n) n * r.factorial * n.factorial := by ring
        _ ≤ 2 ^ (r + n) * r.factorial * n.factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    exact_mod_cast hnat


private lemma sg2ListFold_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (vs : List E) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (vs.foldr sg2DirD f) (vs.foldr sg2DirD g) U := by
  induction vs with
  | nil => exact hfg
  | cons v vs ih => exact fun y hy => sg2DirD_congr v hU ih hy


private lemma sg2ListFold_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (vs : List E) {f g : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (vs.foldr sg2DirD (fun y => f y + g y))
      (fun y => vs.foldr sg2DirD f y + vs.foldr sg2DirD g y) U := by
  induction vs with
  | nil => intro _ _; rfl
  | cons v vs ih =>
    intro y hy
    change sg2DirD v (vs.foldr sg2DirD (fun z => f z + g z)) y = _
    rw [sg2DirD_congr v hU ih hy]
    have hf' : AnalyticOnNhd ℂ (vs.foldr sg2DirD f) U := by
      clear ih y hy hg; induction vs with
      | nil => exact hf
      | cons w ws ihw => exact sg2DirD_analyticOnNhd w ihw
    have hg' : AnalyticOnNhd ℂ (vs.foldr sg2DirD g) U := by
      clear ih y hy hf hf'; induction vs with
      | nil => exact hg
      | cons w ws ihw => exact sg2DirD_analyticOnNhd w ihw
    exact sg2DirD_add v (hf' y hy).differentiableAt (hg' y hy).differentiableAt


private lemma sg2ListFold_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (vs : List E) (x : E) : (vs.foldr sg2DirD (fun _ => (0 : ℂ))) x = 0 := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have h0 : vs.foldr sg2DirD (fun _ : E => (0 : ℂ)) = fun _ => 0 := funext ih
    change sg2DirD v (vs.foldr sg2DirD (fun _ => (0 : ℂ))) x = 0
    rw [h0, sg2DirD_const]


private lemma sg2ListFold_sum {E ι : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (vs : List E) (s : Finset ι) (F : ι → E → ℂ)
    (hF : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) U) :
    Set.EqOn (vs.foldr sg2DirD (fun y => ∑ i ∈ s, F i y))
      (fun y => ∑ i ∈ s, vs.foldr sg2DirD (F i) y) U := by
  induction s using Finset.induction with
  | empty => intro y _; simp [sg2ListFold_zero]
  | @insert a s ha ihs =>
    intro y hy
    have hfn : (fun z => ∑ i ∈ insert a s, F i z) = fun z => F a z + ∑ i ∈ s, F i z :=
      funext fun z => Finset.sum_insert ha
    rw [hfn, sg2ListFold_add hU vs (hF a (Finset.mem_insert_self a s))
      (fun z hz => Finset.analyticAt_fun_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi) z hz) hy]
    dsimp only
    rw [ihs (fun i hi => hF i (Finset.mem_insert_of_mem hi)) hy, Finset.sum_insert ha]


private lemma sg2ListFold_vanish_of_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∀ (vs : List E) (m : ℕ) (gs : Fin m → E → ℂ) (h : E → ℂ),
      vs.length < m →
      (∀ i, AnalyticOnNhd ℂ (gs i) U) →
      (∀ i, gs i x = 0) →
      AnalyticOnNhd ℂ h U →
      (vs.foldr sg2DirD (fun y => (∏ i : Fin m, gs i y) * h y)) x = 0 := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil =>
    intro m gs h hlt _ hzero _
    simp only [List.foldr_nil]
    obtain ⟨i0⟩ : Nonempty (Fin m) := ⟨⟨0, hlt⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) (hzero i0), zero_mul]
  | append_singleton vs v ih =>
    intro m gs h hlt hgsA hzero hhA
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hprodA : ∀ s : Finset (Fin m), AnalyticOnNhd ℂ (fun y => ∏ i ∈ s, gs i y) U := by
      intro s; induction s using Finset.induction with
      | empty => exact fun _ _ => analyticAt_const
      | @insert a s ha ihs =>
        intro y hy
        have hfn : (fun z => ∏ i ∈ insert a s, gs i z) = fun z => gs a z * ∏ i ∈ s, gs i z :=
          funext fun z => Finset.prod_insert ha
        rw [hfn]
        exact (hgsA a y hy).mul (ihs y hy)
    have hprod_deriv : ∀ (s : Finset (Fin m)) (y : E), y ∈ U →
        sg2DirD v (fun z => ∏ i ∈ s, gs i z) y =
          ∑ i ∈ s, (∏ j ∈ s.erase i, gs j y) * sg2DirD v (gs i) y := by
      intro s; induction s using Finset.induction with
      | empty => intro y _; simp [sg2DirD_const]
      | @insert a s ha ihs =>
        intro y hy
        have hfn : (fun z => ∏ i ∈ insert a s, gs i z) = fun z => gs a z * ∏ i ∈ s, gs i z :=
          funext fun z => Finset.prod_insert ha
        rw [hfn, sg2DirD_mul v (hgsA a y hy).differentiableAt (hprodA s y hy).differentiableAt,
          ihs y hy, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
          ring
    have hrule : Set.EqOn (sg2DirD v (fun y => (∏ i : Fin m, gs i y) * h y))
        (fun y => (∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, gs j y) *
          (sg2DirD v (gs i) y * h y)) + (∏ i : Fin m, gs i y) * sg2DirD v h y) U := by
      intro y hy
      rw [sg2DirD_mul v (hprodA Finset.univ y hy).differentiableAt (hhA y hy).differentiableAt,
        hprod_deriv Finset.univ y hy, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlt_vs : vs.length < m := by simp at hlt; omega
    have hAdd1 : AnalyticOnNhd ℂ (fun y => ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, gs j y) *
          (sg2DirD v (gs i) y * h y)) U := fun y hy =>
      Finset.analyticAt_fun_sum Finset.univ fun i _ =>
        (hprodA (Finset.univ.erase i) y hy).mul ((sg2DirD_analyticOnNhd v (hgsA i) y hy).mul (hhA y hy))
    have hAdd2 : AnalyticOnNhd ℂ (fun y => (∏ i : Fin m, gs i y) * sg2DirD v h y) U := fun y hy =>
      (hprodA Finset.univ y hy).mul (sg2DirD_analyticOnNhd v hhA y hy)
    rw [sg2ListFold_congr hU vs hrule hx, sg2ListFold_add hU vs hAdd1 hAdd2 hx]
    dsimp only
    rw [ih m gs (sg2DirD v h) hlt_vs hgsA hzero (sg2DirD_analyticOnNhd v hhA), add_zero]
    rw [sg2ListFold_sum hU vs Finset.univ
      (fun i y => (∏ j ∈ Finset.univ.erase i, gs j y) * (sg2DirD v (gs i) y * h y))
      (fun i _ y hy =>
        (hprodA (Finset.univ.erase i) y hy).mul ((sg2DirD_analyticOnNhd v (hgsA i) y hy).mul (hhA y hy))) hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases m with
    | zero => omega
    | succ m' =>
      let gs' : Fin m' → E → ℂ := fun j => gs (i.succAbove j)
      have hprod_eq : (fun y => (∏ j ∈ Finset.univ.erase i, gs j y) * (sg2DirD v (gs i) y * h y)) =
          fun y => (∏ j : Fin m', gs' j y) * (sg2DirD v (gs i) y * h y) := by
        ext y; congr 1; symm
        refine Finset.prod_bij (fun j _ => i.succAbove j)
          (fun j _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
          (fun b hb => let ⟨z, hz⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hb).1; ⟨z, Finset.mem_univ z, hz⟩)
          (fun _ _ => rfl)
      rw [hprod_eq]
      exact ih m' gs' (fun y => sg2DirD v (gs i) y * h y) (by simp at hlt; omega)
        (fun j => hgsA (i.succAbove j)) (fun j => hzero (i.succAbove j))
        (fun y hy => (sg2DirD_analyticOnNhd v (hgsA i) y hy).mul (hhA y hy))


private lemma sg2ListFold_replicate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) (f : E → ℂ) :
    (List.replicate n v).foldr sg2DirD f = (sg2DirD v)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ']
    rfl


private lemma sg2ModIterQT_vanish_of_prod {W : Set G1ModPt} (hW : IsOpen W)
    {qt : G1ModPt} (hqt : qt ∈ W) {β : Fin 2 → ℕ} {a g0 g1 gT : ℕ}
    (hlt : β 0 + β 1 + a < g0 + g1 + gT) {u0 u1 uT h : G1ModPt → ℂ}
    (hu0A : AnalyticOnNhd ℂ u0 W) (hu1A : AnalyticOnNhd ℂ u1 W) (huTA : AnalyticOnNhd ℂ uT W)
    (hu0 : u0 qt = 0) (hu1 : u1 qt = 0) (huT : uT qt = 0)
    (hhA : AnalyticOnNhd ℂ h W) :
    g1ModIterQ β (g1ModIterT a (fun y => u0 y ^ g0 * u1 y ^ g1 * uT y ^ gT * h y)) qt = 0 := by
  let vs : List G1ModPt :=
    List.replicate (β 1) (sg2DirQ 1) ++ List.replicate (β 0) (sg2DirQ 0) ++ List.replicate a sg2DirT
  have hvs_eq : ∀ F : G1ModPt → ℂ, g1ModIterQ β (g1ModIterT a F) = vs.foldr sg2DirD F := by
    intro F
    simp only [vs, List.foldr_append, sg2ListFold_replicate, g1ModIterQ, g1ModIterT]
    rfl
  let m := g0 + g1 + gT
  let gs : Fin m → G1ModPt → ℂ := fun i =>
    if i.1 < g0 then u0 else if i.1 < g0 + g1 then u1 else uT
  have hprod_eq : (fun y => u0 y ^ g0 * u1 y ^ g1 * uT y ^ gT * h y) =
      fun y => (∏ i : Fin m, gs i y) * h y := by
    ext y; congr 1
    have hsplit : ∀ (p q : ℕ) (f : Fin (p + q) → ℂ),
        ∏ i : Fin (p + q), f i =
          (∏ i : Fin p, f (Fin.castAdd q i)) * (∏ j : Fin q, f (Fin.natAdd p j)) := by
      intro p q f
      exact Fin.prod_univ_add f
    have h1 := hsplit (g0 + g1) gT (fun i => gs i y)
    have h2 := hsplit g0 g1 (fun i => gs (Fin.castAdd gT i) y)
    rw [h1, h2]
    have hp0 : ∏ i : Fin g0, gs (Fin.castAdd gT (Fin.castAdd g1 i)) y = u0 y ^ g0 := by
      have : ∀ i : Fin g0, gs (Fin.castAdd gT (Fin.castAdd g1 i)) y = u0 y := fun i => by
        simp [gs, i.2]
      simp [this]
    have hp1 : ∏ j : Fin g1, gs (Fin.castAdd gT (Fin.natAdd g0 j)) y = u1 y ^ g1 := by
      have : ∀ j : Fin g1, gs (Fin.castAdd gT (Fin.natAdd g0 j)) y = u1 y := fun j => by
        have h1' : ¬ g0 + j.1 < g0 := by omega
        have h2' : g0 + j.1 < g0 + g1 := by omega
        simp [gs, h1', h2']
      simp [this]
    have hpT : ∏ j : Fin gT, gs (Fin.natAdd (g0 + g1) j) y = uT y ^ gT := by
      have : ∀ j : Fin gT, gs (Fin.natAdd (g0 + g1) j) y = uT y := fun j => by
        have h1' : ¬ g0 + g1 + j.1 < g0 := by omega
        have h2' : ¬ g0 + g1 + j.1 < g0 + g1 := by omega
        simp [gs, h1', h2']
      simp [this]
    rw [hp0, hp1, hpT]
  rw [hvs_eq, hprod_eq]
  refine sg2ListFold_vanish_of_prod hW hqt vs m gs h (by simp [vs, m]; omega) ?_ ?_ hhA
  · intro i; dsimp only [gs]; split_ifs <;> assumption
  · intro i; dsimp only [gs]; split_ifs <;> assumption


private lemma sg2IteratedDeriv_analyticOnNhd (k : ℕ) {D : Set ℂ} {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h D) : AnalyticOnNhd ℂ (iteratedDeriv k h) D := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact (ih z hz).deriv


private lemma sg2Taylor1D_integral {h : ℂ → ℂ} {D : Set ℂ} (_hD : IsOpen D)
    (hIcc : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) ∈ D) (hh : AnalyticOnNhd ℂ h D) (N : ℕ) :
    h 1 = (∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ))⁻¹ * iteratedDeriv k h 0) +
      ((N.factorial : ℂ))⁻¹ *
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ N * iteratedDeriv (N + 1) h (u : ℂ) := by
  -- Prove by FTC on F(u) = ∑_{k=0}^N (1-u)^k / k! * iteratedDeriv k h u
  let F : ℝ → ℂ := fun u =>
    ∑ k ∈ Finset.range (N + 1), (((1 - u : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k h (u : ℂ)
  have hderivF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((((1 - u : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * iteratedDeriv (N + 1) h (u : ℂ)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hofR : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have h1mu : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (-1 : ℂ) u := by
      have : (fun x : ℝ => ((1 - x : ℝ) : ℂ)) = fun x : ℝ => (1 : ℂ) - (x : ℂ) := by ext x; push_cast; rfl
      rw [this]
      simpa using (hasDerivAt_const u (1 : ℂ)).fun_sub hofR
    have hterm : ∀ k ∈ Finset.range (N + 1),
        HasDerivAt (fun x : ℝ => (((1 - x : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k h (x : ℂ))
          ((if k = 0 then 0 else -((((1 - u : ℝ) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) * iteratedDeriv k h (u : ℂ))) +
            (((1 - u : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv (k + 1) h (u : ℂ)) u := by
      intro k _
      have hiterA : AnalyticAt ℂ (iteratedDeriv k h) (u : ℂ) :=
        sg2IteratedDeriv_analyticOnNhd k hh _ (hIcc u hu)
      have hiterD : HasDerivAt (fun x : ℝ => iteratedDeriv k h (x : ℂ)) (iteratedDeriv (k + 1) h (u : ℂ)) u := by
        rw [iteratedDeriv_succ]
        have hfd := hiterA.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
        have hc := hfd.comp_hasDerivAt u hofR
        simpa [Function.comp_def, smul_eq_mul] using hc
      have hpowD : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) ^ k / (k.factorial : ℂ))
          (if k = 0 then 0 else -(((1 - u : ℝ) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))) u := by
        cases k with
        | zero => simp [hasDerivAt_const]
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hp := (h1mu.pow (k' + 1)).div_const (((k' + 1).factorial : ℂ))
          convert hp using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
          simp only [Nat.add_sub_cancel]; field_simp [hne]
      have hmul := hpowD.mul hiterD
      convert hmul using 1
      split_ifs <;> ring
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    -- Telescoping sum
    have htele : ∀ M : ℕ,
        ∑ k ∈ Finset.range (M + 1),
          ((if k = 0 then (0 : ℂ) else -((((1 - u : ℝ) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) * iteratedDeriv k h (u : ℂ))) +
            (((1 - u : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv (k + 1) h (u : ℂ)) =
        (((1 - u : ℝ) : ℂ) ^ M / (M.factorial : ℂ)) * iteratedDeriv (M + 1) h (u : ℂ) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        ring
    exact (htele N).symm
  have hint : IntervalIntegrable (fun u : ℝ =>
      (((1 - u : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * iteratedDeriv (N + 1) h (u : ℂ)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro u hu
    have h1 : ContinuousAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) u := by fun_prop
    have h2 : ContinuousAt (fun x : ℝ => iteratedDeriv (N + 1) h (x : ℂ)) u :=
      (sg2IteratedDeriv_analyticOnNhd (N + 1) hh _ (hIcc u hu)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact (h1.mul h2).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF hint
  have hF1 : F 1 = h 1 := by
    dsimp only [F]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos N)))
  have hF0 : F 0 = ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ))⁻¹ * iteratedDeriv k h 0 := by
    dsimp only [F]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [div_eq_mul_inv]
  rw [hF1, hF0] at hftc
  have hpull : ∫ u in (0 : ℝ)..1, (((1 - u : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * iteratedDeriv (N + 1) h (u : ℂ) =
      ((N.factorial : ℂ))⁻¹ * ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ N * iteratedDeriv (N + 1) h (u : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => by ring
  rw [hpull] at hftc
  linear_combination -hftc


private lemma sg2IteratedDeriv_line {W : Set G1ModPt} (hW : IsOpen W)
    {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W)
    (z0 v : G1ModPt) {u0 : ℂ} (hu0 : z0 + u0 • v ∈ W) (k : ℕ) :
    iteratedDeriv k (fun u : ℂ => f (z0 + u • v)) u0 =
      ∑ g0 ∈ Finset.range (k + 1),
        ∑ g1 ∈ Finset.range (k + 1 - g0),
          ((k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k - g0 - g1).factorial : ℂ))) *
            (v.1 0) ^ g0 * (v.1 1) ^ g1 * (v.2) ^ (k - g0 - g1) *
            g1ModIterQ ![g0, g1] (g1ModIterT (k - g0 - g1) f) (z0 + u0 • v) := by
  induction k generalizing f with
  | zero =>
    simp [g1ModIterQ, g1ModIterT]
  | succ k ih =>
    -- First compute deriv (fun u => f (z0 + u • v)) in a neighborhood of u0
    have hv_decomp : v = (v.1 0) • sg2DirQ 0 + (v.1 1) • sg2DirQ 1 + v.2 • sg2DirT := by
      ext j
      · rcases sg2Fin2_cases j with rfl | rfl <;> simp [sg2DirQ, sg2DirT]
      · simp [sg2DirQ, sg2DirT]
    have hderiv_ev : deriv (fun u : ℂ => f (z0 + u • v)) =ᶠ[𝓝 u0]
        fun u => v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v) +
          v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v) +
          v.2 * sg2DirD sg2DirT f (z0 + u • v) := by
      have hcont : Continuous (fun u : ℂ => z0 + u • v) := by fun_prop
      have hmem : (fun u : ℂ => z0 + u • v) ⁻¹' W ∈ 𝓝 u0 :=
        hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds hu0)
      filter_upwards [hmem] with u hu
      have hL : HasDerivAt (fun w : ℂ => z0 + w • v) v u := by
        let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun w : ℂ => z0 + M w) (M 1) u :=
          ((M.hasFDerivAt (x := u)).const_add z0).hasDerivAt
        have hMeq : (fun w : ℂ => z0 + M w) = fun w => z0 + w • v := funext fun w => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      have hcomp : deriv (fun u : ℂ => f (z0 + u • v)) u = fderiv ℂ f (z0 + u • v) v :=
        ((hf _ hu).differentiableAt.hasFDerivAt.comp_hasDerivAt u hL).deriv
      have hv_arg : fderiv ℂ f (z0 + u • v) v =
          v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v) +
          v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v) +
          v.2 * sg2DirD sg2DirT f (z0 + u • v) := by
        conv_lhs => arg 2; rw [hv_decomp]
        rw [map_add, map_add, map_smul, map_smul, map_smul]
        rfl
      rw [hcomp, hv_arg]
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
    have hA : ∀ (w : G1ModPt), AnalyticAt ℂ (fun u : ℂ => sg2DirD w f (z0 + u • v)) u0 := fun w =>
      AnalyticAt.comp (g := sg2DirD w f) (f := fun u : ℂ => z0 + u • v)
        (sg2DirD_analyticOnNhd w hf _ hu0) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have hCD : ∀ (w : G1ModPt), ContDiffAt ℂ k (fun u : ℂ => sg2DirD w f (z0 + u • v)) u0 := fun w =>
      (hA w).contDiffAt.of_le le_top
    have hlin : iteratedDeriv k
        (fun u : ℂ => v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v) +
          v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v) +
          v.2 * sg2DirD sg2DirT f (z0 + u • v)) u0 =
        v.1 0 * iteratedDeriv k (fun u => sg2DirD (sg2DirQ 0) f (z0 + u • v)) u0 +
        v.1 1 * iteratedDeriv k (fun u => sg2DirD (sg2DirQ 1) f (z0 + u • v)) u0 +
        v.2 * iteratedDeriv k (fun u => sg2DirD sg2DirT f (z0 + u • v)) u0 := by
      have h1 : ContDiffAt ℂ k (fun u : ℂ => v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v)) u0 :=
        contDiffAt_const.mul (hCD (sg2DirQ 0))
      have h2 : ContDiffAt ℂ k (fun u : ℂ => v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v)) u0 :=
        contDiffAt_const.mul (hCD (sg2DirQ 1))
      have h3 : ContDiffAt ℂ k (fun u : ℂ => v.2 * sg2DirD sg2DirT f (z0 + u • v)) u0 :=
        contDiffAt_const.mul (hCD sg2DirT)
      have h12 : ContDiffAt ℂ k
          ((fun u : ℂ => v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v)) +
           (fun u : ℂ => v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v))) u0 := h1.add h2
      have h12_eq : (fun u : ℂ => v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v) +
            v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v) +
            v.2 * sg2DirD sg2DirT f (z0 + u • v)) =
          ((fun u : ℂ => v.1 0 * sg2DirD (sg2DirQ 0) f (z0 + u • v)) +
           (fun u : ℂ => v.1 1 * sg2DirD (sg2DirQ 1) f (z0 + u • v))) +
          (fun u : ℂ => v.2 * sg2DirD sg2DirT f (z0 + u • v)) := rfl
      rw [h12_eq, iteratedDeriv_add h12 h3, iteratedDeriv_add h1 h2,
        iteratedDeriv_const_mul (v.1 0) (hCD (sg2DirQ 0)),
        iteratedDeriv_const_mul (v.1 1) (hCD (sg2DirQ 1)),
        iteratedDeriv_const_mul v.2 (hCD sg2DirT)]
    rw [hlin,
      ih (sg2DirD_analyticOnNhd (sg2DirQ 0) hf),
      ih (sg2DirD_analyticOnNhd (sg2DirQ 1) hf),
      ih (sg2DirD_analyticOnNhd sg2DirT hf)]
    -- Commute inner derivative into g1ModIterQ ![g0, g1] (g1ModIterT gT f)
    have hcomm0 : ∀ g0 g1 gT : ℕ,
        g1ModIterQ ![g0, g1] (g1ModIterT gT (sg2DirD (sg2DirQ 0) f)) (z0 + u0 • v) =
          g1ModIterQ ![g0 + 1, g1] (g1ModIterT gT f) (z0 + u0 • v) := by
      intro g0 g1 gT
      unfold g1ModIterQ g1ModIterT
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq, sg2ModDt_eq]
      have hc := sg2DirD_iter_comm sg2DirT (sg2DirQ 0) gT 1 hW hf
      simp only [Function.iterate_one] at hc
      rw [sg2DirD_iter_congr (sg2DirQ 1) g1 hW (fun x hx =>
        sg2DirD_iter_congr (sg2DirQ 0) g0 hW hc hx) hu0]
      refine sg2DirD_iter_congr (sg2DirQ 1) g1 hW (fun x _ => ?_) hu0
      rw [← Function.iterate_succ_apply]
    have hcomm1 : ∀ g0 g1 gT : ℕ,
        g1ModIterQ ![g0, g1] (g1ModIterT gT (sg2DirD (sg2DirQ 1) f)) (z0 + u0 • v) =
          g1ModIterQ ![g0, g1 + 1] (g1ModIterT gT f) (z0 + u0 • v) := by
      intro g0 g1 gT
      unfold g1ModIterQ g1ModIterT
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq, sg2ModDt_eq]
      have hc1 := sg2DirD_iter_comm sg2DirT (sg2DirQ 1) gT 1 hW hf
      have hc2 := sg2DirD_iter_comm (sg2DirQ 0) (sg2DirQ 1) g0 1 hW (sg2DirD_iter_analyticOnNhd sg2DirT gT hf)
      simp only [Function.iterate_one] at hc1 hc2
      rw [sg2DirD_iter_congr (sg2DirQ 1) g1 hW (fun x hx =>
        sg2DirD_iter_congr (sg2DirQ 0) g0 hW hc1 hx) hu0,
        sg2DirD_iter_congr (sg2DirQ 1) g1 hW hc2 hu0]
      rw [← Function.iterate_succ_apply]
    have hcommT : ∀ g0 g1 gT : ℕ,
        g1ModIterQ ![g0, g1] (g1ModIterT gT (sg2DirD sg2DirT f)) (z0 + u0 • v) =
          g1ModIterQ ![g0, g1] (g1ModIterT (gT + 1) f) (z0 + u0 • v) := by
      intro g0 g1 gT
      unfold g1ModIterQ g1ModIterT
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq, sg2ModDt_eq]
      refine sg2DirD_iter_congr (sg2DirQ 1) g1 hW (fun x hx =>
        sg2DirD_iter_congr (sg2DirQ 0) g0 hW (fun y _ => ?_) hx) hu0
      rw [← Function.iterate_succ_apply]
    -- Reindex and sum Pascal-multinomial identity:
    -- (k+1)! / (g0! g1! gT!) = [g0>0] k! / ((g0-1)! g1! gT!) + [g1>0] k! / (g0! (g1-1)! gT!) + [gT>0] k! / (g0! g1! (gT-1)!)
    let T : ℕ → ℕ → ℕ → ℂ := fun a b c =>
      (v.1 0) ^ a * (v.1 1) ^ b * (v.2) ^ c * g1ModIterQ ![a, b] (g1ModIterT c f) (z0 + u0 • v)
    let C : ℕ → ℕ → ℕ → ℂ := fun a b c =>
      ((a + b + c).factorial : ℂ) / ((a.factorial * b.factorial * c.factorial : ℂ))
    have hpascal : ∀ g0 g1 gT : ℕ, g0 + g1 + gT = k + 1 →
        ((k + 1).factorial : ℂ) / ((g0.factorial * g1.factorial * gT.factorial : ℂ)) =
          (if g0 = 0 then 0 else (k.factorial : ℂ) / (((g0 - 1).factorial * g1.factorial * gT.factorial : ℂ))) +
          (if g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * (g1 - 1).factorial * gT.factorial : ℂ))) +
          (if gT = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * g1.factorial * (gT - 1).factorial : ℂ))) := by
      intro g0 g1 gT hsum
      have hne0 : (g0.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne1 : (g1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hneT : (gT.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have ht0 : (if g0 = 0 then (0 : ℂ) else (k.factorial : ℂ) / (((g0 - 1).factorial * g1.factorial * gT.factorial : ℂ))) =
          (g0 : ℂ) * (k.factorial : ℂ) / ((g0.factorial * g1.factorial * gT.factorial : ℂ)) := by
        cases g0 with
        | zero => simp
        | succ g0 =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hne' : ((g0.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne_s : ((g0 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hne', hne1, hneT, hne_s]
      have ht1 : (if g1 = 0 then (0 : ℂ) else (k.factorial : ℂ) / ((g0.factorial * (g1 - 1).factorial * gT.factorial : ℂ))) =
          (g1 : ℂ) * (k.factorial : ℂ) / ((g0.factorial * g1.factorial * gT.factorial : ℂ)) := by
        cases g1 with
        | zero => simp
        | succ g1 =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hne' : ((g1.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne_s : ((g1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hne0, hne', hneT, hne_s]
      have htT : (if gT = 0 then (0 : ℂ) else (k.factorial : ℂ) / ((g0.factorial * g1.factorial * (gT - 1).factorial : ℂ))) =
          (gT : ℂ) * (k.factorial : ℂ) / ((g0.factorial * g1.factorial * gT.factorial : ℂ)) := by
        cases gT with
        | zero => simp
        | succ gT =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hne' : ((gT.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne_s : ((gT + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hne0, hne1, hne', hne_s]
      rw [ht0, ht1, htT, ← add_div, ← add_div, Nat.factorial_succ, Nat.cast_mul]
      have hsumC : ((g0 : ℂ) + (g1 : ℂ) + (gT : ℂ)) = ((k + 1 : ℕ) : ℂ) := by exact_mod_cast hsum
      rw [← hsumC]; ring
    -- Rewrite RHS using hpascal and split into 3 sums matching the 3 LHS sums
    have hRHS_split :
        ∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          ((k + 1).factorial : ℂ) / ((g0.factorial * g1.factorial * (k + 1 - g0 - g1).factorial : ℂ)) *
            T g0 g1 (k + 1 - g0 - g1) =
        (∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          (if g0 = 0 then 0 else (k.factorial : ℂ) / (((g0 - 1).factorial * g1.factorial * (k + 1 - g0 - g1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1)) +
        (∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          (if g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * (g1 - 1).factorial * (k + 1 - g0 - g1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1)) +
        (∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          (if k + 1 - g0 - g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k + 1 - g0 - g1 - 1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1)) := by
      have hpt : ∀ g0 ∈ Finset.range (k + 1 + 1), ∀ g1 ∈ Finset.range (k + 1 + 1 - g0),
          ((k + 1).factorial : ℂ) / ((g0.factorial * g1.factorial * (k + 1 - g0 - g1).factorial : ℂ)) *
            T g0 g1 (k + 1 - g0 - g1) =
          (if g0 = 0 then 0 else (k.factorial : ℂ) / (((g0 - 1).factorial * g1.factorial * (k + 1 - g0 - g1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1) +
          (if g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * (g1 - 1).factorial * (k + 1 - g0 - g1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1) +
          (if k + 1 - g0 - g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k + 1 - g0 - g1 - 1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1) := by
        intro g0 hg0 g1 hg1
        have hsum : g0 + g1 + (k + 1 - g0 - g1) = k + 1 := by
          have := Finset.mem_range.mp hg0; have := Finset.mem_range.mp hg1; omega
        rw [hpascal g0 g1 (k + 1 - g0 - g1) hsum]; ring
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g0 hg0 => Finset.sum_congr rfl fun g1 hg1 => hpt g0 hg0 g1 hg1
    have hR0 : v.1 0 * ∑ g0 ∈ Finset.range (k + 1), ∑ g1 ∈ Finset.range (k + 1 - g0),
          ((k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k - g0 - g1).factorial : ℂ))) *
            (v.1 0) ^ g0 * (v.1 1) ^ g1 * (v.2) ^ (k - g0 - g1) *
            g1ModIterQ ![g0, g1] (g1ModIterT (k - g0 - g1) (sg2DirD (sg2DirQ 0) f)) (z0 + u0 • v) =
        ∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          (if g0 = 0 then 0 else (k.factorial : ℂ) / (((g0 - 1).factorial * g1.factorial * (k + 1 - g0 - g1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1) := by
      rw [Finset.mul_sum]
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      have h1 : k + 1 + 1 - (g0 + 1) = k + 1 - g0 := by omega
      have h2 : k + 1 - (g0 + 1) = k - g0 := by omega
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g1 _ => ?_
      rw [h2, hcomm0]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T, pow_succ]
      ring
    have hR1 : v.1 1 * ∑ g0 ∈ Finset.range (k + 1), ∑ g1 ∈ Finset.range (k + 1 - g0),
          ((k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k - g0 - g1).factorial : ℂ))) *
            (v.1 0) ^ g0 * (v.1 1) ^ g1 * (v.2) ^ (k - g0 - g1) *
            g1ModIterQ ![g0, g1] (g1ModIterT (k - g0 - g1) (sg2DirD (sg2DirQ 1) f)) (z0 + u0 • v) =
        ∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          (if g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * (g1 - 1).factorial * (k + 1 - g0 - g1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1) := by
      rw [Finset.mul_sum]
      symm
      rw [Finset.sum_range_succ]
      have htop : ∑ g1 ∈ Finset.range (k + 1 + 1 - (k + 1)),
          (if g1 = 0 then 0 else (k.factorial : ℂ) / (((k + 1).factorial * (g1 - 1).factorial * (k + 1 - (k + 1) - g1).factorial : ℂ))) *
            T (k + 1) g1 (k + 1 - (k + 1) - g1) = 0 := by
        have h1 : k + 1 + 1 - (k + 1) = 1 := by omega
        rw [h1]; simp
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun g0 hg0 => ?_
      have hg0le : g0 ≤ k := by have := Finset.mem_range.mp hg0; omega
      have h1 : k + 1 + 1 - g0 = (k + 1 - g0) + 1 := by omega
      rw [h1, Finset.sum_range_succ', Finset.mul_sum]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun g1 _ => ?_
      have h2 : k + 1 - g0 - (g1 + 1) = k - g0 - g1 := by omega
      rw [h2, hcomm1]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T, pow_succ]
      ring
    have hRT : v.2 * ∑ g0 ∈ Finset.range (k + 1), ∑ g1 ∈ Finset.range (k + 1 - g0),
          ((k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k - g0 - g1).factorial : ℂ))) *
            (v.1 0) ^ g0 * (v.1 1) ^ g1 * (v.2) ^ (k - g0 - g1) *
            g1ModIterQ ![g0, g1] (g1ModIterT (k - g0 - g1) (sg2DirD sg2DirT f)) (z0 + u0 • v) =
        ∑ g0 ∈ Finset.range (k + 1 + 1), ∑ g1 ∈ Finset.range (k + 1 + 1 - g0),
          (if k + 1 - g0 - g1 = 0 then 0 else (k.factorial : ℂ) / ((g0.factorial * g1.factorial * (k + 1 - g0 - g1 - 1).factorial : ℂ))) *
            T g0 g1 (k + 1 - g0 - g1) := by
      rw [Finset.mul_sum]
      symm
      rw [Finset.sum_range_succ]
      have htop : ∑ g1 ∈ Finset.range (k + 1 + 1 - (k + 1)),
          (if k + 1 - (k + 1) - g1 = 0 then 0 else (k.factorial : ℂ) / (((k + 1).factorial * g1.factorial * (k + 1 - (k + 1) - g1 - 1).factorial : ℂ))) *
            T (k + 1) g1 (k + 1 - (k + 1) - g1) = 0 := by
        have h1 : k + 1 + 1 - (k + 1) = 1 := by omega
        rw [h1]; simp
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun g0 hg0 => ?_
      have hg0le : g0 ≤ k := by have := Finset.mem_range.mp hg0; omega
      have h1 : k + 1 + 1 - g0 = (k + 1 - g0) + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.mul_sum]
      have htop1 : (if k + 1 - g0 - (k + 1 - g0) = 0 then 0 else
            (k.factorial : ℂ) / ((g0.factorial * (k + 1 - g0).factorial * (k + 1 - g0 - (k + 1 - g0) - 1).factorial : ℂ))) *
            T g0 (k + 1 - g0) (k + 1 - g0 - (k + 1 - g0)) = 0 := by simp
      rw [htop1, add_zero]
      refine Finset.sum_congr rfl fun g1 hg1 => ?_
      have hg1le : g1 ≤ k - g0 := by have := Finset.mem_range.mp hg1; omega
      have h2 : k + 1 - g0 - g1 = (k - g0 - g1) + 1 := by omega
      rw [h2, hcommT]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T, pow_succ]
      ring
    rw [hR0, hR1, hRT, ← hRHS_split]
    refine Finset.sum_congr rfl fun g0 _ => Finset.sum_congr rfl fun g1 _ => ?_
    simp only [T]; ring


private lemma sg2Part2_taylorConj (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv) :
    ∀ (V1 V2 : Set G1Q) (χ : G1Q → G1Q) (lam J : G1Q → ℂ) (f : G1ModPt → ℂ),
      IsOpen V1 → IsOpen V2 →
      (∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ q i) V1) →
      AnalyticOnNhd ℂ lam V1 → AnalyticOnNhd ℂ J V1 →
      (∀ q ∈ V1, χ q ∈ V2 ∧ lam q ≠ 0) →
      AnalyticOnNhd ℂ f (g1ConeDom V2) →
      ∀ (β : Fin 2 → ℕ) (a : ℕ) (qt : G1ModPt), qt ∈ g1ConeDom V1 →
        g1ModIterQ β (g1ModIterT a (g2HalfFormPull χ lam J f)) qt =
          ∑ g0 ∈ Finset.range (β 0 + β 1 + a + 1),
            ∑ g1 ∈ Finset.range (β 0 + β 1 + a + 1 - g0),
              ∑ gT ∈ Finset.range (β 0 + β 1 + a + 1 - g0 - g1),
                g2ConjDerivCoeff χ lam J β a ![g0, g1] gT qt *
                  g1ModIterQ ![g0, g1] (g1ModIterT gT f) (χ qt.1, lam qt.1 * qt.2) := by
  intro V1 V2 χ lam J f hV1 hV2 hχA hlamA hJA hmap hf β a qt hqt
  let N := β 0 + β 1 + a
  let Psi : G1ModPt → G1ModPt := fun w => (χ w.1, lam w.1 * w.2)
  let z0 : G1ModPt := Psi qt
  have hz0 : z0 ∈ g1ConeDom V2 := ⟨(hmap qt.1 hqt.1).1, mul_ne_zero (hmap qt.1 hqt.1).2 hqt.2⟩
  have hW2 : IsOpen (g1ConeDom V2) := sg2ConeDom_isOpen hV2
  have hW1 : IsOpen (g1ConeDom V1) := sg2ConeDom_isOpen hV1
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hW2 z0 hz0
  have hPsiA : AnalyticOnNhd ℂ Psi (g1ConeDom V1) := by
    intro w hw
    have hχq : AnalyticAt ℂ (fun x : G1ModPt => χ x.1) w :=
      AnalyticAt.pi fun i => (hχA i w.1 hw.1).comp analyticAt_fst
    exact hχq.prod (((hlamA w.1 hw.1).comp analyticAt_fst).mul analyticAt_snd)
  let W0 : Set G1ModPt := g1ConeDom V1 ∩ Psi ⁻¹' Metric.ball z0 ε
  have hW0 : IsOpen W0 := hPsiA.continuousOn.isOpen_inter_preimage hW1 Metric.isOpen_ball
  -- Simpler: W0 is open via ContinuousOn.isOpen_inter_preimage
  have hqtW0 : qt ∈ W0 := ⟨hqt, Metric.mem_ball_self hεpos⟩
  have hseg : ∀ w ∈ W0, ∀ u ∈ Set.Icc (0 : ℝ) 1, z0 + (u : ℂ) • (Psi w - z0) ∈ Metric.ball z0 ε := by
    intro w hw u hu
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    have hlt : ‖Psi w - z0‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw.2
    nlinarith [norm_nonneg (Psi w - z0), hu.2]
  -- Expand g2HalfFormPull χ lam J f w on W0 using 1D Taylor + multinomial line derivative
  let Ppoly : G1ModPt → ℂ := fun w =>
    ∑ g0 ∈ Finset.range (N + 1),
      ∑ g1 ∈ Finset.range (N + 1 - g0),
        ∑ gT ∈ Finset.range (N + 1 - g0 - g1),
          (((g0.factorial * g1.factorial * gT.factorial : ℂ))⁻¹ *
            g1ModIterQ ![g0, g1] (g1ModIterT gT f) z0) *
          (J w.1 * (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
            (lam w.1 * w.2 - lam qt.1 * qt.2) ^ gT)
  let Rem : G1ModPt → ℂ := fun w =>
    ∑ g0 ∈ Finset.range (N + 2),
      ∑ g1 ∈ Finset.range (N + 2 - g0),
        let gT := N + 1 - g0 - g1
        (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
          (lam w.1 * w.2 - lam qt.1 * qt.2) ^ gT *
          (J w.1 * (((N.factorial : ℂ))⁻¹ *
            (((N + 1).factorial : ℂ) / ((g0.factorial * g1.factorial * gT.factorial : ℂ)))) *
            ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ N *
              g1ModIterQ ![g0, g1] (g1ModIterT gT f) (z0 + (u : ℂ) • (Psi w - z0)))
  have hEqOn : Set.EqOn (g2HalfFormPull χ lam J f) (fun w => Ppoly w + Rem w) W0 := by
    intro w hw
    let D : Set ℂ := {u : ℂ | z0 + u • (Psi w - z0) ∈ Metric.ball z0 ε}
    have hD : IsOpen D := Metric.isOpen_ball.preimage (by fun_prop)
    have hIcc : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) ∈ D := fun u hu => hseg w hw u hu
    have hhA : AnalyticOnNhd ℂ (fun u : ℂ => f (z0 + u • (Psi w - z0))) D := fun u hu =>
      AnalyticAt.comp (g := f) (f := fun u : ℂ => z0 + u • (Psi w - z0))
        (hf _ (hεsub hu)) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have htay := sg2Taylor1D_integral hD hIcc hhA N
    have hfPsi : f (Psi w) = f (z0 + (1 : ℂ) • (Psi w - z0)) := by simp
    unfold g2HalfFormPull
    change J w.1 * f (Psi w) = Ppoly w + Rem w
    rw [hfPsi, htay, mul_add]
    congr 1
    · -- Match polynomial part
      have hline0 : ∀ k : ℕ, ((k.factorial : ℂ))⁻¹ *
          iteratedDeriv k (fun u : ℂ => f (z0 + u • (Psi w - z0))) 0 =
          ∑ g0 ∈ Finset.range (k + 1), ∑ g1 ∈ Finset.range (k + 1 - g0),
            ((g0.factorial * g1.factorial * (k - g0 - g1).factorial : ℂ))⁻¹ *
              (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
              (lam w.1 * w.2 - lam qt.1 * qt.2) ^ (k - g0 - g1) *
              g1ModIterQ ![g0, g1] (g1ModIterT (k - g0 - g1) f) z0 := by
        intro k
        rw [sg2IteratedDeriv_line hW2 hf z0 (Psi w - z0) (by simpa using hz0) k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g1 _ => ?_
        have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        simp only [zero_smul, add_zero, Psi, z0, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
        field_simp [hkf]
      simp_rw [hline0]
      rw [Finset.mul_sum]
      -- Reindex ∑_{k=0}^N ∑_{g0=0}^k ∑_{g1=0}^{k-g0} into ∑_{g0=0}^N ∑_{g1=0}^{N-g0} ∑_{gT=0}^{N-g0-g1}
      have hreindex : ∀ F : ℕ → ℕ → ℕ → ℂ,
          (∑ k ∈ Finset.range (N + 1), ∑ g0 ∈ Finset.range (k + 1), ∑ g1 ∈ Finset.range (k + 1 - g0),
            F g0 g1 (k - g0 - g1)) =
          ∑ g0 ∈ Finset.range (N + 1), ∑ g1 ∈ Finset.range (N + 1 - g0),
            ∑ gT ∈ Finset.range (N + 1 - g0 - g1), F g0 g1 gT := by
        intro F
        induction N with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          -- Add k = M + 1 slice to the RHS
          symm
          rw [Finset.sum_range_succ]
          have htop_g0 : ∑ g1 ∈ Finset.range (M + 1 + 1 - (M + 1)),
              ∑ gT ∈ Finset.range (M + 1 + 1 - (M + 1) - g1), F (M + 1) g1 gT = F (M + 1) 0 0 := by
            have h1 : M + 1 + 1 - (M + 1) = 1 := by omega
            rw [h1]; simp
          rw [htop_g0]
          have hsplit : ∑ g0 ∈ Finset.range (M + 1),
              ∑ g1 ∈ Finset.range (M + 1 + 1 - g0), ∑ gT ∈ Finset.range (M + 1 + 1 - g0 - g1), F g0 g1 gT =
              (∑ g0 ∈ Finset.range (M + 1), ∑ g1 ∈ Finset.range (M + 1 - g0),
                ∑ gT ∈ Finset.range (M + 1 - g0 - g1), F g0 g1 gT) +
              (∑ g0 ∈ Finset.range (M + 1), ∑ g1 ∈ Finset.range (M + 1 + 1 - g0),
                F g0 g1 (M + 1 - g0 - g1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g0 hg0 => ?_
            have hg0le : g0 ≤ M := by have := Finset.mem_range.mp hg0; omega
            have h1 : M + 1 + 1 - g0 = (M + 1 - g0) + 1 := by omega
            rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
            have htop1 : ∑ gT ∈ Finset.range ((M + 1 - g0) + 1 - (M + 1 - g0)), F g0 (M + 1 - g0) gT =
                F g0 (M + 1 - g0) (M + 1 - g0 - (M + 1 - g0)) := by
              have : (M + 1 - g0) + 1 - (M + 1 - g0) = 1 := by omega
              rw [this]; simp
            rw [htop1]
            have hmid : ∑ g1 ∈ Finset.range (M + 1 - g0),
                ∑ gT ∈ Finset.range ((M + 1 - g0) + 1 - g1), F g0 g1 gT =
                (∑ g1 ∈ Finset.range (M + 1 - g0), ∑ gT ∈ Finset.range (M + 1 - g0 - g1), F g0 g1 gT) +
                (∑ g1 ∈ Finset.range (M + 1 - g0), F g0 g1 (M + 1 - g0 - g1)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun g1 hg1 => ?_
              have hg1le : g1 ≤ M - g0 := by have := Finset.mem_range.mp hg1; omega
              have h2 : (M + 1 - g0) + 1 - g1 = (M + 1 - g0 - g1) + 1 := by omega
              rw [h2, Finset.sum_range_succ]
            rw [hmid]; ring
          rw [hsplit, add_assoc]
          congr 1
          symm
          rw [Finset.sum_range_succ]
          have hlast : ∑ g1 ∈ Finset.range (M + 1 + 1 - (M + 1)), F (M + 1) g1 (M + 1 - (M + 1) - g1) =
              F (M + 1) 0 0 := by
            have : M + 1 + 1 - (M + 1) = 1 := by omega
            rw [this]; simp
          rw [hlast]
      dsimp only [Ppoly]
      rw [← hreindex (fun g0 g1 gT =>
        (((g0.factorial * g1.factorial * gT.factorial : ℂ))⁻¹ *
          g1ModIterQ ![g0, g1] (g1ModIterT gT f) z0) *
        (J w.1 * (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
          (lam w.1 * w.2 - lam qt.1 * qt.2) ^ gT))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g1 _ => by ring
    · -- Match integral remainder
      let Grem : ℕ → ℕ → ℝ → ℂ := fun g0 g1 u =>
        (((N + 1).factorial : ℂ) / ((g0.factorial * g1.factorial * (N + 1 - g0 - g1).factorial : ℂ))) *
          (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
          (lam w.1 * w.2 - lam qt.1 * qt.2) ^ (N + 1 - g0 - g1) *
          (((1 - u : ℝ) : ℂ) ^ N *
            g1ModIterQ ![g0, g1] (g1ModIterT (N + 1 - g0 - g1) f) (z0 + (u : ℂ) • (Psi w - z0)))
      have hlineN : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          ((1 - u : ℝ) : ℂ) ^ N * iteratedDeriv (N + 1) (fun z : ℂ => f (z0 + z • (Psi w - z0))) (u : ℂ) =
          ∑ g0 ∈ Finset.range (N + 2), ∑ g1 ∈ Finset.range (N + 2 - g0), Grem g0 g1 u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        rw [sg2IteratedDeriv_line hW2 hf z0 (Psi w - z0) (hεsub (hseg w hw u hu)) (N + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun g0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g1 _ => ?_
        simp only [Grem, Psi, z0, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring
      rw [intervalIntegral.integral_congr hlineN]
      have hint_term : ∀ g0 g1 : ℕ, IntervalIntegrable (Grem g0 g1) MeasureTheory.volume 0 1 := by
        intro g0 g1
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        intro u hu
        have hA := sg2ModIterQT_analyticOnNhd ![g0, g1] (N + 1 - g0 - g1) hf _ (hεsub (hseg w hw u hu))
        have hc1 : ContinuousAt (fun x : ℝ => z0 + (x : ℂ) • (Psi w - z0)) u := by fun_prop
        have hc2 : ContinuousAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) ^ N) u := by fun_prop
        exact (continuousAt_const.mul (hc2.mul
          (ContinuousAt.comp (g := g1ModIterQ ![g0, g1] (g1ModIterT (N + 1 - g0 - g1) f))
            (f := fun x : ℝ => z0 + (x : ℂ) • (Psi w - z0)) hA.continuousAt hc1))).continuousWithinAt
      have hint_g0 : ∀ g0 ∈ Finset.range (N + 2),
          IntervalIntegrable (fun u : ℝ => ∑ g1 ∈ Finset.range (N + 2 - g0), Grem g0 g1 u) MeasureTheory.volume 0 1 :=
        fun g0 _ => by
          have hsum := IntervalIntegrable.sum (Finset.range (N + 2 - g0)) (fun g1 _ => hint_term g0 g1)
          have heq : (∑ g1 ∈ Finset.range (N + 2 - g0), Grem g0 g1) =
              (fun u : ℝ => ∑ g1 ∈ Finset.range (N + 2 - g0), Grem g0 g1 u) := by
            funext u; simp only [Finset.sum_apply]
          rwa [heq] at hsum
      rw [intervalIntegral.integral_finsetSum hint_g0]
      simp_rw [intervalIntegral.integral_finsetSum (fun g1 _ => hint_term _ g1)]
      dsimp only [Grem, Rem]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g1 _ => by ring
  -- Now differentiate on W0 at qt!
  have hPpolyA : AnalyticOnNhd ℂ Ppoly W0 := by
    intro w hw
    refine Finset.analyticAt_fun_sum _ fun g0 _ =>
      Finset.analyticAt_fun_sum _ fun g1 _ =>
        Finset.analyticAt_fun_sum _ fun gT _ => analyticAt_const.mul ?_
    exact (((((hJA w.1 hw.1.1).comp analyticAt_fst).mul
      (((hχA 0 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g0)).mul
      (((hχA 1 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g1)).mul
      ((((hlamA w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_snd).sub analyticAt_const |>.pow gT))
  have hRemTermA : ∀ g0 g1 : ℕ, AnalyticOnNhd ℂ (fun w : G1ModPt =>
      J w.1 * (((N.factorial : ℂ))⁻¹ *
        (((N + 1).factorial : ℂ) / ((g0.factorial * g1.factorial * (N + 1 - g0 - g1).factorial : ℂ)))) *
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ N *
          g1ModIterQ ![g0, g1] (g1ModIterT (N + 1 - g0 - g1) f) (z0 + (u : ℂ) • (Psi w - z0))) W0 := by
    intro g0 g1
    have hIntA : AnalyticOnNhd ℂ (fun w : G1ModPt =>
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ N *
          g1ModIterQ ![g0, g1] (g1ModIterT (N + 1 - g0 - g1) f) (z0 + (u : ℂ) • (Psi w - z0))) W0 := by
      let gT := N + 1 - g0 - g1
      let G : G1ModPt → ℂ := g1ModIterQ ![g0, g1] (g1ModIterT gT f)
      have hGA : AnalyticOnNhd ℂ G (g1ConeDom V2) := sg2ModIterQT_analyticOnNhd ![g0, g1] gT hf
      let F : G1ModPt → ℝ → ℂ := fun y u => ((1 - u : ℝ) : ℂ) ^ N * G (z0 + (u : ℂ) • (Psi y - z0))
      have hcontF : ContinuousOn (fun p : G1ModPt × ℝ => F p.1 p.2) (W0 ×ˢ Set.Icc 0 1) := by
        intro ⟨y, u⟩ ⟨hy, hu⟩
        have hPsi_fst : ContinuousAt (fun p : G1ModPt × ℝ => Psi p.1) (y, u) :=
          ContinuousAt.comp (g := Psi) (f := Prod.fst) (hPsiA y hy.1).continuousAt continuousAt_fst
        have hu_snd : ContinuousAt (fun p : G1ModPt × ℝ => (p.2 : ℂ)) (y, u) :=
          ContinuousAt.comp (g := Complex.ofReal) (f := Prod.snd) Complex.continuous_ofReal.continuousAt continuousAt_snd
        have h1 : ContinuousAt (fun p : G1ModPt × ℝ => z0 + (p.2 : ℂ) • (Psi p.1 - z0)) (y, u) :=
          continuousAt_const.add (hu_snd.smul (hPsi_fst.sub continuousAt_const))
        have h2 : ContinuousAt (fun p : G1ModPt × ℝ => ((1 - p.2 : ℝ) : ℂ) ^ N) (y, u) := by fun_prop
        exact (h2.mul (ContinuousAt.comp (g := G)
          (f := fun p : G1ModPt × ℝ => z0 + (p.2 : ℂ) • (Psi p.1 - z0))
          (hGA _ (hεsub (hseg y hy u hu))).continuousAt h1)).continuousWithinAt
      have hdiffF : ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun y => F y u) W0 := fun u hu y hy => by
        have hsub' : AnalyticAt ℂ (fun y' : G1ModPt => Psi y' - z0) y := (hPsiA y hy.1).sub analyticAt_const
        have hsm' : AnalyticAt ℂ (fun y' : G1ModPt => (u : ℂ) • (Psi y' - z0)) y :=
          (((u : ℂ) • ContinuousLinearMap.id ℂ G1ModPt).analyticAt (Psi y - z0)).comp
            (f := fun y' : G1ModPt => Psi y' - z0) hsub'
        have hlin : AnalyticAt ℂ (fun y' : G1ModPt => z0 + (u : ℂ) • (Psi y' - z0)) y :=
          analyticAt_const.add hsm'
        exact (analyticAt_const.mul (AnalyticAt.comp (g := G)
          (f := fun y' : G1ModPt => z0 + (u : ℂ) • (Psi y' - z0))
          (hGA _ (hεsub (hseg y hy u hu))) hlin)).differentiableAt.differentiableWithinAt
      exact hOsgood G1ModPt W0 _ hW0 (hIntFDeriv G1ModPt W0 F 0 1 hW0 (by norm_num) hcontF hdiffF).1
    intro w hw
    exact (((hJA w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_const).mul (hIntA w hw)
  have hRemA : AnalyticOnNhd ℂ Rem W0 := fun w hw =>
    Finset.analyticAt_fun_sum _ fun g0 _ => Finset.analyticAt_fun_sum _ fun g1 _ =>
      (((((hχA 0 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g0).mul
        (((hχA 1 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g1)).mul
        ((((hlamA w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_snd).sub analyticAt_const |>.pow _)).mul
        (hRemTermA g0 g1 w hw)
  rw [sg2ModIterQ_congr hW0 β (fun w hw => sg2ModIterT_congr hW0 a hEqOn hw) hqtW0]
  have hiter_add : g1ModIterQ β (g1ModIterT a (fun w => Ppoly w + Rem w)) qt =
      g1ModIterQ β (g1ModIterT a Ppoly) qt + g1ModIterQ β (g1ModIterT a Rem) qt := by
    unfold g1ModIterQ g1ModIterT
    simp only [sg2ModDq_eq, sg2ModDt_eq]
    rw [sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW0 (fun x hx =>
      sg2DirD_iter_congr (sg2DirQ 0) (β 0) hW0 (sg2DirD_iter_add sg2DirT a hW0 hPpolyA hRemA) hx) hqtW0,
      sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW0
        (sg2DirD_iter_add (sg2DirQ 0) (β 0) hW0
          (sg2DirD_iter_analyticOnNhd sg2DirT a hPpolyA)
          (sg2DirD_iter_analyticOnNhd sg2DirT a hRemA)) hqtW0,
      sg2DirD_iter_add (sg2DirQ 1) (β 1) hW0
        (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) (sg2DirD_iter_analyticOnNhd sg2DirT a hPpolyA))
        (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) (sg2DirD_iter_analyticOnNhd sg2DirT a hRemA)) hqtW0]
  rw [hiter_add]
  have hModQT_sum : ∀ (s : Finset ℕ) (F : ℕ → G1ModPt → ℂ),
      (∀ i ∈ s, AnalyticOnNhd ℂ (F i) W0) →
      g1ModIterQ β (g1ModIterT a (fun w => ∑ i ∈ s, F i w)) qt =
        ∑ i ∈ s, g1ModIterQ β (g1ModIterT a (F i)) qt := by
    intro s F hF
    unfold g1ModIterQ g1ModIterT
    simp only [sg2ModDq_eq, sg2ModDt_eq]
    rw [sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW0 (fun x hx =>
      sg2DirD_iter_congr (sg2DirQ 0) (β 0) hW0 (sg2DirD_iter_finset_sum sg2DirT a hW0 s F hF) hx) hqtW0,
      sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW0
        (sg2DirD_iter_finset_sum (sg2DirQ 0) (β 0) hW0 s (fun i => (sg2DirD sg2DirT)^[a] (F i)) (fun i hi =>
          sg2DirD_iter_analyticOnNhd sg2DirT a (hF i hi))) hqtW0,
      sg2DirD_iter_finset_sum (sg2DirQ 1) (β 1) hW0 s
        (fun i => (sg2DirD (sg2DirQ 0))^[β 0] ((sg2DirD sg2DirT)^[a] (F i))) (fun i hi =>
        sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) (sg2DirD_iter_analyticOnNhd sg2DirT a (hF i hi))) hqtW0]
  have hModQT_smul : ∀ (c : ℂ) (F : G1ModPt → ℂ), AnalyticOnNhd ℂ F W0 →
      g1ModIterQ β (g1ModIterT a (fun w => c * F w)) qt = c * g1ModIterQ β (g1ModIterT a F) qt := by
    intro c F hF
    unfold g1ModIterQ g1ModIterT
    simp only [sg2ModDq_eq, sg2ModDt_eq]
    rw [sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW0 (fun x hx =>
      sg2DirD_iter_congr (sg2DirQ 0) (β 0) hW0 (sg2DirD_iter_smul sg2DirT a c hW0 hF) hx) hqtW0,
      sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW0
        (sg2DirD_iter_smul (sg2DirQ 0) (β 0) c hW0 (sg2DirD_iter_analyticOnNhd sg2DirT a hF)) hqtW0,
      sg2DirD_iter_smul (sg2DirQ 1) (β 1) c hW0
        (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) (sg2DirD_iter_analyticOnNhd sg2DirT a hF)) hqtW0]
  have hRemZero : g1ModIterQ β (g1ModIterT a Rem) qt = 0 := by
    let RTerm : ℕ → ℕ → G1ModPt → ℂ := fun g0 g1 w =>
      (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
        (lam w.1 * w.2 - lam qt.1 * qt.2) ^ (N + 1 - g0 - g1) *
        (J w.1 * (((N.factorial : ℂ))⁻¹ *
          ((N + 1).factorial / (g0.factorial * g1.factorial * (N + 1 - g0 - g1).factorial : ℂ))) *
          ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ N *
            g1ModIterQ ![g0, g1] (g1ModIterT (N + 1 - g0 - g1) f) (z0 + (u : ℂ) • (Psi w - z0)))
    have hRTermA : ∀ g0 g1 : ℕ, AnalyticOnNhd ℂ (RTerm g0 g1) W0 := fun g0 g1 w hw =>
      (((((hχA 0 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g0).mul
        (((hχA 1 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g1)).mul
        ((((hlamA w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_snd).sub analyticAt_const |>.pow (N + 1 - g0 - g1))).mul
        (hRemTermA g0 g1 w hw)
    change g1ModIterQ β (g1ModIterT a (fun w => ∑ g0 ∈ Finset.range (N + 2), ∑ g1 ∈ Finset.range (N + 2 - g0), RTerm g0 g1 w)) qt = 0
    rw [hModQT_sum (Finset.range (N + 2)) (fun g0 w => ∑ g1 ∈ Finset.range (N + 2 - g0), RTerm g0 g1 w)
      (fun g0 _ w hw => Finset.analyticAt_fun_sum _ fun g1 _ => hRTermA g0 g1 w hw)]
    refine Finset.sum_eq_zero fun g0 hg0 => ?_
    rw [hModQT_sum (Finset.range (N + 2 - g0)) (RTerm g0) (fun g1 _ => hRTermA g0 g1)]
    refine Finset.sum_eq_zero fun g1 hg1 => ?_
    have hlt : β 0 + β 1 + a < g0 + g1 + (N + 1 - g0 - g1) := by
      have := Finset.mem_range.mp hg0; have := Finset.mem_range.mp hg1; omega
    exact sg2ModIterQT_vanish_of_prod hW0 hqtW0 hlt
      (fun w hw => ((hχA 0 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const)
      (fun w hw => ((hχA 1 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const)
      (fun w hw => (((hlamA w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_snd).sub analyticAt_const)
      (sub_self _) (sub_self _) (sub_self _) (hRemTermA g0 g1)
  rw [hRemZero, add_zero]
  -- Evaluate g1ModIterQ β (g1ModIterT a Ppoly) qt by linearity
  have hBaseA : ∀ g0 g1 gT : ℕ, AnalyticOnNhd ℂ (fun w : G1ModPt =>
      J w.1 * (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
        (lam w.1 * w.2 - lam qt.1 * qt.2) ^ gT) W0 := fun g0 g1 gT w hw =>
    (((((hJA w.1 hw.1.1).comp analyticAt_fst).mul
      (((hχA 0 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g0)).mul
      (((hχA 1 w.1 hw.1.1).comp analyticAt_fst).sub analyticAt_const |>.pow g1)).mul
      ((((hlamA w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_snd).sub analyticAt_const |>.pow gT))
  let PTerm : ℕ → ℕ → ℕ → G1ModPt → ℂ := fun g0 g1 gT w =>
    (((g0.factorial * g1.factorial * gT.factorial : ℂ))⁻¹ *
      g1ModIterQ ![g0, g1] (g1ModIterT gT f) z0) *
    (J w.1 * (χ w.1 0 - χ qt.1 0) ^ g0 * (χ w.1 1 - χ qt.1 1) ^ g1 *
      (lam w.1 * w.2 - lam qt.1 * qt.2) ^ gT)
  have hTermA : ∀ g0 g1 gT : ℕ, AnalyticOnNhd ℂ (PTerm g0 g1 gT) W0 :=
    fun g0 g1 gT w hw => analyticAt_const.mul (hBaseA g0 g1 gT w hw)
  have hPpoly_eq : g1ModIterQ β (g1ModIterT a Ppoly) qt =
      g1ModIterQ β (g1ModIterT a (fun w => ∑ g0 ∈ Finset.range (N + 1),
        ∑ g1 ∈ Finset.range (N + 1 - g0), ∑ gT ∈ Finset.range (N + 1 - g0 - g1), PTerm g0 g1 gT w)) qt := rfl
  rw [hPpoly_eq]
  refine (hModQT_sum (Finset.range (N + 1))
    (fun g0 w => ∑ g1 ∈ Finset.range (N + 1 - g0), ∑ gT ∈ Finset.range (N + 1 - g0 - g1), PTerm g0 g1 gT w)
    (fun g0 _ w hw => Finset.analyticAt_fun_sum _ fun g1 _ => Finset.analyticAt_fun_sum _ fun gT _ => hTermA g0 g1 gT w hw)).trans ?_
  refine Finset.sum_congr rfl fun g0 _ => ?_
  refine (hModQT_sum (Finset.range (N + 1 - g0))
    (fun g1 w => ∑ gT ∈ Finset.range (N + 1 - g0 - g1), PTerm g0 g1 gT w)
    (fun g1 _ w hw => Finset.analyticAt_fun_sum _ fun gT _ => hTermA g0 g1 gT w hw)).trans ?_
  refine Finset.sum_congr rfl fun g1 _ => ?_
  refine (hModQT_sum (Finset.range (N + 1 - g0 - g1))
    (PTerm g0 g1)
    (fun gT _ w hw => hTermA g0 g1 gT w hw)).trans ?_
  refine Finset.sum_congr rfl fun gT _ => ?_
  refine (hModQT_smul _ _ (hBaseA g0 g1 gT)).trans ?_
  unfold g2ConjDerivCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z0, Psi]
  ring


private lemma sg2Multinomial_le_three_pow (a b c : ℕ) :
    (a + b + c).factorial ≤ 3 ^ (a + b + c) * (a.factorial * b.factorial * c.factorial) := by
  suffices h : ∀ n a b c : ℕ, a + b + c = n →
      n.factorial ≤ 3 ^ n * (a.factorial * b.factorial * c.factorial) from h (a + b + c) a b c rfl
  intro n
  induction n with
  | zero => intro a b c h; have ha : a = 0 := by omega
            have hb : b = 0 := by omega
            have hc : c = 0 := by omega
            subst ha hb hc; simp
  | succ n ih =>
    intro a b c hsum
    have ha : a * n.factorial ≤ 3 ^ n * (a.factorial * b.factorial * c.factorial) := by
      cases a with
      | zero => simp
      | succ a' =>
        have h1 := ih a' b c (by omega)
        calc (a' + 1) * n.factorial
            ≤ (a' + 1) * (3 ^ n * (a'.factorial * b.factorial * c.factorial)) :=
              Nat.mul_le_mul_left _ h1
          _ = 3 ^ n * ((a' + 1).factorial * b.factorial * c.factorial) := by
              rw [Nat.factorial_succ]; ring
    have hb : b * n.factorial ≤ 3 ^ n * (a.factorial * b.factorial * c.factorial) := by
      cases b with
      | zero => simp
      | succ b' =>
        have h1 := ih a b' c (by omega)
        calc (b' + 1) * n.factorial
            ≤ (b' + 1) * (3 ^ n * (a.factorial * b'.factorial * c.factorial)) :=
              Nat.mul_le_mul_left _ h1
          _ = 3 ^ n * (a.factorial * (b' + 1).factorial * c.factorial) := by
              rw [Nat.factorial_succ]; ring
    have hc : c * n.factorial ≤ 3 ^ n * (a.factorial * b.factorial * c.factorial) := by
      cases c with
      | zero => simp
      | succ c' =>
        have h1 := ih a b c' (by omega)
        calc (c' + 1) * n.factorial
            ≤ (c' + 1) * (3 ^ n * (a.factorial * b.factorial * c'.factorial)) :=
              Nat.mul_le_mul_left _ h1
          _ = 3 ^ n * (a.factorial * b.factorial * (c' + 1).factorial) := by
              rw [Nat.factorial_succ]; ring
    rw [Nat.factorial_succ, pow_succ, ← hsum]
    linarith


private lemma sg2Cauchy_1D_mod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : E} {r M : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (x + z • v)‖ ≤ M) :
    ‖(sg2DirD v)^[n] f x‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hx : x ∈ U := by simpa using hsub 0 (Metric.mem_closedBall_self hr.le)
  rw [sg2DirD_iter_eq_iteratedDeriv v n hU hf hx]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => x + w • v) v z := by
      let M0 : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => x + M0 w) (M0 1) z :=
        ((M0.hasFDerivAt (x := z)).const_add x).hasDerivAt
      have hMeq : (fun w : ℂ => x + M0 w) = fun w : ℂ => x + w • v := funext fun w => by simp [M0]
      have hM1 : M0 1 = v := by simp [M0]
      rwa [hMeq, hM1] at hM
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (x + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound


private lemma sg2Cauchy3D_modPt {W : Set G1ModPt} (hW : IsOpen W)
    {F : G1ModPt → ℂ} (hFA : AnalyticOnNhd ℂ F W)
    {qt : G1ModPt} {r0 M : ℝ} (hr0 : 0 < r0) (_hM : 0 ≤ M)
    (hsub : Metric.closedBall qt.1 r0 ×ˢ Metric.closedBall qt.2 r0 ⊆ W)
    (hbd : ∀ w ∈ Metric.closedBall qt.1 r0 ×ˢ Metric.closedBall qt.2 r0, ‖F w‖ ≤ M)
    (b0 b1 a : ℕ) :
    ‖g1ModIterQ ![b0, b1] (g1ModIterT a F) qt‖ ≤
      M * ((b0.factorial * b1.factorial * a.factorial : ℕ) : ℝ) / r0 ^ (b0 + b1 + a) := by
  have h1 : ∀ q ∈ Metric.closedBall qt.1 r0,
      ‖(sg2DirD sg2DirT)^[a] F (q, qt.2)‖ ≤ M * (a.factorial : ℝ) / r0 ^ a := by
    intro q hq
    refine sg2Cauchy_1D_mod sg2DirT a hW hFA hr0 (fun w hw => hsub ⟨?_, ?_⟩) (fun w hw => hbd _ ⟨?_, ?_⟩)
    · simpa [sg2DirT] using hq
    · simpa [sg2DirT, Metric.mem_closedBall, dist_eq_norm] using hw
    · simpa [sg2DirT] using hq
    · simpa [sg2DirT, Metric.mem_closedBall, dist_eq_norm] using hw
  have h2 : ∀ q1 ∈ Metric.closedBall (qt.1 1) r0,
      ‖(sg2DirD (sg2DirQ 0))^[b0] ((sg2DirD sg2DirT)^[a] F) (![qt.1 0, q1], qt.2)‖ ≤
        (M * (a.factorial : ℝ) / r0 ^ a) * (b0.factorial : ℝ) / r0 ^ b0 := by
    intro q1 hq1
    have hpt0 : ∀ w : ℂ, (![qt.1 0, q1], qt.2) + w • sg2DirQ 0 = (![qt.1 0 + w, q1], qt.2) := fun w => by
      refine Prod.ext (funext fun j => ?_) (by simp [sg2DirQ])
      change (![qt.1 0, q1] : G1Q) j + w • (Pi.single 0 (1 : ℂ) : G1Q) j = (![qt.1 0 + w, q1] : G1Q) j
      rcases sg2Fin2_cases j with rfl | rfl <;> simp
    have hq_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) r0,
        (![qt.1 0 + w, q1] : G1Q) ∈ Metric.closedBall qt.1 r0 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_pi_le_iff hr0.le]
      intro j; rcases sg2Fin2_cases j with rfl | rfl
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      · simpa [Metric.mem_closedBall] using hq1
    refine sg2Cauchy_1D_mod (sg2DirQ 0) b0 hW (sg2DirD_iter_analyticOnNhd sg2DirT a hFA) hr0
      (fun w hw => by rw [hpt0 w]; exact hsub ⟨hq_mem w hw, Metric.mem_closedBall_self hr0.le⟩)
      (fun w hw => by rw [hpt0 w]; exact h1 _ (hq_mem w hw))
  have h3 : ‖(sg2DirD (sg2DirQ 1))^[b1] ((sg2DirD (sg2DirQ 0))^[b0] ((sg2DirD sg2DirT)^[a] F)) qt‖ ≤
      ((M * (a.factorial : ℝ) / r0 ^ a) * (b0.factorial : ℝ) / r0 ^ b0) * (b1.factorial : ℝ) / r0 ^ b1 := by
    have hpt_eq : ∀ w : ℂ, qt + w • sg2DirQ 1 = (![qt.1 0, qt.1 1 + w], qt.2) := fun w => by
      ext j; · rcases sg2Fin2_cases j with rfl | rfl <;> simp [sg2DirQ]
      · simp [sg2DirQ]
    refine sg2Cauchy_1D_mod (sg2DirQ 1) b1 hW
      (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) b0 (sg2DirD_iter_analyticOnNhd sg2DirT a hFA)) hr0
      (fun w hw => hsub ⟨by
        rw [hpt_eq w, Metric.mem_closedBall, dist_pi_le_iff hr0.le]
        intro j; rcases sg2Fin2_cases j with rfl | rfl
        · simp [hr0.le]
        · simpa [Metric.mem_closedBall, dist_eq_norm] using hw,
        by rw [hpt_eq w]; exact Metric.mem_closedBall_self hr0.le⟩)
      (fun w hw => by
        rw [hpt_eq w]
        exact h2 (qt.1 1 + w) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
  change ‖(sg2DirD (sg2DirQ 1))^[b1] ((sg2DirD (sg2DirQ 0))^[b0] ((sg2DirD sg2DirT)^[a] F)) qt‖ ≤ _
  refine h3.trans (le_of_eq ?_)
  push_cast
  have hpow : r0 ^ (b0 + b1 + a) = r0 ^ a * r0 ^ b0 * r0 ^ b1 := by rw [pow_add, pow_add]; ring
  rw [hpow]; field_simp [hr0.ne']


private lemma sg2Part2_conjBound :
    ∀ (V1 : Set G1Q) (χ : G1Q → G1Q) (lam J : G1Q → ℂ) (qt : G1ModPt)
      (r0 M_J M_Psi : ℝ),
      IsOpen V1 → 0 < r0 → 0 ≤ M_J → 0 ≤ M_Psi →
      (∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ q i) V1) →
      AnalyticOnNhd ℂ lam V1 → AnalyticOnNhd ℂ J V1 →
      Metric.closedBall qt.1 r0 ⊆ V1 →
      (∀ w ∈ Metric.closedBall qt.1 r0 ×ˢ Metric.closedBall qt.2 r0,
        ‖J w.1‖ ≤ M_J ∧
        ‖χ w.1 0 - χ qt.1 0‖ ≤ M_Psi ∧
        ‖χ w.1 1 - χ qt.1 1‖ ≤ M_Psi ∧
        ‖lam w.1 * w.2 - lam qt.1 * qt.2‖ ≤ M_Psi) →
      ∀ (β γQ : Fin 2 → ℕ) (a γT : ℕ),
        γQ 0 + γQ 1 + γT ≤ β 0 + β 1 + a →
        let j : ℕ := β 0 + β 1 + a
        let i : ℕ := γQ 0 + γQ 1 + γT
        ‖g2ConjDerivCoeff χ lam J β a γQ γT qt‖ ≤
          M_J * ((max 1 (3 * M_Psi)) / r0) ^ j * ((j.factorial : ℝ) / (i.factorial : ℝ)) := by
  intro V1 χ lam J qt r0 M_J M_Psi hV1 hr0 hMJ hMPsi hχA hlamA hJA hcb hbd β γQ a γT hij j i
  let W : Set G1ModPt := V1 ×ˢ Set.univ
  have hW : IsOpen W := hV1.prod isOpen_univ
  let F : G1ModPt → ℂ := fun w =>
    J w.1 * (χ w.1 0 - χ qt.1 0) ^ (γQ 0) * (χ w.1 1 - χ qt.1 1) ^ (γQ 1) *
      (lam w.1 * w.2 - lam qt.1 * qt.2) ^ γT
  have hFA : AnalyticOnNhd ℂ F W := fun w hw =>
    (((((hJA w.1 hw.1).comp analyticAt_fst).mul
      (((hχA 0 w.1 hw.1).comp analyticAt_fst).sub analyticAt_const |>.pow (γQ 0))).mul
      (((hχA 1 w.1 hw.1).comp analyticAt_fst).sub analyticAt_const |>.pow (γQ 1))).mul
      ((((hlamA w.1 hw.1).comp analyticAt_fst).mul analyticAt_snd).sub analyticAt_const |>.pow γT))
  have hsub : Metric.closedBall qt.1 r0 ×ˢ Metric.closedBall qt.2 r0 ⊆ W :=
    fun w hw => ⟨hcb hw.1, trivial⟩
  have hFbd : ∀ w ∈ Metric.closedBall qt.1 r0 ×ˢ Metric.closedBall qt.2 r0,
      ‖F w‖ ≤ M_J * M_Psi ^ i := by
    intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hpow : M_J * M_Psi ^ (γQ 0) * M_Psi ^ (γQ 1) * M_Psi ^ γT = M_J * M_Psi ^ i := by
      dsimp only [i]; rw [pow_add, pow_add]; ring
    rw [← hpow]
    gcongr
  have hβeq : ![β 0, β 1] = β := by ext k; rcases sg2Fin2_cases k with rfl | rfl <;> rfl
  have hcauchy := sg2Cauchy3D_modPt hW hFA hr0 (by positivity) hsub hFbd (β 0) (β 1) a
  rw [hβeq] at hcauchy
  push_cast at hcauchy
  change ‖g1ModIterQ β (g1ModIterT a F) qt‖ ≤
    M_J * M_Psi ^ i * (((β 0).factorial : ℝ) * ((β 1).factorial : ℝ) * (a.factorial : ℝ)) / r0 ^ j at hcauchy
  unfold g2ConjDerivCoeff
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  have hfact_j : ((β 0).factorial * (β 1).factorial * a.factorial : ℝ) ≤ (j.factorial : ℝ) := by
    have hnat : (β 0).factorial * (β 1).factorial * a.factorial ≤ (β 0 + β 1 + a).factorial :=
      le_trans (Nat.mul_le_mul_right _ (sg2Fact_mul_le _ _)) (sg2Fact_mul_le _ _)
    exact_mod_cast hnat
  have hfact_i : ((i.factorial : ℝ)) ≤ (3 : ℝ) ^ i * ((γQ 0).factorial * (γQ 1).factorial * γT.factorial : ℝ) := by
    exact_mod_cast sg2Multinomial_le_three_pow (γQ 0) (γQ 1) γT
  have hinv_le : (((γQ 0).factorial * (γQ 1).factorial * γT.factorial : ℝ))⁻¹ ≤
      (3 : ℝ) ^ i / (i.factorial : ℝ) := by
    have hpos1 : (0 : ℝ) < ((γQ 0).factorial * (γQ 1).factorial * γT.factorial : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (i.factorial : ℝ) := by positivity
    rw [inv_le_iff_one_le_mul₀ hpos1, div_mul_eq_mul_div, le_div_iff₀ hpos2, one_mul]
    exact hfact_i
  have h3pow : (3 : ℝ) ^ i * M_Psi ^ i ≤ (max 1 (3 * M_Psi)) ^ j := by
    rw [← mul_pow]
    calc (3 * M_Psi) ^ i ≤ (max 1 (3 * M_Psi)) ^ i :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) i
      _ ≤ (max 1 (3 * M_Psi)) ^ j := pow_le_pow_right₀ (le_max_left _ _) hij
  calc (((γQ 0).factorial * (γQ 1).factorial * γT.factorial : ℝ))⁻¹ *
        ‖g1ModIterQ β (g1ModIterT a F) qt‖
      ≤ ((3 : ℝ) ^ i / (i.factorial : ℝ)) *
        (M_J * M_Psi ^ i * ((β 0).factorial * (β 1).factorial * a.factorial : ℝ) / r0 ^ j) := by
        exact mul_le_mul hinv_le hcauchy (norm_nonneg _) (by positivity)
    _ ≤ ((3 : ℝ) ^ i / (i.factorial : ℝ)) *
        (M_J * M_Psi ^ i * (j.factorial : ℝ) / r0 ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hfact_j (by positivity)
    _ = M_J * ((3 : ℝ) ^ i * M_Psi ^ i) / r0 ^ j * ((j.factorial : ℝ) / (i.factorial : ℝ)) := by ring
    _ ≤ M_J * (max 1 (3 * M_Psi)) ^ j / r0 ^ j * ((j.factorial : ℝ) / (i.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left h3pow hMJ
    _ = M_J * ((max 1 (3 * M_Psi)) / r0) ^ j * ((j.factorial : ℝ) / (i.factorial : ℝ)) := by
        rw [div_pow]; ring


/-- Constructive Stage-2a proof of `T_g_2a_leading_and_conj_v1`. -/
theorem S_g_2a_leading_and_conj_v1_v1
    (hG1 : T_g_1_local_model_v1)
    (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv) :
    T_g_2a_leading_and_conj_v1 :=
  ⟨sg2Part1 hG1,
    sg2Part2_fact1,
    sg2Part2_fact2,
    sg2Part2_taylorConj hOsgood hIntFDeriv,
    sg2Part2_conjBound⟩

end ProjectiveTwistorEinsteinGerms.Cards
