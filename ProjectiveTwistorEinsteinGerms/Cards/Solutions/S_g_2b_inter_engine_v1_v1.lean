module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2a_leading_and_conj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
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
# Proof of Stage-2b of Appendix G.2 (`S_g_2b_inter_engine_v1_v1`)

Constructive Stage-2b proof of `T_g_2b_inter_engine_v1` (generic `g2InteractionPrefix` /
`g2InteractionEvol` stability, Volterra recurrence, locality, joint holomorphy, `t`-homogeneity,
and uniform Nagumo-Cauchy Gevrey-1 factorial estimates).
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


private lemma sg2DirD_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (s : Finset ι) (F : ι → E → ℂ) {x : E}
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) x) :
    sg2DirD v (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, sg2DirD v (F i) x := by
  simp [sg2DirD, fderiv_fun_sum hF]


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


private lemma sg2AnalyticAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => w ^ k) z := by
  cases k with
  | ofNat n =>
    have heq : (fun w : ℂ => w ^ (Int.ofNat n)) = fun w => w ^ n := funext fun w => zpow_natCast w n
    rw [heq]; exact analyticAt_id.pow n
  | negSucc n =>
    have heq : (fun w : ℂ => w ^ Int.negSucc n) = fun w => (w ^ (n + 1))⁻¹ :=
      funext fun w => zpow_negSucc w n
    rw [heq]
    exact (analyticAt_id.pow (n + 1)).inv (pow_ne_zero (n + 1) hz)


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

private lemma sg2ContinuousAt_finset_sum {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (F : ι → X → ℂ) {x : X} (hF : ∀ i ∈ s, ContinuousAt (F i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, F i y) x := by
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have hfn : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y :=
      funext fun y => Finset.sum_insert ha
    rw [hfn]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma sg2Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hpos : 1 ≤ Nat.choose (a + b) a := Nat.choose_pos (Nat.le_add_right a b)
  calc a.factorial * b.factorial
      = 1 * (a.factorial * b.factorial) := by ring
    _ ≤ Nat.choose (a + b) a * (a.factorial * b.factorial) :=
        Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by
        simpa [Nat.add_sub_cancel_left, mul_assoc] using h1


private lemma sg2ClosedBall_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (x : E) (y : F) (r : ℝ) :
    Metric.closedBall (x, y) r = Metric.closedBall x r ×ˢ Metric.closedBall y r := by
  ext ⟨a, b⟩
  simp [Metric.mem_closedBall, Prod.dist_eq]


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


private lemma sg2Nagumo_step_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (hv : ‖v‖ = 1) {W : Set E} (_hW : IsOpen W) {K : Set E}
    {δ : ℝ} (_hδ : 0 < δ)
    (hKsub : ∀ x ∈ K, ∀ y : E, ‖y - x‖ ≤ δ → y ∈ W)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f W)
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hbound : ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : E, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖f y‖ ≤ C * (δ - ρ) ^ (-(p : ℤ))) :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : E, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖sg2DirD v f y‖ ≤ (2 * Real.exp 1) * C * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  intro ρ hρ0 hρlt y ⟨x, hxK, hyx⟩
  have hδρ : 0 < δ - ρ := sub_pos.mpr hρlt
  let ε : ℝ := (δ - ρ) / ((p + 2 : ℕ) : ℝ)
  have hp2pos : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by positivity
  have hεpos : 0 < ε := div_pos hδρ hp2pos
  have hρε : ρ + ε < δ := by
    have : ε < δ - ρ := by
      dsimp only [ε]
      rw [div_lt_iff₀ hp2pos]
      have h1 : (1 : ℝ) < ((p + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos p)
      nlinarith
    linarith
  have hδρε : δ - (ρ + ε) = (δ - ρ) * (((p + 1 : ℕ) : ℝ) / ((p + 2 : ℕ) : ℝ)) := by
    dsimp only [ε]
    have hne : ((p + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hp2pos
    push_cast
    field_simp [hne]
    ring
  let g : ℂ → ℂ := fun w => f (y + w • v)
  have hg_diff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ε) := by
    have hsub : Metric.closedBall (0 : ℂ) ε ⊆ {w : ℂ | y + w • v ∈ W} := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      refine hKsub x hxK (y + w • v) ?_
      calc ‖y + w • v - x‖ = ‖(y - x) + w • v‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ ρ + ε := by rw [hv, mul_one]; linarith
        _ ≤ δ := le_of_lt hρε
    have hdiff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ε) := by
      intro w hw
      have hlin : DifferentiableAt ℂ (fun z : ℂ => y + z • v) w :=
        (differentiableAt_const y).add (differentiableAt_id.smul_const v)
      exact ((hf _ (hsub hw)).differentiableAt.comp w hlin).differentiableWithinAt
    exact hdiff.diffContOnCl_ball subset_rfl
  have hM : ∀ w ∈ Metric.sphere (0 : ℂ) ε, ‖g w‖ ≤ C * (δ - (ρ + ε)) ^ (-(p : ℤ)) := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    refine hbound (ρ + ε) (by linarith) hρε (y + w • v) ⟨x, hxK, ?_⟩
    calc ‖y + w • v - x‖ = ‖(y - x) + w • v‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖w • v‖ := norm_add_le _ _
      _ = ‖y - x‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
      _ ≤ ρ + ε := by rw [hv, mul_one, hw]; linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hεpos hg_diff hM
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hcauchy
  have hyW : y ∈ W := hKsub x hxK y (le_trans hyx (le_of_lt hρlt))
  rw [sg2DirD_eq_deriv v (hf y hyW).differentiableAt]
  have hratio : (((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ p ≤ Real.exp 1 := by
    have hp1pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) = 1 + 1 / ((p + 1 : ℕ) : ℝ) := by
      have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hp1pos
      push_cast; field_simp [hne]; ring
    rw [hstep]
    calc (1 + 1 / ((p + 1 : ℕ) : ℝ)) ^ p
        ≤ (Real.exp (1 / ((p + 1 : ℕ) : ℝ))) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p + 1 : ℕ) : ℝ))]) p
      _ = Real.exp ((p : ℝ) * (1 / ((p + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ p).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hp1pos]
          exact_mod_cast Nat.le_succ p
  have hfactor : ε⁻¹ * (δ - (ρ + ε)) ^ (-(p : ℤ)) ≤
      (2 * Real.exp 1) * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    have hδρε_pos : 0 < δ - (ρ + ε) := sub_pos.mpr hρε
    have hp1pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hεinv : ε⁻¹ = ((p + 2 : ℕ) : ℝ) * (δ - ρ)⁻¹ := by
      dsimp only [ε]; rw [inv_div, div_eq_mul_inv]
    rw [hεinv, hδρε, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow, div_pow, mul_inv, inv_div]
    have hp2le : ((p + 2 : ℕ) : ℝ) ≤ 2 * ((p + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hpow_succ : ((δ - ρ) ^ (p + 1))⁻¹ = (δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [hpow_succ]
    have hnonneg : 0 ≤ (δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹ := by positivity
    calc ((p + 2 : ℕ) : ℝ) * (δ - ρ)⁻¹ * (((δ - ρ) ^ p)⁻¹ * (((p + 2 : ℕ) : ℝ) ^ p / ((p + 1 : ℕ) : ℝ) ^ p))
        = ((p + 2 : ℕ) : ℝ) * ((((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ p) *
            ((δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹) := by rw [div_pow]; ring
      _ ≤ (2 * ((p + 1 : ℕ) : ℝ)) * Real.exp 1 * ((δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ hnonneg
          exact mul_le_mul hp2le hratio (by positivity) (by positivity)
      _ = (2 * Real.exp 1) * ((p + 1 : ℕ) : ℝ) * ((δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹) := by ring
  calc ‖deriv g 0‖
      ≤ C * (δ - (ρ + ε)) ^ (-(p : ℤ)) / ε := hcauchy
    _ = C * (ε⁻¹ * (δ - (ρ + ε)) ^ (-(p : ℤ))) := by rw [div_eq_mul_inv]; ring
    _ ≤ C * ((2 * Real.exp 1) * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left hfactor hC
    _ = (2 * Real.exp 1) * C * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ)) := by ring


private lemma sg2DirQ_norm (i : Fin 2) : ‖sg2DirQ i‖ = 1 := by
  simp only [sg2DirQ, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  rw [Pi.norm_single, norm_one]


private lemma sg2DirT_norm : ‖sg2DirT‖ = 1 := by
  simp [sg2DirT, Prod.norm_def]


private lemma sg2Nagumo_iter_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (hv : ‖v‖ = 1) (k : ℕ) {W : Set E} (hW : IsOpen W) {K : Set E}
    {δ : ℝ} (hδ : 0 < δ)
    (hKsub : ∀ x ∈ K, ∀ y : E, ‖y - x‖ ≤ δ → y ∈ W)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f W)
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hbound : ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : E, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖f y‖ ≤ C * (δ - ρ) ^ (-(p : ℤ))) :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : E, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖(sg2DirD v)^[k] f y‖ ≤
        (2 * Real.exp 1) ^ k * C * (((p + k).factorial : ℝ) / (p.factorial : ℝ)) *
          (δ - ρ) ^ (-((p + k : ℕ) : ℤ)) := by
  induction k with
  | zero =>
    intro ρ hρ0 hρlt y hy
    have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    simpa [div_self hpf] using hbound ρ hρ0 hρlt y hy
  | succ k ih =>
    intro ρ hρ0 hρlt y hy
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ (2 * Real.exp 1) ^ k * C * (((p + k).factorial : ℝ) / (p.factorial : ℝ)) := by
      positivity
    have hstep := sg2Nagumo_step_dir v hv hW hδ hKsub (sg2DirD_iter_analyticOnNhd v k hf)
      hC' (p := p + k) ih ρ hρ0 hρlt y hy
    have hfact : (((p + k).factorial : ℝ) / (p.factorial : ℝ)) * ((p + k + 1 : ℕ) : ℝ) =
        (((p + (k + 1)).factorial : ℝ) / (p.factorial : ℝ)) := by
      have h1 : p + (k + 1) = (p + k) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.cast_mul]
      ring
    calc ‖sg2DirD v ((sg2DirD v)^[k] f) y‖
        ≤ (2 * Real.exp 1) * ((2 * Real.exp 1) ^ k * C * (((p + k).factorial : ℝ) / (p.factorial : ℝ))) *
            ((p + k + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + k + 1 : ℕ) : ℤ)) := hstep
      _ = (2 * Real.exp 1) ^ (k + 1) * C *
            ((((p + k).factorial : ℝ) / (p.factorial : ℝ)) * ((p + k + 1 : ℕ) : ℝ)) *
            (δ - ρ) ^ (-((p + (k + 1) : ℕ) : ℤ)) := by rw [pow_succ', Nat.add_assoc]; ring
      _ = (2 * Real.exp 1) ^ (k + 1) * C * (((p + (k + 1)).factorial : ℝ) / (p.factorial : ℝ)) *
            (δ - ρ) ^ (-((p + (k + 1) : ℕ) : ℤ)) := by rw [hfact]


private lemma sg2Nagumo_iterQT {W : Set G1ModPt} (hW : IsOpen W) {K : Set G1ModPt}
    {δ : ℝ} (hδ : 0 < δ)
    (hKsub : ∀ x ∈ K, ∀ y : G1ModPt, ‖y - x‖ ≤ δ → y ∈ W)
    {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W)
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hbound : ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : G1ModPt, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖f y‖ ≤ C * (δ - ρ) ^ (-(p : ℤ)))
    (g0 g1 gT : ℕ) :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : G1ModPt, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖g1ModIterQ ![g0, g1] (g1ModIterT gT f) y‖ ≤
        (2 * Real.exp 1) ^ (g0 + g1 + gT) * C *
          (((p + (g0 + g1 + gT)).factorial : ℝ) / (p.factorial : ℝ)) *
          (δ - ρ) ^ (-((p + (g0 + g1 + gT) : ℕ) : ℤ)) := by
  have h1 := sg2Nagumo_iter_dir sg2DirT sg2DirT_norm gT hW hδ hKsub hf hC (p := p) hbound
  have hC1 : 0 ≤ (2 * Real.exp 1) ^ gT * C * (((p + gT).factorial : ℝ) / (p.factorial : ℝ)) := by
    positivity
  have h2 := sg2Nagumo_iter_dir (sg2DirQ 0) (sg2DirQ_norm 0) g0 hW hδ hKsub
    (sg2DirD_iter_analyticOnNhd sg2DirT gT hf) hC1 (p := p + gT) h1
  have hC2 : 0 ≤ (2 * Real.exp 1) ^ g0 *
      ((2 * Real.exp 1) ^ gT * C * (((p + gT).factorial : ℝ) / (p.factorial : ℝ))) *
      (((p + gT + g0).factorial : ℝ) / ((p + gT).factorial : ℝ)) := by positivity
  have h3 := sg2Nagumo_iter_dir (sg2DirQ 1) (sg2DirQ_norm 1) g1 hW hδ hKsub
    (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) g0 (sg2DirD_iter_analyticOnNhd sg2DirT gT hf))
    hC2 (p := p + gT + g0) h2
  intro ρ hρ0 hρlt y hy
  have hres := h3 ρ hρ0 hρlt y hy
  have hp1 : ((p + gT).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2 : ((p + gT + g0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq_idx : p + gT + g0 + g1 = p + (g0 + g1 + gT) := by omega
  have heq_pow : (2 * Real.exp 1) ^ g1 * ((2 * Real.exp 1) ^ g0 * (2 * Real.exp 1) ^ gT) =
      (2 * Real.exp 1) ^ (g0 + g1 + gT) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  unfold g1ModIterQ g1ModIterT
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq_idx] at hres
  refine le_trans hres (le_of_eq ?_)
  field_simp [hp1, hp2]
  rw [← heq_pow]
  ring


private lemma sg2CompactThick {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      IsCompact {y : E | ∃ x ∈ K, ‖y - x‖ ≤ δ} ∧
      {y : E | ∃ x ∈ K, ‖y - x‖ ≤ δ} ⊆ U := by
  have hcomp_of_pos : ∀ δ : ℝ, IsCompact {y : E | ∃ x ∈ K, ‖y - x‖ ≤ δ} := by
    intro δ
    have heq : {y : E | ∃ x ∈ K, ‖y - x‖ ≤ δ} =
        (fun p : E × E => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E) δ) := by
      ext y; constructor
      · rintro ⟨x, hx, hle⟩
        exact ⟨(x, y - x), ⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩,
          add_sub_cancel x y⟩
      · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
        exact ⟨x, hx, by simpa [Metric.mem_closedBall, dist_zero_right, add_sub_cancel_left] using hv⟩
    rw [heq]
    exact (hK.prod (isCompact_closedBall (0 : E) δ)).image continuous_add
  by_cases hKne : K.Nonempty
  · by_cases hUne : Uᶜ.Nonempty
    · have hcont : ContinuousOn (fun x : E => Metric.infDist x Uᶜ) K :=
        Metric.continuous_infDist_pt Uᶜ |>.continuousOn
      obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne hcont
      have hpos : 0 < Metric.infDist x0 Uᶜ := by
        have hne : Metric.infDist x0 Uᶜ ≠ 0 := by
          intro h0
          have hmem : x0 ∈ closure Uᶜ := (hU.isClosed_compl.closure_eq ▸
            ((Metric.mem_closure_iff_infDist_zero hUne).mpr h0))
          rw [hU.isClosed_compl.closure_eq] at hmem
          exact hmem (hKU hx0)
        exact lt_of_le_of_ne Metric.infDist_nonneg hne.symm
      refine ⟨min 1 (Metric.infDist x0 Uᶜ / 2), lt_min zero_lt_one (half_pos hpos),
        min_le_left _ _, hcomp_of_pos _, ?_⟩
      rintro y ⟨x, hx, hle⟩
      by_contra hyU
      have hdist : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
      have h1 : Metric.infDist x0 Uᶜ ≤ dist x y := (hmin hx).trans hdist
      have h2 : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
      have h3 : ‖y - x‖ ≤ Metric.infDist x0 Uᶜ / 2 := hle.trans (min_le_right _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUne
      refine ⟨1, zero_lt_one, le_rfl, hcomp_of_pos 1, ?_⟩
      rw [hUne]; exact Set.subset_univ _
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, le_rfl, hcomp_of_pos 1, ?_⟩
    rintro y ⟨x, hx, _⟩; rw [hKne] at hx; exact False.elim hx


private lemma sg2Cauchy_1D_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : E} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • v ∈ U)
    (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (x + z • v)‖ ≤ M) :
    ‖(sg2DirD v)^[n] f x‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hx : x ∈ U := by simpa using hsub 0 (Metric.mem_closedBall_self hr.le)
  rw [sg2DirD_iter_eq_iteratedDeriv v n hU hf hx]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (Metric.closedBall (0 : ℂ) r) := by
    intro z hz
    have hL : DifferentiableAt ℂ (fun w : ℂ => x + w • v) z :=
      (differentiableAt_const x).add (differentiableAt_id.smul_const v)
    exact ((hf _ (hsub z hz)).differentiableAt.comp z hL).differentiableWithinAt
  have hg_diff : DiffContOnCl ℂ (fun z : ℂ => f (x + z • v)) (Metric.ball (0 : ℂ) r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hg_diff
    (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hcb


private lemma sg2Cauchy_Phase3D {U : Set F1PhasePt} (hU : IsOpen U)
    {g : F1PhasePt → ℂ} (hg : AnalyticOnNhd ℂ g U)
    {x : F1PhasePt} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hsub : Metric.closedBall x.1 δ ×ˢ Metric.closedBall x.2 δ ⊆ U)
    (hbd : ∀ w ∈ Metric.closedBall x.1 δ ×ˢ Metric.closedBall x.2 δ, ‖g w‖ ≤ M)
    (h b0 b1 : ℕ) :
    ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] g))) x‖ ≤
      M * ((h.factorial * b0.factorial * b1.factorial : ℕ) : ℝ) / δ ^ (h + b0 + b1) := by
  have h_step1 : ∀ (z0 w1 : ℂ), ‖z0‖ ≤ δ → ‖w1‖ ≤ δ →
      ‖((sg2DirD (sg2DirP 2))^[b1] g) (x + z0 • sg2DirY 0 + w1 • sg2DirP 1)‖ ≤
        M * (b1.factorial : ℝ) / δ ^ b1 := by
    intro z0 w1 hz0 hw1
    refine sg2Cauchy_1D_dir (sg2DirP 2) b1 hU hg hδ hM ?_ ?_
    · intro w2 hw2
      have hw2' : ‖w2‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw2
      refine hsub ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0 + w1 • sg2DirP 1 + w2 • sg2DirP 2).1 - x.1 = z0 • Pi.single 0 1 := by
          ext j; simp [sg2DirY, sg2DirP]
        rw [hdiff, norm_smul, Pi.norm_single, norm_one, mul_one]; exact hz0
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0 + w1 • sg2DirP 1 + w2 • sg2DirP 2).2 - x.2 =
            w1 • Pi.single 1 1 + w2 • Pi.single 2 1 := by
          ext j; simp [sg2DirY, sg2DirP]; ring
        rw [hdiff, pi_norm_le_iff_of_nonneg hδ.le]
        intro j; fin_cases j <;> simp [hw1, hw2', hδ.le]
    · intro w2 hw2
      have hw2' : ‖w2‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw2
      refine hbd _ ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0 + w1 • sg2DirP 1 + w2 • sg2DirP 2).1 - x.1 = z0 • Pi.single 0 1 := by
          ext j; simp [sg2DirY, sg2DirP]
        rw [hdiff, norm_smul, Pi.norm_single, norm_one, mul_one]; exact hz0
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0 + w1 • sg2DirP 1 + w2 • sg2DirP 2).2 - x.2 =
            w1 • Pi.single 1 1 + w2 • Pi.single 2 1 := by
          ext j; simp [sg2DirY, sg2DirP]; ring
        rw [hdiff, pi_norm_le_iff_of_nonneg hδ.le]
        intro j; fin_cases j <;> simp [hw1, hw2', hδ.le]
  have h_step2 : ∀ (z0 : ℂ), ‖z0‖ ≤ δ →
      ‖((sg2DirD (sg2DirP 1))^[b0] ((sg2DirD (sg2DirP 2))^[b1] g)) (x + z0 • sg2DirY 0)‖ ≤
        (M * (b1.factorial : ℝ) / δ ^ b1) * (b0.factorial : ℝ) / δ ^ b0 := by
    intro z0 hz0
    refine sg2Cauchy_1D_dir (sg2DirP 1) b0 hU (sg2DirD_iter_analyticOnNhd (sg2DirP 2) b1 hg) hδ
      (by positivity) ?_ ?_
    · intro w1 hw1
      have hw1' : ‖w1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw1
      refine hsub ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0 + w1 • sg2DirP 1).1 - x.1 = z0 • Pi.single 0 1 := by
          ext j; simp [sg2DirY, sg2DirP]
        rw [hdiff, norm_smul, Pi.norm_single, norm_one, mul_one]; exact hz0
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0 + w1 • sg2DirP 1).2 - x.2 = w1 • Pi.single 1 1 := by
          ext j; simp [sg2DirY, sg2DirP]
        rw [hdiff, norm_smul, Pi.norm_single, norm_one, mul_one]; exact hw1'
    · intro w1 hw1
      exact h_step1 z0 w1 hz0 (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1)
  have h_step3 : ‖((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[b0] ((sg2DirD (sg2DirP 2))^[b1] g))) x‖ ≤
      ((M * (b1.factorial : ℝ) / δ ^ b1) * (b0.factorial : ℝ) / δ ^ b0) * (h.factorial : ℝ) / δ ^ h := by
    refine sg2Cauchy_1D_dir (sg2DirY 0) h hU
      (sg2DirD_iter_analyticOnNhd (sg2DirP 1) b0 (sg2DirD_iter_analyticOnNhd (sg2DirP 2) b1 hg)) hδ
      (by positivity) ?_ ?_
    · intro z0 hz0
      have hz0' : ‖z0‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz0
      refine hsub ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0).1 - x.1 = z0 • Pi.single 0 1 := by ext j; simp [sg2DirY]
        rw [hdiff, norm_smul, Pi.norm_single, norm_one, mul_one]; exact hz0'
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : (x + z0 • sg2DirY 0).2 - x.2 = 0 := by ext j; simp [sg2DirY]
        rw [hdiff, norm_zero]; exact hδ.le
    · intro z0 hz0
      exact h_step2 z0 (by simpa [Metric.mem_closedBall, dist_zero_right] using hz0)
  change ‖((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[b0] ((sg2DirD (sg2DirP 2))^[b1] g))) x‖ ≤ _
  refine h_step3.trans (le_of_eq ?_)
  push_cast
  have hpow : δ ^ (h + b0 + b1) = δ ^ h * δ ^ b0 * δ ^ b1 := by rw [pow_add, pow_add]
  rw [hpow]; field_simp [hδ.ne']


private lemma sg2DirD_param_analyticOnNhd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {Ω : Set (P × E)} (hΩ : IsOpen Ω) {F : P × E → ℂ} (hF : AnalyticOnNhd ℂ F Ω) :
    AnalyticOnNhd ℂ (fun px : P × E => sg2DirD v (fun y => F (px.1, y)) px.2) Ω := by
  have heq : Set.EqOn (fun px : P × E => sg2DirD v (fun y => F (px.1, y)) px.2)
      (sg2DirD ((0 : P), v) F) Ω := by
    intro px hpx
    have hL : HasFDerivAt (fun y : E => (px.1, y))
        ((0 : E →L[ℂ] P).prod (ContinuousLinearMap.id ℂ E)) px.2 :=
      (hasFDerivAt_const px.1 px.2).prodMk (hasFDerivAt_id px.2)
    have hcomp := (hF px hpx).differentiableAt.hasFDerivAt.comp px.2 hL
    have hfd := congrArg (fun L : E →L[ℂ] ℂ => L v) hcomp.fderiv
    simpa [sg2DirD, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hfd
  intro px hpx
  exact (sg2DirD_analyticOnNhd ((0 : P), v) hF px hpx).congr
    (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hpx) fun y hy => (heq hy).symm)


private lemma sg2DirD_param_iter_analyticOnNhd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {Ω : Set (P × E)} (hΩ : IsOpen Ω) {F : P × E → ℂ} (hF : AnalyticOnNhd ℂ F Ω) :
    AnalyticOnNhd ℂ (fun px : P × E => (sg2DirD v)^[k] (fun y => F (px.1, y)) px.2) Ω := by
  induction k generalizing F with
  | zero => simpa using hF
  | succ k ih =>
    have h1 := sg2DirD_param_analyticOnNhd v hΩ hF
    have h2 := ih h1
    intro px hpx
    have heq : (fun qx : P × E => (sg2DirD v)^[k + 1] (fun y => F (qx.1, y)) qx.2) =
        fun qx : P × E => (sg2DirD v)^[k] (fun y => sg2DirD v (fun z => F (qx.1, z)) y) qx.2 := by
      ext qx; rw [Function.iterate_succ_apply]
    rw [heq]; exact h2 px hpx


private def sg2ConjKernelCoeff (B : F1ZSym) (χ χInv : G1Q → G1Q) (lam J : G1Q → ℂ)
    (Δ g0 g1 gT : ℕ) (qt : G1ModPt) : ℂ :=
  let q1 := χInv qt.1
  let t1 := (lam q1)⁻¹ * qt.2
  let qt1 : G1ModPt := (q1, t1)
  (J q1)⁻¹ *
    ∑ l ∈ Finset.range (Δ + 2),
      ∑ h ∈ Finset.range (Δ + 2 - l),
        ∑ b0 ∈ Finset.range (Δ + 2 - l - h),
          let b1 : ℕ := Δ + 1 - l - h - b0
          let β : Fin 2 → ℕ := ![b0, b1]
          let s : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
          g1SymTaylorCoeff 1 B l h β q1 * (-1 : ℂ) ^ h *
            ∑ a ∈ Finset.range (h + 1),
              if g0 + g1 + gT ≤ b0 + b1 + a then
                (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
                  t1 ^ (s - (h : ℤ) + (a : ℤ)) *
                  g2ConjDerivCoeff χ lam J β a ![g0, g1] gT qt1
              else 0


private lemma sg2ConjHigherDrop_eq (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1)
    {W_dom V_B : Set G1Q} (hWdom : IsOpen W_dom) (hVB : IsOpen V_B)
    {B : F1ZSym} {χ χInv : G1Q → G1Q} {lam J : G1Q → ℂ}
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ q i) V_B)
    (hlamA : AnalyticOnNhd ℂ lam V_B) (hJA : AnalyticOnNhd ℂ J V_B)
    (hlam0 : ∀ q ∈ V_B, lam q ≠ 0)
    {g : G1ModPt → ℂ} (hg : AnalyticOnNhd ℂ g (g1ConeDom W_dom))
    {Δ : ℕ} {qt : G1ModPt} (hqt : qt ∈ g1ConeDom W_dom)
    (hq1 : χInv qt.1 ∈ V_B) (hinv : χ (χInv qt.1) = qt.1) :
    g2HalfFormPullInv χInv lam J (g2HigherDropOp B Δ (g2HalfFormPull χ lam J g)) qt =
      ∑ g0 ∈ Finset.range (Δ + 2),
        ∑ g1 ∈ Finset.range (Δ + 2 - g0),
          ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1),
            sg2ConjKernelCoeff B χ χInv lam J Δ g0 g1 gT qt *
              g1ModIterQ ![g0, g1] (g1ModIterT gT g) qt := by
  let q1 := χInv qt.1
  let t1 := (lam q1)⁻¹ * qt.2
  let qt1 : G1ModPt := (q1, t1)
  have hlam1 : lam q1 ≠ 0 := hlam0 q1 hq1
  have ht1 : t1 ≠ 0 := mul_ne_zero (inv_ne_zero hlam1) hqt.2
  have hΨ1 : (χ q1, lam q1 * t1) = qt := by
    ext
    · exact congrFun hinv _
    · dsimp only [t1]; field_simp [hlam1]
  -- Open domain V1 = {q ∈ V_B | χ q ∈ W_dom} containing q1
  let V1 : Set G1Q := {q ∈ V_B | χ q ∈ W_dom}
  have hχ_cont : ContinuousOn χ V_B := continuousOn_pi.mpr fun i => (hχA i).continuousOn
  have hV1 : IsOpen V1 := hχ_cont.isOpen_inter_preimage hVB hWdom
  have hq1V1 : q1 ∈ V1 := ⟨hq1, by rw [hinv]; exact hqt.1⟩
  have hqt1W1 : qt1 ∈ g1ConeDom V1 := ⟨hq1V1, ht1⟩
  have hW1open : IsOpen (g1ConeDom V1) := sg2ConeDom_isOpen hV1
  -- Half-form pullback U g is analytic on g1ConeDom V1
  have hUgA : AnalyticOnNhd ℂ (g2HalfFormPull χ lam J g) (g1ConeDom V1) := by
    intro w hw
    have hw_map : AnalyticAt ℂ (fun z : G1ModPt => (χ z.1, lam z.1 * z.2)) w :=
      (AnalyticAt.pi fun i => AnalyticAt.comp (g := fun q => χ q i) (f := Prod.fst)
        (hχA i w.1 hw.1.1) analyticAt_fst).prod
        ((AnalyticAt.comp (g := lam) (f := Prod.fst) (hlamA w.1 hw.1.1) analyticAt_fst).mul analyticAt_snd)
    have hmem : (χ w.1, lam w.1 * w.2) ∈ g1ConeDom W_dom :=
      ⟨hw.1.2, mul_ne_zero (hlam0 w.1 hw.1.1) hw.2⟩
    exact (AnalyticAt.comp (g := J) (f := Prod.fst) (hJA w.1 hw.1.1) analyticAt_fst).mul
      (AnalyticAt.comp (g := g) (f := fun z : G1ModPt => (χ z.1, lam z.1 * z.2)) (hg _ hmem) hw_map)
  -- Expand g2HigherDropOp via hG1.2.1.2.2.2.2 and sg2Part2_taylorConj!
  have hZexp := hG1.2.1.2.2.2.2
  have hterm : ∀ l ∈ Finset.range (Δ + 2), ∀ h ∈ Finset.range (Δ + 2 - l),
      ∀ b0 ∈ Finset.range (Δ + 2 - l - h),
        let b1 : ℕ := Δ + 1 - l - h - b0
        let β : Fin 2 → ℕ := ![b0, b1]
        let s : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
        (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g2HalfFormPull χ lam J g) x)) qt1 =
          (-1 : ℂ) ^ h *
            ∑ a ∈ Finset.range (h + 1),
              (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
                t1 ^ (s - (h : ℤ) + (a : ℤ)) *
                ∑ g0 ∈ Finset.range (Δ + 2),
                  ∑ g1 ∈ Finset.range (Δ + 2 - g0),
                    ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1),
                      (if g0 + g1 + gT ≤ b0 + b1 + a then
                        g2ConjDerivCoeff χ lam J β a ![g0, g1] gT qt1 *
                          g1ModIterQ ![g0, g1] (g1ModIterT gT g) qt
                      else 0) := by
    intro l hl h hh b0 hb0 b1 β s
    have hlle : l ≤ Δ + 1 := by have := Finset.mem_range.mp hl; omega
    have hhle : h ≤ Δ + 1 - l := by have := Finset.mem_range.mp hh; omega
    have hb0le : b0 ≤ Δ + 1 - l - h := by have := Finset.mem_range.mp hb0; omega
    have hQA : AnalyticOnNhd ℂ (g1ModIterQ β (g2HalfFormPull χ lam J g)) (g1ConeDom V1) :=
      sg2ModIterQT_analyticOnNhd β 0 hUgA
    rw [hZexp (g1ConeDom V1) _ h s hW1open (fun _ hx => hx.2) hQA qt1 hqt1W1]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hale : a ≤ h := by have := Finset.mem_range.mp ha; omega
    congr 1
    -- Commute g1ModIterT a past g1ModIterQ β on g1ConeDom V1!
    have hcomm : g1ModIterT a (g1ModIterQ β (g2HalfFormPull χ lam J g)) qt1 =
        g1ModIterQ β (g1ModIterT a (g2HalfFormPull χ lam J g)) qt1 := by
      unfold g1ModIterT g1ModIterQ
      simp only [sg2ModDt_eq, sg2ModDq_eq]
      rw [sg2DirD_iter_comm sg2DirT (sg2DirQ 1) a (β 1) hW1open
        (sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) hUgA) hqt1W1]
      exact sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW1open
        (sg2DirD_iter_comm sg2DirT (sg2DirQ 0) a (β 0) hW1open hUgA) hqt1W1
    rw [hcomm]
    have hconj := hG2a.2.2.2.1 V1 W_dom χ lam J g hV1 hWdom
      (fun i q hq => hχA i q hq.1) (fun q hq => hlamA q hq.1) (fun q hq => hJA q hq.1)
      (fun q hq => ⟨hq.2, hlam0 q hq.1⟩) hg β a qt1 hqt1W1
    rw [hconj, hΨ1]
    -- Extend the upper summation limit from b0 + b1 + a to Δ + 1 using the indicator!
    have hMle : β 0 + β 1 + a ≤ Δ + 1 := by simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    have hbe : β 0 + β 1 + a = b0 + b1 + a := by simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hbe]
    have hext3 : ∀ (N1 N2 : ℕ) (F : ℕ → ℕ → ℕ → ℂ), N1 ≤ N2 →
        (∑ g0 ∈ Finset.range (N1 + 1), ∑ g1 ∈ Finset.range (N1 + 1 - g0),
          ∑ gT ∈ Finset.range (N1 + 1 - g0 - g1), F g0 g1 gT) =
        ∑ g0 ∈ Finset.range (N2 + 1), ∑ g1 ∈ Finset.range (N2 + 1 - g0),
          ∑ gT ∈ Finset.range (N2 + 1 - g0 - g1),
            if g0 + g1 + gT ≤ N1 then F g0 g1 gT else 0 := by
      intro N1 N2 F hle
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))]
      · refine Finset.sum_congr rfl fun g0 hg0 => ?_
        have hg0le : g0 ≤ N1 := by have := Finset.mem_range.mp hg0; omega
        rw [← Finset.sum_subset (Finset.range_mono (by omega : N1 + 1 - g0 ≤ N2 + 1 - g0))]
        · refine Finset.sum_congr rfl fun g1 hg1 => ?_
          have hg1le : g1 ≤ N1 - g0 := by have := Finset.mem_range.mp hg1; omega
          rw [← Finset.sum_subset (Finset.range_mono (by omega : N1 + 1 - g0 - g1 ≤ N2 + 1 - g0 - g1))]
          · refine Finset.sum_congr rfl fun gT hgT => ?_
            have hgTle : gT ≤ N1 - g0 - g1 := by have := Finset.mem_range.mp hgT; omega
            have hcond : g0 + g1 + gT ≤ N1 := by omega
            simp [hcond]
          · intro gT hgT hnot
            have hgt : ¬ (g0 + g1 + gT ≤ N1) := by
              rw [Finset.mem_range] at hgT hnot; omega
            simp [hgt]
        · intro g1 hg1 hnot
          refine Finset.sum_eq_zero fun gT _ => ?_
          have hgt : ¬ (g0 + g1 + gT ≤ N1) := by
            rw [Finset.mem_range] at hg1 hnot; omega
          simp [hgt]
      · intro g0 hg0 hnot
        refine Finset.sum_eq_zero fun g1 _ => Finset.sum_eq_zero fun gT _ => ?_
        have hgt : ¬ (g0 + g1 + gT ≤ N1) := by
          rw [Finset.mem_range] at hg0 hnot; omega
        simp [hgt]
    exact hext3 (b0 + b1 + a) (Δ + 1)
      (fun g0 g1 gT => g2ConjDerivCoeff χ lam J β a ![g0, g1] gT qt1 *
        g1ModIterQ ![g0, g1] (g1ModIterT gT g) qt) (by omega)
  -- Now swap the finite sums to match sg2ConjKernelCoeff!
  unfold g2HalfFormPullInv g2HigherDropOp sg2ConjKernelCoeff
  dsimp only
  have hLHS_rew : (J q1)⁻¹ *
      (∑ l ∈ Finset.range (Δ + 2), ∑ h ∈ Finset.range (Δ + 2 - l),
        ∑ b0 ∈ Finset.range (Δ + 2 - l - h),
          g1SymTaylorCoeff 1 B l h ![b0, Δ + 1 - l - h - b0] q1 *
            (g1WeylZ^[h] (fun x => x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, Δ + 1 - l - h - b0] (g2HalfFormPull χ lam J g) x)) qt1) =
      ∑ g0 ∈ Finset.range (Δ + 2), ∑ g1 ∈ Finset.range (Δ + 2 - g0),
        ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1),
          ((J q1)⁻¹ *
            ∑ l ∈ Finset.range (Δ + 2), ∑ h ∈ Finset.range (Δ + 2 - l),
              ∑ b0 ∈ Finset.range (Δ + 2 - l - h),
                g1SymTaylorCoeff 1 B l h ![b0, Δ + 1 - l - h - b0] q1 * (-1 : ℂ) ^ h *
                  ∑ a ∈ Finset.range (h + 1),
                    if g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + a then
                      (Nat.choose h a : ℂ) *
                        g1FallingFact (((1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2)
                          (h - a) *
                        t1 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (a : ℤ)) *
                        g2ConjDerivCoeff χ lam J ![b0, Δ + 1 - l - h - b0] a ![g0, g1] gT qt1
                    else 0) *
          g1ModIterQ ![g0, g1] (g1ModIterT gT g) qt := by
    calc (J q1)⁻¹ *
          (∑ l ∈ Finset.range (Δ + 2), ∑ h ∈ Finset.range (Δ + 2 - l),
            ∑ b0 ∈ Finset.range (Δ + 2 - l - h),
              g1SymTaylorCoeff 1 B l h ![b0, Δ + 1 - l - h - b0] q1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, Δ + 1 - l - h - b0] (g2HalfFormPull χ lam J g) x)) qt1)
        = ∑ l ∈ Finset.range (Δ + 2), ∑ h ∈ Finset.range (Δ + 2 - l),
            ∑ b0 ∈ Finset.range (Δ + 2 - l - h), ∑ a ∈ Finset.range (h + 1),
              ∑ g0 ∈ Finset.range (Δ + 2), ∑ g1 ∈ Finset.range (Δ + 2 - g0),
                ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1),
                  (J q1)⁻¹ * (g1SymTaylorCoeff 1 B l h ![b0, Δ + 1 - l - h - b0] q1 * (-1 : ℂ) ^ h *
                    (if g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + a then
                      (Nat.choose h a : ℂ) *
                        g1FallingFact (((1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2)
                          (h - a) *
                        t1 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (a : ℤ)) *
                        g2ConjDerivCoeff χ lam J ![b0, Δ + 1 - l - h - b0] a ![g0, g1] gT qt1
                    else 0)) *
                  g1ModIterQ ![g0, g1] (g1ModIterT gT g) qt := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b0 hb0 => ?_
          rw [hterm l hl h hh b0 hb0]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun g0 _ =>
              Finset.sum_congr rfl fun g1 _ =>
                Finset.sum_congr rfl fun gT _ => ?_
          split_ifs <;> ring
      _ = ∑ g0 ∈ Finset.range (Δ + 2), ∑ g1 ∈ Finset.range (Δ + 2 - g0),
            ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1),
              ∑ l ∈ Finset.range (Δ + 2), ∑ h ∈ Finset.range (Δ + 2 - l),
                ∑ b0 ∈ Finset.range (Δ + 2 - l - h), ∑ a ∈ Finset.range (h + 1),
                  (J q1)⁻¹ * (g1SymTaylorCoeff 1 B l h ![b0, Δ + 1 - l - h - b0] q1 * (-1 : ℂ) ^ h *
                    (if g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + a then
                      (Nat.choose h a : ℂ) *
                        g1FallingFact (((1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2)
                          (h - a) *
                        t1 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (a : ℤ)) *
                        g2ConjDerivCoeff χ lam J ![b0, Δ + 1 - l - h - b0] a ![g0, g1] gT qt1
                    else 0)) *
                  g1ModIterQ ![g0, g1] (g1ModIterT gT g) qt := by
          -- Swap (g0, g1, gT) outside (l, h, b0, a) step by step
          have hswap : ∀ (s1 s2 : Finset ℕ) (F : ℕ → ℕ → ℂ),
              (∑ x ∈ s1, ∑ y ∈ s2, F x y) = ∑ y ∈ s2, ∑ x ∈ s1, F x y := fun _ _ _ => Finset.sum_comm
          simp_rw [hswap (Finset.range (_ + 1)) (Finset.range (Δ + 2))]
          simp_rw [hswap (Finset.range (Δ + 2 - _ - _)) (Finset.range (Δ + 2))]
          simp_rw [hswap (Finset.range (Δ + 2 - _)) (Finset.range (Δ + 2))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g0 _ => ?_
          simp_rw [hswap (Finset.range (_ + 1)) (Finset.range (Δ + 2 - g0))]
          simp_rw [hswap (Finset.range (Δ + 2 - _ - _)) (Finset.range (Δ + 2 - g0))]
          simp_rw [hswap (Finset.range (Δ + 2 - _)) (Finset.range (Δ + 2 - g0))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g1 _ => ?_
          simp_rw [hswap (Finset.range (_ + 1)) (Finset.range (Δ + 2 - g0 - g1))]
          simp_rw [hswap (Finset.range (Δ + 2 - _ - _)) (Finset.range (Δ + 2 - g0 - g1))]
          simp_rw [hswap (Finset.range (Δ + 2 - _)) (Finset.range (Δ + 2 - g0 - g1))]
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun g0 _ =>
            Finset.sum_congr rfl fun g1 _ =>
              Finset.sum_congr rfl fun gT _ => ?_
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact hLHS_rew


private lemma sg2ConjKernelCoeff_analyticOnNhd
    {E_μ : Type*} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {S_μ : Set E_μ} {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hS : IsOpen S_μ) (hDt : IsOpen D_t) (hWdom : IsOpen W_dom) (hVB : IsOpen V_B)
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B)
    (hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0)
    (hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0)
    (Δ g0 g1 gT : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        sg2ConjKernelCoeff (B p.1.1 p.1.2) (χ p.1.1 p.1.2) (χInv p.1.1 p.1.2)
          (lam p.1.1 p.1.2) (J p.1.1 p.1.2) Δ g0 g1 gT p.2)
      ((S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom) := by
  let Ω : Set ((E_μ × ℂ) × G1ModPt) := (S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom
  have hΩ : IsOpen Ω := (hS.prod hDt).prod (sg2ConeDom_isOpen hWdom)
  let U_B : Set F1PhasePt := g1Tube V_B rZ rTheta
  have hUB : IsOpen U_B := sg2Tube_isOpen hVB
  let q1Map : (E_μ × ℂ) × G1ModPt → G1Q := fun p => χInv p.1.1 p.1.2 p.2.1
  have hq1_ana : ∀ p ∈ Ω, AnalyticAt ℂ q1Map p := fun p hp =>
    AnalyticAt.pi fun i =>
      AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χInv x.1.1 x.1.2 x.2 i)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
        (hχInvA i (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  have hq1_mem : ∀ p ∈ Ω, q1Map p ∈ V_B := fun p hp => hχInv_mem p.1.1 hp.1.1 p.1.2 hp.1.2 p.2.1 hp.2.1
  let qt1Map : (E_μ × ℂ) × G1ModPt → G1ModPt := fun p =>
    (q1Map p, (lam p.1.1 p.1.2 (q1Map p))⁻¹ * p.2.2)
  have hlam1_ana : ∀ p ∈ Ω, AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => lam x.1.1 x.1.2 (q1Map x)) p :=
    fun p hp =>
      AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, q1Map x))
        (hlamA (p.1, q1Map p) ⟨hp.1, hq1_mem p hp⟩) (analyticAt_fst.prod (hq1_ana p hp))
  have hJ1_ana : ∀ p ∈ Ω, AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => J x.1.1 x.1.2 (q1Map x)) p :=
    fun p hp =>
      AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, q1Map x))
        (hJA (p.1, q1Map p) ⟨hp.1, hq1_mem p hp⟩) (analyticAt_fst.prod (hq1_ana p hp))
  have ht1_ana : ∀ p ∈ Ω, AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => (qt1Map x).2) p := fun p hp =>
    ((hlam1_ana p hp).inv (hlam0 p.1.1 hp.1.1 p.1.2 hp.1.2 _ (hq1_mem p hp))).mul
      (analyticAt_snd.comp analyticAt_snd)
  have hqt1_ana : ∀ p ∈ Ω, AnalyticAt ℂ qt1Map p := fun p hp => (hq1_ana p hp).prod (ht1_ana p hp)
  have ht1_ne : ∀ p ∈ Ω, (qt1Map p).2 ≠ 0 := fun p hp =>
    mul_ne_zero (inv_ne_zero (hlam0 p.1.1 hp.1.1 p.1.2 hp.1.2 _ (hq1_mem p hp))) hp.2.2
  -- Joint analyticity of g1SymTaylorCoeff 1 (B μ a) l h β (q1Map p)
  have hsym_ana : ∀ (l h b0 b1 : ℕ), AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt => g1SymTaylorCoeff 1 (B p.1.1 p.1.2) l h ![b0, b1] (q1Map p)) Ω := by
    intro l h b0 b1
    have hD3 : AnalyticOnNhd ℂ
        (fun px : (E_μ × ℂ) × F1PhasePt =>
          ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[b0] ((sg2DirD (sg2DirP 2))^[b1]
            (fun y : F1PhasePt => B px.1.1 px.1.2 (1 - (l : ℤ)) y.1 y.2)))) px.2)
        ((S_μ ×ˢ D_t) ×ˢ U_B) :=
      sg2DirD_param_iter_analyticOnNhd (sg2DirY 0) h ((hS.prod hDt).prod hUB)
        (sg2DirD_param_iter_analyticOnNhd (sg2DirP 1) b0 ((hS.prod hDt).prod hUB)
          (sg2DirD_param_iter_analyticOnNhd (sg2DirP 2) b1 ((hS.prod hDt).prod hUB) (hBA l)))
    intro p hp
    have hemb : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt =>
        (x.1, ((![0, q1Map x 0, q1Map x 1], ![1, 0, 0]) : F1PhasePt))) p := by
      refine analyticAt_fst.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
      fin_cases j
      · exact analyticAt_const
      · exact (sg2BaseQCLM 0).analyticAt (q1Map p) |>.comp (hq1_ana p hp)
      · exact (sg2BaseQCLM 1).analyticAt (q1Map p) |>.comp (hq1_ana p hp)
    have hmem : (p.1, ((![0, q1Map p 0, q1Map p 1], ![1, 0, 0]) : F1PhasePt)) ∈ (S_μ ×ˢ D_t) ×ˢ U_B :=
      ⟨hp.1, sg2Embed_mem_tube hrZ hrTheta (hq1_mem p hp)⟩
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2DY_eq, sg2DP_eq]
    exact analyticAt_const.mul
      (AnalyticAt.comp
        (g := fun px : (E_μ × ℂ) × F1PhasePt =>
          ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[b0] ((sg2DirD (sg2DirP 2))^[b1]
            (fun y : F1PhasePt => B px.1.1 px.1.2 (1 - (l : ℤ)) y.1 y.2)))) px.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt =>
          (x.1, ((![0, q1Map x 0, q1Map x 1], ![1, 0, 0]) : F1PhasePt)))
        (hD3 _ hmem) hemb)
  -- Joint analyticity of g2ConjDerivCoeff at qt1Map p
  have hconj_ana : ∀ (b0 b1 a : ℕ), AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        g2ConjDerivCoeff (χ p.1.1 p.1.2) (lam p.1.1 p.1.2) (J p.1.1 p.1.2)
          ![b0, b1] a ![g0, g1] gT (qt1Map p)) Ω := by
    intro b0 b1 a
    -- Define F : Ω × (V_B × ℂ) → ℂ where the first slot holds p (fixing basepoint qt1Map p) and second holds w!
    let W_VB : Set G1ModPt := V_B ×ˢ Set.univ
    have hWVB : IsOpen W_VB := hVB.prod isOpen_univ
    let F : (((E_μ × ℂ) × G1ModPt) × G1ModPt) → ℂ := fun pw =>
      let p := pw.1
      let w := pw.2
      J p.1.1 p.1.2 w.1 *
        (χ p.1.1 p.1.2 w.1 0 - χ p.1.1 p.1.2 (qt1Map p).1 0) ^ g0 *
        (χ p.1.1 p.1.2 w.1 1 - χ p.1.1 p.1.2 (qt1Map p).1 1) ^ g1 *
        (lam p.1.1 p.1.2 w.1 * w.2 - lam p.1.1 p.1.2 (qt1Map p).1 * (qt1Map p).2) ^ gT
    have hFA : AnalyticOnNhd ℂ F (Ω ×ˢ W_VB) := by
      intro pw hpw
      have hJ_w : AnalyticAt ℂ (fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => J x.1.1.1 x.1.1.2 x.2.1) pw :=
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
          (f := fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => (x.1.1, x.2.1))
          (hJA (pw.1.1, pw.2.1) ⟨hpw.1.1, hpw.2.1⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
      have hχ_w : ∀ i : Fin 2, AnalyticAt ℂ
          (fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => χ x.1.1.1 x.1.1.2 x.2.1 i) pw := fun i =>
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
          (f := fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => (x.1.1, x.2.1))
          (hχA i (pw.1.1, pw.2.1) ⟨hpw.1.1, hpw.2.1⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
      have hχ_p : ∀ i : Fin 2, AnalyticAt ℂ
          (fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => χ x.1.1.1 x.1.1.2 (qt1Map x.1).1 i) pw := fun i =>
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
          (f := fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => (x.1.1, q1Map x.1))
          (hχA i (pw.1.1, q1Map pw.1) ⟨hpw.1.1, hq1_mem pw.1 hpw.1⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod ((hq1_ana pw.1 hpw.1).comp analyticAt_fst))
      have hlam_w : AnalyticAt ℂ
          (fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => lam x.1.1.1 x.1.1.2 x.2.1) pw :=
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
          (f := fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => (x.1.1, x.2.1))
          (hlamA (pw.1.1, pw.2.1) ⟨hpw.1.1, hpw.2.1⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
      have hlam_p : AnalyticAt ℂ
          (fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => lam x.1.1.1 x.1.1.2 (qt1Map x.1).1) pw :=
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1ModPt => lam x.1.1 x.1.2 (q1Map x))
          (f := Prod.fst) (hlam1_ana pw.1 hpw.1) analyticAt_fst
      have ht_p : AnalyticAt ℂ
          (fun x : (((E_μ × ℂ) × G1ModPt) × G1ModPt) => (qt1Map x.1).2) pw :=
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1ModPt => (qt1Map x).2)
          (f := Prod.fst) (ht1_ana pw.1 hpw.1) analyticAt_fst
      exact (((hJ_w.mul (((hχ_w 0).sub (hχ_p 0)).pow g0)).mul
        (((hχ_w 1).sub (hχ_p 1)).pow g1)).mul
        (((hlam_w.mul (analyticAt_snd.comp analyticAt_snd)).sub (hlam_p.mul ht_p)).pow gT))
    have hD_ana := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 1) b1 (hΩ.prod hWVB)
      (sg2DirD_param_iter_analyticOnNhd (sg2DirQ 0) b0 (hΩ.prod hWVB)
        (sg2DirD_param_iter_analyticOnNhd sg2DirT a (hΩ.prod hWVB) hFA))
    intro p hp
    unfold g2ConjDerivCoeff g1ModIterQ g1ModIterT
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq, sg2ModDt_eq]
    have hmem : (p, qt1Map p) ∈ Ω ×ˢ W_VB := ⟨hp, hq1_mem p hp, trivial⟩
    exact analyticAt_const.mul
      (AnalyticAt.comp
        (g := fun pw : (((E_μ × ℂ) × G1ModPt) × G1ModPt) =>
          ((sg2DirD (sg2DirQ 1))^[b1] ((sg2DirD (sg2DirQ 0))^[b0] ((sg2DirD sg2DirT)^[a]
            (fun y => F (pw.1, y))))) pw.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x, qt1Map x))
        (hD_ana _ hmem) (analyticAt_id.prod (hqt1_ana p hp)))
  -- Assemble sg2ConjKernelCoeff!
  intro p hp
  unfold sg2ConjKernelCoeff
  dsimp only
  refine ((hJ1_ana p hp).inv (hJ0 p.1.1 hp.1.1 p.1.2 hp.1.2 _ (hq1_mem p hp))).mul ?_
  refine Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun h _ =>
    Finset.analyticAt_fun_sum _ fun b0 _ => ?_
  refine ((hsym_ana l h b0 (Δ + 1 - l - h - b0) p hp).mul analyticAt_const).mul ?_
  refine Finset.analyticAt_fun_sum _ fun a _ => ?_
  by_cases hcond : g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + a
  · simp only [hcond, ↓reduceIte]
    have htpow : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt =>
        (qt1Map x).2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (a : ℤ))) p :=
      AnalyticAt.comp (g := fun z : ℂ => z ^ _) (f := fun x : (E_μ × ℂ) × G1ModPt => (qt1Map x).2)
        (sg2AnalyticAt_zpow _ (ht1_ne p hp)) (ht1_ana p hp)
    exact ((analyticAt_const.mul analyticAt_const).mul htpow).mul
      (hconj_ana b0 (Δ + 1 - l - h - b0) a p hp)
  · simp only [hcond, ↓reduceIte]; exact analyticAt_const


private lemma sg2ConjKernelCoeff_bound (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {S_μ : Set E_μ} {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hB_ana : ∀ μ ∈ S_μ, ∀ a ∈ D_t, f1ZIsAnalytic 1 (g1Tube V_B rZ rTheta) (B μ a))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_t → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B)
    (hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0)
    (hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0)
    {K_μ : Set E_μ} {K_a : Set ℂ} {K_W : Set G1ModPt}
    (hKμ : IsCompact K_μ) (hKμS : K_μ ⊆ S_μ)
    (hKa : IsCompact K_a) (hKaD : K_a ⊆ D_t)
    (hKW : IsCompact K_W) (hKWW : K_W ⊆ g1ConeDom W_dom) :
    ∃ M_K A_K : ℝ, 0 ≤ M_K ∧ 1 ≤ A_K ∧
      ∀ μ ∈ K_μ, ∀ a ∈ K_a, ∀ y ∈ K_W,
        ∀ (Δ g0 g1 gT : ℕ), 1 ≤ Δ → g0 + g1 + gT ≤ Δ + 1 →
          ‖sg2ConjKernelCoeff (B μ a) (χ μ a) (χInv μ a) (lam μ a) (J μ a) Δ g0 g1 gT y‖ ≤
            M_K * A_K ^ Δ * ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ) := by
  let K_P : Set ((E_μ × ℂ) × G1ModPt) := (K_μ ×ˢ K_a) ×ˢ K_W
  have hKP : IsCompact K_P := (hKμ.prod hKa).prod hKW
  by_cases hKPne : K_P.Nonempty
  · let q1Map : (E_μ × ℂ) × G1ModPt → G1Q := fun p => χInv p.1.1 p.1.2 p.2.1
    have hq1_cont : ContinuousOn q1Map K_P := continuousOn_pi.mpr fun i => fun p hp =>
      (AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χInv x.1.1 x.1.2 x.2 i)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
        (hχInvA i (p.1, p.2.1) ⟨⟨hKμS hp.1.1, hKaD hp.1.2⟩, (hKWW hp.2).1⟩)
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).continuousAt.continuousWithinAt
    let K_Q1 : Set G1Q := q1Map '' K_P
    have hKQ1 : IsCompact K_Q1 := hKP.image_of_continuousOn hq1_cont
    have hKQ1_sub : K_Q1 ⊆ V_B := by
      rintro _ ⟨p, hp, rfl⟩; exact hχInv_mem p.1.1 (hKμS hp.1.1) p.1.2 (hKaD hp.1.2) p.2.1 (hKWW hp.2).1
    obtain ⟨r0, hr0, hr0le1, hKQ1_thick_comp, hKQ1_thick_sub⟩ := sg2CompactThick hVB hKQ1 hKQ1_sub
    let K_Q1t : Set G1Q := {q : G1Q | ∃ q0 ∈ K_Q1, ‖q - q0‖ ≤ r0}
    -- Compact thickening of emb(K_Q1) inside U_B = g1Tube V_B rZ rTheta
    let emb : G1Q → F1PhasePt := fun q => (![0, q 0, q 1], ![1, 0, 0])
    have hemb_cont : Continuous emb := (continuous_pi fun j : Fin 3 => by
      fin_cases j
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1).prodMk continuous_const
    let K_emb : Set F1PhasePt := emb '' K_Q1
    have hKemb : IsCompact K_emb := hKQ1.image hemb_cont
    have hKemb_sub : K_emb ⊆ g1Tube V_B rZ rTheta := by
      rintro _ ⟨q, hq, rfl⟩; exact sg2Embed_mem_tube hrZ hrTheta (hKQ1_sub hq)
    obtain ⟨δB, hδB, _, hKUt_comp, hKUt_sub⟩ := sg2CompactThick (sg2Tube_isOpen hVB) hKemb hKemb_sub
    let K_Ut : Set F1PhasePt := {w : F1PhasePt | ∃ w0 ∈ K_emb, ‖w - w0‖ ≤ δB}
    obtain ⟨M_B, A_B, hMB, hAB, hBbd⟩ := hB_gev K_μ K_a K_Ut hKμ hKμS hKa hKaD hKUt_comp hKUt_sub
    -- Compact bounds on J⁻¹, t1, t1⁻¹, and M_J, M_Psi on (K_μ × K_a) × K_Q1t × K_T1t
    let t1Map : (E_μ × ℂ) × G1ModPt → ℂ := fun p => (lam p.1.1 p.1.2 (q1Map p))⁻¹ * p.2.2
    have hlam_cont : ContinuousOn (fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2) ((K_μ ×ˢ K_a) ×ˢ K_Q1t) :=
      fun x hx => (hlamA x ⟨⟨hKμS hx.1.1, hKaD hx.1.2⟩, hKQ1_thick_sub hx.2⟩).continuousAt.continuousWithinAt
    have hJ_cont : ContinuousOn (fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2) ((K_μ ×ˢ K_a) ×ˢ K_Q1t) :=
      fun x hx => (hJA x ⟨⟨hKμS hx.1.1, hKaD hx.1.2⟩, hKQ1_thick_sub hx.2⟩).continuousAt.continuousWithinAt
    have hχ_cont : ∀ i : Fin 2, ContinuousOn (fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
        ((K_μ ×ˢ K_a) ×ˢ K_Q1t) := fun i x hx =>
      (hχA i x ⟨⟨hKμS hx.1.1, hKaD hx.1.2⟩, hKQ1_thick_sub hx.2⟩).continuousAt.continuousWithinAt
    have hlam1_cont : ContinuousOn (fun p : (E_μ × ℂ) × G1ModPt => lam p.1.1 p.1.2 (q1Map p)) K_P :=
      fun p hp => (ContinuousOn.comp hlam_cont
        (continuousOn_fst.prodMk hq1_cont)
        (fun x hx => ⟨hx.1, ⟨q1Map x, ⟨x, hx, rfl⟩, by simp [hr0.le]⟩⟩)) p hp
    have hJ1_cont : ContinuousOn (fun p : (E_μ × ℂ) × G1ModPt => J p.1.1 p.1.2 (q1Map p)) K_P :=
      fun p hp => (ContinuousOn.comp hJ_cont
        (continuousOn_fst.prodMk hq1_cont)
        (fun x hx => ⟨hx.1, ⟨q1Map x, ⟨x, hx, rfl⟩, by simp [hr0.le]⟩⟩)) p hp
    have ht1_cont : ContinuousOn t1Map K_P :=
      (hlam1_cont.inv₀ fun p hp =>
        hlam0 p.1.1 (hKμS hp.1.1) p.1.2 (hKaD hp.1.2) (q1Map p) (hKQ1_sub ⟨p, hp, rfl⟩)).mul
        (continuous_snd.comp continuous_snd).continuousOn
    have hJinv_cont : ContinuousOn (fun p : (E_μ × ℂ) × G1ModPt => ‖(J p.1.1 p.1.2 (q1Map p))⁻¹‖) K_P :=
      (hJ1_cont.inv₀ fun p hp =>
        hJ0 p.1.1 (hKμS hp.1.1) p.1.2 (hKaD hp.1.2) (q1Map p) (hKQ1_sub ⟨p, hp, rfl⟩)).norm
    obtain ⟨pJ, hpJ, hpJmax⟩ := hKP.exists_isMaxOn hKPne hJinv_cont
    let C_Jinv : ℝ := max 1 ‖(J pJ.1.1 pJ.1.2 (q1Map pJ))⁻¹‖
    have hCJinv : 1 ≤ C_Jinv := le_max_left _ _
    obtain ⟨ptmax, hptmax, hRt_max⟩ := hKP.exists_isMaxOn hKPne ht1_cont.norm
    let R_t : ℝ := max 1 ‖t1Map ptmax‖
    have hRt : 1 ≤ R_t := le_max_left _ _
    have ht1_ne : ∀ p ∈ K_P, t1Map p ≠ 0 := fun p hp =>
      mul_ne_zero (inv_ne_zero (hlam0 p.1.1 (hKμS hp.1.1) p.1.2 (hKaD hp.1.2) (q1Map p)
        (hKQ1_sub ⟨p, hp, rfl⟩))) (hKWW hp.2).2
    obtain ⟨ptmin, hptmin, hRtinv_max⟩ := hKP.exists_isMaxOn hKPne (ht1_cont.inv₀ ht1_ne).norm
    let R_tinv : ℝ := max 1 ‖(t1Map ptmin)⁻¹‖
    have hRtinv : 1 ≤ R_tinv := le_max_left _ _
    -- Uniform bounds M_J, M_Psi on (K_μ × K_a) × K_Q1t × closedBall(t1, r0)
    let K_all : Set ((E_μ × ℂ) × G1Q) := (K_μ ×ˢ K_a) ×ˢ K_Q1t
    have hKall : IsCompact K_all := (hKμ.prod hKa).prod hKQ1_thick_comp
    have hKall_ne : K_all.Nonempty := by
      obtain ⟨p0, hp0⟩ := hKPne
      exact ⟨(p0.1, q1Map p0), hp0.1, q1Map p0, ⟨p0, hp0, rfl⟩, by simp [hr0.le]⟩
    obtain ⟨xJ, _, hxJmax⟩ := hKall.exists_isMaxOn hKall_ne hJ_cont.norm
    let M_J : ℝ := max 1 ‖J xJ.1.1 xJ.1.2 xJ.2‖
    have hMJ : 1 ≤ M_J := le_max_left _ _
    obtain ⟨xχ0, _, hxχ0max⟩ := hKall.exists_isMaxOn hKall_ne (hχ_cont 0).norm
    obtain ⟨xχ1, _, hxχ1max⟩ := hKall.exists_isMaxOn hKall_ne (hχ_cont 1).norm
    obtain ⟨xlam, _, hxlammax⟩ := hKall.exists_isMaxOn hKall_ne hlam_cont.norm
    let M_χ : ℝ := max (‖χ xχ0.1.1 xχ0.1.2 xχ0.2 0‖) (‖χ xχ1.1.1 xχ1.1.2 xχ1.2 1‖)
    let M_lam : ℝ := ‖lam xlam.1.1 xlam.1.2 xlam.2‖
    let M_Psi : ℝ := max 1 (2 * max M_χ (M_lam * (R_t + r0)))
    have hMPsi : 1 ≤ M_Psi := le_max_left _ _
    -- Assemble exponential constant A_K and prefactor M_K!
    let C_t : ℝ := R_t * R_tinv
    have hCt1 : 1 ≤ C_t := by nlinarith
    let C_Psi : ℝ := max 1 (max 1 (3 * M_Psi) / r0)
    have hCPsi : 1 ≤ C_Psi := le_max_left _ _
    let C_B : ℝ := max 1 (max A_B (δB⁻¹))
    have hCB : 1 ≤ C_B := le_max_left _ _
    let A_K : ℝ := 256 * C_B * C_t * C_Psi
    have hAK1 : 1 ≤ A_K := by
      have : 1 ≤ C_B * C_t * C_Psi := by nlinarith [mul_le_mul hCB hCt1 zero_le_one (by linarith)]
      nlinarith
    let M_K : ℝ := C_Jinv * M_B * M_J * A_K
    have hMK0 : 0 ≤ M_K := by positivity
    refine ⟨M_K, A_K, hMK0, hAK1, fun μ hμ a ha y hy Δ g0 g1 gT hΔ hi => ?_⟩
    let p : (E_μ × ℂ) × G1ModPt := ((μ, a), y)
    have hp : p ∈ K_P := ⟨⟨hμ, ha⟩, hy⟩
    let q1 : G1Q := q1Map p
    let t1 : ℂ := t1Map p
    let qt1 : G1ModPt := (q1, t1)
    have hq1_mem : q1 ∈ K_Q1 := ⟨p, hp, rfl⟩
    have hq1_VB : q1 ∈ V_B := hKQ1_sub hq1_mem
    have hcb_q1 : Metric.closedBall q1 r0 ⊆ V_B := fun q hq =>
      hKQ1_thick_sub ⟨q1, hq1_mem, by simpa [Metric.mem_closedBall, dist_eq_norm] using hq⟩
    have hbd_conj : ∀ w ∈ Metric.closedBall q1 r0 ×ˢ Metric.closedBall t1 r0,
        ‖J μ a w.1‖ ≤ M_J ∧
        ‖χ μ a w.1 0 - χ μ a q1 0‖ ≤ M_Psi ∧
        ‖χ μ a w.1 1 - χ μ a q1 1‖ ≤ M_Psi ∧
        ‖lam μ a w.1 * w.2 - lam μ a q1 * t1‖ ≤ M_Psi := by
      intro w hw
      have hwK : ((μ, a), w.1) ∈ K_all := ⟨⟨hμ, ha⟩, q1, hq1_mem, by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1⟩
      have hq1K : ((μ, a), q1) ∈ K_all := ⟨⟨hμ, ha⟩, q1, hq1_mem, by simp [hr0.le]⟩
      have hJ_le : ‖J μ a w.1‖ ≤ M_J := (hxJmax hwK).trans (le_max_right _ _)
      have hχ0_w : ‖χ μ a w.1 0‖ ≤ M_χ := (hxχ0max hwK).trans (le_max_left _ _)
      have hχ0_q : ‖χ μ a q1 0‖ ≤ M_χ := (hxχ0max hq1K).trans (le_max_left _ _)
      have hχ1_w : ‖χ μ a w.1 1‖ ≤ M_χ := (hxχ1max hwK).trans (le_max_right _ _)
      have hχ1_q : ‖χ μ a q1 1‖ ≤ M_χ := (hxχ1max hq1K).trans (le_max_right _ _)
      have hlam_w : ‖lam μ a w.1‖ ≤ M_lam := hxlammax hwK
      have hlam_q : ‖lam μ a q1‖ ≤ M_lam := hxlammax hq1K
      have ht1_le : ‖t1‖ ≤ R_t := (hRt_max hp).trans (le_max_right _ _)
      have hw2_le : ‖w.2‖ ≤ R_t + r0 := by
        have hdist : ‖w.2 - t1‖ ≤ r0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        calc ‖w.2‖ = ‖(w.2 - t1) + t1‖ := by ring_nf
          _ ≤ ‖w.2 - t1‖ + ‖t1‖ := norm_add_le _ _
          _ ≤ r0 + R_t := add_le_add hdist ht1_le
          _ = R_t + r0 := add_comm _ _
      refine ⟨hJ_le, ?_, ?_, ?_⟩
      · calc ‖χ μ a w.1 0 - χ μ a q1 0‖ ≤ ‖χ μ a w.1 0‖ + ‖χ μ a q1 0‖ := norm_sub_le _ _
          _ ≤ M_χ + M_χ := add_le_add hχ0_w hχ0_q
          _ = 2 * M_χ := by ring
          _ ≤ 2 * max M_χ (M_lam * (R_t + r0)) := by gcongr; exact le_max_left _ _
          _ ≤ M_Psi := le_max_right _ _
      · calc ‖χ μ a w.1 1 - χ μ a q1 1‖ ≤ ‖χ μ a w.1 1‖ + ‖χ μ a q1 1‖ := norm_sub_le _ _
          _ ≤ M_χ + M_χ := add_le_add hχ1_w hχ1_q
          _ = 2 * M_χ := by ring
          _ ≤ 2 * max M_χ (M_lam * (R_t + r0)) := by gcongr; exact le_max_left _ _
          _ ≤ M_Psi := le_max_right _ _
      · calc ‖lam μ a w.1 * w.2 - lam μ a q1 * t1‖
            ≤ ‖lam μ a w.1 * w.2‖ + ‖lam μ a q1 * t1‖ := norm_sub_le _ _
          _ = ‖lam μ a w.1‖ * ‖w.2‖ + ‖lam μ a q1‖ * ‖t1‖ := by rw [norm_mul, norm_mul]
          _ ≤ M_lam * (R_t + r0) + M_lam * (R_t + r0) :=
              add_le_add (mul_le_mul hlam_w hw2_le (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul hlam_q (ht1_le.trans (by linarith)) (norm_nonneg _) (norm_nonneg _))
          _ = 2 * (M_lam * (R_t + r0)) := by ring
          _ ≤ 2 * max M_χ (M_lam * (R_t + r0)) := by gcongr; exact le_max_right _ _
          _ ≤ M_Psi := le_max_right _ _
    -- Bound each Taylor coefficient of B μ a at q1 via sg2Cauchy_Phase3D
    have hsym_bd : ∀ (l h b0 b1 : ℕ),
        ‖g1SymTaylorCoeff 1 (B μ a) l h ![b0, b1] q1‖ ≤
          M_B * A_B ^ l * (l.factorial : ℝ) / δB ^ (h + b0 + b1) := by
      intro l h b0 b1
      have hsubU : Metric.closedBall (emb q1).1 δB ×ˢ Metric.closedBall (emb q1).2 δB ⊆ g1Tube V_B rZ rTheta := by
        rw [← sg2ClosedBall_prod]
        intro w hw
        exact hKUt_sub ⟨emb q1, ⟨q1, hq1_mem, rfl⟩, by simpa [Metric.mem_closedBall, dist_eq_norm] using hw⟩
      have hbdU : ∀ w ∈ Metric.closedBall (emb q1).1 δB ×ˢ Metric.closedBall (emb q1).2 δB,
          ‖f1ZPiece (B μ a) (1 - (l : ℤ)) w‖ ≤ M_B * A_B ^ l * (l.factorial : ℝ) := by
        intro w hw; rw [← sg2ClosedBall_prod] at hw
        exact (hBbd (μ, a) ⟨hμ, ha⟩).2.2 l w ⟨emb q1, ⟨q1, hq1_mem, rfl⟩,
          by simpa [Metric.mem_closedBall, dist_eq_norm] using hw⟩
      have hC := sg2Cauchy_Phase3D (sg2Tube_isOpen hVB)
        ((hB_ana μ (hKμS hμ) a (hKaD ha)).2.2.2.1 l).1 hδB (by positivity) hsubU hbdU h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
      have hne : (h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ) ≠ 0 := by positivity
      calc ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ))⁻¹ *
            ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (B μ a) (1 - (l : ℤ)))))) (emb q1)‖
          ≤ ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ))⁻¹ *
            (M_B * A_B ^ l * (l.factorial : ℝ) * ((h.factorial * b0.factorial * b1.factorial : ℕ) : ℝ) /
              δB ^ (h + b0 + b1)) := mul_le_mul_of_nonneg_left hC (by positivity)
        _ = M_B * A_B ^ l * (l.factorial : ℝ) / δB ^ (h + b0 + b1) := by push_cast; field_simp [hne]
    -- Bound each inner summand for fixed (l, h, b0, aIdx)
    have hinner_bd : ∀ l ∈ Finset.range (Δ + 2), ∀ h ∈ Finset.range (Δ + 2 - l),
        ∀ b0 ∈ Finset.range (Δ + 2 - l - h), ∀ aIdx ∈ Finset.range (h + 1),
          let b1 : ℕ := Δ + 1 - l - h - b0
          let β : Fin 2 → ℕ := ![b0, b1]
          let s : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
          ‖g1SymTaylorCoeff 1 (B μ a) l h β q1 * (-1 : ℂ) ^ h *
            (if g0 + g1 + gT ≤ b0 + b1 + aIdx then
              (Nat.choose h aIdx : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - aIdx) *
                t1 ^ (s - (h : ℤ) + (aIdx : ℤ)) *
                g2ConjDerivCoeff (χ μ a) (lam μ a) (J μ a) β aIdx ![g0, g1] gT qt1
            else 0)‖ ≤
            M_B * M_J * (16 * C_B * C_t * C_Psi) ^ (Δ + 1) * ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ) := by
      intro l hl h hh b0 hb0 aIdx haIdx b1 β s
      have hlle : l ≤ Δ + 1 := by have := Finset.mem_range.mp hl; omega
      have hhle : h ≤ Δ + 1 - l := by have := Finset.mem_range.mp hh; omega
      have hb0le : b0 ≤ Δ + 1 - l - h := by have := Finset.mem_range.mp hb0; omega
      have hale : aIdx ≤ h := by have := Finset.mem_range.mp haIdx; omega
      by_cases hcond : g0 + g1 + gT ≤ b0 + b1 + aIdx
      · simp only [hcond, ↓reduceIte]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          mul_one, Complex.norm_natCast]
        let j : ℕ := b0 + b1 + aIdx
        let i : ℕ := g0 + g1 + gT
        have hsum_eq : l + h + b0 + b1 = Δ + 1 := by omega
        have hj_le : j ≤ Δ + 1 := by omega
        have hij : i ≤ j := hcond
        have hlha : l + (h - aIdx) = Δ + 1 - j := by omega
        have hff := hG1.2.1.2.2.1 1 l (b0 + b1) (h - aIdx)
        rw [hlha] at hff
        have hff_exp : ((2 : ℝ) ^ ((1 : ℤ).natAbs + 1)) ^ (l + (b0 + b1) + (h - aIdx)) ≤ (4 : ℝ) ^ (Δ + 1) := by
          have h4 : (2 : ℝ) ^ ((1 : ℤ).natAbs + 1) = 4 := by norm_num
          rw [h4]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hff' : (l.factorial : ℝ) * ‖g1FallingFact ((s : ℂ) - 1 / 2) (h - aIdx)‖ ≤
            (4 : ℝ) ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right hff_exp (by positivity))
          simpa [s] using hff
        have hchoose : (Nat.choose h aIdx : ℝ) ≤ (2 : ℝ) ^ (Δ + 1) := by
          have h1 : Nat.choose h aIdx ≤ 2 ^ h := Nat.choose_le_two_pow h aIdx
          have h2 : (2 : ℝ) ^ h ≤ (2 : ℝ) ^ (Δ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact (Nat.cast_le.mpr h1).trans (by exact_mod_cast h2)
        have ht_exp : s - (h : ℤ) + (aIdx : ℤ) = (aIdx : ℤ) - (Δ : ℤ) := by dsimp only [s]; omega
        have ht_bd : ‖t1 ^ (s - (h : ℤ) + (aIdx : ℤ))‖ ≤ C_t ^ (Δ + 1) := by
          rw [ht_exp, norm_zpow, zpow_sub₀ (norm_ne_zero_iff.mpr (ht1_ne p hp)), zpow_natCast, zpow_natCast,
            div_eq_mul_inv, ← inv_pow]
          have h1 : ‖t1‖ ^ aIdx ≤ R_t ^ (Δ + 1) :=
            (pow_le_pow_left₀ (norm_nonneg _) ((hRt_max hp).trans (le_max_right _ _)) aIdx).trans
              (pow_le_pow_right₀ hRt (by omega))
          have h2 : ‖t1‖⁻¹ ^ Δ ≤ R_tinv ^ (Δ + 1) := by
            have hi1 : ‖t1‖⁻¹ ≤ R_tinv := by
              rw [← norm_inv]; exact (hRtinv_max hp).trans (le_max_right _ _)
            exact (pow_le_pow_left₀ (by positivity) hi1 Δ).trans (pow_le_pow_right₀ hRtinv (by omega))
          calc ‖t1‖ ^ aIdx * ‖t1‖⁻¹ ^ Δ ≤ R_t ^ (Δ + 1) * R_tinv ^ (Δ + 1) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = C_t ^ (Δ + 1) := (mul_pow R_t R_tinv (Δ + 1)).symm
        have hconj_bd := hG2a.2.2.2.2 V_B (χ μ a) (lam μ a) (J μ a) qt1 r0 M_J M_Psi hVB hr0
          (by linarith) (by linarith)
          (fun k q hq => AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 k)
            (f := fun q' : G1Q => ((μ, a), q')) (hχA k ((μ, a), q) ⟨⟨hKμS hμ, hKaD ha⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id))
          (fun q hq => AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
            (f := fun q' : G1Q => ((μ, a), q')) (hlamA ((μ, a), q) ⟨⟨hKμS hμ, hKaD ha⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id))
          (fun q hq => AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
            (f := fun q' : G1Q => ((μ, a), q')) (hJA ((μ, a), q) ⟨⟨hKμS hμ, hKaD ha⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id))
          hcb_q1 hbd_conj β ![g0, g1] aIdx gT (by simpa [β] using hcond)
        have hconj_bd' : ‖g2ConjDerivCoeff (χ μ a) (lam μ a) (J μ a) β aIdx ![g0, g1] gT qt1‖ ≤
            M_J * C_Psi ^ (Δ + 1) * ((j.factorial : ℝ) / (i.factorial : ℝ)) := by
          have hβj : β 0 + β 1 + aIdx = j := by simp [β, j]
          have hgi : (![g0, g1] : Fin 2 → ℕ) 0 + (![g0, g1] : Fin 2 → ℕ) 1 + gT = i := by simp [i]
          rw [hβj, hgi] at hconj_bd
          refine hconj_bd.trans ?_
          have hpow : (max 1 (3 * M_Psi) / r0) ^ j ≤ C_Psi ^ (Δ + 1) :=
            (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j).trans (pow_le_pow_right₀ hCPsi hj_le)
          gcongr
        have hfact := hG2a.2.1 Δ j i hΔ hij hj_le
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (Δ + 1) := pow_le_pow_right₀ (by norm_num) hj_le
        have hBpow : A_B ^ l / δB ^ (h + b0 + b1) ≤ C_B ^ (Δ + 1) := by
          rw [div_eq_mul_inv, ← inv_pow]
          calc A_B ^ l * (δB⁻¹) ^ (h + b0 + b1)
              ≤ C_B ^ l * C_B ^ (h + b0 + b1) :=
                mul_le_mul (pow_le_pow_left₀ hAB.le ((le_max_left _ _).trans (le_max_right _ _)) l)
                  (pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans (le_max_right _ _)) _)
                  (by positivity) (by positivity)
            _ = C_B ^ (l + (h + b0 + b1)) := (pow_add _ _ _).symm
            _ = C_B ^ (Δ + 1) := by congr 1; omega
        have hsb := hsym_bd l h b0 b1
        calc ‖g1SymTaylorCoeff 1 (B μ a) l h β q1‖ *
              ((Nat.choose h aIdx : ℝ) * ‖g1FallingFact ((s : ℂ) - 1 / 2) (h - aIdx)‖ *
                ‖t1 ^ (s - (h : ℤ) + (aIdx : ℤ))‖ *
                ‖g2ConjDerivCoeff (χ μ a) (lam μ a) (J μ a) β aIdx ![g0, g1] gT qt1‖)
            ≤ (M_B * A_B ^ l * (l.factorial : ℝ) / δB ^ (h + b0 + b1)) *
              ((2 : ℝ) ^ (Δ + 1) * ‖g1FallingFact ((s : ℂ) - 1 / 2) (h - aIdx)‖ *
                C_t ^ (Δ + 1) * (M_J * C_Psi ^ (Δ + 1) * ((j.factorial : ℝ) / (i.factorial : ℝ)))) := by
              gcongr
          _ = M_B * M_J * (A_B ^ l / δB ^ (h + b0 + b1)) * (2 : ℝ) ^ (Δ + 1) * C_t ^ (Δ + 1) *
                C_Psi ^ (Δ + 1) * ((l.factorial : ℝ) * ‖g1FallingFact ((s : ℂ) - 1 / 2) (h - aIdx)‖) *
                ((j.factorial : ℝ) / (i.factorial : ℝ)) := by ring
          _ ≤ M_B * M_J * C_B ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) * C_t ^ (Δ + 1) *
                C_Psi ^ (Δ + 1) * ((4 : ℝ) ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ)) *
                ((j.factorial : ℝ) / (i.factorial : ℝ)) := by gcongr
          _ = M_B * M_J * C_B ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) * (4 : ℝ) ^ (Δ + 1) * C_t ^ (Δ + 1) *
                C_Psi ^ (Δ + 1) * (((Δ + 1 - j).factorial : ℝ) * (j.factorial : ℝ) / (i.factorial : ℝ)) := by ring
          _ ≤ M_B * M_J * C_B ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) * (4 : ℝ) ^ (Δ + 1) * C_t ^ (Δ + 1) *
                C_Psi ^ (Δ + 1) * ((2 : ℝ) ^ j * ((Δ + 1 - i).factorial : ℝ)) := by gcongr
          _ ≤ M_B * M_J * C_B ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) * (4 : ℝ) ^ (Δ + 1) * C_t ^ (Δ + 1) *
                C_Psi ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((Δ + 1 - i).factorial : ℝ)) := by gcongr
          _ = M_B * M_J * (16 * C_B * C_t * C_Psi) ^ (Δ + 1) * ((Δ + 1 - i).factorial : ℝ) := by
              have h16 : (16 * C_B * C_t * C_Psi) ^ (Δ + 1) =
                  C_B ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) * (4 : ℝ) ^ (Δ + 1) * C_t ^ (Δ + 1) *
                    C_Psi ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) := by
                have : (16 : ℝ) = 2 * 4 * 2 := by norm_num
                rw [this, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
              rw [h16]; ring
      · simp only [hcond, ↓reduceIte, mul_zero, norm_zero]; positivity
    -- Sum over (l, h, b0, aIdx): at most (Δ + 2)^4 ≤ 16^(Δ + 1) terms!
    have hcard_le : ((Δ + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Δ + 1) := by
      have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ihn => have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega
      exact_mod_cast hnat (Δ + 1)
    unfold sg2ConjKernelCoeff
    dsimp only
    rw [norm_mul]
    have hJinv_bd : ‖(J μ a q1)⁻¹‖ ≤ C_Jinv := (hpJmax hp).trans (le_max_right _ _)
    let T_bd : ℝ := M_B * M_J * (16 * C_B * C_t * C_Psi) ^ (Δ + 1) * ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ)
    have hsum_bd : ‖∑ l ∈ Finset.range (Δ + 2), ∑ h ∈ Finset.range (Δ + 2 - l),
        ∑ b0 ∈ Finset.range (Δ + 2 - l - h),
          g1SymTaylorCoeff 1 (B μ a) l h ![b0, Δ + 1 - l - h - b0] q1 * (-1 : ℂ) ^ h *
            ∑ aIdx ∈ Finset.range (h + 1),
              if g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + aIdx then
                (Nat.choose h aIdx : ℂ) *
                  g1FallingFact (((1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2)
                    (h - aIdx) *
                  t1 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (aIdx : ℤ)) *
                  g2ConjDerivCoeff (χ μ a) (lam μ a) (J μ a) ![b0, Δ + 1 - l - h - b0] aIdx ![g0, g1] gT qt1
              else 0‖ ≤ (16 : ℝ) ^ (Δ + 1) * T_bd := by
      have h1 : ∀ l ∈ Finset.range (Δ + 2), ∀ h ∈ Finset.range (Δ + 2 - l),
          ∀ b0 ∈ Finset.range (Δ + 2 - l - h),
            ‖g1SymTaylorCoeff 1 (B μ a) l h ![b0, Δ + 1 - l - h - b0] q1 * (-1 : ℂ) ^ h *
              ∑ aIdx ∈ Finset.range (h + 1),
                if g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + aIdx then
                  (Nat.choose h aIdx : ℂ) *
                    g1FallingFact (((1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2)
                      (h - aIdx) *
                    t1 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (aIdx : ℤ)) *
                    g2ConjDerivCoeff (χ μ a) (lam μ a) (J μ a) ![b0, Δ + 1 - l - h - b0] aIdx ![g0, g1] gT qt1
                else 0‖ ≤ (2 : ℝ) ^ (Δ + 1) * T_bd := by
        intro l hl h hh b0 hb0
        rw [Finset.mul_sum]
        have hh_le : h + 1 ≤ Δ + 2 := by
          have := Finset.mem_range.mp hl; have := Finset.mem_range.mp hh; omega
        calc ‖∑ aIdx ∈ Finset.range (h + 1), _‖
            ≤ ∑ aIdx ∈ Finset.range (h + 1), T_bd :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun aIdx haIdx => hinner_bd l hl h hh b0 hb0 aIdx haIdx)
          _ = ((h + 1 : ℕ) : ℝ) * T_bd := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((Δ + 2 : ℕ) : ℝ) * T_bd := by gcongr
          _ ≤ (2 : ℝ) ^ (Δ + 1) * T_bd := by gcongr
      let F_term : ℕ → ℕ → ℕ → ℂ := fun l h b0 =>
        g1SymTaylorCoeff 1 (B μ a) l h ![b0, Δ + 1 - l - h - b0] q1 * (-1 : ℂ) ^ h *
          ∑ aIdx ∈ Finset.range (h + 1),
            if g0 + g1 + gT ≤ b0 + (Δ + 1 - l - h - b0) + aIdx then
              (Nat.choose h aIdx : ℂ) *
                g1FallingFact (((1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2)
                  (h - aIdx) *
                t1 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ) - (h : ℤ) + (aIdx : ℤ)) *
                g2ConjDerivCoeff (χ μ a) (lam μ a) (J μ a) ![b0, Δ + 1 - l - h - b0] aIdx ![g0, g1] gT qt1
            else 0
      have h2 : ∀ l ∈ Finset.range (Δ + 2), ∀ h ∈ Finset.range (Δ + 2 - l),
          ‖∑ b0 ∈ Finset.range (Δ + 2 - l - h), F_term l h b0‖ ≤ (2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd) := by
        intro l hl h hh
        have hb_le : Δ + 2 - l - h ≤ Δ + 2 := by omega
        calc ‖∑ b0 ∈ Finset.range (Δ + 2 - l - h), F_term l h b0‖
            ≤ ∑ _b0 ∈ Finset.range (Δ + 2 - l - h), ((2 : ℝ) ^ (Δ + 1) * T_bd) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun b0 hb0 => h1 l hl h hh b0 hb0)
          _ = ((Δ + 2 - l - h : ℕ) : ℝ) * ((2 : ℝ) ^ (Δ + 1) * T_bd) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((Δ + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (Δ + 1) * T_bd) := by gcongr
          _ ≤ (2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd) := by gcongr
      have h3 : ∀ l ∈ Finset.range (Δ + 2),
          ‖∑ h ∈ Finset.range (Δ + 2 - l), ∑ b0 ∈ Finset.range (Δ + 2 - l - h), F_term l h b0‖ ≤
            (2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd)) := by
        intro l hl
        have hh_le : Δ + 2 - l ≤ Δ + 2 := by omega
        calc ‖∑ h ∈ Finset.range (Δ + 2 - l), ∑ b0 ∈ Finset.range (Δ + 2 - l - h), F_term l h b0‖
            ≤ ∑ _h ∈ Finset.range (Δ + 2 - l), ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => h2 l hl h hh)
          _ = ((Δ + 2 - l : ℕ) : ℝ) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((Δ + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd)) := by gcongr
          _ ≤ (2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd)) := by gcongr
      calc ‖∑ l ∈ Finset.range (Δ + 2), _‖
          ≤ ∑ _l ∈ Finset.range (Δ + 2), ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => h3 l hl)
        _ = ((Δ + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * ((2 : ℝ) ^ (Δ + 1) * T_bd))) := by
            gcongr
        _ = (16 : ℝ) ^ (Δ + 1) * T_bd := by
            have h16 : (16 : ℝ) ^ (Δ + 1) = (2 : ℝ) ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) *
                (2 : ℝ) ^ (Δ + 1) * (2 : ℝ) ^ (Δ + 1) := by
              have : (16 : ℝ) = 2 * 2 * 2 * 2 := by norm_num
              rw [this, mul_pow, mul_pow, mul_pow]
            rw [h16]; ring
    calc ‖(J μ a q1)⁻¹‖ * ‖∑ l ∈ Finset.range (Δ + 2), _‖
        ≤ C_Jinv * ((16 : ℝ) ^ (Δ + 1) * T_bd) := mul_le_mul hJinv_bd hsum_bd (norm_nonneg _) (by positivity)
      _ = M_K * A_K ^ Δ * ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ) := by
          dsimp only [T_bd, M_K, A_K]
          have h256 : (256 * C_B * C_t * C_Psi) ^ (Δ + 1) =
              (16 : ℝ) ^ (Δ + 1) * (16 * C_B * C_t * C_Psi) ^ (Δ + 1) := by
            rw [← mul_pow]; congr 1; ring
          have hmul : (256 * C_B * C_t * C_Psi) * (256 * C_B * C_t * C_Psi) ^ Δ =
              (256 * C_B * C_t * C_Psi) ^ (Δ + 1) := (pow_succ' _ _).symm
          calc C_Jinv * ((16 : ℝ) ^ (Δ + 1) * (M_B * M_J * (16 * C_B * C_t * C_Psi) ^ (Δ + 1) *
                ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ)))
              = C_Jinv * M_B * M_J * ((16 : ℝ) ^ (Δ + 1) * (16 * C_B * C_t * C_Psi) ^ (Δ + 1)) *
                  ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ) := by ring
            _ = C_Jinv * M_B * M_J * (256 * C_B * C_t * C_Psi) ^ (Δ + 1) *
                  ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ) := by rw [← h256]
            _ = C_Jinv * M_B * M_J * ((256 * C_B * C_t * C_Psi) * (256 * C_B * C_t * C_Psi) ^ Δ) *
                  ((Δ + 1 - (g0 + g1 + gT)).factorial : ℝ) := by rw [← hmul]
            _ = _ := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKPne
    refine ⟨0, 1, le_rfl, le_rfl, fun μ hμ a ha y hy => ?_⟩
    have hmem : ((μ, a), y) ∈ K_P := ⟨⟨hμ, ha⟩, hy⟩
    rw [hKPne] at hmem; exact False.elim hmem


private lemma sg2Analytic_star_integral
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (hOsgood : T_holo_osgood) (hIntFDeriv : T_holo_interval_integral_fderiv)
    {S_μ : Set E_μ} {D_t : Set ℂ} {W : Set G1ModPt}
    (hS : IsOpen S_μ) (hDt : IsOpen D_t)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    (hW : IsOpen W)
    {F : (E_μ × ℂ) × G1ModPt → ℂ}
    (hF : AnalyticOnNhd ℂ F ((S_μ ×ˢ D_t) ×ˢ W)) :
    AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        ∫ s in (0 : ℝ)..1, p.1.2 * F ((p.1.1, (s : ℂ) * p.1.2), p.2))
      ((S_μ ×ˢ D_t) ×ˢ W) := by
  intro p0 hp0
  have hopen_pre : IsOpen {q : ℝ × ℂ | (q.1 : ℂ) * q.2 ∈ D_t} :=
    hDt.preimage ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  obtain ⟨r0, hr0, _⟩ := Metric.isOpen_iff.mp hDt p0.1.2 hp0.1.2
  obtain ⟨r1, hr1pos, hr1sub⟩ : ∃ r1 > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ a ∈ Metric.ball p0.1.2 r1, (s : ℂ) * a ∈ D_t := by
    have hcov : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
        Metric.ball s δ ×ˢ Metric.ball p0.1.2 δ ⊆ {q : ℝ × ℂ | (q.1 : ℂ) * q.2 ∈ D_t} := by
      intro s hs
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hopen_pre (s, p0.1.2) (hDstar p0.1.2 hp0.1.2 s hs)
      refine ⟨δ, hδpos, fun q hq => hδsub ?_⟩
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq ⊢
      exact hq
    choose δ hδpos hδsub using hcov
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
      (fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then Metric.ball s (δ s h) else ∅)
      (fun s hs => by simp only [hs, ↓reduceDIte]; exact Metric.ball_mem_nhds s (hδpos s hs))
    have ht_ne : t.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have := ht_cov h0
      simp [hempty] at this
    let r1 : ℝ := t.inf' ht_ne (fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then δ s h else 1)
    have hr1pos : 0 < r1 := by
      rw [Finset.lt_inf'_iff]
      intro s hs
      have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ht_sub s hs
      simp only [hsm, ↓reduceDIte]
      exact hδpos s hsm
    refine ⟨r1, hr1pos, fun s hs a ha => ?_⟩
    have hmem := ht_cov hs
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨s0, hs0t, hsball⟩
    have hs0m : s0 ∈ Set.Icc (0 : ℝ) 1 := ht_sub s0 hs0t
    simp only [hs0m, ↓reduceDIte] at hsball
    have hr1le : r1 ≤ δ s0 hs0m := by
      have h0 : r1 ≤ (if h : s0 ∈ Set.Icc (0 : ℝ) 1 then δ s0 h else 1) :=
        Finset.inf'_le (f := fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then δ s h else 1) hs0t
      simpa [hs0m] using h0
    have ha_ball : a ∈ Metric.ball p0.1.2 (δ s0 hs0m) :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ha) hr1le)
    exact hδsub s0 hs0m (show (s, a) ∈ Metric.ball s0 (δ s0 hs0m) ×ˢ Metric.ball p0.1.2 (δ s0 hs0m) from ⟨hsball, ha_ball⟩)
  let r2 := min r0 r1
  have hr2 : 0 < r2 := lt_min hr0 hr1pos
  let Ω0 : Set ((E_μ × ℂ) × G1ModPt) := (S_μ ×ˢ Metric.ball p0.1.2 r2) ×ˢ W
  have hΩ0 : IsOpen Ω0 := (hS.prod Metric.isOpen_ball).prod hW
  have hp0_mem : p0 ∈ Ω0 := ⟨⟨hp0.1.1, Metric.mem_ball_self hr2⟩, hp0.2⟩
  let Φ : ((E_μ × ℂ) × G1ModPt) → ℝ → ℂ := fun p s => p.1.2 * F ((p.1.1, (s : ℂ) * p.1.2), p.2)
  have hmap_mem : ∀ p ∈ Ω0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((p.1.1, (s : ℂ) * p.1.2), p.2) ∈ (S_μ ×ˢ D_t) ×ˢ W := fun p hp s hs =>
    ⟨⟨hp.1.1, hr1sub s hs p.1.2 (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hp.1.2) (min_le_right _ _)))⟩, hp.2⟩
  have hcont : ContinuousOn (fun ps : ((E_μ × ℂ) × G1ModPt) × ℝ => Φ ps.1 ps.2) (Ω0 ×ˢ Set.Icc 0 1) := by
    rintro ⟨p, s⟩ ⟨hp, hs⟩
    have harg : ContinuousAt (fun ps : ((E_μ × ℂ) × G1ModPt) × ℝ =>
        ((ps.1.1.1, (ps.2 : ℂ) * ps.1.1.2), ps.1.2)) (p, s) :=
      ((continuousAt_fst.comp (continuousAt_fst.comp continuousAt_fst)).prodMk
        ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).mul
          (continuousAt_snd.comp (continuousAt_fst.comp continuousAt_fst)))).prodMk
        (continuousAt_snd.comp continuousAt_fst)
    exact ((continuousAt_snd.comp (continuousAt_fst.comp continuousAt_fst)).mul
      (ContinuousAt.comp (g := F)
        (f := fun ps : ((E_μ × ℂ) × G1ModPt) × ℝ => ((ps.1.1.1, (ps.2 : ℂ) * ps.1.1.2), ps.1.2))
        (hF _ (hmap_mem p hp s hs)).continuousAt harg)).continuousWithinAt
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun p => Φ p s) Ω0 := by
    intro s hs p hp
    have harg : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => ((x.1.1, (s : ℂ) * x.1.2), x.2)) p :=
      ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_const.mul (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd
    exact ((analyticAt_snd.comp analyticAt_fst).mul
      (AnalyticAt.comp (g := F)
        (f := fun x : (E_μ × ℂ) × G1ModPt => ((x.1.1, (s : ℂ) * x.1.2), x.2))
        (hF _ (hmap_mem p hp s hs)) harg)).differentiableAt.differentiableWithinAt
  exact hOsgood ((E_μ × ℂ) × G1ModPt) Ω0 _ hΩ0
    (hIntFDeriv ((E_μ × ℂ) × G1ModPt) Ω0 Φ 0 1 hΩ0 (by norm_num) hcont hdiff).1 p0 hp0_mem


private lemma sg2InterPrefix_stable (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm) :
    ∀ (r k : ℕ) (a : ℂ) (qt : G1ModPt), k ≤ r →
      g2InteractionPrefix B χ χInv lam J m r k a qt =
        g2InteractionPrefix B χ χInv lam J m k k a qt := by
  intro r
  induction r with
  | zero =>
    intro k a qt hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ r ih =>
    intro k a qt hk
    by_cases hkr : k ≤ r
    · simp only [g2InteractionPrefix, hkr, ↓reduceIte]
      exact ih k a qt hkr
    · have hkeq : k = r + 1 := by omega
      subst hkeq; rfl


private lemma sg2InterPrefix_succ_eq (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm)
    (r : ℕ) (a : ℂ) (qt : G1ModPt) :
    g2InteractionPrefix B χ χInv lam J m (r + 1) (r + 1) a qt =
      m (r + 1) qt.1 qt.2 +
        ∫ s in (0 : ℝ)..1,
          a * ∑ d ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
              (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
                (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                  (g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) ((s : ℂ) * a)))) qt := by
  have h1 : ¬ (r + 1 ≤ r) := by omega
  simp only [g2InteractionPrefix, h1, ↓reduceIte]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfn : g2InteractionPrefix B χ χInv lam J m r (r - d) ((s : ℂ) * a) =
      g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) ((s : ℂ) * a) :=
    funext fun w => sg2InterPrefix_stable B χ χInv lam J m r (r - d) ((s : ℂ) * a) w (Nat.sub_le r d)
  rw [hfn]


private lemma sg2InterPrefix_zero (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm)
    (r : ℕ) (qt : G1ModPt) :
    g2InteractionPrefix B χ χInv lam J m r r 0 qt = m r qt.1 qt.2 := by
  cases r with
  | zero => simp [g2InteractionPrefix]
  | succ r =>
    rw [sg2InterPrefix_succ_eq]
    simp [intervalIntegral.integral_zero]


private lemma sg2HigherDropOp_congr {W : Set G1ModPt} (hW : IsOpen W)
    (B : F1ZSym) (Δ : ℕ) {g₁ g₂ : G1ModPt → ℂ} (hfg : Set.EqOn g₁ g₂ W) :
    Set.EqOn (g2HigherDropOp B Δ g₁) (g2HigherDropOp B Δ g₂) W := by
  intro qt hqt
  unfold g2HigherDropOp
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun b0 _ => ?_
  dsimp only
  congr 1
  have hWeyl_congr : ∀ k : ℕ, ∀ {u v : G1ModPt → ℂ}, Set.EqOn u v W →
      Set.EqOn (g1WeylZ^[k] u) (g1WeylZ^[k] v) W := by
    intro k
    induction k with
    | zero => intro u v huv; exact huv
    | succ k ih =>
      intro u v huv x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hd : g1ModDt (g1WeylZ^[k] u) x = g1ModDt (g1WeylZ^[k] v) x :=
        sg2DirD_congr sg2DirT hW (ih huv) hx
      change -g1ModDt (g1WeylZ^[k] u) x + 1 / (2 * x.2) * (g1WeylZ^[k] u) x =
        -g1ModDt (g1WeylZ^[k] v) x + 1 / (2 * x.2) * (g1WeylZ^[k] v) x
      rw [hd, ih huv hx]
  exact hWeyl_congr h (fun x hx =>
    congrArg (fun z => x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) * z)
      (sg2ModIterQ_congr hW ![b0, Δ + 1 - l - h - b0] hfg hx)) hqt


private lemma sg2HigherDropOp_zero (B : F1ZSym) (Δ : ℕ) (qt : G1ModPt) :
    g2HigherDropOp B Δ (fun _ => 0) qt = 0 := by
  unfold g2HigherDropOp
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
    Finset.sum_eq_zero fun b0 _ => ?_
  have hQ0 : g1ModIterQ ![b0, Δ + 1 - l - h - b0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq]
    have hiter0 : ∀ (v : G1ModPt) (k : ℕ), (sg2DirD v)^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
      intro v k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        funext x; simp [sg2DirD]
    rw [hiter0, hiter0]
  have hW0 : ∀ k : ℕ, g1WeylZ^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x; simp [g1WeylZ, g1ModDt]
  have hmul0 : (fun x : G1ModPt => x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
      g1ModIterQ ![b0, Δ + 1 - l - h - b0] (fun _ => 0) x) = fun _ => 0 := by
    rw [hQ0]; funext x; simp
  dsimp only; rw [hmul0, hW0 h, mul_zero]


private lemma sg2InterPrefix_congr_m
    {D_t : Set ℂ} {W_loc V_B : Set G1Q}
    (hWloc : IsOpen W_loc) (hVB : IsOpen V_B)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hχ_cont : ∀ u ∈ D_t, ContinuousOn (χ u) V_B)
    (hχInv_mem : ∀ u ∈ D_t, ∀ q ∈ W_loc, χInv u q ∈ V_B)
    (hχ_inv : ∀ u ∈ D_t, ∀ q ∈ W_loc, χ u (χInv u q) = q)
    (_hlam_cont : ∀ u ∈ D_t, ContinuousOn (lam u) V_B)
    (hlam0 : ∀ u ∈ D_t, ∀ q ∈ V_B, lam u q ≠ 0)
    {m₁ m₂ : G1ModForm} (hm : g1ModEqOn (g1ConeDom W_loc) m₁ m₂) :
    ∀ (r : ℕ) (a : ℂ), a ∈ D_t → ∀ qt ∈ g1ConeDom W_loc,
      g2InteractionPrefix B χ χInv lam J m₁ r r a qt =
        g2InteractionPrefix B χ χInv lam J m₂ r r a qt := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a ha qt hqt
    cases r with
    | zero =>
      simp only [g2InteractionPrefix, ↓reduceIte]
      exact hm 0 qt hqt
    | succ r =>
      rw [sg2InterPrefix_succ_eq, sg2InterPrefix_succ_eq, hm (r + 1) qt hqt]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hus : (s : ℂ) * a ∈ D_t := hDstar a ha s hs
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdlt : r - d < r + 1 := by omega
      let q1 := χInv ((s : ℂ) * a) qt.1
      let t1 := (lam ((s : ℂ) * a) q1)⁻¹ * qt.2
      have hq1 : q1 ∈ V_B := hχInv_mem _ hus qt.1 hqt.1
      have hV1 : IsOpen {q ∈ V_B | χ ((s : ℂ) * a) q ∈ W_loc} :=
        (hχ_cont _ hus).isOpen_inter_preimage hVB hWloc
      have hq1_mem : q1 ∈ {q ∈ V_B | χ ((s : ℂ) * a) q ∈ W_loc} :=
        ⟨hq1, by rw [hχ_inv _ hus qt.1 hqt.1]; exact hqt.1⟩
      have ht1_ne : t1 ≠ 0 := mul_ne_zero (inv_ne_zero (hlam0 _ hus q1 hq1)) hqt.2
      unfold g2HalfFormPullInv
      congr 1
      refine sg2HigherDropOp_congr (sg2ConeDom_isOpen hV1) (B ((s : ℂ) * a)) (d + 1) ?_ ⟨hq1_mem, ht1_ne⟩
      intro w hw
      unfold g2HalfFormPull
      congr 1
      have hw_img : (χ ((s : ℂ) * a) w.1, lam ((s : ℂ) * a) w.1 * w.2) ∈ g1ConeDom W_loc :=
        ⟨hw.1.2, mul_ne_zero (hlam0 _ hus w.1 hw.1.1) hw.2⟩
      exact ih (r - d) hdlt ((s : ℂ) * a) hus _ hw_img


private lemma sg2InterPrefix_analytic
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1) (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    {S_μ : Set E_μ} {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hS : IsOpen S_μ) (hDt : IsOpen D_t)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    (hWdom : IsOpen W_dom) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B)
    (hχ_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χ μ a (χInv μ a q) = q)
    (hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0)
    (hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0)
    {m : E_μ → G1ModForm}
    (hmA : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom W_dom)) :
    ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        g2InteractionPrefix (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) (m p.1.1)
          r r p.1.2 p.2)
      ((S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom) := by
  let Ω : Set ((E_μ × ℂ) × G1ModPt) := (S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom
  have hΩ : IsOpen Ω := (hS.prod hDt).prod (sg2ConeDom_isOpen hWdom)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro p hp
      simp only [g2InteractionPrefix, ↓reduceIte]
      exact AnalyticAt.comp (g := fun x : E_μ × G1ModPt => m x.1 0 x.2.1 x.2.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1.1, x.2))
        (hmA 0 (p.1.1, p.2) ⟨hp.1.1, hp.2⟩) ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
    | succ r =>
      -- Rewrite integrand via sg2ConjHigherDrop_eq into a finite sum of analytic terms!
      let F : (E_μ × ℂ) × G1ModPt → ℂ := fun p =>
        ∑ d ∈ Finset.range (r + 1),
          ∑ g0 ∈ Finset.range (d + 3),
            ∑ g1 ∈ Finset.range (d + 3 - g0),
              ∑ gT ∈ Finset.range (d + 3 - g0 - g1),
                sg2ConjKernelCoeff (B p.1.1 p.1.2) (χ p.1.1 p.1.2) (χInv p.1.1 p.1.2)
                  (lam p.1.1 p.1.2) (J p.1.1 p.1.2) (d + 1) g0 g1 gT p.2 *
                  g1ModIterQ ![g0, g1] (g1ModIterT gT
                    (g2InteractionPrefix (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1)
                      (m p.1.1) (r - d) (r - d) p.1.2)) p.2
      have hFA : AnalyticOnNhd ℂ F Ω := by
        intro p hp
        refine Finset.analyticAt_fun_sum _ fun d _ =>
          Finset.analyticAt_fun_sum _ fun g0 _ =>
            Finset.analyticAt_fun_sum _ fun g1 _ =>
              Finset.analyticAt_fun_sum _ fun gT _ => ?_
        have hK := sg2ConjKernelCoeff_analyticOnNhd hS hDt hWdom hVB hrZ hrTheta
          hBA hχA hχInvA hlamA hJA hχInv_mem hlam0 hJ0 (d + 1) g0 g1 gT p hp
        have hPrev : AnalyticOnNhd ℂ
            (fun x : (E_μ × ℂ) × G1ModPt =>
              g2InteractionPrefix (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1)
                (m x.1.1) (r - d) (r - d) x.1.2 x.2) Ω := ih (r - d) (by omega)
        have hD := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 1) g1 hΩ
          (sg2DirD_param_iter_analyticOnNhd (sg2DirQ 0) g0 hΩ
            (sg2DirD_param_iter_analyticOnNhd sg2DirT gT hΩ hPrev)) p hp
        exact hK.mul (by simpa only [g1ModIterQ, g1ModIterT, Matrix.cons_val_zero, Matrix.cons_val_one,
          sg2ModDq_eq, sg2ModDt_eq] using hD)
      have hIntA := sg2Analytic_star_integral hOsgood hIntFDeriv hS hDt hDstar
        (sg2ConeDom_isOpen hWdom) hFA
      have hmA' : AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => m p.1.1 (r + 1) p.2.1 p.2.2) Ω := fun p hp =>
        AnalyticAt.comp (g := fun x : E_μ × G1ModPt => m x.1 (r + 1) x.2.1 x.2.2)
          (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1.1, x.2))
          (hmA (r + 1) (p.1.1, p.2) ⟨hp.1.1, hp.2⟩) ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
      have hEq : Set.EqOn
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2InteractionPrefix (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) (m p.1.1)
              (r + 1) (r + 1) p.1.2 p.2)
          (fun p : (E_μ × ℂ) × G1ModPt =>
            m p.1.1 (r + 1) p.2.1 p.2.2 + ∫ s in (0 : ℝ)..1, p.1.2 * F ((p.1.1, (s : ℂ) * p.1.2), p.2)) Ω := by
        intro p hp
        dsimp only
        rw [sg2InterPrefix_succ_eq]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hus : (s : ℂ) * p.1.2 ∈ D_t := hDstar p.1.2 hp.1.2 s hs
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        have hPrevA : AnalyticOnNhd ℂ
            (g2InteractionPrefix (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1)
              (m p.1.1) (r - d) (r - d) ((s : ℂ) * p.1.2)) (g1ConeDom W_dom) := by
          intro y hy
          exact AnalyticAt.comp
            (g := fun x : (E_μ × ℂ) × G1ModPt =>
              g2InteractionPrefix (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1)
                (m x.1.1) (r - d) (r - d) x.1.2 x.2)
            (f := fun y' : G1ModPt => ((p.1.1, (s : ℂ) * p.1.2), y'))
            (ih (r - d) (by omega) _ ⟨⟨hp.1.1, hus⟩, hy⟩) (analyticAt_const.prod analyticAt_id)
        have hχs : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ p.1.1 ((s : ℂ) * p.1.2) q i) V_B := fun i q hq =>
          AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
            (f := fun q' : G1Q => ((p.1.1, (s : ℂ) * p.1.2), q'))
            (hχA i _ ⟨⟨hp.1.1, hus⟩, hq⟩) (analyticAt_const.prod analyticAt_id)
        have hlams : AnalyticOnNhd ℂ (lam p.1.1 ((s : ℂ) * p.1.2)) V_B := fun q hq =>
          AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
            (f := fun q' : G1Q => ((p.1.1, (s : ℂ) * p.1.2), q'))
            (hlamA _ ⟨⟨hp.1.1, hus⟩, hq⟩) (analyticAt_const.prod analyticAt_id)
        have hJs : AnalyticOnNhd ℂ (J p.1.1 ((s : ℂ) * p.1.2)) V_B := fun q hq =>
          AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
            (f := fun q' : G1Q => ((p.1.1, (s : ℂ) * p.1.2), q'))
            (hJA _ ⟨⟨hp.1.1, hus⟩, hq⟩) (analyticAt_const.prod analyticAt_id)
        exact sg2ConjHigherDrop_eq hG1 hG2a hWdom hVB hχs hlams hJs
          (hlam0 p.1.1 hp.1.1 _ hus) hPrevA hp.2
          (hχInv_mem p.1.1 hp.1.1 _ hus p.2.1 hp.2.1) (hχ_inv p.1.1 hp.1.1 _ hus p.2.1 hp.2.1)
      intro p hp
      exact ((hmA' p hp).add (hIntA p hp)).congr
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun x hx => (hEq hx).symm)


private lemma sg2InterPrefix_homog
    {W_dom V_B : Set G1Q} {D_t : Set ℂ}
    (hWdom : IsOpen W_dom) (hVB : IsOpen V_B)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hχ_cont : ∀ u ∈ D_t, ContinuousOn (χ u) V_B)
    (hχInv_mem : ∀ u ∈ D_t, ∀ q ∈ W_dom, χInv u q ∈ V_B)
    (hχ_inv : ∀ u ∈ D_t, ∀ q ∈ W_dom, χ u (χInv u q) = q)
    (hlam0 : ∀ u ∈ D_t, ∀ q ∈ V_B, lam u q ≠ 0)
    {d : ℤ} {m : G1ModForm}
    (hmH : ∀ r : ℕ, g1ModIsHomog (d - (r : ℤ)) (g1ConeDom W_dom) (g1ModPiece m r))
    (hAna : ∀ r : ℕ, ∀ a ∈ D_t,
      AnalyticOnNhd ℂ (g2InteractionPrefix B χ χInv lam J m r r a) (g1ConeDom W_dom))
    (hχA : ∀ u ∈ D_t, ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ u q i) V_B)
    (hlamA : ∀ u ∈ D_t, AnalyticOnNhd ℂ (lam u) V_B)
    (hJA : ∀ u ∈ D_t, AnalyticOnNhd ℂ (J u) V_B) :
    ∀ (r : ℕ) (a : ℂ), a ∈ D_t →
      g1ModIsHomog (d - (r : ℤ)) (g1ConeDom W_dom) (g2InteractionPrefix B χ χInv lam J m r r a) := by
  -- Helper: g1ModIterQ preserves t-homogeneity and g1WeylZ lowers it by 1!
  have hDq_hom : ∀ (V : Set G1Q) (k : ℤ) (i : Fin 2) (g : G1ModPt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ g (g1ConeDom V) → g1ModIsHomog k (g1ConeDom V) g →
      g1ModIsHomog k (g1ConeDom V) (g1ModDq i g) := by
    intro V k i g _ hgA hgH qt hqt u hu
    have hqt' : (qt.1, u * qt.2) ∈ g1ConeDom V := ⟨hqt.1, mul_ne_zero hu hqt.2⟩
    rw [sg2ModDq_eq,
      sg2DirD_eq_deriv (sg2DirQ i) (hgA _ hqt').differentiableAt,
      sg2DirD_eq_deriv (sg2DirQ i) (hgA _ hqt).differentiableAt]
    have hev : (fun w : ℂ => g ((qt.1, u * qt.2) + w • sg2DirQ i)) =ᶠ[𝓝 (0 : ℂ)]
        (fun w : ℂ => u ^ k * g (qt + w • sg2DirQ i)) := by
      have hopen : IsOpen {w : ℂ | qt + w • sg2DirQ i ∈ g1ConeDom V} :=
        (sg2ConeDom_isOpen (by assumption)).preimage (continuous_const.add (continuous_id.smul continuous_const))
      refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hqt)) fun w hw => ?_
      have hpt : (qt.1, u * qt.2) + w • sg2DirQ i = ((qt + w • sg2DirQ i).1, u * (qt + w • sg2DirQ i).2) := by
        ext <;> simp [sg2DirQ]
      dsimp only
      rw [hpt, hgH _ hw u hu]
    have hg_at : AnalyticAt ℂ (fun w : ℂ => g (qt + w • sg2DirQ i)) 0 :=
      AnalyticAt.comp (g := g) (f := fun w : ℂ => qt + w • sg2DirQ i)
        (hgA _ (by simpa using hqt)) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    rw [hev.deriv_eq, deriv_const_mul _ hg_at.differentiableAt]
  have hIterQ_hom : ∀ (V : Set G1Q) (k : ℤ) (β : Fin 2 → ℕ) (g : G1ModPt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ g (g1ConeDom V) → g1ModIsHomog k (g1ConeDom V) g →
      g1ModIsHomog k (g1ConeDom V) (g1ModIterQ β g) := by
    intro V k β g hV hgA hgH
    have hiter : ∀ (i : Fin 2) (n : ℕ) (f : G1ModPt → ℂ),
        AnalyticOnNhd ℂ f (g1ConeDom V) → g1ModIsHomog k (g1ConeDom V) f →
        g1ModIsHomog k (g1ConeDom V) ((g1ModDq i)^[n] f) := by
      intro i n
      induction n with
      | zero => intro f _ hfH; exact hfH
      | succ n ihn =>
        intro f hfA hfH
        rw [Function.iterate_succ']
        exact hDq_hom V k i _ hV (by simpa only [sg2ModDq_eq] using sg2DirD_iter_analyticOnNhd (sg2DirQ i) n hfA)
          (ihn f hfA hfH)
    exact hiter 1 (β 1) _ (by simpa only [sg2ModDq_eq] using sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) hgA)
      (hiter 0 (β 0) g hgA hgH)
  have hWeylZ_hom : ∀ (V : Set G1Q) (k : ℤ) (g : G1ModPt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ g (g1ConeDom V) → g1ModIsHomog k (g1ConeDom V) g →
      g1ModIsHomog (k - 1) (g1ConeDom V) (g1WeylZ g) := by
    intro V k g hV hgA hgH qt hqt u hu
    have hqt' : (qt.1, u * qt.2) ∈ g1ConeDom V := ⟨hqt.1, mul_ne_zero hu hqt.2⟩
    unfold g1WeylZ
    have hdt : g1ModDt g (qt.1, u * qt.2) = u ^ (k - 1) * g1ModDt g qt := by
      rw [sg2ModDt_eq,
        sg2DirD_eq_deriv sg2DirT (hgA _ hqt').differentiableAt,
        sg2DirD_eq_deriv sg2DirT (hgA _ hqt).differentiableAt]
      have hopen : IsOpen {w : ℂ | qt + (u⁻¹ * w) • sg2DirT ∈ g1ConeDom V} :=
        (sg2ConeDom_isOpen hV).preimage (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))
      have hev : (fun w : ℂ => g ((qt.1, u * qt.2) + w • sg2DirT)) =ᶠ[𝓝 (0 : ℂ)]
          (fun w : ℂ => u ^ k * g (qt + (u⁻¹ * w) • sg2DirT)) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hqt)) fun w hw => ?_
        have hpt : (qt.1, u * qt.2) + w • sg2DirT = ((qt + (u⁻¹ * w) • sg2DirT).1, u * (qt + (u⁻¹ * w) • sg2DirT).2) := by
          ext
          · simp [sg2DirT]
          · simp [sg2DirT]; field_simp [hu]
        dsimp only
        rw [hpt, hgH _ hw u hu]
      rw [hev.deriv_eq]
      have hg0 : HasDerivAt (fun w : ℂ => g (qt + w • sg2DirT)) (deriv (fun w : ℂ => g (qt + w • sg2DirT)) (0 : ℂ)) (0 : ℂ) :=
        (AnalyticAt.comp (g := g) (f := fun w : ℂ => qt + w • sg2DirT) (x := (0 : ℂ))
          (hgA (qt + (0 : ℂ) • sg2DirT) (by simpa using hqt))
          (analyticAt_const.add (analyticAt_id.smul analyticAt_const))).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => u⁻¹ * w) u⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u⁻¹
      have hg0' : HasDerivAt (fun w : ℂ => g (qt + w • sg2DirT))
          (deriv (fun w : ℂ => g (qt + w • sg2DirT)) (0 : ℂ)) (u⁻¹ * (0 : ℂ)) := by
        simpa only [mul_zero] using hg0
      have hcomp : HasDerivAt (fun w : ℂ => u ^ k * g (qt + (u⁻¹ * w) • sg2DirT))
          (u ^ k * (deriv (fun w : ℂ => g (qt + w • sg2DirT)) (0 : ℂ) * u⁻¹)) (0 : ℂ) :=
        (hg0'.comp (0 : ℂ) hlin).const_mul (u ^ k)
      rw [hcomp.deriv, zpow_sub₀ hu k 1, zpow_one, div_eq_mul_inv]
      ring
    rw [hdt, hgH qt hqt u hu, zpow_sub₀ hu k 1, zpow_one]
    have ht0 : qt.2 ≠ 0 := hqt.2
    field_simp [hu, ht0]
  have hWeylZ_iter_hom : ∀ (V : Set G1Q) (hIdx : ℕ) (k : ℤ) (g : G1ModPt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ g (g1ConeDom V) → g1ModIsHomog k (g1ConeDom V) g →
      g1ModIsHomog (k - (hIdx : ℤ)) (g1ConeDom V) (g1WeylZ^[hIdx] g) := by
    intro V hIdx
    induction hIdx with
    | zero => intro k g _ _ hgH; simpa using hgH
    | succ hIdx ih =>
      intro k g hV hgA hgH
      rw [Function.iterate_succ']
      have hPrevA : AnalyticOnNhd ℂ (g1WeylZ^[hIdx] g) (g1ConeDom V) := by
        clear ih hgH; induction hIdx with
        | zero => exact hgA
        | succ n ihn =>
          rw [Function.iterate_succ']; intro x hx
          have hinv : AnalyticAt ℂ (fun y : G1ModPt => (1 : ℂ) / (2 * y.2)) x :=
            analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero (by norm_num) hx.2)
          exact ((sg2DirD_analyticOnNhd sg2DirT ihn x hx).neg).add (hinv.mul (ihn x hx))
      have hstep := hWeylZ_hom V (k - (hIdx : ℤ)) _ hV hPrevA (ih k g hV hgA hgH)
      have heq : k - (hIdx : ℤ) - 1 = k - ((hIdx + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hstep
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a ha
    cases r with
    | zero =>
      intro qt hqt u hu
      simp only [g2InteractionPrefix, ↓reduceIte]
      exact hmH 0 qt hqt u hu
    | succ r =>
      intro qt hqt u hu
      rw [sg2InterPrefix_succ_eq, sg2InterPrefix_succ_eq]
      have hm_eq := hmH (r + 1) qt hqt u hu
      change m (r + 1) qt.1 (u * qt.2) = u ^ (d - ((r + 1 : ℕ) : ℤ)) * m (r + 1) qt.1 qt.2 at hm_eq
      rw [hm_eq, mul_add]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hus : (s : ℂ) * a ∈ D_t := hDstar a ha s hs
      have hsum_eq :
          (∑ dIdx ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
              (g2HigherDropOp (B ((s : ℂ) * a)) (dIdx + 1)
                (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                  (g2InteractionPrefix B χ χInv lam J m (r - dIdx) (r - dIdx) ((s : ℂ) * a)))) (qt.1, u * qt.2)) =
          u ^ (d - ((r + 1 : ℕ) : ℤ)) *
          ∑ dIdx ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
              (g2HigherDropOp (B ((s : ℂ) * a)) (dIdx + 1)
                (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                  (g2InteractionPrefix B χ χInv lam J m (r - dIdx) (r - dIdx) ((s : ℂ) * a)))) qt := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun dIdx hdIdx => ?_
        have hdle : dIdx ≤ r := by have := Finset.mem_range.mp hdIdx; omega
        let V1 := {q ∈ V_B | χ ((s : ℂ) * a) q ∈ W_dom}
        have hV1 : IsOpen V1 := (hχ_cont _ hus).isOpen_inter_preimage hVB hWdom
        let q1 := χInv ((s : ℂ) * a) qt.1
        let t1 := (lam ((s : ℂ) * a) q1)⁻¹ * qt.2
        have hq1 : q1 ∈ V_B := hχInv_mem _ hus qt.1 hqt.1
        have hq1V1 : q1 ∈ V1 := ⟨hq1, by rw [hχ_inv _ hus qt.1 hqt.1]; exact hqt.1⟩
        have ht1 : t1 ≠ 0 := mul_ne_zero (inv_ne_zero (hlam0 _ hus q1 hq1)) hqt.2
        let g := g2InteractionPrefix B χ χInv lam J m (r - dIdx) (r - dIdx) ((s : ℂ) * a)
        have hgA : AnalyticOnNhd ℂ g (g1ConeDom W_dom) := hAna (r - dIdx) _ hus
        have hgH : g1ModIsHomog (d - ((r - dIdx : ℕ) : ℤ)) (g1ConeDom W_dom) g :=
          ih (r - dIdx) (by omega) _ hus
        have hUgA : AnalyticOnNhd ℂ (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g)
            (g1ConeDom V1) := fun w hw => by
          have hw_map : AnalyticAt ℂ (fun z : G1ModPt => (χ ((s : ℂ) * a) z.1, lam ((s : ℂ) * a) z.1 * z.2)) w :=
            (AnalyticAt.pi fun i => (hχA _ hus i w.1 hw.1.1).comp analyticAt_fst).prod
              (((hlamA _ hus w.1 hw.1.1).comp analyticAt_fst).mul analyticAt_snd)
          exact ((hJA _ hus w.1 hw.1.1).comp analyticAt_fst).mul
            ((hgA _ ⟨hw.1.2, mul_ne_zero (hlam0 _ hus w.1 hw.1.1) hw.2⟩).comp hw_map)
        have hUgH : g1ModIsHomog (d - ((r - dIdx : ℕ) : ℤ)) (g1ConeDom V1)
            (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g) := by
          intro w hw c hc
          unfold g2HalfFormPull
          have hmem : (χ ((s : ℂ) * a) w.1, lam ((s : ℂ) * a) w.1 * w.2) ∈ g1ConeDom W_dom :=
            ⟨hw.1.2, mul_ne_zero (hlam0 _ hus w.1 hw.1.1) hw.2⟩
          have heq : lam ((s : ℂ) * a) w.1 * (c * w.2) = c * (lam ((s : ℂ) * a) w.1 * w.2) := by ring
          rw [heq, hgH _ hmem c hc]; ring
        unfold g2HalfFormPullInv
        dsimp only
        have ht1_eq : (lam ((s : ℂ) * a) q1)⁻¹ * (u * qt.2) = u * t1 := by dsimp only [t1]; ring
        rw [ht1_eq]
        have hHD : g2HigherDropOp (B ((s : ℂ) * a)) (dIdx + 1)
              (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g) (q1, u * t1) =
            u ^ (d - ((r + 1 : ℕ) : ℤ)) *
            g2HigherDropOp (B ((s : ℂ) * a)) (dIdx + 1)
              (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g) (q1, t1) := by
          unfold g2HigherDropOp
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun hIdx hhIdx => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b0 hb0 => ?_
          have hlle : l ≤ dIdx + 2 := by have := Finset.mem_range.mp hl; omega
          have hhle : hIdx ≤ dIdx + 2 - l := by have := Finset.mem_range.mp hhIdx; omega
          have hb0le : b0 ≤ dIdx + 2 - l - hIdx := by have := Finset.mem_range.mp hb0; omega
          let b1 := dIdx + 1 + 1 - l - hIdx - b0
          let sExp : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
          have hQA : AnalyticOnNhd ℂ (g1ModIterQ ![b0, b1]
              (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g)) (g1ConeDom V1) :=
            sg2ModIterQT_analyticOnNhd ![b0, b1] 0 hUgA
          have hQH := hIterQ_hom V1 (d - ((r - dIdx : ℕ) : ℤ)) ![b0, b1] _ hV1 hUgA hUgH
          have hProdA : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ sExp *
              g1ModIterQ ![b0, b1] (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g) x)
              (g1ConeDom V1) := fun x hx =>
            ((sg2AnalyticAt_zpow sExp hx.2).comp analyticAt_snd).mul (hQA x hx)
          have hProdH : g1ModIsHomog (d - ((r - dIdx : ℕ) : ℤ) + sExp) (g1ConeDom V1)
              (fun x : G1ModPt => x.2 ^ sExp *
                g1ModIterQ ![b0, b1] (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) g) x) := by
            intro x hx c hc
            dsimp only
            rw [mul_zpow, hQH x hx c hc, zpow_add₀ hc]; ring
          have hZH := hWeylZ_iter_hom V1 hIdx (d - ((r - dIdx : ℕ) : ℤ) + sExp) _ hV1 hProdA hProdH
            (q1, t1) ⟨hq1V1, ht1⟩ u hu
          have hexp : d - ((r - dIdx : ℕ) : ℤ) + sExp - (hIdx : ℤ) = d - ((r + 1 : ℕ) : ℤ) := by
            dsimp only [sExp, b1]; omega
          rw [hexp] at hZH
          dsimp only; rw [hZH]; ring
        rw [hHD]; ring
      rw [hsum_eq]; ring


private def sg2InterTerm (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (m : G1ModForm) : ℕ → ℕ → ℂ → G1ModPt → ℂ
  | 0 => fun r _ qt => m r qt.1 qt.2
  | n + 1 => fun r a qt =>
      ∫ s in (0 : ℝ)..1,
        a * ∑ d ∈ Finset.range r,
          g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
            (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
              (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                (sg2InterTerm B χ χInv lam J m n (r - 1 - d) ((s : ℂ) * a)))) qt


private lemma sg2InterTerm_zero_of_lt (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm) :
    ∀ (n r : ℕ) (a : ℂ) (qt : G1ModPt), r < n →
      sg2InterTerm B χ χInv lam J m n r a qt = 0 := by
  intro n
  induction n with
  | zero => intro r _ _ h; omega
  | succ n ih =>
    intro r a qt hr
    unfold sg2InterTerm
    have hsum0 : ∀ s : ℝ, ∑ d ∈ Finset.range r,
        g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
          (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
            (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
              (sg2InterTerm B χ χInv lam J m n (r - 1 - d) ((s : ℂ) * a)))) qt = 0 := by
      intro s
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdlt : d < r := Finset.mem_range.mp hd
      have hlt : r - 1 - d < n := by omega
      have hfn : sg2InterTerm B χ χInv lam J m n (r - 1 - d) ((s : ℂ) * a) = fun _ => 0 :=
        funext fun w => ih (r - 1 - d) ((s : ℂ) * a) w hlt
      have hpull : g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a)) (fun _ => 0) = fun _ => 0 := by
        funext w; simp [g2HalfFormPull]
      rw [hfn, hpull]
      unfold g2HalfFormPullInv
      rw [sg2HigherDropOp_zero, mul_zero]
    simp [hsum0, intervalIntegral.integral_zero]


private lemma sg2InterTerm_analytic
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1) (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    {S_μ : Set E_μ} {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hS : IsOpen S_μ) (hDt : IsOpen D_t)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    (hWdom : IsOpen W_dom) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B)
    (hχ_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χ μ a (χInv μ a q) = q)
    (hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0)
    (hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0)
    {m : E_μ → G1ModForm}
    (hmA : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom W_dom)) :
    ∀ n r : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        sg2InterTerm (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) (m p.1.1)
          n r p.1.2 p.2)
      ((S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom) := by
  let Ω : Set ((E_μ × ℂ) × G1ModPt) := (S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom
  have hΩ : IsOpen Ω := (hS.prod hDt).prod (sg2ConeDom_isOpen hWdom)
  intro n
  induction n with
  | zero =>
    intro r p hp
    unfold sg2InterTerm
    exact AnalyticAt.comp (g := fun x : E_μ × G1ModPt => m x.1 r x.2.1 x.2.2)
      (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1.1, x.2))
      (hmA r (p.1.1, p.2) ⟨hp.1.1, hp.2⟩) ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
  | succ n ih =>
    intro r
    let F : (E_μ × ℂ) × G1ModPt → ℂ := fun p =>
      ∑ d ∈ Finset.range r,
        ∑ g0 ∈ Finset.range (d + 3),
          ∑ g1 ∈ Finset.range (d + 3 - g0),
            ∑ gT ∈ Finset.range (d + 3 - g0 - g1),
              sg2ConjKernelCoeff (B p.1.1 p.1.2) (χ p.1.1 p.1.2) (χInv p.1.1 p.1.2)
                (lam p.1.1 p.1.2) (J p.1.1 p.1.2) (d + 1) g0 g1 gT p.2 *
                g1ModIterQ ![g0, g1] (g1ModIterT gT
                  (sg2InterTerm (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1)
                    (m p.1.1) n (r - 1 - d) p.1.2)) p.2
    have hFA : AnalyticOnNhd ℂ F Ω := by
      intro p hp
      refine Finset.analyticAt_fun_sum _ fun d _ =>
        Finset.analyticAt_fun_sum _ fun g0 _ =>
          Finset.analyticAt_fun_sum _ fun g1 _ =>
            Finset.analyticAt_fun_sum _ fun gT _ => ?_
      have hK := sg2ConjKernelCoeff_analyticOnNhd hS hDt hWdom hVB hrZ hrTheta
        hBA hχA hχInvA hlamA hJA hχInv_mem hlam0 hJ0 (d + 1) g0 g1 gT p hp
      have hD := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 1) g1 hΩ
        (sg2DirD_param_iter_analyticOnNhd (sg2DirQ 0) g0 hΩ
          (sg2DirD_param_iter_analyticOnNhd sg2DirT gT hΩ (ih (r - 1 - d)))) p hp
      exact hK.mul (by simpa only [g1ModIterQ, g1ModIterT, Matrix.cons_val_zero, Matrix.cons_val_one,
        sg2ModDq_eq, sg2ModDt_eq] using hD)
    have hIntA := sg2Analytic_star_integral hOsgood hIntFDeriv hS hDt hDstar
      (sg2ConeDom_isOpen hWdom) hFA
    have hEq : Set.EqOn
        (fun p : (E_μ × ℂ) × G1ModPt =>
          sg2InterTerm (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) (m p.1.1)
            (n + 1) r p.1.2 p.2)
        (fun p : (E_μ × ℂ) × G1ModPt =>
          ∫ s in (0 : ℝ)..1, p.1.2 * F ((p.1.1, (s : ℂ) * p.1.2), p.2)) Ω := by
      intro p hp
      unfold sg2InterTerm
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hus : (s : ℂ) * p.1.2 ∈ D_t := hDstar p.1.2 hp.1.2 s hs
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      have hPrevA : AnalyticOnNhd ℂ
          (sg2InterTerm (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1)
            (m p.1.1) n (r - 1 - d) ((s : ℂ) * p.1.2)) (g1ConeDom W_dom) := fun y hy =>
        AnalyticAt.comp
          (g := fun x : (E_μ × ℂ) × G1ModPt =>
            sg2InterTerm (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1)
              (m x.1.1) n (r - 1 - d) x.1.2 x.2)
          (f := fun y' : G1ModPt => ((p.1.1, (s : ℂ) * p.1.2), y'))
          (ih (r - 1 - d) _ ⟨⟨hp.1.1, hus⟩, hy⟩) (analyticAt_const.prod analyticAt_id)
      have hχs : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ p.1.1 ((s : ℂ) * p.1.2) q i) V_B := fun i q hq =>
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
          (f := fun q' : G1Q => ((p.1.1, (s : ℂ) * p.1.2), q'))
          (hχA i _ ⟨⟨hp.1.1, hus⟩, hq⟩) (analyticAt_const.prod analyticAt_id)
      have hlams : AnalyticOnNhd ℂ (lam p.1.1 ((s : ℂ) * p.1.2)) V_B := fun q hq =>
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
          (f := fun q' : G1Q => ((p.1.1, (s : ℂ) * p.1.2), q'))
          (hlamA _ ⟨⟨hp.1.1, hus⟩, hq⟩) (analyticAt_const.prod analyticAt_id)
      have hJs : AnalyticOnNhd ℂ (J p.1.1 ((s : ℂ) * p.1.2)) V_B := fun q hq =>
        AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
          (f := fun q' : G1Q => ((p.1.1, (s : ℂ) * p.1.2), q'))
          (hJA _ ⟨⟨hp.1.1, hus⟩, hq⟩) (analyticAt_const.prod analyticAt_id)
      exact sg2ConjHigherDrop_eq hG1 hG2a hWdom hVB hχs hlams hJs
        (hlam0 p.1.1 hp.1.1 _ hus) hPrevA hp.2
        (hχInv_mem p.1.1 hp.1.1 _ hus p.2.1 hp.2.1) (hχ_inv p.1.1 hp.1.1 _ hus p.2.1 hp.2.1)
    intro p hp
    exact (hIntA p hp).congr
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun x hx => (hEq hx).symm)


private lemma sg2InterPrefix_eq_sum_interTerm
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1) (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    {S_μ : Set E_μ} {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hS : IsOpen S_μ) (hDt : IsOpen D_t)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    (hWdom : IsOpen W_dom) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B)
    (hχ_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χ μ a (χInv μ a q) = q)
    (hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0)
    (hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0)
    {m : E_μ → G1ModForm}
    (hmA : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom W_dom)) :
    ∀ (r : ℕ) (μ : E_μ), μ ∈ S_μ → ∀ (a : ℂ), a ∈ D_t → ∀ qt ∈ g1ConeDom W_dom,
      g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) r r a qt =
        ∑ n ∈ Finset.range (r + 1),
          sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n r a qt := by
  have hPreA := sg2InterPrefix_analytic hG1 hG2a hOsgood hIntFDeriv hS hDt hDstar hWdom hVB hrZ hrTheta
    hBA hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0 hmA
  have hTermA := sg2InterTerm_analytic hG1 hG2a hOsgood hIntFDeriv hS hDt hDstar hWdom hVB hrZ hrTheta
    hBA hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0 hmA
  have hΩ : IsOpen ((S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom) := (hS.prod hDt).prod (sg2ConeDom_isOpen hWdom)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro μ hμ a ha qt hqt
    cases r with
    | zero =>
      simp [g2InteractionPrefix, sg2InterTerm]
    | succ r =>
      rw [sg2InterPrefix_succ_eq, Finset.sum_range_succ']
      change m μ (r + 1) qt.1 qt.2 + _ = _ + m μ (r + 1) qt.1 qt.2
      rw [add_comm]
      congr 1
      -- Rewrite integrand as sum over n ∈ Finset.range (r + 1)
      have hint_eq : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          a * ∑ d ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
              (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                  (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) (r - d) (r - d) ((s : ℂ) * a)))) qt =
          ∑ n ∈ Finset.range (r + 1),
            a * ∑ d ∈ Finset.range (r + 1),
              g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                  (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                    (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a)))) qt := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hus : (s : ℂ) * a ∈ D_t := hDstar a ha s hs
        have hχs : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ μ ((s : ℂ) * a) q i) V_B := fun i q hq =>
          AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
            (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hχA i _ ⟨⟨hμ, hus⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id)
        have hlams : AnalyticOnNhd ℂ (lam μ ((s : ℂ) * a)) V_B := fun q hq =>
          AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
            (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hlamA _ ⟨⟨hμ, hus⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id)
        have hJs : AnalyticOnNhd ℂ (J μ ((s : ℂ) * a)) V_B := fun q hq =>
          AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
            (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hJA _ ⟨⟨hμ, hus⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id)
        have hterm_eq : ∀ d ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
              (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                  (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) (r - d) (r - d) ((s : ℂ) * a)))) qt =
            ∑ n ∈ Finset.range (r + 1),
              g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                  (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                    (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a)))) qt := by
          intro d hd
          have hPre_dA : AnalyticOnNhd ℂ
              (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) (r - d) (r - d) ((s : ℂ) * a))
              (g1ConeDom W_dom) := fun y hy =>
            AnalyticAt.comp
              (g := fun x : (E_μ × ℂ) × G1ModPt =>
                g2InteractionPrefix (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1)
                  (m x.1.1) (r - d) (r - d) x.1.2 x.2)
              (f := fun y' : G1ModPt => ((μ, (s : ℂ) * a), y'))
              (hPreA (r - d) _ ⟨⟨hμ, hus⟩, hy⟩) (analyticAt_const.prod analyticAt_id)
          have hT_dA : ∀ n : ℕ, AnalyticOnNhd ℂ
              (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a))
              (g1ConeDom W_dom) := fun n y hy =>
            AnalyticAt.comp
              (g := fun x : (E_μ × ℂ) × G1ModPt =>
                sg2InterTerm (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1)
                  (m x.1.1) n (r - d) x.1.2 x.2)
              (f := fun y' : G1ModPt => ((μ, (s : ℂ) * a), y'))
              (hTermA n (r - d) _ ⟨⟨hμ, hus⟩, hy⟩) (analyticAt_const.prod analyticAt_id)
          rw [sg2ConjHigherDrop_eq hG1 hG2a hWdom hVB hχs hlams hJs
            (hlam0 μ hμ _ hus) hPre_dA hqt (hχInv_mem μ hμ _ hus qt.1 hqt.1) (hχ_inv μ hμ _ hus qt.1 hqt.1)]
          have hsum_on : Set.EqOn
              (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) (r - d) (r - d) ((s : ℂ) * a))
              (fun y => ∑ n ∈ Finset.range (r + 1),
                sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a) y)
              (g1ConeDom W_dom) := by
            intro y hy
            rw [ih (r - d) (by omega) μ hμ ((s : ℂ) * a) hus y hy]
            refine (Finset.sum_subset (Finset.range_mono (by omega : r - d + 1 ≤ r + 1)) ?_)
            intro n _ hnot
            rw [Finset.mem_range] at hnot
            exact sg2InterTerm_zero_of_lt _ _ _ _ _ _ n (r - d) _ y (by omega)
          have hiter_sum : ∀ g0 g1 gT : ℕ,
              g1ModIterQ ![g0, g1] (g1ModIterT gT
                (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) (r - d) (r - d) ((s : ℂ) * a))) qt =
              ∑ n ∈ Finset.range (r + 1),
                g1ModIterQ ![g0, g1] (g1ModIterT gT
                  (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a))) qt := by
            intro g0 g1 gT
            have hWopen := sg2ConeDom_isOpen hWdom
            rw [sg2ModIterQ_congr hWopen ![g0, g1] (fun y hy => sg2ModIterT_congr hWopen gT hsum_on hy) hqt]
            unfold g1ModIterQ g1ModIterT
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq, sg2ModDt_eq]
            rw [sg2DirD_iter_congr (sg2DirQ 1) g1 hWopen (fun y hy =>
              sg2DirD_iter_congr (sg2DirQ 0) g0 hWopen (fun z hz =>
                sg2DirD_iter_finset_sum sg2DirT gT hWopen (Finset.range (r + 1))
                  (fun n w => sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a) w)
                  (fun n _ => hT_dA n) hz) hy) hqt]
            rw [sg2DirD_iter_congr (sg2DirQ 1) g1 hWopen (fun y hy =>
              sg2DirD_iter_finset_sum (sg2DirQ 0) g0 hWopen (Finset.range (r + 1))
                (fun n w => (sg2DirD sg2DirT)^[gT]
                  (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a)) w)
                (fun n _ => sg2DirD_iter_analyticOnNhd sg2DirT gT (hT_dA n)) hy) hqt]
            exact sg2DirD_iter_finset_sum (sg2DirQ 1) g1 hWopen (Finset.range (r + 1))
              (fun n w => (sg2DirD (sg2DirQ 0))^[g0] ((sg2DirD sg2DirT)^[gT]
                (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a))) w)
              (fun n _ => sg2DirD_iter_analyticOnNhd (sg2DirQ 0) g0
                (sg2DirD_iter_analyticOnNhd sg2DirT gT (hT_dA n))) hqt
          simp_rw [hiter_sum, Finset.mul_sum]
          have hswap : ∀ (s1 t1 : Finset ℕ) (F : ℕ → ℕ → ℂ),
              (∑ x ∈ s1, ∑ y ∈ t1, F x y) = ∑ y ∈ t1, ∑ x ∈ s1, F x y := fun _ _ _ => Finset.sum_comm
          simp_rw [hswap (Finset.range (d + 3 - _ - _)) (Finset.range (r + 1))]
          simp_rw [hswap (Finset.range (d + 3 - _)) (Finset.range (r + 1))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          exact (sg2ConjHigherDrop_eq hG1 hG2a hWdom hVB hχs hlams hJs
            (hlam0 μ hμ _ hus) (hT_dA n) hqt (hχInv_mem μ hμ _ hus qt.1 hqt.1)
            (hχ_inv μ hμ _ hus qt.1 hqt.1)).symm
        calc a * ∑ d ∈ Finset.range (r + 1), _
            = a * ∑ d ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1), _ := by
                congr 1; exact Finset.sum_congr rfl hterm_eq
          _ = a * ∑ n ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1), _ := by
                congr 1; exact Finset.sum_comm
          _ = ∑ n ∈ Finset.range (r + 1), a * ∑ d ∈ Finset.range (r + 1), _ := Finset.mul_sum _ _ _
      rw [intervalIntegral.integral_congr hint_eq]
      have hint_int : ∀ n ∈ Finset.range (r + 1), IntervalIntegrable
          (fun s : ℝ => a * ∑ d ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
              (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                  (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a)))) qt)
          MeasureTheory.volume 0 1 := by
        intro n _
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have heq_c : Set.EqOn
            (fun s : ℝ => a * ∑ d ∈ Finset.range (r + 1),
              g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                  (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                    (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a)))) qt)
            (fun s : ℝ => a * ∑ d ∈ Finset.range (r + 1),
              ∑ g0 ∈ Finset.range (d + 3), ∑ g1 ∈ Finset.range (d + 3 - g0), ∑ gT ∈ Finset.range (d + 3 - g0 - g1),
                sg2ConjKernelCoeff (B μ ((s : ℂ) * a)) (χ μ ((s : ℂ) * a)) (χInv μ ((s : ℂ) * a))
                  (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a)) (d + 1) g0 g1 gT qt *
                g1ModIterQ ![g0, g1] (g1ModIterT gT
                  (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a))) qt)
            (Set.Icc 0 1) := by
          intro s hs
          have hus : (s : ℂ) * a ∈ D_t := hDstar a ha s hs
          dsimp only; congr 1; refine Finset.sum_congr rfl fun d _ => ?_
          have hT_dA : AnalyticOnNhd ℂ
              (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((s : ℂ) * a))
              (g1ConeDom W_dom) := fun y hy =>
            AnalyticAt.comp
              (g := fun x : (E_μ × ℂ) × G1ModPt =>
                sg2InterTerm (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1)
                  (m x.1.1) n (r - d) x.1.2 x.2)
              (f := fun y' : G1ModPt => ((μ, (s : ℂ) * a), y'))
              (hTermA n (r - d) _ ⟨⟨hμ, hus⟩, hy⟩) (analyticAt_const.prod analyticAt_id)
          have hχs : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ μ ((s : ℂ) * a) q i) V_B := fun i q hq =>
            AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 i)
              (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hχA i _ ⟨⟨hμ, hus⟩, hq⟩)
              (analyticAt_const.prod analyticAt_id)
          have hlams : AnalyticOnNhd ℂ (lam μ ((s : ℂ) * a)) V_B := fun q hq =>
            AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
              (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hlamA _ ⟨⟨hμ, hus⟩, hq⟩)
              (analyticAt_const.prod analyticAt_id)
          have hJs : AnalyticOnNhd ℂ (J μ ((s : ℂ) * a)) V_B := fun q hq =>
            AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
              (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hJA _ ⟨⟨hμ, hus⟩, hq⟩)
              (analyticAt_const.prod analyticAt_id)
          exact sg2ConjHigherDrop_eq hG1 hG2a hWdom hVB hχs hlams hJs
            (hlam0 μ hμ _ hus) hT_dA hqt (hχInv_mem μ hμ _ hus qt.1 hqt.1) (hχ_inv μ hμ _ hus qt.1 hqt.1)
        refine ContinuousOn.congr ?_ heq_c
        intro s hs
        have hus : (s : ℂ) * a ∈ D_t := hDstar a ha s hs
        have hpath : ContinuousAt (fun x : ℝ => ((μ, (x : ℂ) * a), qt)) s :=
          (continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).prodMk
            continuousAt_const
        have hsum_cont : ContinuousAt (fun x : ℝ => ∑ d ∈ Finset.range (r + 1),
            ∑ g0 ∈ Finset.range (d + 3), ∑ g1 ∈ Finset.range (d + 3 - g0), ∑ gT ∈ Finset.range (d + 3 - g0 - g1),
              sg2ConjKernelCoeff (B μ ((x : ℂ) * a)) (χ μ ((x : ℂ) * a)) (χInv μ ((x : ℂ) * a))
                (lam μ ((x : ℂ) * a)) (J μ ((x : ℂ) * a)) (d + 1) g0 g1 gT qt *
              g1ModIterQ ![g0, g1] (g1ModIterT gT
                (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((x : ℂ) * a))) qt) s := by
          refine sg2ContinuousAt_finset_sum _ _ fun d _ => sg2ContinuousAt_finset_sum _ _ fun g0 _ =>
            sg2ContinuousAt_finset_sum _ _ fun g1 _ => sg2ContinuousAt_finset_sum _ _ fun gT _ => ?_
          have hK := (sg2ConjKernelCoeff_analyticOnNhd hS hDt hWdom hVB hrZ hrTheta
            hBA hχA hχInvA hlamA hJA hχInv_mem hlam0 hJ0 (d + 1) g0 g1 gT _ ⟨⟨hμ, hus⟩, hqt⟩).continuousAt.comp hpath
          have hD : ContinuousAt (fun x : ℝ =>
              g1ModIterQ ![g0, g1] (g1ModIterT gT
                (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - d) ((x : ℂ) * a))) qt) s :=
            (sg2DirD_param_iter_analyticOnNhd (sg2DirQ 1) g1 hΩ
              (sg2DirD_param_iter_analyticOnNhd (sg2DirQ 0) g0 hΩ
                (sg2DirD_param_iter_analyticOnNhd sg2DirT gT hΩ (hTermA n (r - d))))
              _ ⟨⟨hμ, hus⟩, hqt⟩).continuousAt.comp hpath
          exact hK.mul hD
        exact (continuousAt_const.mul hsum_cont).continuousWithinAt
      rw [intervalIntegral.integral_finsetSum hint_int]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [sg2InterTerm, Nat.add_sub_cancel]


private lemma sg2InterPrefix_uniform_gevrey
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1) (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    {S_μ : Set E_μ} {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hS : IsOpen S_μ) (hDt : IsOpen D_t)
    (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    (hWdom : IsOpen W_dom) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hB_ana : ∀ μ ∈ S_μ, ∀ a ∈ D_t, f1ZIsAnalytic 1 (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_t → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B))
    (hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B)
    (hχ_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χ μ a (χInv μ a q) = q)
    (hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0)
    (hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0)
    {m : E_μ → G1ModForm}
    (hmA : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom W_dom))
    (hm_gev : ∀ (K_μ : Set E_μ) (K_W : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W → K_W ⊆ g1ConeDom W_dom →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W m M A)
    {K_μ : Set E_μ} {K_a : Set ℂ} {K_W : Set G1ModPt}
    (hKμ : IsCompact K_μ) (hKμS : K_μ ⊆ S_μ)
    (hKa : IsCompact K_a) (hKaD : K_a ⊆ D_t)
    (hKaStar : ∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a)
    (hKW : IsCompact K_W) (hKWW : K_W ⊆ g1ConeDom W_dom) :
    ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W
      (fun p => g2InteractionEvol (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) p.2) M' A' := by
  have hWopen : IsOpen (g1ConeDom W_dom) := sg2ConeDom_isOpen hWdom
  obtain ⟨δ, hδ, hδle1, hKWt_comp, hKWt_sub⟩ := sg2CompactThick hWopen hKW hKWW
  let K_Wt : Set G1ModPt := {y : G1ModPt | ∃ x ∈ K_W, ‖y - x‖ ≤ δ}
  have hKsub : ∀ x ∈ K_W, ∀ y : G1ModPt, ‖y - x‖ ≤ δ → y ∈ g1ConeDom W_dom :=
    fun x hx y hyx => hKWt_sub ⟨x, hx, hyx⟩
  obtain ⟨M_m, A_m, hMm0, hAm0, hm_bd⟩ := hm_gev K_μ K_Wt hKμ hKμS hKWt_comp hKWt_sub
  obtain ⟨M_K, A_K, hMK0, hAK1, hK_bd⟩ := sg2ConjKernelCoeff_bound hG1 hG2a hVB hrZ hrTheta
    hB_ana hB_gev hχA hχInvA hlamA hJA hχInv_mem hlam0 hJ0
    hKμ hKμS hKa hKaD hKWt_comp hKWt_sub
  have hTermA := sg2InterTerm_analytic hG1 hG2a hOsgood hIntFDeriv hS hDt hDstar hWdom hVB hrZ hrTheta
    hBA hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0 hmA
  let C_e : ℝ := 2 * Real.exp 1
  have hCe1 : 1 ≤ C_e := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    dsimp only [C_e]; linarith
  let B_0 : ℝ := max (max 1 A_m) (128 * A_K * C_e ^ 2)
  have hB0_1 : 1 ≤ B_0 := (le_max_left _ _).trans (le_max_left _ _)
  have hAm_le : A_m ≤ B_0 := (le_max_right _ _).trans (le_max_left _ _)
  have hAK_le : 128 * A_K * C_e ^ 2 ≤ B_0 := le_max_right _ _
  let B_1 : ℝ := max 1 M_K
  have hB1_1 : 1 ≤ B_1 := le_max_left _ _
  have hMK_le : M_K ≤ B_1 := le_max_right _ _
  -- Nagumo-Cauchy induction on n for sg2InterTerm!
  have hTerm_bd : ∀ (n r : ℕ) (ρ : ℝ), 0 ≤ ρ → ρ < δ →
      ∀ μ ∈ K_μ, ∀ a ∈ K_a, ∀ y : G1ModPt, (∃ x ∈ K_W, ‖y - x‖ ≤ ρ) →
        ‖sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n r a y‖ ≤
          M_m * B_0 ^ r * B_1 ^ n * (‖a‖ ^ n / (n.factorial : ℝ)) *
            ((r + n).factorial : ℝ) * (δ - ρ) ^ (-((r + n : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero =>
      intro r ρ hρ0 hρlt μ hμ a _ y ⟨x, hx, hyx⟩
      unfold sg2InterTerm
      have hyKWt : y ∈ K_Wt := ⟨x, hx, hyx.trans hρlt.le⟩
      have h1 := (hm_bd μ hμ).2.2 r y hyKWt
      have hδρ_le1 : δ - ρ ≤ 1 := by linarith
      have hδρ_pos : 0 < δ - ρ := sub_pos.mpr hρlt
      have hpow_ge1 : (1 : ℝ) ≤ (δ - ρ) ^ (-(r : ℤ)) := by
        rw [zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hδρ_pos r)]
        exact pow_le_one₀ hδρ_pos.le hδρ_le1
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]
      calc ‖m μ r y.1 y.2‖ ≤ M_m * A_m ^ r * (r.factorial : ℝ) := h1
        _ ≤ M_m * B_0 ^ r * (r.factorial : ℝ) := by gcongr
        _ = (M_m * B_0 ^ r * (r.factorial : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (M_m * B_0 ^ r * (r.factorial : ℝ)) * (δ - ρ) ^ (-(r : ℤ)) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
        _ = M_m * B_0 ^ r * (r.factorial : ℝ) * (δ - ρ) ^ (-(r : ℤ)) := rfl
    | succ n ih =>
      intro r ρ hρ0 hρlt μ hμ a ha y ⟨x, hx, hyx⟩
      have hδρ_pos : 0 < δ - ρ := sub_pos.mpr hρlt
      have hδρ_le1 : δ - ρ ≤ 1 := by linarith
      have hyKWt : y ∈ K_Wt := ⟨x, hx, hyx.trans hρlt.le⟩
      have hyW : y ∈ g1ConeDom W_dom := hKWt_sub hyKWt
      have hsub_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖a * ∑ d ∈ Finset.range r,
            g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
              (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                  (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - 1 - d) ((s : ℂ) * a)))) y‖ ≤
          s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * (‖a‖ ^ (n + 1) / (n.factorial : ℝ)) *
            ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ))) := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hsa_Ka : (s : ℂ) * a ∈ K_a := hKaStar a ha s hs
        have hsa_Dt : (s : ℂ) * a ∈ D_t := hKaD hsa_Ka
        have hχs : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ μ ((s : ℂ) * a) q i) V_B := fun i q hq =>
          AnalyticAt.comp (g := fun z : (E_μ × ℂ) × G1Q => χ z.1.1 z.1.2 z.2 i)
            (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hχA i _ ⟨⟨hKμS hμ, hsa_Dt⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id)
        have hlams : AnalyticOnNhd ℂ (lam μ ((s : ℂ) * a)) V_B := fun q hq =>
          AnalyticAt.comp (g := fun z : (E_μ × ℂ) × G1Q => lam z.1.1 z.1.2 z.2)
            (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hlamA _ ⟨⟨hKμS hμ, hsa_Dt⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id)
        have hJs : AnalyticOnNhd ℂ (J μ ((s : ℂ) * a)) V_B := fun q hq =>
          AnalyticAt.comp (g := fun z : (E_μ × ℂ) × G1Q => J z.1.1 z.1.2 z.2)
            (f := fun q' : G1Q => ((μ, (s : ℂ) * a), q')) (hJA _ ⟨⟨hKμS hμ, hsa_Dt⟩, hq⟩)
            (analyticAt_const.prod analyticAt_id)
        have hnorm_sa : ‖(s : ℂ) * a‖ = s * ‖a‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have hd_bd : ∀ d ∈ Finset.range r,
            ‖g2HalfFormPullInv (χInv μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
              (g2HigherDropOp (B μ ((s : ℂ) * a)) (d + 1)
                (g2HalfFormPull (χ μ ((s : ℂ) * a)) (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a))
                  (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n (r - 1 - d) ((s : ℂ) * a)))) y‖ ≤
            ((1 / 2 : ℝ) ^ (d + 1)) * (s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * (‖a‖ ^ n / (n.factorial : ℝ)) *
              ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)))) := by
          intro d hd
          have hdlt : d < r := Finset.mem_range.mp hd
          let Δ := d + 1
          let r' := r - 1 - d
          have hr'_add : r' + Δ = r := by dsimp only [Δ, r']; omega
          have hT_A : AnalyticOnNhd ℂ
              (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n r' ((s : ℂ) * a)) (g1ConeDom W_dom) :=
            fun w hw => AnalyticAt.comp
              (g := fun z : (E_μ × ℂ) × G1ModPt =>
                sg2InterTerm (B z.1.1) (χ z.1.1) (χInv z.1.1) (lam z.1.1) (J z.1.1) (m z.1.1) n r' z.1.2 z.2)
              (f := fun w' : G1ModPt => ((μ, (s : ℂ) * a), w'))
              (hTermA n r' _ ⟨⟨hKμS hμ, hsa_Dt⟩, hw⟩) (analyticAt_const.prod analyticAt_id)
          rw [sg2ConjHigherDrop_eq hG1 hG2a hWdom hVB hχs hlams hJs
            (hlam0 μ (hKμS hμ) _ hsa_Dt) hT_A hyW
            (hχInv_mem μ (hKμS hμ) _ hsa_Dt y.1 hyW.1) (hχ_inv μ (hKμS hμ) _ hsa_Dt y.1 hyW.1)]
          let C_in : ℝ := M_m * B_0 ^ r' * B_1 ^ n * (‖(s : ℂ) * a‖ ^ n / (n.factorial : ℝ)) * ((r' + n).factorial : ℝ)
          have hCin0 : 0 ≤ C_in := by positivity
          have hT_bd : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < δ → ∀ w : G1ModPt, (∃ x' ∈ K_W, ‖w - x'‖ ≤ ρ') →
              ‖sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n r' ((s : ℂ) * a) w‖ ≤
                C_in * (δ - ρ') ^ (-((r' + n : ℕ) : ℤ)) :=
            fun ρ' hρ'0 hρ'lt w hw => ih r' ρ' hρ'0 hρ'lt μ hμ _ hsa_Ka w hw
          -- Bound each (g0, g1, gT) summand
          have htriple_bd : ∀ g0 ∈ Finset.range (Δ + 2), ∀ g1 ∈ Finset.range (Δ + 2 - g0),
              ∀ gT ∈ Finset.range (Δ + 2 - g0 - g1),
                ‖sg2ConjKernelCoeff (B μ ((s : ℂ) * a)) (χ μ ((s : ℂ) * a)) (χInv μ ((s : ℂ) * a))
                  (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a)) Δ g0 g1 gT y *
                  g1ModIterQ ![g0, g1] (g1ModIterT gT
                    (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n r' ((s : ℂ) * a))) y‖ ≤
                M_K * A_K ^ Δ * C_e ^ (2 * Δ) *
                  (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)) := by
            intro g0 hg0 g1 hg1 gT hgT
            have hi_le : g0 + g1 + gT ≤ Δ + 1 := by
              have := Finset.mem_range.mp hg0
              have := Finset.mem_range.mp hg1
              have := Finset.mem_range.mp hgT; omega
            let i := g0 + g1 + gT
            rw [norm_mul]
            have hK1 := hK_bd μ hμ _ hsa_Ka y hyKWt Δ g0 g1 gT (by dsimp only [Δ]; omega) hi_le
            have hD1 := sg2Nagumo_iterQT hWopen hδ hKsub hT_A hCin0 (p := r' + n) hT_bd g0 g1 gT
              ρ hρ0 hρlt y ⟨x, hx, hyx⟩
            have hfact_mul : ((Δ + 1 - i).factorial : ℝ) * (((r' + n + i).factorial : ℝ)) ≤
                ((r + (n + 1)).factorial : ℝ) := by
              have hnat : (Δ + 1 - i).factorial * (r' + n + i).factorial ≤ (r + (n + 1)).factorial := by
                have hsum : (Δ + 1 - i) + (r' + n + i) = r + (n + 1) := by omega
                simpa [hsum] using sg2Fact_mul_le (Δ + 1 - i) (r' + n + i)
              exact_mod_cast hnat
            have hCe_pow : C_e ^ i ≤ C_e ^ (2 * Δ) := by
              refine pow_le_pow_right₀ hCe1 ?_; dsimp only [i, Δ]; omega
            have hδ_pow : (δ - ρ) ^ (-((r' + n + i : ℕ) : ℤ)) ≤ (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)) := by
              rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
              refine pow_le_pow_right₀ ((one_le_inv₀ hδρ_pos).mpr hδρ_le1) ?_; omega
            have hrnf : ((r' + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hCin_simp : C_in * ((((r' + n + i).factorial : ℝ) / ((r' + n).factorial : ℝ))) =
                (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) * ((r' + n + i).factorial : ℝ) := by
              dsimp only [C_in]
              rw [hnorm_sa, mul_pow]
              have : ((r' + n).factorial : ℝ) * (((r' + n + i).factorial : ℝ) / ((r' + n).factorial : ℝ)) =
                  ((r' + n + i).factorial : ℝ) := mul_div_cancel₀ _ hrnf
              calc M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ)) * ((r' + n).factorial : ℝ) *
                    (((r' + n + i).factorial : ℝ) / ((r' + n).factorial : ℝ))
                  = M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ)) *
                      (((r' + n).factorial : ℝ) * (((r' + n + i).factorial : ℝ) / ((r' + n).factorial : ℝ))) := by ring
                _ = _ := by rw [this]
            calc ‖sg2ConjKernelCoeff _ _ _ _ _ Δ g0 g1 gT y‖ * ‖g1ModIterQ ![g0, g1] (g1ModIterT gT _) y‖
                ≤ (M_K * A_K ^ Δ * ((Δ + 1 - i).factorial : ℝ)) *
                    (C_e ^ i * C_in * (((r' + n + i).factorial : ℝ) / ((r' + n).factorial : ℝ)) *
                      (δ - ρ) ^ (-((r' + n + i : ℕ) : ℤ))) :=
                  mul_le_mul hK1 hD1 (norm_nonneg _) (by positivity)
              _ = M_K * A_K ^ Δ * C_e ^ i * ((Δ + 1 - i).factorial : ℝ) *
                    (C_in * (((r' + n + i).factorial : ℝ) / ((r' + n).factorial : ℝ))) *
                    (δ - ρ) ^ (-((r' + n + i : ℕ) : ℤ)) := by ring
              _ = M_K * A_K ^ Δ * C_e ^ i *
                    (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) *
                    (((Δ + 1 - i).factorial : ℝ) * ((r' + n + i).factorial : ℝ)) *
                    (δ - ρ) ^ (-((r' + n + i : ℕ) : ℤ)) := by rw [hCin_simp]; ring
              _ ≤ M_K * A_K ^ Δ * C_e ^ (2 * Δ) *
                    (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) *
                    ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)) := by
                  gcongr
          -- Sum over (g0, g1, gT): at most (Δ + 2)^3 ≤ 64^Δ terms
          let T3 : ℝ := M_K * A_K ^ Δ * C_e ^ (2 * Δ) *
              (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) *
              ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ))
          have hT3_0 : 0 ≤ T3 := by positivity
          have hcard : ((Δ + 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ Δ := by
            have hnat : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ 4 ^ k := fun k hk => by
              cases k with
              | zero => omega
              | succ k =>
                clear hk
                induction k with
                | zero => norm_num
                | succ k ihk =>
                  have : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
                  rw [pow_succ]; omega
            exact_mod_cast hnat Δ (by dsimp only [Δ]; omega)
          let S_tri : ℕ → ℕ → ℕ → ℂ := fun g0 g1 gT =>
            sg2ConjKernelCoeff (B μ ((s : ℂ) * a)) (χ μ ((s : ℂ) * a)) (χInv μ ((s : ℂ) * a))
              (lam μ ((s : ℂ) * a)) (J μ ((s : ℂ) * a)) Δ g0 g1 gT y *
            g1ModIterQ ![g0, g1] (g1ModIterT gT
              (sg2InterTerm (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (m μ) n r' ((s : ℂ) * a))) y
          have hsum3 : ‖∑ g0 ∈ Finset.range (Δ + 2), ∑ g1 ∈ Finset.range (Δ + 2 - g0),
              ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1), S_tri g0 g1 gT‖ ≤ (64 : ℝ) ^ Δ * T3 := by
            have h1 : ∀ g0 ∈ Finset.range (Δ + 2), ∀ g1 ∈ Finset.range (Δ + 2 - g0),
                ‖∑ gT ∈ Finset.range (Δ + 2 - g0 - g1), S_tri g0 g1 gT‖ ≤ (4 : ℝ) ^ Δ * T3 := fun g0 hg0 g1 hg1 => by
              have hle : Δ + 2 - g0 - g1 ≤ Δ + 2 := by omega
              calc ‖∑ gT ∈ Finset.range (Δ + 2 - g0 - g1), S_tri g0 g1 gT‖
                  ≤ ∑ _gT ∈ Finset.range (Δ + 2 - g0 - g1), T3 :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun gT hgT => htriple_bd g0 hg0 g1 hg1 gT hgT)
                _ = ((Δ + 2 - g0 - g1 : ℕ) : ℝ) * T3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ ((Δ + 2 : ℕ) : ℝ) * T3 := by gcongr
                _ ≤ (4 : ℝ) ^ Δ * T3 := by gcongr
            have h2 : ∀ g0 ∈ Finset.range (Δ + 2),
                ‖∑ g1 ∈ Finset.range (Δ + 2 - g0), ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1), S_tri g0 g1 gT‖ ≤
                  (4 : ℝ) ^ Δ * ((4 : ℝ) ^ Δ * T3) := fun g0 hg0 => by
              have hle : Δ + 2 - g0 ≤ Δ + 2 := by omega
              calc ‖∑ g1 ∈ Finset.range (Δ + 2 - g0), ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1), S_tri g0 g1 gT‖
                  ≤ ∑ _g1 ∈ Finset.range (Δ + 2 - g0), ((4 : ℝ) ^ Δ * T3) :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun g1 hg1 => h1 g0 hg0 g1 hg1)
                _ = ((Δ + 2 - g0 : ℕ) : ℝ) * ((4 : ℝ) ^ Δ * T3) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ ((Δ + 2 : ℕ) : ℝ) * ((4 : ℝ) ^ Δ * T3) := by gcongr
                _ ≤ (4 : ℝ) ^ Δ * ((4 : ℝ) ^ Δ * T3) := by gcongr
            calc ‖∑ g0 ∈ Finset.range (Δ + 2), ∑ g1 ∈ Finset.range (Δ + 2 - g0),
                    ∑ gT ∈ Finset.range (Δ + 2 - g0 - g1), S_tri g0 g1 gT‖
                ≤ ∑ _g0 ∈ Finset.range (Δ + 2), ((4 : ℝ) ^ Δ * ((4 : ℝ) ^ Δ * T3)) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun g0 hg0 => h2 g0 hg0)
              _ = ((Δ + 2 : ℕ) : ℝ) * ((4 : ℝ) ^ Δ * ((4 : ℝ) ^ Δ * T3)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (4 : ℝ) ^ Δ * ((4 : ℝ) ^ Δ * ((4 : ℝ) ^ Δ * T3)) := by gcongr
              _ = (64 : ℝ) ^ Δ * T3 := by
                  have h64 : (64 : ℝ) ^ Δ = (4 : ℝ) ^ Δ * (4 : ℝ) ^ Δ * (4 : ℝ) ^ Δ := by
                    have : (64 : ℝ) = 4 * 4 * 4 := by norm_num
                    rw [this, mul_pow, mul_pow]
                  rw [h64]; ring
          have hB0_step : (64 : ℝ) ^ Δ * A_K ^ Δ * C_e ^ (2 * Δ) ≤ ((1 / 2 : ℝ) ^ Δ) * B_0 ^ Δ := by
            rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ Δ
            linarith
          have hB0_pow : B_0 ^ Δ * B_0 ^ r' = B_0 ^ r := by rw [← pow_add, add_comm, hr'_add]
          calc ‖∑ g0 ∈ Finset.range (Δ + 2), _‖
              ≤ (64 : ℝ) ^ Δ * T3 := hsum3
            _ = M_K * ((64 : ℝ) ^ Δ * A_K ^ Δ * C_e ^ (2 * Δ)) *
                  (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)) := by
                dsimp only [T3]; ring
            _ ≤ B_1 * (((1 / 2 : ℝ) ^ Δ) * B_0 ^ Δ) *
                  (M_m * B_0 ^ r' * B_1 ^ n * (s ^ n * ‖a‖ ^ n / (n.factorial : ℝ))) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)) := by
                gcongr
            _ = ((1 / 2 : ℝ) ^ (d + 1)) * (s ^ n * (M_m * (B_0 ^ Δ * B_0 ^ r') * (B_1 * B_1 ^ n) *
                  (‖a‖ ^ n / (n.factorial : ℝ)) * ((r + (n + 1)).factorial : ℝ) *
                  (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)))) := by ring
            _ = ((1 / 2 : ℝ) ^ (d + 1)) * (s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) *
                  (‖a‖ ^ n / (n.factorial : ℝ)) * ((r + (n + 1)).factorial : ℝ) *
                  (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)))) := by rw [hB0_pow, ← pow_succ']
        have hgeom : ∑ d ∈ Finset.range r, ((1 / 2 : ℝ) ^ (d + 1)) ≤ 1 := by
          clear hd_bd
          induction r with
          | zero => simp
          | succ k ihk =>
            have hhalf : ∀ m : ℕ, ∑ d ∈ Finset.range m, ((1 / 2 : ℝ) ^ (d + 1)) = 1 - (1 / 2 : ℝ) ^ m := by
              intro m; induction m with
              | zero => simp
              | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
            rw [hhalf (k + 1)]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
            linarith
        rw [norm_mul]
        calc ‖a‖ * ‖∑ d ∈ Finset.range r, _‖
            ≤ ‖a‖ * ∑ d ∈ Finset.range r, ((1 / 2 : ℝ) ^ (d + 1)) *
                (s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * (‖a‖ ^ n / (n.factorial : ℝ)) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ)))) :=
              mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hd_bd)) (norm_nonneg _)
          _ = ‖a‖ * ((∑ d ∈ Finset.range r, ((1 / 2 : ℝ) ^ (d + 1))) *
                (s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * (‖a‖ ^ n / (n.factorial : ℝ)) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ))))) := by
                rw [← Finset.sum_mul]
          _ ≤ ‖a‖ * (1 * (s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * (‖a‖ ^ n / (n.factorial : ℝ)) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ))))) := by
                gcongr
          _ = s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * ((‖a‖ * ‖a‖ ^ n) / (n.factorial : ℝ)) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ))) := by ring
          _ = s ^ n * (M_m * B_0 ^ r * B_1 ^ (n + 1) * (‖a‖ ^ (n + 1) / (n.factorial : ℝ)) *
                  ((r + (n + 1)).factorial : ℝ) * (δ - ρ) ^ (-((r + (n + 1) : ℕ) : ℤ))) := by
                rw [← pow_succ']
      unfold sg2InterTerm
      refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun s hs => hsub_bd s (Set.Ioc_subset_Icc_self hs))
        (((continuous_id.pow n).mul continuous_const).intervalIntegrable 0 1)).trans ?_
      have hIs : ∫ s in (0 : ℝ)..1, s ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := by
          intro x _
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have h1 := (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ)
          convert h1 using 1; rw [Nat.add_sub_cancel]; field_simp [hn1]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_id.pow n).intervalIntegrable 0 1)]
        simp
      rw [intervalIntegral.integral_mul_const, hIs]
      refine le_of_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
  -- Evaluate at ρ = 0 and sum n = 0..r using sg2Part2_fact2!
  by_cases hKane : K_a.Nonempty
  · obtain ⟨aMax, _, haMax⟩ := hKa.exists_isMaxOn hKane continuous_norm.continuousOn
    let R_a : ℝ := max 1 ‖aMax‖
    have hRa1 : 1 ≤ R_a := le_max_left _ _
    let C_n : ℝ := max 1 (2 * B_1 * R_a * δ⁻¹)
    have hCn1 : 1 ≤ C_n := le_max_left _ _
    let A' : ℝ := 4 * B_0 * δ⁻¹ * C_n
    have hA'0 : 0 < A' := by positivity
    refine ⟨M_m, A', hMm0, hA'0, fun p hp => ⟨hMm0, hA'0, fun r y hy => ?_⟩⟩
    have hsum_eq := sg2InterPrefix_eq_sum_interTerm hG1 hG2a hOsgood hIntFDeriv hS hDt hDstar hWdom hVB hrZ hrTheta
      hBA hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0 hmA r p.1 (hKμS hp.1) p.2 (hKaD hp.2) y (hKWW hy)
    change ‖g2InteractionPrefix (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) r r p.2 y‖ ≤ _
    rw [hsum_eq]
    have hnorm_a : ‖p.2‖ ≤ R_a := (haMax hp.2).trans (le_max_right _ _)
    have hterm_r : ∀ n ∈ Finset.range (r + 1),
        ‖sg2InterTerm (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) n r p.2 y‖ ≤
          M_m * (2 * B_0 * δ⁻¹ * C_n) ^ r * (r.factorial : ℝ) := by
      intro n hn
      have hnle : n ≤ r := by have := Finset.mem_range.mp hn; omega
      have h0 := hTerm_bd n r 0 le_rfl hδ p.1 hp.1 p.2 hp.2 y ⟨y, hy, by simp⟩
      have hfn_le : ((r + n).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 : ℝ) ^ (r + n) * (r.factorial : ℝ) := by
        have h1 : Nat.choose (r + n) n * n.factorial * r.factorial = (r + n).factorial := by
          simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n r)
        have h2 : Nat.choose (r + n) n ≤ 2 ^ (r + n) := by
          calc Nat.choose (r + n) n ≤ ∑ k ∈ Finset.range (r + n + 1), Nat.choose (r + n) k :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            _ = 2 ^ (r + n) := Nat.sum_range_choose (r + n)
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (show (r + n).factorial ≤ 2 ^ (r + n) * r.factorial * n.factorial by
          rw [← h1]; calc Nat.choose (r + n) n * n.factorial * r.factorial
              = Nat.choose (r + n) n * r.factorial * n.factorial := by ring
            _ ≤ 2 ^ (r + n) * r.factorial * n.factorial :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
      have hδ0 : (δ - 0) ^ (-((r + n : ℕ) : ℤ)) = (δ⁻¹) ^ r * (δ⁻¹) ^ n := by
        rw [sub_zero, zpow_neg, zpow_natCast, ← inv_pow, pow_add]
      have hCn_pow : (2 * B_1 * R_a * δ⁻¹) ^ n ≤ C_n ^ r :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n).trans (pow_le_pow_right₀ hCn1 hnle)
      calc ‖sg2InterTerm _ _ _ _ _ _ n r p.2 y‖
          ≤ M_m * B_0 ^ r * B_1 ^ n * (‖p.2‖ ^ n / (n.factorial : ℝ)) *
              ((r + n).factorial : ℝ) * (δ - 0) ^ (-((r + n : ℕ) : ℤ)) := h0
        _ = M_m * B_0 ^ r * B_1 ^ n * ‖p.2‖ ^ n * (((r + n).factorial : ℝ) / (n.factorial : ℝ)) *
              ((δ⁻¹) ^ r * (δ⁻¹) ^ n) := by rw [hδ0]; ring
        _ ≤ M_m * B_0 ^ r * B_1 ^ n * R_a ^ n * ((2 : ℝ) ^ (r + n) * (r.factorial : ℝ)) *
              ((δ⁻¹) ^ r * (δ⁻¹) ^ n) := by gcongr
        _ = M_m * (2 * B_0 * δ⁻¹) ^ r * (2 * B_1 * R_a * δ⁻¹) ^ n * (r.factorial : ℝ) := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ M_m * (2 * B_0 * δ⁻¹) ^ r * C_n ^ r * (r.factorial : ℝ) := by gcongr
        _ = M_m * (2 * B_0 * δ⁻¹ * C_n) ^ r * (r.factorial : ℝ) := by rw [mul_pow]; ring
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      have hnat : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ihk => have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
      exact_mod_cast hnat r
    calc ‖∑ n ∈ Finset.range (r + 1), _‖
        ≤ ∑ _n ∈ Finset.range (r + 1), (M_m * (2 * B_0 * δ⁻¹ * C_n) ^ r * (r.factorial : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_r)
      _ = ((r + 1 : ℕ) : ℝ) * (M_m * (2 * B_0 * δ⁻¹ * C_n) ^ r * (r.factorial : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ r * (M_m * (2 * B_0 * δ⁻¹ * C_n) ^ r * (r.factorial : ℝ)) := by gcongr
      _ = M_m * A' ^ r * (r.factorial : ℝ) := by
          dsimp only [A']
          have h4 : (4 * B_0 * δ⁻¹ * C_n) ^ r = (2 : ℝ) ^ r * (2 * B_0 * δ⁻¹ * C_n) ^ r := by
            rw [← mul_pow]; congr 1; ring
          rw [h4]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKane
    refine ⟨0, 1, le_rfl, zero_lt_one, fun p hp => ?_⟩
    have hmem : p.2 ∈ K_a := hp.2
    rw [hKane] at hmem; exact False.elim hmem


/-- Constructive Stage-2b proof of `T_g_2b_inter_engine_v1`. -/
theorem S_g_2b_inter_engine_v1_v1
    (hG1 : T_g_1_local_model_v1)
    (hG2a : T_g_2a_leading_and_conj_v1)
    (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv) :
    T_g_2b_inter_engine_v1 := by
  refine ⟨⟨sg2InterPrefix_stable, sg2InterPrefix_succ_eq, sg2InterPrefix_zero⟩,
    ?_, ?_, ?_, ?_⟩
  · intro D_t W_loc V_B B χ χInv lam J m₁ m₂ hWloc hVB hDstar hχ_cont hχInv_mem hχ_inv hlam_cont hlam0 hm
    exact sg2InterPrefix_congr_m hWloc hVB hDstar hχ_cont hχInv_mem hχ_inv hlam_cont hlam0 hm
  · intro E_μ _ _ _ S_μ D_t W_dom V_B rZ rTheta B χ χInv lam J m hS hDt hDstar hWdom hVB hrZ hrTheta
      hBA hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0 hmA
    exact sg2InterPrefix_analytic hG1 hG2a hOsgood hIntFDeriv hS hDt hDstar hWdom hVB hrZ hrTheta
      hBA hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0 hmA
  · intro W_dom V_B D_t B χ χInv lam J d m hWdom hVB hDstar hχ_cont hχInv_mem hχ_inv hlam0
      hmH hAna hχA hlamA hJA
    exact sg2InterPrefix_homog hWdom hVB hDstar hχ_cont hχInv_mem hχ_inv hlam0 hmH hAna hχA hlamA hJA
  · intro E_μ _ _ _ S_μ D_t W_dom V_B rZ rTheta B χ χInv lam J m K_μ K_a K_W hS hDt hDstar
      hWdom hVB hrZ hrTheta hB_ana hBA hB_gev hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0
      hmA hm_gev hKμ hKμS hKa hKaD hKaStar hKW hKWW
    exact sg2InterPrefix_uniform_gevrey hG1 hG2a hOsgood hIntFDeriv hS hDt hDstar hWdom hVB
      hrZ hrTheta hB_ana hBA hB_gev hχA hχInvA hlamA hJA hχInv_mem hχ_inv hlam0 hJ0
      hmA hm_gev hKμ hKμS hKa hKaD hKaStar hKW hKWW

end ProjectiveTwistorEinsteinGerms.Cards
