module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2d_jets_and_witness_v1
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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of Stage-2d of Appendix G.2 (`S_g_2d_jets_and_witness_v1_v1`)

Constructive Stage-2d proof of `T_g_2d_jets_and_witness_v1`:
1. Finite parameter-jet compatibility (`g2ParamJetEq N μ0`) for holomorphic 1-parameter families
   of tangent skew operators, tangent cone flows, and analytic module sections, via uniform
   `O(|μ - μ0|^{N+1})` radial FTC bounds and 1D Cauchy estimates.
2. Concrete nontrivial witness `H(y, p) = y₀ p₀ + p₁ + y₀² p₀`, `B = f1OfDrop 1 (f1SkewLift H)`,
   `χ_a(q) = (q₀ + a, q₁)`, `λ_a = exp(-a)`, `J_a = 1`, proving exact skew-adjointness,
   tangent cone flow, `b = 1, v⁰ = 1, v¹ = 0`, and `S_1(u_0)_1(0, 1) = (exp 1 - 1) / 4 ≠ 0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

/-! ### 1. Basic Directional Derivative, Tube, and Parameter Helpers -/

private lemma sg2dFin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma sg2dFin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private def sg2dDirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def sg2dDirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def sg2dDirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)
private def sg2dDirT : G1ModPt := (0, 1)

private def sg2dDirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℂ f x v

private lemma sg2dDY_eq (i : Fin 3) : f1DY i = sg2dDirD (sg2dDirY i) := rfl
private lemma sg2dDP_eq (i : Fin 3) : f1DP i = sg2dDirD (sg2dDirP i) := rfl
private lemma sg2dModDq_eq (i : Fin 2) : g1ModDq i = sg2dDirD (sg2dDirQ i) := rfl
private lemma sg2dModDt_eq : g1ModDt = sg2dDirD sg2dDirT := rfl

private lemma sg2dDirD_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    ∀ ⦃x⦄, x ∈ U → sg2dDirD v f x = sg2dDirD v g x := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hfg⟩
  simp only [sg2dDirD, hev.fderiv_eq]

private lemma sg2dDirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    ∀ ⦃x⦄, x ∈ U → (sg2dDirD v)^[k] f x = (sg2dDirD v)^[k] g x := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg2dDirD_congr v hU (fun y hy => ih hy) hx

private lemma sg2dDirD_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (sg2dDirD v f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private lemma sg2dDirD_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (sg2dDirD v f) U :=
  fun x hx => sg2dDirD_analyticAt v (hf x hx)

private lemma sg2dDirD_iter_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((sg2dDirD v)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact sg2dDirD_analyticOnNhd v ih

private lemma sg2dDirD_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    sg2dDirD v (sg2dDirD w f) x = sg2dDirD w (sg2dDirD v f) x := by
  have hcont : ContDiffAt ℂ 2 f x := hf.contDiffAt.of_le le_top
  have hfd : fderiv ℂ (sg2dDirD w f) x = (fderiv ℂ (fderiv ℂ f) x).flip w := by
    have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ ℂ w) (fderiv ℂ f y))
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt).comp x hf.fderiv.differentiableAt.hasFDerivAt
    exact h1.fderiv
  have hfd2 : fderiv ℂ (sg2dDirD v f) x = (fderiv ℂ (fderiv ℂ f) x).flip v := by
    have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ f y))
        ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt).comp x hf.fderiv.differentiableAt.hasFDerivAt
    exact h1.fderiv
  simp only [sg2dDirD, hfd, hfd2, ContinuousLinearMap.flip_apply]
  exact hcont.isSymmSndFDerivAt (by simp) v w

private lemma sg2dDirD_iter_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) (a b : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃x⦄, x ∈ U → (sg2dDirD v)^[a] ((sg2dDirD w)^[b] f) x = (sg2dDirD w)^[b] ((sg2dDirD v)^[a] f) x := by
  have hstep : ∀ {g : E → ℂ}, AnalyticOnNhd ℂ g U →
      Set.EqOn (sg2dDirD v ((sg2dDirD w)^[b] g)) ((sg2dDirD w)^[b] (sg2dDirD v g)) U := by
    induction b with
    | zero => intro _ _ _ _; rfl
    | succ b ihb =>
      intro g hg y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [sg2dDirD_comm v w (sg2dDirD_iter_analyticOnNhd w b hg y hy)]
      exact sg2dDirD_congr w hU (fun z hz => ihb hg hz) hy
  induction a generalizing f with
  | zero => intro x _; rfl
  | succ a iha =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg2dDirD_congr v hU (fun y hy => iha hf hy) hx]
    exact hstep (sg2dDirD_iter_analyticOnNhd v a hf) hx

private lemma sg2dDirD_param_analyticOnNhd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {Ω : Set (P × E)} (hΩ : IsOpen Ω) {F : P × E → ℂ} (hF : AnalyticOnNhd ℂ F Ω) :
    AnalyticOnNhd ℂ (fun px : P × E => sg2dDirD v (fun y => F (px.1, y)) px.2) Ω := by
  have heq : Set.EqOn (fun px : P × E => sg2dDirD v (fun y => F (px.1, y)) px.2)
      (sg2dDirD ((0 : P), v) F) Ω := by
    intro px hpx
    have hL : HasFDerivAt (fun y : E => (px.1, y))
        ((0 : E →L[ℂ] P).prod (ContinuousLinearMap.id ℂ E)) px.2 :=
      (hasFDerivAt_const px.1 px.2).prodMk (hasFDerivAt_id px.2)
    have hcomp : HasFDerivAt (fun y : E => F (px.1, y))
        ((fderiv ℂ F px).comp ((0 : E →L[ℂ] P).prod (ContinuousLinearMap.id ℂ E))) px.2 :=
      (hF px hpx).differentiableAt.hasFDerivAt.comp px.2 hL
    have hfd := congrArg (fun L : E →L[ℂ] ℂ => L v) hcomp.fderiv
    simpa [sg2dDirD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hfd
  intro px hpx
  exact (sg2dDirD_analyticOnNhd ((0 : P), v) hF px hpx).congr
    (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hpx) fun y hy => (heq hy).symm)

private lemma sg2dDirD_param_iter_analyticOnNhd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {Ω : Set (P × E)} (hΩ : IsOpen Ω) {F : P × E → ℂ} (hF : AnalyticOnNhd ℂ F Ω) :
    AnalyticOnNhd ℂ (fun px : P × E => (sg2dDirD v)^[k] (fun y => F (px.1, y)) px.2) Ω := by
  induction k generalizing F with
  | zero => simpa using hF
  | succ k ih =>
    have h1 := sg2dDirD_param_analyticOnNhd v hΩ hF
    have h2 := ih h1
    intro px hpx
    have heq : (fun qx : P × E => (sg2dDirD v)^[k + 1] (fun y => F (qx.1, y)) qx.2) =
        fun qx : P × E => (sg2dDirD v)^[k] (fun y => sg2dDirD v (fun z => F (qx.1, z)) y) qx.2 := by
      ext qx; rw [Function.iterate_succ_apply]
    rw [heq]; exact h2 px hpx

private lemma sg2dIteratedDeriv_param_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {W : Set E} (hD : IsOpen D) (hW : IsOpen W)
    {F : ℂ × E → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ W)) (k : ℕ) :
    Set.EqOn (fun p : ℂ × E => iteratedDeriv k (fun u => F (u, p.2)) p.1)
      ((sg2dDirD ((1 : ℂ), (0 : E)))^[k] F) (D ×ˢ W) := by
  have hΩ : IsOpen (D ×ˢ W) := hD.prod hW
  have h1 : ∀ (G : ℂ × E → ℂ), AnalyticOnNhd ℂ G (D ×ˢ W) →
      Set.EqOn (fun p : ℂ × E => deriv (fun u => G (u, p.2)) p.1)
        (sg2dDirD ((1 : ℂ), (0 : E)) G) (D ×ˢ W) := by
    intro G hG p hp
    have hL : HasDerivAt (fun u : ℂ => (u, p.2)) ((1 : ℂ), (0 : E)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hG p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hL).deriv
  induction k generalizing F with
  | zero => intro p _; simp
  | succ k ih =>
    intro p hp
    dsimp only
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : (fun u => iteratedDeriv k (fun w => F (w, p.2)) u) =ᶠ[𝓝 p.1]
        (fun u => ((sg2dDirD ((1 : ℂ), (0 : E)))^[k] F) (u, p.2)) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp.1) fun u hu => ih hF (show (u, p.2) ∈ D ×ˢ W from ⟨hu, hp.2⟩)
    rw [hev.deriv_eq]
    exact h1 _ (sg2dDirD_iter_analyticOnNhd ((1 : ℂ), (0 : E)) k hF) hp

private lemma sg2dDirD_param_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {D : Set ℂ} {W : Set E} (hD : IsOpen D) (hW : IsOpen W)
    {F : ℂ × E → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ W)) (k m : ℕ)
    {a : ℂ} {x : E} (ha : a ∈ D) (hx : x ∈ W) :
    iteratedDeriv k (fun u : ℂ => (sg2dDirD v)^[m] (fun y => F (u, y)) x) a =
      (sg2dDirD v)^[m] (fun y => iteratedDeriv k (fun u : ℂ => F (u, y)) a) x := by
  have hΩ : IsOpen (D ×ˢ W) := hD.prod hW
  have hdv : ∀ (j : ℕ) (G : ℂ × E → ℂ), AnalyticOnNhd ℂ G (D ×ˢ W) →
      Set.EqOn (fun p : ℂ × E => (sg2dDirD v)^[j] (fun y => G (p.1, y)) p.2)
        ((sg2dDirD ((0 : ℂ), v))^[j] G) (D ×ˢ W) := by
    intro j
    induction j with
    | zero => intro G _ p _; rfl
    | succ j ih =>
      intro G hG p hp
      have h1 : Set.EqOn (fun q : ℂ × E => sg2dDirD v (fun y => G (q.1, y)) q.2)
          (sg2dDirD ((0 : ℂ), v) G) (D ×ˢ W) := by
        intro q hq
        have hL : HasFDerivAt (fun y : E => (q.1, y))
            ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E)) q.2 :=
          (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
        have hcomp : HasFDerivAt (fun y : E => G (q.1, y))
            ((fderiv ℂ G q).comp ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E))) q.2 :=
          (hG q hq).differentiableAt.hasFDerivAt.comp q.2 hL
        simpa [sg2dDirD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
          congrArg (fun L : E →L[ℂ] ℂ => L v) hcomp.fderiv
      have h1_ana := sg2dDirD_param_analyticOnNhd v hΩ hG
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact (ih _ h1_ana hp).trans (sg2dDirD_iter_congr ((0 : ℂ), v) j hΩ h1 hp)
  have hax : (a, x) ∈ D ×ˢ W := ⟨ha, hx⟩
  have hLHS : iteratedDeriv k (fun u : ℂ => (sg2dDirD v)^[m] (fun y => F (u, y)) x) a =
      ((sg2dDirD ((1 : ℂ), (0 : E)))^[k] ((sg2dDirD ((0 : ℂ), v))^[m] F)) (a, x) := by
    have hA := sg2dDirD_param_iter_analyticOnNhd v m hΩ hF
    have hstep := sg2dIteratedDeriv_param_eq hD hW hA k hax
    dsimp only at hstep
    rw [hstep]
    exact sg2dDirD_iter_congr ((1 : ℂ), (0 : E)) k hΩ (hdv m F hF) hax
  have hRHS : (sg2dDirD v)^[m] (fun y => iteratedDeriv k (fun u : ℂ => F (u, y)) a) x =
      ((sg2dDirD ((0 : ℂ), v))^[m] ((sg2dDirD ((1 : ℂ), (0 : E)))^[k] F)) (a, x) := by
    have hA : AnalyticOnNhd ℂ (fun p : ℂ × E => iteratedDeriv k (fun u => F (u, p.2)) p.1) (D ×ˢ W) := by
      intro p hp
      exact (sg2dDirD_iter_analyticOnNhd ((1 : ℂ), (0 : E)) k hF p hp).congr
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun q hq =>
          (sg2dIteratedDeriv_param_eq hD hW hF k hq).symm)
    have hstep := hdv m _ hA hax
    dsimp only at hstep
    rw [hstep]
    exact sg2dDirD_iter_congr ((0 : ℂ), v) m hΩ (sg2dIteratedDeriv_param_eq hD hW hF k) hax
  rw [hLHS, hRHS]
  exact sg2dDirD_iter_comm ((1 : ℂ), (0 : E)) ((0 : ℂ), v) k m hΩ hF hax

private def sg2dBaseQCLM (i : Fin 2) : G1Q →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i

private def sg2dCoordYCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def sg2dCoordPCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private lemma sg2dConeDom_isOpen {V : Set G1Q} (hV : IsOpen V) : IsOpen (g1ConeDom V) :=
  hV.prod isOpen_ne

private lemma sg2dTube_isOpen {V : Set G1Q} (hV : IsOpen V) {rZ rTheta : ℝ} :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage (sg2dCoordPCLM 0).continuous
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := by
    have hcont : Continuous g1BaseQ := by
      rw [continuous_pi_iff]
      intro i; rcases sg2dFin2_cases i with rfl | rfl
      · exact (sg2dCoordYCLM 1).continuous
      · exact (sg2dCoordYCLM 2).continuous
    exact hV.preimage hcont
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt (sg2dCoordYCLM 0).continuous.norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} :=
    (ContinuousOn.isOpen_inter_preimage
      ((sg2dCoordPCLM 1).continuous.continuousOn.div (sg2dCoordPCLM 0).continuous.continuousOn
        fun pt hpt => hpt).norm h1 isOpen_Iio)
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} :=
    (ContinuousOn.isOpen_inter_preimage
      ((sg2dCoordPCLM 2).continuous.continuousOn.div (sg2dCoordPCLM 0).continuous.continuousOn
        fun pt hpt => hpt).norm h1 isOpen_Iio)
  have heq : g1Tube V rZ rTheta =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | g1BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩
       ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} ∩
        {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, ⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2.1.2, h.2.2.2.2⟩⟩
  rw [heq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma sg2dTube_isConic {V : Set G1Q} {rZ rTheta : ℝ} :
    f1IsConic (g1Tube V rZ rTheta) := by
  intro pt hpt c hc
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma sg2dEmbed_mem_tube {V : Set G1Q} {rZ rTheta : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {q : G1Q} (hq : q ∈ V) : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta := by
  refine ⟨by simp, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have hqeq : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; rcases sg2dFin2_cases i with rfl | rfl <;> simp [g1BaseQ]
  rwa [hqeq]

private lemma sg2dAnalyticAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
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

private lemma sg2dSnd_zpow_analyticAt (k : ℤ) {qt : G1ModPt} (ht : qt.2 ≠ 0) :
    AnalyticAt ℂ (fun x : G1ModPt => x.2 ^ k) qt :=
  AnalyticAt.comp (g := fun w : ℂ => w ^ k) (f := Prod.snd) (sg2dAnalyticAt_zpow k ht) analyticAt_snd

/-! ### 2. Finite Parameter-Jet Engine (`g2ParamJetEq` ↔ `O(|μ - μ0|^{N+1})`) -/

private lemma sg2dIteratedDeriv_sub_zero {f g : ℂ → ℂ} {μ0 : ℂ}
    (hf : AnalyticAt ℂ f μ0) (hg : AnalyticAt ℂ g μ0) (k : ℕ) :
    iteratedDeriv k (fun μ => f μ - g μ) μ0 = iteratedDeriv k f μ0 - iteratedDeriv k g μ0 := by
  obtain ⟨U, hU, hfU⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨V, hV, hgV⟩ := hg.exists_ball_analyticOnNhd
  let r := min U V
  have hr : 0 < r := lt_min hU hV
  have hfB : AnalyticOnNhd ℂ f (Metric.ball μ0 r) :=
    hfU.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hgB : AnalyticOnNhd ℂ g (Metric.ball μ0 r) :=
    hgV.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hfB_iter : ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n f) (Metric.ball μ0 r) := by
    intro n; induction n with
    | zero => intro w hw; simpa [iteratedDeriv_zero] using hfB w hw
    | succ n ih => intro w hw; rw [iteratedDeriv_succ]; exact (ih w hw).deriv
  have hgB_iter : ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n g) (Metric.ball μ0 r) := by
    intro n; induction n with
    | zero => intro w hw; simpa [iteratedDeriv_zero] using hgB w hw
    | succ n ih => intro w hw; rw [iteratedDeriv_succ]; exact (ih w hw).deriv
  have hgen : ∀ n : ℕ, ∀ w ∈ Metric.ball μ0 r,
      iteratedDeriv n (fun μ => f μ - g μ) w = iteratedDeriv n f w - iteratedDeriv n g w := by
    intro n
    induction n with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : iteratedDeriv n (fun μ => f μ - g μ) =ᶠ[𝓝 w]
          fun z => iteratedDeriv n f z - iteratedDeriv n g z :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => ih z hz
      rw [hev.deriv_eq]
      exact deriv_fun_sub ((hfB_iter n w hw).differentiableAt)
        ((hgB_iter n w hw).differentiableAt)
  exact hgen k μ0 (Metric.mem_ball_self hr)

private lemma sg2dJet_radial_bound {g : ℂ → ℂ} {μ0 : ℂ} {r M : ℝ}
    (_hr : 0 < r) (hM : 0 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall μ0 r)) (m : ℕ)
    (hvan : ∀ k < m, iteratedDeriv k g μ0 = 0)
    (hbd : ∀ w ∈ Metric.closedBall μ0 r, ‖iteratedDeriv m g w‖ ≤ M) :
    ∀ w ∈ Metric.closedBall μ0 r, ‖g w‖ ≤ M * ‖w - μ0‖ ^ m := by
  induction m generalizing g with
  | zero =>
    intro w hw
    simpa only [pow_zero, mul_one, iteratedDeriv_zero] using hbd w hw
  | succ m ih =>
    have hg0 : g μ0 = 0 := by simpa using hvan 0 (Nat.succ_pos m)
    have hdg_ana : AnalyticOnNhd ℂ (deriv g) (Metric.closedBall μ0 r) :=
      fun w hw => (hg w hw).deriv
    have hdg_van : ∀ k < m, iteratedDeriv k (deriv g) μ0 = 0 := by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact hvan (k + 1) (Nat.succ_lt_succ hk)
    have hdg_bd : ∀ w ∈ Metric.closedBall μ0 r, ‖iteratedDeriv m (deriv g) w‖ ≤ M := by
      intro w hw
      rw [← iteratedDeriv_succ']
      exact hbd w hw
    have hih := ih hdg_ana hdg_van hdg_bd
    intro w hw
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, μ0 + (s : ℂ) * (w - μ0) ∈ Metric.closedBall μ0 r := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hs.1]
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      calc s * ‖w - μ0‖ ≤ 1 * r := mul_le_mul hs.2 hw (norm_nonneg _) zero_le_one
        _ = r := one_mul _
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => g (μ0 + (x : ℂ) * (w - μ0)))
          ((w - μ0) * deriv g (μ0 + (s : ℂ) * (w - μ0))) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hlin : HasDerivAt (fun x : ℝ => μ0 + (x : ℂ) * (w - μ0)) (w - μ0) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (w - μ0)).const_add μ0
      have hfd := ((hg _ (hseg s hs)).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have hc := hfd.comp_hasDerivAt s hlin
      change HasDerivAt (fun x : ℝ => g (μ0 + (x : ℂ) * (w - μ0))) _ s at hc
      have hder : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv g (μ0 + (s : ℂ) * (w - μ0))))) (w - μ0) =
          (w - μ0) * deriv g (μ0 + (s : ℂ) * (w - μ0)) := by simp
      rwa [hder] at hc
    have hint : IntervalIntegrable (fun s : ℝ => (w - μ0) * deriv g (μ0 + (s : ℂ) * (w - μ0)))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      have hc1 : ContinuousAt (fun x : ℝ => μ0 + (x : ℂ) * (w - μ0)) s :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (continuousAt_const.mul (ContinuousAt.comp (g := deriv g)
        (f := fun x : ℝ => μ0 + (x : ℂ) * (w - μ0)) (hdg_ana _ (hseg s hs)).continuousAt hc1)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
      add_zero, hg0, sub_zero] at hftc
    rw [← hftc]
    have hsub : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖(w - μ0) * deriv g (μ0 + (s : ℂ) * (w - μ0))‖ ≤ M * ‖w - μ0‖ ^ (m + 1) := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
      have h1 := hih _ (hseg s hsI)
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsI.1] at h1
      rw [norm_mul]
      have hsle : (s * ‖w - μ0‖) ^ m ≤ ‖w - μ0‖ ^ m := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m) (pow_le_one₀ hsI.1 hsI.2)
      calc ‖w - μ0‖ * ‖deriv g (μ0 + (s : ℂ) * (w - μ0))‖
          ≤ ‖w - μ0‖ * (M * (s * ‖w - μ0‖) ^ m) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ ‖w - μ0‖ * (M * ‖w - μ0‖ ^ m) := by gcongr
        _ = M * ‖w - μ0‖ ^ (m + 1) := by rw [pow_succ']; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hsub
    simpa [sub_zero, norm_one, mul_one] using hle

private lemma sg2dJet_uniform_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set ℂ} {W K : Set E} (hS : IsOpen S) (hW : IsOpen W)
    {μ0 : ℂ} (hμ0 : μ0 ∈ S) (hK : IsCompact K) (hKW : K ⊆ W)
    {H : ℂ × E → ℂ} (hHA : AnalyticOnNhd ℂ H (S ×ˢ W)) (N : ℕ)
    (hvan : ∀ x ∈ W, ∀ k ≤ N, iteratedDeriv k (fun μ => H (μ, x)) μ0 = 0) :
    ∃ r > 0, ∃ C ≥ 0, Metric.closedBall μ0 r ⊆ S ∧
      ∀ μ ∈ Metric.closedBall μ0 r, ∀ x ∈ K, ‖H (μ, x)‖ ≤ C * ‖μ - μ0‖ ^ (N + 1) := by
  obtain ⟨r0, hr0, hr0sub⟩ := Metric.isOpen_iff.mp hS μ0 hμ0
  let r := r0 / 2
  have hr : 0 < r := half_pos hr0
  have hrsub : Metric.closedBall μ0 r ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hr0sub
  let D_N : ℂ × E → ℂ := (sg2dDirD ((1 : ℂ), (0 : E)))^[N + 1] H
  have hDN_ana : AnalyticOnNhd ℂ D_N (S ×ˢ W) :=
    sg2dDirD_iter_analyticOnNhd ((1 : ℂ), (0 : E)) (N + 1) hHA
  let K_prod : Set (ℂ × E) := Metric.closedBall μ0 r ×ˢ K
  have hKprod : IsCompact K_prod := (isCompact_closedBall _ _).prod hK
  have hKprod_sub : K_prod ⊆ S ×ˢ W := Set.prod_mono hrsub hKW
  by_cases hKne : K_prod.Nonempty
  · have hcont : ContinuousOn (fun p : ℂ × E => ‖D_N p‖) K_prod :=
      fun p hp => (hDN_ana p (hKprod_sub hp)).continuousAt.norm.continuousWithinAt
    obtain ⟨pMax, _, hpMax⟩ := hKprod.exists_isMaxOn hKne hcont
    let C : ℝ := ‖D_N pMax‖
    refine ⟨r, hr, C, norm_nonneg _, hrsub, fun μ hμ x hx => ?_⟩
    have hxW : x ∈ W := hKW hx
    have hgx_ana : AnalyticOnNhd ℂ (fun w : ℂ => H (w, x)) (Metric.closedBall μ0 r) := fun w hw =>
      AnalyticAt.comp (g := H) (f := fun z : ℂ => (z, x)) (hHA (w, x) ⟨hrsub hw, hxW⟩)
        (analyticAt_id.prod analyticAt_const)
    have hgx_bd : ∀ w ∈ Metric.closedBall μ0 r, ‖iteratedDeriv (N + 1) (fun u => H (u, x)) w‖ ≤ C := by
      intro w hw
      have heq := sg2dIteratedDeriv_param_eq hS hW hHA (N + 1) (show (w, x) ∈ S ×ˢ W from ⟨hrsub hw, hxW⟩)
      dsimp only at heq
      rw [heq]
      exact hpMax ⟨hw, hx⟩
    exact sg2dJet_radial_bound hr (norm_nonneg _) hgx_ana (N + 1)
      (fun k hk => hvan x hxW k (Nat.lt_succ_iff.mp hk)) hgx_bd μ hμ
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨r, hr, 0, le_rfl, hrsub, fun μ hμ x hx => ?_⟩
    have hmem : (μ, x) ∈ K_prod := ⟨hμ, hx⟩
    rw [hKne] at hmem
    exact False.elim hmem

private lemma sg2dJetEq_to_bigO {f g : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf : AnalyticAt ℂ f μ0) (hg : AnalyticAt ℂ g μ0) (hjet : g2ParamJetEq N μ0 f g) :
    ∃ C ≥ 0, ∀ᶠ μ in 𝓝 μ0, ‖f μ - g μ‖ ≤ C * ‖μ - μ0‖ ^ (N + 1) := by
  obtain ⟨r1, hr1, hfB⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r2, hr2, hgB⟩ := hg.exists_ball_analyticOnNhd
  let r0 := min r1 r2
  have hr0 : 0 < r0 := lt_min hr1 hr2
  have hH_ana : AnalyticOnNhd ℂ (fun p : ℂ × Unit => f p.1 - g p.1) (Metric.ball μ0 r0 ×ˢ Set.univ) :=
    fun p hp =>
      ((hfB p.1 (Metric.ball_subset_ball (min_le_left _ _) hp.1)).comp analyticAt_fst).sub
      ((hgB p.1 (Metric.ball_subset_ball (min_le_right _ _) hp.1)).comp analyticAt_fst)
  obtain ⟨r, hr, C, hC, _, hbd⟩ := sg2dJet_uniform_bound Metric.isOpen_ball isOpen_univ
    (Metric.mem_ball_self hr0) isCompact_singleton (Set.subset_univ {()}) hH_ana N
    (fun _ _ k hk => by rw [sg2dIteratedDeriv_sub_zero hf hg k, hjet k hk, sub_self])
  refine ⟨C, hC, Filter.eventually_of_mem (Metric.ball_mem_nhds μ0 hr) fun μ hμ => ?_⟩
  exact hbd μ (Metric.ball_subset_closedBall hμ) () rfl

private lemma sg2dJetEq_of_bigO {f g : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf : AnalyticAt ℂ f μ0) (hg : AnalyticAt ℂ g μ0)
    (hO : ∃ C ≥ 0, ∀ᶠ μ in 𝓝 μ0, ‖f μ - g μ‖ ≤ C * ‖μ - μ0‖ ^ (N + 1)) :
    g2ParamJetEq N μ0 f g := by
  obtain ⟨C, hC, hEv⟩ := hO
  obtain ⟨r1, hr1, hEvSub⟩ := Metric.eventually_nhds_iff.mp hEv
  obtain ⟨r2, hr2, hfB⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r3, hr3, hgB⟩ := hg.exists_ball_analyticOnNhd
  let r0 := min (min r1 r2) r3 / 2
  have hr0 : 0 < r0 := half_pos (lt_min (lt_min hr1 hr2) hr3)
  let h : ℂ → ℂ := fun μ => f μ - g μ
  have hhA : AnalyticOnNhd ℂ h (Metric.closedBall μ0 r0) := by
    intro w hw
    have hr0_lt : r0 < min (min r1 r2) r3 := half_lt_self (lt_min (lt_min hr1 hr2) hr3)
    have hw_lt : dist w μ0 < min (min r1 r2) r3 := lt_of_le_of_lt (Metric.mem_closedBall.mp hw) hr0_lt
    exact (hfB w (lt_of_lt_of_le (lt_of_lt_of_le hw_lt (min_le_left _ _)) (min_le_right _ _))).sub
      (hgB w (lt_of_lt_of_le hw_lt (min_le_right _ _)))
  have hhBd : ∀ w ∈ Metric.closedBall μ0 r0, ‖h w‖ ≤ C * ‖w - μ0‖ ^ (N + 1) := by
    intro w hw
    have hr0_lt : r0 < min (min r1 r2) r3 := half_lt_self (lt_min (lt_min hr1 hr2) hr3)
    have hw_lt : dist w μ0 < r1 :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hw)
        (lt_of_lt_of_le hr0_lt
          ((min_le_left _ _).trans (min_le_left _ _)))
    exact hEvSub hw_lt
  intro k hk
  suffices h0 : iteratedDeriv k h μ0 = 0 by
    have hsub := sg2dIteratedDeriv_sub_zero hf hg k
    exact sub_eq_zero.mp (hsub.symm.trans h0)
  have hle_eps : ∀ ε : ℝ, 0 < ε → ε ≤ r0 →
      ‖iteratedDeriv k h μ0‖ ≤ (k.factorial : ℝ) * C * ε ^ (N + 1 - k) := by
    intro ε hε hεr0
    have hdiff : DiffContOnCl ℂ h (Metric.ball μ0 ε) :=
      ⟨fun w hw => (hhA w (Metric.closedBall_subset_closedBall hεr0 (Metric.ball_subset_closedBall hw))).differentiableAt.differentiableWithinAt,
       fun w hw => (hhA w (Metric.closedBall_subset_closedBall hεr0 (Metric.closure_ball_subset_closedBall hw))).continuousAt.continuousWithinAt⟩
    have hM : ∀ w ∈ Metric.sphere μ0 ε, ‖h w‖ ≤ C * ε ^ (N + 1) := by
      intro w hw
      have hdist : ‖w - μ0‖ = ε := by rwa [Metric.mem_sphere, dist_eq_norm] at hw
      have hmem : w ∈ Metric.closedBall μ0 r0 := by
        rw [Metric.mem_closedBall, dist_eq_norm, hdist]; exact hεr0
      simpa [hdist] using hhBd w hmem
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hε hdiff hM
    refine hcauchy.trans (le_of_eq ?_)
    have hsplit : N + 1 = k + (N + 1 - k) := by omega
    have hε0 : ε ≠ 0 := ne_of_gt hε
    conv_lhs => rw [hsplit, pow_add]
    field_simp [hε0]
  have hle_n : ∀ n : ℕ, ‖iteratedDeriv k h μ0‖ ≤
      (k.factorial : ℝ) * C * (r0 / ((n + 1 : ℕ) : ℝ)) ^ (N + 1 - k) := by
    intro n
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact hle_eps (r0 / ((n + 1 : ℕ) : ℝ)) (div_pos hr0 (by positivity)) (div_le_self hr0.le hn1)
  have htend : Filter.Tendsto (fun n : ℕ => (k.factorial : ℝ) * C * (r0 / ((n + 1 : ℕ) : ℝ)) ^ (N + 1 - k))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => r0 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := r0)).div_atTop
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hpow : Filter.Tendsto (fun n : ℕ => (r0 / ((n + 1 : ℕ) : ℝ)) ^ (N + 1 - k))
        Filter.atTop (nhds (0 ^ (N + 1 - k))) := h1.pow (N + 1 - k)
    have hpos : N + 1 - k ≠ 0 := by omega
    rw [zero_pow hpos] at hpow
    simpa using hpow.const_mul ((k.factorial : ℝ) * C)
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle_n)) (norm_nonneg _))

private lemma sg2dJetEq_mul {f₁ f₂ g₁ g₂ : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf₁ : AnalyticAt ℂ f₁ μ0) (hf₂ : AnalyticAt ℂ f₂ μ0)
    (hg₁ : AnalyticAt ℂ g₁ μ0) (hg₂ : AnalyticAt ℂ g₂ μ0)
    (hf : g2ParamJetEq N μ0 f₁ f₂) (hg : g2ParamJetEq N μ0 g₁ g₂) :
    g2ParamJetEq N μ0 (fun μ => f₁ μ * g₁ μ) (fun μ => f₂ μ * g₂ μ) := by
  obtain ⟨Cf, hCf, hEf⟩ := sg2dJetEq_to_bigO hf₁ hf₂ hf
  obtain ⟨Cg, hCg, hEg⟩ := sg2dJetEq_to_bigO hg₁ hg₂ hg
  have hBg1 : ∀ᶠ μ in 𝓝 μ0, ‖g₁ μ‖ ≤ ‖g₁ μ0‖ + 1 :=
    (hg₁.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))
  have hBf2 : ∀ᶠ μ in 𝓝 μ0, ‖f₂ μ‖ ≤ ‖f₂ μ0‖ + 1 :=
    (hf₂.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))
  refine sg2dJetEq_of_bigO (hf₁.mul hg₁) (hf₂.mul hg₂)
    ⟨Cf * (‖g₁ μ0‖ + 1) + (‖f₂ μ0‖ + 1) * Cg, by positivity, ?_⟩
  filter_upwards [hEf, hEg, hBg1, hBf2] with μ h1 h2 h3 h4
  calc ‖f₁ μ * g₁ μ - f₂ μ * g₂ μ‖
      = ‖(f₁ μ - f₂ μ) * g₁ μ + f₂ μ * (g₁ μ - g₂ μ)‖ := by ring_nf
    _ ≤ ‖(f₁ μ - f₂ μ) * g₁ μ‖ + ‖f₂ μ * (g₁ μ - g₂ μ)‖ := norm_add_le _ _
    _ = ‖f₁ μ - f₂ μ‖ * ‖g₁ μ‖ + ‖f₂ μ‖ * ‖g₁ μ - g₂ μ‖ := by rw [norm_mul, norm_mul]
    _ ≤ (Cf * ‖μ - μ0‖ ^ (N + 1)) * (‖g₁ μ0‖ + 1) + (‖f₂ μ0‖ + 1) * (Cg * ‖μ - μ0‖ ^ (N + 1)) :=
        add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
          (mul_le_mul h4 h2 (norm_nonneg _) (by positivity))
    _ = (Cf * (‖g₁ μ0‖ + 1) + (‖f₂ μ0‖ + 1) * Cg) * ‖μ - μ0‖ ^ (N + 1) := by ring

private lemma sg2dJetEq_add {f₁ f₂ g₁ g₂ : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf₁ : AnalyticAt ℂ f₁ μ0) (hf₂ : AnalyticAt ℂ f₂ μ0)
    (hg₁ : AnalyticAt ℂ g₁ μ0) (hg₂ : AnalyticAt ℂ g₂ μ0)
    (hf : g2ParamJetEq N μ0 f₁ f₂) (hg : g2ParamJetEq N μ0 g₁ g₂) :
    g2ParamJetEq N μ0 (fun μ => f₁ μ + g₁ μ) (fun μ => f₂ μ + g₂ μ) := by
  obtain ⟨Cf, hCf, hEf⟩ := sg2dJetEq_to_bigO hf₁ hf₂ hf
  obtain ⟨Cg, hCg, hEg⟩ := sg2dJetEq_to_bigO hg₁ hg₂ hg
  refine sg2dJetEq_of_bigO (hf₁.add hg₁) (hf₂.add hg₂) ⟨Cf + Cg, by positivity, ?_⟩
  filter_upwards [hEf, hEg] with μ h1 h2
  calc ‖f₁ μ + g₁ μ - (f₂ μ + g₂ μ)‖ = ‖(f₁ μ - f₂ μ) + (g₁ μ - g₂ μ)‖ := by ring_nf
    _ ≤ ‖f₁ μ - f₂ μ‖ + ‖g₁ μ - g₂ μ‖ := norm_add_le _ _
    _ ≤ Cf * ‖μ - μ0‖ ^ (N + 1) + Cg * ‖μ - μ0‖ ^ (N + 1) := add_le_add h1 h2
    _ = (Cf + Cg) * ‖μ - μ0‖ ^ (N + 1) := by ring

private lemma sg2dJetEq_finset_sum {ι : Type*} (s : Finset ι)
    {F₁ F₂ : ι → ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hA₁ : ∀ i ∈ s, AnalyticAt ℂ (F₁ i) μ0) (hA₂ : ∀ i ∈ s, AnalyticAt ℂ (F₂ i) μ0)
    (hJ : ∀ i ∈ s, g2ParamJetEq N μ0 (F₁ i) (F₂ i)) :
    g2ParamJetEq N μ0 (fun μ => ∑ i ∈ s, F₁ i μ) (fun μ => ∑ i ∈ s, F₂ i μ) := by
  classical
  induction s using Finset.induction with
  | empty => intro k _; simp
  | insert a t hat ih =>
    have h1 := ih (fun i hi => hA₁ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hA₂ i (Finset.mem_insert_of_mem hi)) (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
    have hsum := sg2dJetEq_add (hA₁ a (Finset.mem_insert_self a t)) (hA₂ a (Finset.mem_insert_self a t))
      (Finset.analyticAt_fun_sum t fun i hi => hA₁ i (Finset.mem_insert_of_mem hi))
      (Finset.analyticAt_fun_sum t fun i hi => hA₂ i (Finset.mem_insert_of_mem hi))
      (hJ a (Finset.mem_insert_self a t)) h1
    intro k hk
    have heq1 : (fun μ => ∑ i ∈ insert a t, F₁ i μ) = fun μ => F₁ a μ + ∑ i ∈ t, F₁ i μ :=
      funext fun μ => Finset.sum_insert hat
    have heq2 : (fun μ => ∑ i ∈ insert a t, F₂ i μ) = fun μ => F₂ a μ + ∑ i ∈ t, F₂ i μ :=
      funext fun μ => Finset.sum_insert hat
    rw [heq1, heq2]; exact hsum k hk

private lemma sg2dJetEq_inv {f₁ f₂ : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf₁ : AnalyticAt ℂ f₁ μ0) (hf₂ : AnalyticAt ℂ f₂ μ0)
    (hne : f₁ μ0 ≠ 0) (hf : g2ParamJetEq N μ0 f₁ f₂) :
    g2ParamJetEq N μ0 (fun μ => (f₁ μ)⁻¹) (fun μ => (f₂ μ)⁻¹) := by
  have heq0 : f₁ μ0 = f₂ μ0 := by simpa using hf 0 (Nat.zero_le N)
  have hne2 : f₂ μ0 ≠ 0 := heq0 ▸ hne
  obtain ⟨Cf, hCf, hEf⟩ := sg2dJetEq_to_bigO hf₁ hf₂ hf
  let c : ℝ := ‖f₁ μ0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hne)
  have hB1 : ∀ᶠ μ in 𝓝 μ0, c ≤ ‖f₁ μ‖ :=
    hf₁.continuousAt.norm.eventually (le_mem_nhds (by dsimp only [c]; linarith [norm_pos_iff.mpr hne]))
  have hB2 : ∀ᶠ μ in 𝓝 μ0, c ≤ ‖f₂ μ‖ :=
    hf₂.continuousAt.norm.eventually (le_mem_nhds (by dsimp only [c]; rw [← heq0]; linarith [norm_pos_iff.mpr hne]))
  refine sg2dJetEq_of_bigO (hf₁.inv hne) (hf₂.inv hne2) ⟨Cf / c ^ 2, by positivity, ?_⟩
  filter_upwards [hEf, hB1, hB2] with μ h1 h2 h3
  have hf10 : f₁ μ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc h2)
  have hf20 : f₂ μ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc h3)
  have hdiff : (f₁ μ)⁻¹ - (f₂ μ)⁻¹ = (f₂ μ - f₁ μ) / (f₁ μ * f₂ μ) := by field_simp [hf10, hf20]
  rw [hdiff, norm_div, norm_mul, norm_sub_rev]
  calc ‖f₁ μ - f₂ μ‖ / (‖f₁ μ‖ * ‖f₂ μ‖)
      ≤ (Cf * ‖μ - μ0‖ ^ (N + 1)) / (c * c) :=
        div_le_div₀ (by positivity) h1 (by positivity) (mul_le_mul h2 h3 hc.le (norm_nonneg _))
    _ = Cf / c ^ 2 * ‖μ - μ0‖ ^ (N + 1) := by rw [sq]; ring

private lemma sg2dLocal_lipschitz_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {S : Set ℂ} {W : Set E} (hS : IsOpen S) (hW : IsOpen W)
    {G : ℂ × E → ℂ} (hG : AnalyticOnNhd ℂ G (S ×ˢ W))
    {μ0 : ℂ} {w0 : E} (hμ0 : μ0 ∈ S) (hw0 : w0 ∈ W) :
    ∃ r > 0, ∃ L ≥ 0, Metric.closedBall μ0 r ⊆ S ∧ Metric.closedBall w0 r ⊆ W ∧
      ∀ μ ∈ Metric.closedBall μ0 r, ∀ w₁ ∈ Metric.closedBall w0 r, ∀ w₂ ∈ Metric.closedBall w0 r,
        ‖G (μ, w₁) - G (μ, w₂)‖ ≤ L * ‖w₁ - w₂‖ := by
  obtain ⟨r1, hr1, hr1sub⟩ := Metric.isOpen_iff.mp hS μ0 hμ0
  obtain ⟨r2, hr2, hr2sub⟩ := Metric.isOpen_iff.mp hW w0 hw0
  let r := min r1 r2 / 2
  have hr : 0 < r := half_pos (lt_min hr1 hr2)
  have hrS : Metric.closedBall μ0 r ⊆ S :=
    (Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self (lt_min hr1 hr2)) (min_le_left _ _))).trans hr1sub
  have hrW : Metric.closedBall w0 r ⊆ W :=
    (Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self (lt_min hr1 hr2)) (min_le_right _ _))).trans hr2sub
  let K : Set (ℂ × E) := Metric.closedBall μ0 r ×ˢ Metric.closedBall w0 r
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKne : K.Nonempty := ⟨(μ0, w0), Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self hr.le⟩
  have hKsub : K ⊆ S ×ˢ W := Set.prod_mono hrS hrW
  have hcont : ContinuousOn (fun p : ℂ × E => ‖fderiv ℂ G p‖) K :=
    fun p hp => (hG p (hKsub hp)).fderiv.continuousAt.norm.continuousWithinAt
  obtain ⟨pMax, _, hpMax⟩ := hK.exists_isMaxOn hKne hcont
  let L : ℝ := ‖fderiv ℂ G pMax‖
  refine ⟨r, hr, L, norm_nonneg _, hrS, hrW, fun μ hμ w₁ hw₁ w₂ hw₂ => ?_⟩
  let γ : ℝ → ℂ × E := fun s => (μ, w₂ + (s : ℂ) • (w₁ - w₂))
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ K := by
    intro s hs
    refine ⟨hμ, ?_⟩
    have hcomb : w₂ + (s : ℂ) • (w₁ - w₂) = (1 - s) • w₂ + s • w₁ := by
      simp only [Complex.coe_smul, sub_smul, one_smul, smul_sub]; abel
    change w₂ + (s : ℂ) • (w₁ - w₂) ∈ Metric.closedBall w0 r
    rw [hcomb]
    exact (convex_closedBall w0 r) hw₂ hw₁ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => G (γ x)) (fderiv ℂ G (γ s) ((0 : ℂ), w₁ - w₂)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hγd : HasDerivAt γ ((0 : ℂ), w₁ - w₂) s := by
      have h1 : HasDerivAt (fun x : ℝ => w₂ + (x : ℂ) • (w₁ - w₂)) (w₁ - w₂) s := by
        have hsm : HasDerivAt (fun x : ℝ => (x : ℂ) • (w₁ - w₂)) ((1 : ℂ) • (w₁ - w₂)) s :=
          Complex.ofRealCLM.hasDerivAt.smul_const (w₁ - w₂)
        simpa using hsm.const_add w₂
      exact (hasDerivAt_const s μ).prodMk h1
    exact ((hG _ (hKsub (hγ_mem s hs))).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγd
  have hint : IntervalIntegrable (fun s : ℝ => fderiv ℂ G (γ s) ((0 : ℂ), w₁ - w₂))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    have hγc : ContinuousAt γ s := continuousAt_const.prodMk
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.smul continuousAt_const))
    exact (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), w₁ - w₂)).continuous.continuousAt).comp
      ((hG _ (hKsub (hγ_mem s hs))).fderiv.continuousAt.comp hγc)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [γ, Complex.ofReal_one, one_smul, add_sub_cancel, Complex.ofReal_zero, zero_smul, add_zero] at hftc
  rw [← hftc]
  have hsub : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖fderiv ℂ G (γ s) ((0 : ℂ), w₁ - w₂)‖ ≤ L * ‖w₁ - w₂‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hmem := hγ_mem s (Set.Ioc_subset_Icc_self hs)
    calc ‖fderiv ℂ G (γ s) ((0 : ℂ), w₁ - w₂)‖
        ≤ ‖fderiv ℂ G (γ s)‖ * ‖((0 : ℂ), w₁ - w₂)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℂ G (γ s)‖ * ‖w₁ - w₂‖ := by simp [Prod.norm_def]
      _ ≤ L * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right (hpMax hmem) (norm_nonneg _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hsub
  simpa only [sub_zero, abs_one, mul_one] using hle

private lemma sg2dJetEq_comp_modPt
    {S : Set ℂ} {W : Set G1ModPt} (hS : IsOpen S) (hW : IsOpen W)
    {μ0 : ℂ} (hμ0 : μ0 ∈ S) {N : ℕ}
    {G₁ G₂ : ℂ × G1ModPt → ℂ} (hG₁ : AnalyticOnNhd ℂ G₁ (S ×ˢ W)) (hG₂ : AnalyticOnNhd ℂ G₂ (S ×ˢ W))
    (hG_jet : ∀ w ∈ W, g2ParamJetEq N μ0 (fun μ => G₁ (μ, w)) (fun μ => G₂ (μ, w)))
    {q₁ q₂ : ℂ → G1Q} {t₁ t₂ : ℂ → ℂ}
    (hq₁A : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => q₁ μ i) μ0)
    (hq₂A : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => q₂ μ i) μ0)
    (ht₁A : AnalyticAt ℂ t₁ μ0) (ht₂A : AnalyticAt ℂ t₂ μ0)
    (hq_jet : ∀ i : Fin 2, g2ParamJetEq N μ0 (fun μ => q₁ μ i) (fun μ => q₂ μ i))
    (ht_jet : g2ParamJetEq N μ0 t₁ t₂)
    (hw0 : (q₁ μ0, t₁ μ0) ∈ W) :
    g2ParamJetEq N μ0 (fun μ => G₁ (μ, (q₁ μ, t₁ μ))) (fun μ => G₂ (μ, (q₂ μ, t₂ μ))) := by
  let Ψ₁ : ℂ → G1ModPt := fun μ => (q₁ μ, t₁ μ)
  let Ψ₂ : ℂ → G1ModPt := fun μ => (q₂ μ, t₂ μ)
  have hΨ₁A : AnalyticAt ℂ Ψ₁ μ0 := (AnalyticAt.pi hq₁A).prod ht₁A
  have hΨ₂A : AnalyticAt ℂ Ψ₂ μ0 := (AnalyticAt.pi hq₂A).prod ht₂A
  have hΨ_eq0 : Ψ₁ μ0 = Ψ₂ μ0 := by
    ext
    · rename_i i; simpa [Ψ₁, Ψ₂] using hq_jet i 0 (Nat.zero_le N)
    · simpa [Ψ₁, Ψ₂] using ht_jet 0 (Nat.zero_le N)
  obtain ⟨rL, hrL, L, hL, hrLS, hrLW, hLip⟩ := sg2dLocal_lipschitz_snd hS hW hG₁ hμ0 hw0
  obtain ⟨rH, hrH, C_H, hCH, _, hHbd⟩ := sg2dJet_uniform_bound hS hW hμ0
    (isCompact_closedBall (Ψ₁ μ0) rL) hrLW
    (fun p hp => (hG₁ p hp).sub (hG₂ p hp)) N
    (fun w hw k hk => by
      have hG1w : AnalyticAt ℂ (fun μ : ℂ => G₁ (μ, w)) μ0 :=
        AnalyticAt.comp (g := G₁) (f := fun u : ℂ => (u, w)) (hG₁ (μ0, w) ⟨hμ0, hw⟩) (analyticAt_id.prod analyticAt_const)
      have hG2w : AnalyticAt ℂ (fun μ : ℂ => G₂ (μ, w)) μ0 :=
        AnalyticAt.comp (g := G₂) (f := fun u : ℂ => (u, w)) (hG₂ (μ0, w) ⟨hμ0, hw⟩) (analyticAt_id.prod analyticAt_const)
      change iteratedDeriv k (fun μ => G₁ (μ, w) - G₂ (μ, w)) μ0 = 0
      rw [sg2dIteratedDeriv_sub_zero hG1w hG2w k, hG_jet w hw k hk, sub_self])
  obtain ⟨Cq0, hCq0, hEq0⟩ := sg2dJetEq_to_bigO (hq₁A 0) (hq₂A 0) (hq_jet 0)
  obtain ⟨Cq1, hCq1, hEq1⟩ := sg2dJetEq_to_bigO (hq₁A 1) (hq₂A 1) (hq_jet 1)
  obtain ⟨Ct, hCt, hEt⟩ := sg2dJetEq_to_bigO ht₁A ht₂A ht_jet
  let C_Ψ : ℝ := max (max Cq0 Cq1) Ct
  have hCΨ : 0 ≤ C_Ψ := le_trans hCt (le_max_right _ _)
  have hΨ1_ball : ∀ᶠ μ in 𝓝 μ0, Ψ₁ μ ∈ Metric.closedBall (Ψ₁ μ0) rL :=
    hΨ₁A.continuousAt.eventually (Metric.closedBall_mem_nhds _ hrL)
  have hΨ2_ball : ∀ᶠ μ in 𝓝 μ0, Ψ₂ μ ∈ Metric.closedBall (Ψ₁ μ0) rL := by
    rw [hΨ_eq0]; exact hΨ₂A.continuousAt.eventually (Metric.closedBall_mem_nhds _ hrL)
  have hμ_rL : ∀ᶠ μ in 𝓝 μ0, μ ∈ Metric.closedBall μ0 rL := Metric.closedBall_mem_nhds _ hrL
  have hμ_rH : ∀ᶠ μ in 𝓝 μ0, μ ∈ Metric.closedBall μ0 rH := Metric.closedBall_mem_nhds _ hrH
  have hA1 : AnalyticAt ℂ (fun μ => G₁ (μ, Ψ₁ μ)) μ0 :=
    AnalyticAt.comp (g := G₁) (f := fun μ => (μ, Ψ₁ μ)) (hG₁ (μ0, Ψ₁ μ0) ⟨hμ0, hw0⟩)
      (analyticAt_id.prod hΨ₁A)
  have hA2 : AnalyticAt ℂ (fun μ => G₂ (μ, Ψ₂ μ)) μ0 :=
    AnalyticAt.comp (g := G₂) (f := fun μ => (μ, Ψ₂ μ)) (hG₂ (μ0, Ψ₂ μ0) ⟨hμ0, hΨ_eq0 ▸ hw0⟩)
      (analyticAt_id.prod hΨ₂A)
  refine sg2dJetEq_of_bigO hA1 hA2 ⟨L * C_Ψ + C_H, by positivity, ?_⟩
  filter_upwards [hEq0, hEq1, hEt, hΨ1_ball, hΨ2_ball, hμ_rL, hμ_rH] with μ h0 h1 ht hb1 hb2 hμ1 hμ2
  have hΨdiff : ‖Ψ₁ μ - Ψ₂ μ‖ ≤ C_Ψ * ‖μ - μ0‖ ^ (N + 1) := by
    rw [Prod.norm_def]
    refine max_le ?_ (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rcases sg2dFin2_cases i with rfl | rfl
    · exact h0.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
    · exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  calc ‖G₁ (μ, Ψ₁ μ) - G₂ (μ, Ψ₂ μ)‖
      = ‖(G₁ (μ, Ψ₁ μ) - G₁ (μ, Ψ₂ μ)) + (G₁ (μ, Ψ₂ μ) - G₂ (μ, Ψ₂ μ))‖ := by ring_nf
    _ ≤ ‖G₁ (μ, Ψ₁ μ) - G₁ (μ, Ψ₂ μ)‖ + ‖G₁ (μ, Ψ₂ μ) - G₂ (μ, Ψ₂ μ)‖ := norm_add_le _ _
    _ ≤ L * ‖Ψ₁ μ - Ψ₂ μ‖ + C_H * ‖μ - μ0‖ ^ (N + 1) :=
        add_le_add (hLip μ hμ1 (Ψ₁ μ) hb1 (Ψ₂ μ) hb2) (hHbd μ hμ2 (Ψ₂ μ) hb2)
    _ ≤ L * (C_Ψ * ‖μ - μ0‖ ^ (N + 1)) + C_H * ‖μ - μ0‖ ^ (N + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hΨdiff hL) le_rfl
    _ = (L * C_Ψ + C_H) * ‖μ - μ0‖ ^ (N + 1) := by ring

private lemma sg2dJetEq_comp_q
    {S : Set ℂ} {V : Set G1Q} (hS : IsOpen S) (hV : IsOpen V)
    {μ0 : ℂ} (hμ0 : μ0 ∈ S) {N : ℕ}
    {G₁ G₂ : ℂ × G1Q → ℂ} (hG₁ : AnalyticOnNhd ℂ G₁ (S ×ˢ V)) (hG₂ : AnalyticOnNhd ℂ G₂ (S ×ˢ V))
    (hG_jet : ∀ q ∈ V, g2ParamJetEq N μ0 (fun μ => G₁ (μ, q)) (fun μ => G₂ (μ, q)))
    {q₁ q₂ : ℂ → G1Q}
    (hq₁A : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => q₁ μ i) μ0)
    (hq₂A : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => q₂ μ i) μ0)
    (hq_jet : ∀ i : Fin 2, g2ParamJetEq N μ0 (fun μ => q₁ μ i) (fun μ => q₂ μ i))
    (hq0 : q₁ μ0 ∈ V) :
    g2ParamJetEq N μ0 (fun μ => G₁ (μ, q₁ μ)) (fun μ => G₂ (μ, q₂ μ)) := by
  have h1 := sg2dJetEq_comp_modPt hS (sg2dConeDom_isOpen hV) hμ0 (N := N)
    (G₁ := fun p : ℂ × G1ModPt => G₁ (p.1, p.2.1))
    (G₂ := fun p : ℂ × G1ModPt => G₂ (p.1, p.2.1))
    (fun p hp => AnalyticAt.comp (g := G₁) (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
      (hG₁ (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)))
    (fun p hp => AnalyticAt.comp (g := G₂) (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
      (hG₂ (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)))
    (fun w hw => hG_jet w.1 hw.1)
    hq₁A hq₂A analyticAt_const analyticAt_const hq_jet (fun _ _ => rfl) ⟨hq0, one_ne_zero⟩
  simpa using h1

private lemma sg2dHigherDropOp_analytic_param
    (hG1 : T_g_1_local_model_v1)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ω_P : Set P} {V_B : Set G1Q} {rZ rTheta : ℝ}
    (hΩP : IsOpen Ω_P) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : P → F1ZSym}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : P × F1PhasePt => B p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (Ω_P ×ˢ g1Tube V_B rZ rTheta))
    (Δ : ℕ) {g : P → G1ModPt → ℂ}
    (hgA : AnalyticOnNhd ℂ (fun p : P × G1ModPt => g p.1 p.2) (Ω_P ×ˢ g1ConeDom V_B)) :
    AnalyticOnNhd ℂ (fun p : P × G1ModPt => g2HigherDropOp (B p.1) Δ (g p.1) p.2)
      (Ω_P ×ˢ g1ConeDom V_B) := by
  have hUB : IsOpen (g1Tube V_B rZ rTheta) := sg2dTube_isOpen hVB
  have hW : IsOpen (g1ConeDom V_B) := sg2dConeDom_isOpen hVB
  have hW0 : ∀ qt ∈ g1ConeDom V_B, qt.2 ≠ 0 := fun _ h => h.2
  have htcA : ∀ (l h : ℕ) (β : Fin 2 → ℕ), AnalyticOnNhd ℂ
      (fun p : P × G1Q => g1SymTaylorCoeff 1 (B p.1) l h β p.2) (Ω_P ×ˢ V_B) := by
    intro l h β ⟨a, q⟩ ⟨ha, hq⟩
    have hD1 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirP 2) (β 1) (hΩP.prod hUB) (hBA l)
    have hD2 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirP 1) (β 0) (hΩP.prod hUB) hD1
    have hD3 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirY 0) h (hΩP.prod hUB) hD2
    have hemb : AnalyticAt ℂ
        (fun p : P × G1Q => (p.1, ((![0, p.2 0, p.2 1], ![1, 0, 0]) : F1PhasePt))) (a, q) := by
      refine analyticAt_fst.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
      fin_cases j
      · change AnalyticAt ℂ (fun _ : P × G1Q => (0 : ℂ)) (a, q); exact analyticAt_const
      · change AnalyticAt ℂ (fun p : P × G1Q => sg2dBaseQCLM 0 p.2) (a, q)
        exact ((sg2dBaseQCLM 0).analyticAt q).comp analyticAt_snd
      · change AnalyticAt ℂ (fun p : P × G1Q => sg2dBaseQCLM 1 p.2) (a, q)
        exact ((sg2dBaseQCLM 1).analyticAt q).comp analyticAt_snd
    have hfn : (fun p : P × G1Q => g1SymTaylorCoeff 1 (B p.1) l h β p.2) =
        fun p => ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
          ((sg2dDirD (sg2dDirY 0))^[h] ((sg2dDirD (sg2dDirP 1))^[β 0]
            ((sg2dDirD (sg2dDirP 2))^[β 1] (fun x : F1PhasePt => B p.1 (1 - (l : ℤ)) x.1 x.2))))
          (![0, p.2 0, p.2 1], ![1, 0, 0]) := funext fun p => by
      unfold g1SymTaylorCoeff f1ZPiece; simp only [sg2dDY_eq, sg2dDP_eq]
    rw [hfn]
    exact analyticAt_const.mul (AnalyticAt.comp
      (g := fun p : P × F1PhasePt =>
        ((sg2dDirD (sg2dDirY 0))^[h] ((sg2dDirD (sg2dDirP 1))^[β 0]
          ((sg2dDirD (sg2dDirP 2))^[β 1] (fun x : F1PhasePt => B p.1 (1 - (l : ℤ)) x.1 x.2)))) p.2)
      (f := fun p : P × G1Q => (p.1, ((![0, p.2 0, p.2 1], ![1, 0, 0]) : F1PhasePt)))
      (hD3 _ ⟨ha, sg2dEmbed_mem_tube hrZ hrTheta hq⟩) hemb)
  have hQ_ana : ∀ (β : Fin 2 → ℕ), AnalyticOnNhd ℂ
      (fun p : P × G1ModPt => g1ModIterQ β (g p.1) p.2) (Ω_P ×ˢ g1ConeDom V_B) := by
    intro β
    have h1 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirQ 0) (β 0) (hΩP.prod hW) hgA
    have h2 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirQ 1) (β 1) (hΩP.prod hW) h1
    simpa only [g1ModIterQ, sg2dModDq_eq] using h2
  intro p hp
  have hWeyl_eq : ∀ (h : ℕ) (s : ℤ) (β : Fin 2 → ℕ),
      AnalyticAt ℂ (fun x : P × G1ModPt =>
        (g1WeylZ^[h] (fun w => w.2 ^ s * g1ModIterQ β (g x.1) w)) x.2) p := by
    intro h s β
    have hsum : AnalyticAt ℂ (fun x : P × G1ModPt =>
        (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            x.2.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a (g1ModIterQ β (g x.1)) x.2) p := by
      refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ => ?_)
      have hT := sg2dDirD_param_iter_analyticOnNhd sg2dDirT a (hΩP.prod hW) (hQ_ana β) p hp
      have hpow := (sg2dSnd_zpow_analyticAt (s - (h : ℤ) + (a : ℤ)) hp.2.2).comp analyticAt_snd
      exact ((analyticAt_const.mul analyticAt_const).mul hpow).mul (by simpa only [g1ModIterT, sg2dModDt_eq] using hT)
    refine hsum.congr (Filter.eventuallyEq_of_mem ((hΩP.prod hW).mem_nhds hp) fun x hx => ?_)
    have hgxA : AnalyticOnNhd ℂ (g1ModIterQ β (g x.1)) (g1ConeDom V_B) := fun w hw =>
      AnalyticAt.comp (g := fun y : P × G1ModPt => g1ModIterQ β (g y.1) y.2)
        (f := fun w' : G1ModPt => (x.1, w')) (hQ_ana β (x.1, w) ⟨hx.1, hw⟩)
        (analyticAt_const.prod analyticAt_id)
    exact (hG1.2.1.2.2.2.2 (g1ConeDom V_B) (g1ModIterQ β (g x.1)) h s hW hW0 hgxA x.2 hx.2).symm
  unfold g2HigherDropOp
  refine Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun h _ =>
    Finset.analyticAt_fun_sum _ fun b0 _ => ?_
  have hc := AnalyticAt.comp (g := fun x : P × G1Q => g1SymTaylorCoeff 1 (B x.1) l h ![b0, Δ + 1 - l - h - b0] x.2)
    (f := fun x : P × G1ModPt => (x.1, x.2.1))
    (htcA l h ![b0, Δ + 1 - l - h - b0] (p.1, p.2.1) ⟨hp.1, hp.2.1⟩)
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  exact hc.mul (hWeyl_eq h (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) ![b0, Δ + 1 - l - h - b0])

private lemma sg2dJetEq_higherDropOp
    (hG1 : T_g_1_local_model_v1)
    {S : Set ℂ} {V : Set G1Q} {rZ rTheta : ℝ}
    (hS : IsOpen S) (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {μ0 : ℂ} (hμ0 : μ0 ∈ S) {N : ℕ}
    {B₁ B₂ : ℂ → F1ZSym}
    (hB₁A : ∀ l : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B₁ p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (S ×ˢ g1Tube V rZ rTheta))
    (hB₂A : ∀ l : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B₂ p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (S ×ˢ g1Tube V rZ rTheta))
    (hB_jet : ∀ l : ℕ, ∀ pt ∈ g1Tube V rZ rTheta,
      g2ParamJetEq N μ0 (fun μ => B₁ μ (1 - (l : ℤ)) pt.1 pt.2) (fun μ => B₂ μ (1 - (l : ℤ)) pt.1 pt.2))
    (Δ : ℕ) {g₁ g₂ : ℂ → G1ModPt → ℂ}
    (hg₁A : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => g₁ p.1 p.2) (S ×ˢ g1ConeDom V))
    (hg₂A : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => g₂ p.1 p.2) (S ×ˢ g1ConeDom V))
    (hg_jet : ∀ qt ∈ g1ConeDom V, g2ParamJetEq N μ0 (fun μ => g₁ μ qt) (fun μ => g₂ μ qt))
    {qt : G1ModPt} (hqt : qt ∈ g1ConeDom V) :
    g2ParamJetEq N μ0
      (fun μ => g2HigherDropOp (B₁ μ) Δ (g₁ μ) qt)
      (fun μ => g2HigherDropOp (B₂ μ) Δ (g₂ μ) qt) := by
  have hU : IsOpen (g1Tube V rZ rTheta) := sg2dTube_isOpen hV
  have hW : IsOpen (g1ConeDom V) := sg2dConeDom_isOpen hV
  have hW0 : ∀ x ∈ g1ConeDom V, x.2 ≠ 0 := fun _ h => h.2
  have htc_ana_jet : ∀ (l h : ℕ) (β : Fin 2 → ℕ),
      AnalyticAt ℂ (fun μ => g1SymTaylorCoeff 1 (B₁ μ) l h β qt.1) μ0 ∧
      AnalyticAt ℂ (fun μ => g1SymTaylorCoeff 1 (B₂ μ) l h β qt.1) μ0 ∧
      g2ParamJetEq N μ0 (fun μ => g1SymTaylorCoeff 1 (B₁ μ) l h β qt.1)
        (fun μ => g1SymTaylorCoeff 1 (B₂ μ) l h β qt.1) := by
    intro l h β
    let pt0 : F1PhasePt := (![0, qt.1 0, qt.1 1], ![1, 0, 0])
    have hpt0 : pt0 ∈ g1Tube V rZ rTheta := sg2dEmbed_mem_tube hrZ hrTheta hqt.1
    have h1D1 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirP 2) (β 1) (hS.prod hU) (hB₁A l)
    have h1D2 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirP 1) (β 0) (hS.prod hU) h1D1
    have h1D3 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirY 0) h (hS.prod hU) h1D2
    have h2D1 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirP 2) (β 1) (hS.prod hU) (hB₂A l)
    have h2D2 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirP 1) (β 0) (hS.prod hU) h2D1
    have h2D3 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirY 0) h (hS.prod hU) h2D2
    have hfn1 : (fun μ => g1SymTaylorCoeff 1 (B₁ μ) l h β qt.1) =
        fun μ => ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
          ((sg2dDirD (sg2dDirY 0))^[h] ((sg2dDirD (sg2dDirP 1))^[β 0]
            ((sg2dDirD (sg2dDirP 2))^[β 1] (fun x : F1PhasePt => B₁ μ (1 - (l : ℤ)) x.1 x.2)))) pt0 :=
      funext fun μ => by unfold g1SymTaylorCoeff f1ZPiece; simp only [sg2dDY_eq, sg2dDP_eq, pt0]
    have hfn2 : (fun μ => g1SymTaylorCoeff 1 (B₂ μ) l h β qt.1) =
        fun μ => ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
          ((sg2dDirD (sg2dDirY 0))^[h] ((sg2dDirD (sg2dDirP 1))^[β 0]
            ((sg2dDirD (sg2dDirP 2))^[β 1] (fun x : F1PhasePt => B₂ μ (1 - (l : ℤ)) x.1 x.2)))) pt0 :=
      funext fun μ => by unfold g1SymTaylorCoeff f1ZPiece; simp only [sg2dDY_eq, sg2dDP_eq, pt0]
    have hA1 : AnalyticAt ℂ (fun μ => g1SymTaylorCoeff 1 (B₁ μ) l h β qt.1) μ0 := by
      rw [hfn1]
      exact analyticAt_const.mul (AnalyticAt.comp
        (g := fun p : ℂ × F1PhasePt => ((sg2dDirD (sg2dDirY 0))^[h] ((sg2dDirD (sg2dDirP 1))^[β 0]
          ((sg2dDirD (sg2dDirP 2))^[β 1] (fun x : F1PhasePt => B₁ p.1 (1 - (l : ℤ)) x.1 x.2)))) p.2)
        (f := fun μ : ℂ => (μ, pt0)) (h1D3 (μ0, pt0) ⟨hμ0, hpt0⟩) (analyticAt_id.prod analyticAt_const))
    have hA2 : AnalyticAt ℂ (fun μ => g1SymTaylorCoeff 1 (B₂ μ) l h β qt.1) μ0 := by
      rw [hfn2]
      exact analyticAt_const.mul (AnalyticAt.comp
        (g := fun p : ℂ × F1PhasePt => ((sg2dDirD (sg2dDirY 0))^[h] ((sg2dDirD (sg2dDirP 1))^[β 0]
          ((sg2dDirD (sg2dDirP 2))^[β 1] (fun x : F1PhasePt => B₂ p.1 (1 - (l : ℤ)) x.1 x.2)))) p.2)
        (f := fun μ : ℂ => (μ, pt0)) (h2D3 (μ0, pt0) ⟨hμ0, hpt0⟩) (analyticAt_id.prod analyticAt_const))
    refine ⟨hA1, hA2, fun k hk => ?_⟩
    rw [hfn1, hfn2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    congr 1
    rw [sg2dDirD_param_iteratedDeriv (sg2dDirY 0) hS hU h1D2 k h hμ0 hpt0,
        sg2dDirD_param_iteratedDeriv (sg2dDirY 0) hS hU h2D2 k h hμ0 hpt0]
    refine sg2dDirD_iter_congr (sg2dDirY 0) h hU (fun x hx => ?_) hpt0
    rw [sg2dDirD_param_iteratedDeriv (sg2dDirP 1) hS hU h1D1 k (β 0) hμ0 hx,
        sg2dDirD_param_iteratedDeriv (sg2dDirP 1) hS hU h2D1 k (β 0) hμ0 hx]
    refine sg2dDirD_iter_congr (sg2dDirP 1) (β 0) hU (fun y hy => ?_) hx
    rw [sg2dDirD_param_iteratedDeriv (sg2dDirP 2) hS hU (hB₁A l) k (β 1) hμ0 hy,
        sg2dDirD_param_iteratedDeriv (sg2dDirP 2) hS hU (hB₂A l) k (β 1) hμ0 hy]
    exact sg2dDirD_iter_congr (sg2dDirP 2) (β 1) hU (fun z hz => hB_jet l z hz k hk) hy
  have hWeyl_ana_jet : ∀ (h : ℕ) (s : ℤ) (β : Fin 2 → ℕ),
      AnalyticAt ℂ (fun μ => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g₁ μ) x)) qt) μ0 ∧
      AnalyticAt ℂ (fun μ => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g₂ μ) x)) qt) μ0 ∧
      g2ParamJetEq N μ0
        (fun μ => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g₁ μ) x)) qt)
        (fun μ => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g₂ μ) x)) qt) := by
    intro h s β
    have h1Q1 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirQ 0) (β 0) (hS.prod hW) hg₁A
    have h1Q2 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirQ 1) (β 1) (hS.prod hW) h1Q1
    have h2Q1 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirQ 0) (β 0) (hS.prod hW) hg₂A
    have h2Q2 := sg2dDirD_param_iter_analyticOnNhd (sg2dDirQ 1) (β 1) (hS.prod hW) h2Q1
    have hExp1 : (fun μ => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g₁ μ) x)) qt) =ᶠ[𝓝 μ0]
        fun μ => (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
            (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ μ))) qt := by
      refine Filter.eventuallyEq_of_mem (hS.mem_nhds hμ0) fun μ hμ => ?_
      have hQ_ana : AnalyticOnNhd ℂ (g1ModIterQ β (g₁ μ)) (g1ConeDom V) := fun x hx => by
        have h : AnalyticAt ℂ (fun y : G1ModPt => (sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ μ)) y) x :=
          AnalyticAt.comp
            (g := fun p : ℂ × G1ModPt => (sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ p.1)) p.2)
            (f := fun y : G1ModPt => (μ, y)) (h1Q2 (μ, x) ⟨hμ, hx⟩) (analyticAt_const.prod analyticAt_id)
        simpa only [g1ModIterQ, sg2dModDq_eq] using h
      rw [hG1.2.1.2.2.2.2 _ _ h s hW hW0 hQ_ana qt hqt]
      simp only [g1ModIterT, g1ModIterQ, sg2dModDt_eq, sg2dModDq_eq]
    have hExp2 : (fun μ => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g₂ μ) x)) qt) =ᶠ[𝓝 μ0]
        fun μ => (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
            (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ μ))) qt := by
      refine Filter.eventuallyEq_of_mem (hS.mem_nhds hμ0) fun μ hμ => ?_
      have hQ_ana : AnalyticOnNhd ℂ (g1ModIterQ β (g₂ μ)) (g1ConeDom V) := fun x hx => by
        have h : AnalyticAt ℂ (fun y : G1ModPt => (sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ μ)) y) x :=
          AnalyticAt.comp
            (g := fun p : ℂ × G1ModPt => (sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ p.1)) p.2)
            (f := fun y : G1ModPt => (μ, y)) (h2Q2 (μ, x) ⟨hμ, hx⟩) (analyticAt_const.prod analyticAt_id)
        simpa only [g1ModIterQ, sg2dModDq_eq] using h
      rw [hG1.2.1.2.2.2.2 _ _ h s hW hW0 hQ_ana qt hqt]
      simp only [g1ModIterT, g1ModIterQ, sg2dModDt_eq, sg2dModDq_eq]
    have hT1A : ∀ a : ℕ, AnalyticAt ℂ (fun μ =>
        (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ μ))) qt) μ0 := fun a =>
      AnalyticAt.comp
        (g := fun p : ℂ × G1ModPt => (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ p.1))) p.2)
        (f := fun μ : ℂ => (μ, qt))
        (sg2dDirD_param_iter_analyticOnNhd sg2dDirT a (hS.prod hW) h1Q2 (μ0, qt) ⟨hμ0, hqt⟩)
        (analyticAt_id.prod analyticAt_const)
    have hT2A : ∀ a : ℕ, AnalyticAt ℂ (fun μ =>
        (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ μ))) qt) μ0 := fun a =>
      AnalyticAt.comp
        (g := fun p : ℂ × G1ModPt => (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ p.1))) p.2)
        (f := fun μ : ℂ => (μ, qt))
        (sg2dDirD_param_iter_analyticOnNhd sg2dDirT a (hS.prod hW) h2Q2 (μ0, qt) ⟨hμ0, hqt⟩)
        (analyticAt_id.prod analyticAt_const)
    have hSum1A : AnalyticAt ℂ (fun μ => (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
        (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
          (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ μ))) qt) μ0 :=
      analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hT1A a))
    have hSum2A : AnalyticAt ℂ (fun μ => (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
        (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
          (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ μ))) qt) μ0 :=
      analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hT2A a))
    refine ⟨hSum1A.congr hExp1.symm, hSum2A.congr hExp2.symm, fun k hk => ?_⟩
    rw [hExp1.iteratedDeriv_eq, hExp2.iteratedDeriv_eq]
    have hSumJet : g2ParamJetEq N μ0
        (fun μ => ∑ a ∈ Finset.range (h + 1),
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
            (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₁ μ))) qt)
        (fun μ => ∑ a ∈ Finset.range (h + 1),
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
            (sg2dDirD sg2dDirT)^[a] ((sg2dDirD (sg2dDirQ 1))^[β 1] ((sg2dDirD (sg2dDirQ 0))^[β 0] (g₂ μ))) qt) := by
      refine sg2dJetEq_finset_sum _ (fun a _ => analyticAt_const.mul (hT1A a))
        (fun a _ => analyticAt_const.mul (hT2A a)) fun a _ =>
        sg2dJetEq_mul analyticAt_const analyticAt_const (hT1A a) (hT2A a) (fun _ _ => rfl) fun j hj => ?_
      rw [sg2dDirD_param_iteratedDeriv sg2dDirT hS hW h1Q2 j a hμ0 hqt,
          sg2dDirD_param_iteratedDeriv sg2dDirT hS hW h2Q2 j a hμ0 hqt]
      refine sg2dDirD_iter_congr sg2dDirT a hW (fun x hx => ?_) hqt
      rw [sg2dDirD_param_iteratedDeriv (sg2dDirQ 1) hS hW h1Q1 j (β 1) hμ0 hx,
          sg2dDirD_param_iteratedDeriv (sg2dDirQ 1) hS hW h2Q1 j (β 1) hμ0 hx]
      refine sg2dDirD_iter_congr (sg2dDirQ 1) (β 1) hW (fun y hy => ?_) hx
      rw [sg2dDirD_param_iteratedDeriv (sg2dDirQ 0) hS hW hg₁A j (β 0) hμ0 hy,
          sg2dDirD_param_iteratedDeriv (sg2dDirQ 0) hS hW hg₂A j (β 0) hμ0 hy]
      exact sg2dDirD_iter_congr (sg2dDirQ 0) (β 0) hW (fun z hz => hg_jet z hz j hj) hy
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hSumJet k hk]
  unfold g2HigherDropOp
  refine sg2dJetEq_finset_sum _
    (fun l _ => Finset.analyticAt_fun_sum _ fun h _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
      (htc_ana_jet l h ![b0, Δ + 1 - l - h - b0]).1.mul (hWeyl_ana_jet h _ ![b0, Δ + 1 - l - h - b0]).1)
    (fun l _ => Finset.analyticAt_fun_sum _ fun h _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
      (htc_ana_jet l h ![b0, Δ + 1 - l - h - b0]).2.1.mul (hWeyl_ana_jet h _ ![b0, Δ + 1 - l - h - b0]).2.1)
    fun l _ => sg2dJetEq_finset_sum _
      (fun h _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
        (htc_ana_jet l h ![b0, Δ + 1 - l - h - b0]).1.mul (hWeyl_ana_jet h _ ![b0, Δ + 1 - l - h - b0]).1)
      (fun h _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
        (htc_ana_jet l h ![b0, Δ + 1 - l - h - b0]).2.1.mul (hWeyl_ana_jet h _ ![b0, Δ + 1 - l - h - b0]).2.1)
      fun h _ => sg2dJetEq_finset_sum _
        (fun b0 _ => (htc_ana_jet l h ![b0, Δ + 1 - l - h - b0]).1.mul (hWeyl_ana_jet h _ ![b0, Δ + 1 - l - h - b0]).1)
        (fun b0 _ => (htc_ana_jet l h ![b0, Δ + 1 - l - h - b0]).2.1.mul (hWeyl_ana_jet h _ ![b0, Δ + 1 - l - h - b0]).2.1)
        fun b0 _ => sg2dJetEq_mul (htc_ana_jet l h _).1 (htc_ana_jet l h _).2.1
          (hWeyl_ana_jet h _ _).1 (hWeyl_ana_jet h _ _).2.1
          (htc_ana_jet l h _).2.2 (hWeyl_ana_jet h _ _).2.2

/-! ### 3. Part 4: Finite Parameter-Jet Compatibility for `g2TangentEvol` -/

private lemma sg2dPart4
    (hG1 : T_g_1_local_model_v1) (hG2b : T_g_2b_inter_engine_v1)
    {S_μ D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B₁ B₂ : ℂ → ℂ → F1ZSym}
    {χ₁ χInv₁ χ₂ χInv₂ : ℂ → ℂ → G1Q → G1Q}
    {lam₁ J₁ lam₂ J₂ : ℂ → ℂ → G1Q → ℂ}
    {m₁ m₂ : ℂ → G1ModForm} {N : ℕ} {μ0 : ℂ}
    (hS : IsOpen S_μ) (hμ0 : μ0 ∈ S_μ) (_hDaConv : Convex ℝ D_a)
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (_hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a,
      g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B₁ μ a) ∧ g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B₂ μ a))
    (hBA : ∀ l : ℕ,
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B₁ p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2) ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta) ∧
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B₂ p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2) ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hFlow : ∀ μ ∈ S_μ,
      g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) ∧
      g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ))
    (hχA : ∀ i : Fin 2,
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ₁ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ₂ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv₁ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv₂ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlam₁A : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam₁ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlam₂A : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam₂ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJ₁A : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J₁ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJ₂A : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J₂ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hmA : ∀ r : ℕ,
      AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => m₁ p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => m₂ p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2))
    (hB_jet : ∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_B rZ rTheta,
      g2ParamJetEq N μ0 (fun μ => B₁ μ a (1 - (l : ℤ)) pt.1 pt.2)
        (fun μ => B₂ μ a (1 - (l : ℤ)) pt.1 pt.2))
    (hFlow_jet : ∀ a ∈ D_a, ∀ q ∈ V_B,
      (∀ i : Fin 2,
        g2ParamJetEq N μ0 (fun μ => χ₁ μ a q i) (fun μ => χ₂ μ a q i) ∧
        g2ParamJetEq N μ0 (fun μ => χInv₁ μ a q i) (fun μ => χInv₂ μ a q i)) ∧
      g2ParamJetEq N μ0 (fun μ => lam₁ μ a q) (fun μ => lam₂ μ a q) ∧
      g2ParamJetEq N μ0 (fun μ => J₁ μ a q) (fun μ => J₂ μ a q))
    (hm_jet : ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_2,
      g2ParamJetEq N μ0 (fun μ => m₁ μ r qt.1 qt.2) (fun μ => m₂ μ r qt.1 qt.2)) :
    ∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
      g2ParamJetEq N μ0
        (fun μ => g2TangentEvol (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) (m₁ μ) a r qt.1 qt.2)
        (fun μ => g2TangentEvol (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ) (m₂ μ) a r qt.1 qt.2) := by
  obtain ⟨hDa, _hDa0, hDaStar, _hV0, _hV1, hV2, hVB, _hV01, hV12, hV2B, _, _, _, _, _, _, _, _, _, _⟩ :=
    (hFlow μ0 hμ0).1
  have hχInv₁_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χInv₁ μ a q ∈ V_B := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV2_m, _, _, _⟩ := (hFlow μ hμ).1
    exact (hV2_m a ha q hq).2.1
  have hχ₁_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χ₁ μ a (χInv₁ μ a q) = q := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV2_m, _, _, _⟩ := (hFlow μ hμ).1
    exact (hV2_m a ha q hq).2.2.2
  have hlam₁0 : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, lam₁ μ a q ≠ 0 := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNZ, _, _⟩ := (hFlow μ hμ).1
    exact (hNZ a ha q hq).1
  have hJ₁0 : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, J₁ μ a q ≠ 0 := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNZ, _, _⟩ := (hFlow μ hμ).1
    exact (hNZ a ha q hq).2.1
  have hχInv₂_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χInv₂ μ a q ∈ V_B := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV2_m, _, _, _⟩ := (hFlow μ hμ).2
    exact (hV2_m a ha q hq).2.1
  have hχ₂_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χ₂ μ a (χInv₂ μ a q) = q := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV2_m, _, _, _⟩ := (hFlow μ hμ).2
    exact (hV2_m a ha q hq).2.2.2
  have hlam₂0 : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, lam₂ μ a q ≠ 0 := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNZ, _, _⟩ := (hFlow μ hμ).2
    exact (hNZ a ha q hq).1
  have hJ₂0 : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, J₂ μ a q ≠ 0 := fun μ hμ a ha q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNZ, _, _⟩ := (hFlow μ hμ).2
    exact (hNZ a ha q hq).2.1
  have hV₁A := hG2b.2.2.1 ℂ S_μ D_a V_2 V_B rZ rTheta B₁ χ₁ χInv₁ lam₁ J₁ m₁
    hS hDa hDaStar hV2 hVB hrZ hrTheta (fun l => (hBA l).1) (fun i => (hχA i).1)
    (fun i => (hχA i).2.2.1.mono (Set.prod_mono Set.Subset.rfl hV2B))
    hlam₁A hJ₁A hχInv₁_mem hχ₁_inv hlam₁0 hJ₁0 (fun r => (hmA r).1)
  have hV₂A := hG2b.2.2.1 ℂ S_μ D_a V_2 V_B rZ rTheta B₂ χ₂ χInv₂ lam₂ J₂ m₂
    hS hDa hDaStar hV2 hVB hrZ hrTheta (fun l => (hBA l).2) (fun i => (hχA i).2.1)
    (fun i => (hχA i).2.2.2.mono (Set.prod_mono Set.Subset.rfl hV2B))
    hlam₂A hJ₂A hχInv₂_mem hχ₂_inv hlam₂0 hJ₂0 (fun r => (hmA r).2)
  let V₁ : ℂ → ℕ → ℂ → G1ModPt → ℂ := fun μ r a qt =>
    g2InteractionPrefix (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) (m₁ μ) r r a qt
  let V₂ : ℂ → ℕ → ℂ → G1ModPt → ℂ := fun μ r a qt =>
    g2InteractionPrefix (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ) (m₂ μ) r r a qt
  -- Strong induction on r for g2InteractionPrefix on g1ConeDom V_2!
  have hV_jet : ∀ r : ℕ, ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_2,
      g2ParamJetEq N μ0 (fun μ => V₁ μ r a qt) (fun μ => V₂ μ r a qt) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro a ha qt hqt
      cases r with
      | zero =>
        have h1 : (fun μ => V₁ μ 0 a qt) = fun μ => m₁ μ 0 qt.1 qt.2 := funext fun μ => by
          simp [V₁, g2InteractionPrefix]
        have h2 : (fun μ => V₂ μ 0 a qt) = fun μ => m₂ μ 0 qt.1 qt.2 := funext fun μ => by
          simp [V₂, g2InteractionPrefix]
        rw [h1, h2]; exact hm_jet 0 qt hqt
      | succ r =>
        -- Integrand functions F₁, F₂ : ℂ × ℂ → ℂ on S_μ ×ˢ D_a
        let F₁ : ℂ × ℂ → ℂ := fun p =>
          ∑ d ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv₁ p.1 p.2) (lam₁ p.1 p.2) (J₁ p.1 p.2)
              (g2HigherDropOp (B₁ p.1 p.2) (d + 1)
                (g2HalfFormPull (χ₁ p.1 p.2) (lam₁ p.1 p.2) (J₁ p.1 p.2) (V₁ p.1 (r - d) p.2))) qt
        let F₂ : ℂ × ℂ → ℂ := fun p =>
          ∑ d ∈ Finset.range (r + 1),
            g2HalfFormPullInv (χInv₂ p.1 p.2) (lam₂ p.1 p.2) (J₂ p.1 p.2)
              (g2HigherDropOp (B₂ p.1 p.2) (d + 1)
                (g2HalfFormPull (χ₂ p.1 p.2) (lam₂ p.1 p.2) (J₂ p.1 p.2) (V₂ p.1 (r - d) p.2))) qt
        have hF_ana : ∀ (B : ℂ → ℂ → F1ZSym) (χ χInv : ℂ → ℂ → G1Q → G1Q) (lam J : ℂ → ℂ → G1Q → ℂ)
            (V : ℂ → ℕ → ℂ → G1ModPt → ℂ),
            (∀ l : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
              ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta)) →
            (∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
            (∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
            AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
            AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
            (∀ μ ∈ S_μ, ∀ u ∈ D_a, ∀ q ∈ V_2, χInv μ u q ∈ V_B) →
            (∀ μ ∈ S_μ, ∀ u ∈ D_a, ∀ q ∈ V_2, χ μ u (χInv μ u q) = q) →
            (∀ μ ∈ S_μ, ∀ u ∈ D_a, ∀ q ∈ V_B, lam μ u q ≠ 0) →
            (∀ μ ∈ S_μ, ∀ u ∈ D_a, ∀ q ∈ V_B, J μ u q ≠ 0) →
            (∀ k : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1ModPt => V p.1.1 k p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_2)) →
            AnalyticOnNhd ℂ (fun p : ℂ × ℂ => ∑ d ∈ Finset.range (r + 1),
              g2HalfFormPullInv (χInv p.1 p.2) (lam p.1 p.2) (J p.1 p.2)
                (g2HigherDropOp (B p.1 p.2) (d + 1)
                  (g2HalfFormPull (χ p.1 p.2) (lam p.1 p.2) (J p.1 p.2) (V p.1 (r - d) p.2))) qt) (S_μ ×ˢ D_a) := by
          intro B χ χInv lam J V hB' hχ' hχInv' hlam' hJ' hχInv_m hχ_i hlam_0 hJ_0 hV' p0 hp0
          refine Finset.analyticAt_fun_sum _ fun d _ => ?_
          let O : Set ((ℂ × ℂ) × G1Q) := {x ∈ (S_μ ×ˢ D_a) ×ˢ V_B | χ x.1.1 x.1.2 x.2 ∈ V_2}
          have hχ_cont : ContinuousOn (fun x : (ℂ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2) ((S_μ ×ˢ D_a) ×ˢ V_B) :=
            continuousOn_pi.mpr fun k => (hχ' k).continuousOn
          have hO_open : IsOpen O := hχ_cont.isOpen_inter_preimage ((hS.prod hDa).prod hVB) hV2
          have hpt_O : (p0, χInv p0.1 p0.2 qt.1) ∈ O :=
            ⟨⟨hp0, hχInv_m p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1⟩, by rw [hχ_i p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1]; exact hqt.1⟩
          obtain ⟨Ω0, V0, hΩ0, hV0, hp0Ω0, hq1V0, hΩV_sub⟩ :=
            isOpen_prod_iff.mp hO_open p0 (χInv p0.1 p0.2 qt.1) hpt_O
          have hΩ0_sub : Ω0 ⊆ S_μ ×ˢ D_a := fun p hp => (hΩV_sub (show (p, χInv p0.1 p0.2 qt.1) ∈ Ω0 ×ˢ V0 from ⟨hp, hq1V0⟩)).1.1
          have hV0_sub : V0 ⊆ V_B := fun w hw => (hΩV_sub (show (p0, w) ∈ Ω0 ×ˢ V0 from ⟨hp0Ω0, hw⟩)).1.2
          have hgA : AnalyticOnNhd ℂ (fun x : (ℂ × ℂ) × G1ModPt =>
              g2HalfFormPull (χ x.1.1 x.1.2) (lam x.1.1 x.1.2) (J x.1.1 x.1.2) (V x.1.1 (r - d) x.1.2) x.2)
              (Ω0 ×ˢ g1ConeDom V0) := by
            intro x hx
            have hxO : (x.1, x.2.1) ∈ O := hΩV_sub ⟨hx.1, hx.2.1⟩
            have hJat := AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J y.1.1 y.1.2 y.2)
              (f := fun y : (ℂ × ℂ) × G1ModPt => (y.1, y.2.1))
              (hJ' (x.1, x.2.1) hxO.1) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
            have hΨat : AnalyticAt ℂ (fun y : (ℂ × ℂ) × G1ModPt =>
                (y.1, (χ y.1.1 y.1.2 y.2.1, lam y.1.1 y.1.2 y.2.1 * y.2.2))) x := by
              refine analyticAt_fst.prod ((AnalyticAt.pi fun k => ?_).prod ?_)
              · exact AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ y.1.1 y.1.2 y.2 k)
                  (f := fun y : (ℂ × ℂ) × G1ModPt => (y.1, y.2.1))
                  (hχ' k (x.1, x.2.1) hxO.1) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
              · exact (AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam y.1.1 y.1.2 y.2)
                  (f := fun y : (ℂ × ℂ) × G1ModPt => (y.1, y.2.1))
                  (hlam' (x.1, x.2.1) hxO.1) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).mul
                  (analyticAt_snd.comp analyticAt_snd)
            have hΨmem : (x.1, (χ x.1.1 x.1.2 x.2.1, lam x.1.1 x.1.2 x.2.1 * x.2.2)) ∈ (S_μ ×ˢ D_a) ×ˢ g1ConeDom V_2 :=
              ⟨hxO.1.1, hxO.2, mul_ne_zero (hlam_0 x.1.1 hxO.1.1.1 x.1.2 hxO.1.1.2 x.2.1 hxO.1.2) hx.2.2⟩
            exact hJat.mul (AnalyticAt.comp
              (g := fun y : (ℂ × ℂ) × G1ModPt => V y.1.1 (r - d) y.1.2 y.2)
              (f := fun y : (ℂ × ℂ) × G1ModPt => (y.1, (χ y.1.1 y.1.2 y.2.1, lam y.1.1 y.1.2 y.2.1 * y.2.2)))
              (hV' (r - d) _ hΨmem) hΨat)
          have hB0 : ∀ l : ℕ, AnalyticOnNhd ℂ
              (fun x : (ℂ × ℂ) × F1PhasePt => B x.1.1 x.1.2 (1 - (l : ℤ)) x.2.1 x.2.2) (Ω0 ×ˢ g1Tube V0 rZ rTheta) :=
            fun l => (hB' l).mono (Set.prod_mono hΩ0_sub fun y hy => ⟨hy.1, hV0_sub hy.2.1, hy.2.2⟩)
          have hHDA := sg2dHigherDropOp_analytic_param hG1 hΩ0 hV0 hrZ hrTheta
            (B := fun p : ℂ × ℂ => B p.1 p.2) hB0 (d + 1)
            (g := fun p : ℂ × ℂ => g2HalfFormPull (χ p.1 p.2) (lam p.1 p.2) (J p.1 p.2) (V p.1 (r - d) p.2)) hgA
          have hq1_ana : AnalyticAt ℂ (fun p : ℂ × ℂ => χInv p.1 p.2 qt.1) p0 :=
            AnalyticAt.pi fun k => AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χInv y.1.1 y.1.2 y.2 k)
              (f := fun p : ℂ × ℂ => (p, qt.1)) (hχInv' k (p0, qt.1) ⟨hp0, hV2B hqt.1⟩) (analyticAt_id.prod analyticAt_const)
          have hlam1_ana : AnalyticAt ℂ (fun p : ℂ × ℂ => lam p.1 p.2 (χInv p.1 p.2 qt.1)) p0 :=
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam y.1.1 y.1.2 y.2)
              (f := fun p : ℂ × ℂ => (p, χInv p.1 p.2 qt.1))
              (hlam' (p0, χInv p0.1 p0.2 qt.1) ⟨hp0, hχInv_m p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1⟩)
              (analyticAt_id.prod hq1_ana)
          have hJ1_ana : AnalyticAt ℂ (fun p : ℂ × ℂ => J p.1 p.2 (χInv p.1 p.2 qt.1)) p0 :=
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J y.1.1 y.1.2 y.2)
              (f := fun p : ℂ × ℂ => (p, χInv p.1 p.2 qt.1))
              (hJ' (p0, χInv p0.1 p0.2 qt.1) ⟨hp0, hχInv_m p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1⟩)
              (analyticAt_id.prod hq1_ana)
          have hpt1_ana : AnalyticAt ℂ (fun p : ℂ × ℂ => (p, (χInv p.1 p.2 qt.1, (lam p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹ * qt.2))) p0 :=
            analyticAt_id.prod (hq1_ana.prod ((hlam1_ana.inv (hlam_0 p0.1 hp0.1 p0.2 hp0.2 _ (hχInv_m p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1))).mul analyticAt_const))
          have hpt1_mem : (p0, (χInv p0.1 p0.2 qt.1, (lam p0.1 p0.2 (χInv p0.1 p0.2 qt.1))⁻¹ * qt.2)) ∈ Ω0 ×ˢ g1ConeDom V0 :=
            ⟨hp0Ω0, hq1V0, mul_ne_zero (inv_ne_zero (hlam_0 p0.1 hp0.1 p0.2 hp0.2 _ (hχInv_m p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1))) hqt.2⟩
          exact (hJ1_ana.inv (hJ_0 p0.1 hp0.1 p0.2 hp0.2 _ (hχInv_m p0.1 hp0.1 p0.2 hp0.2 qt.1 hqt.1))).mul
            (AnalyticAt.comp
              (g := fun x : (ℂ × ℂ) × G1ModPt => g2HigherDropOp (B x.1.1 x.1.2) (d + 1)
                (g2HalfFormPull (χ x.1.1 x.1.2) (lam x.1.1 x.1.2) (J x.1.1 x.1.2) (V x.1.1 (r - d) x.1.2)) x.2)
              (f := fun p : ℂ × ℂ => (p, (χInv p.1 p.2 qt.1, (lam p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹ * qt.2)))
              (hHDA _ hpt1_mem) hpt1_ana)
        have hF₁A : AnalyticOnNhd ℂ F₁ (S_μ ×ˢ D_a) :=
          hF_ana B₁ χ₁ χInv₁ lam₁ J₁ V₁ (fun l => (hBA l).1) (fun i => (hχA i).1)
            (fun i => (hχA i).2.2.1) hlam₁A hJ₁A hχInv₁_mem hχ₁_inv hlam₁0 hJ₁0 hV₁A
        have hF₂A : AnalyticOnNhd ℂ F₂ (S_μ ×ˢ D_a) :=
          hF_ana B₂ χ₂ χInv₂ lam₂ J₂ V₂ (fun l => (hBA l).2) (fun i => (hχA i).2.1)
            (fun i => (hχA i).2.2.2) hlam₂A hJ₂A hχInv₂_mem hχ₂_inv hlam₂0 hJ₂0 hV₂A
        -- Pointwise N-jet equality of F₁(·, u) and F₂(·, u) for every u ∈ D_a!
        have hF_jet : ∀ u ∈ D_a, g2ParamJetEq N μ0 (fun μ => F₁ (μ, u)) (fun μ => F₂ (μ, u)) := by
          intro u hu
          have hq1_eq0 : χInv₁ μ0 u qt.1 = χInv₂ μ0 u qt.1 := by
            ext i; simpa using ((hFlow_jet u hu qt.1 (hV2B hqt.1)).1 i).2 0 (Nat.zero_le N)
          let q10 : G1Q := χInv₁ μ0 u qt.1
          have hq10_VB : q10 ∈ V_B := hχInv₁_mem μ0 hμ0 u hu qt.1 hqt.1
          let O1 : Set (ℂ × G1Q) := {p ∈ S_μ ×ˢ V_B | χ₁ p.1 u p.2 ∈ V_2}
          let O2 : Set (ℂ × G1Q) := {p ∈ S_μ ×ˢ V_B | χ₂ p.1 u p.2 ∈ V_2}
          have hO1_open : IsOpen O1 :=
            (continuousOn_pi.mpr fun k p hp => (AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₁ y.1.1 y.1.2 y.2 k)
              (f := fun y : ℂ × G1Q => ((y.1, u), y.2)) ((hχA k).1 ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩)
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)).continuousAt.continuousWithinAt).isOpen_inter_preimage
              (hS.prod hVB) hV2
          have hO2_open : IsOpen O2 :=
            (continuousOn_pi.mpr fun k p hp => (AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₂ y.1.1 y.1.2 y.2 k)
              (f := fun y : ℂ × G1Q => ((y.1, u), y.2)) ((hχA k).2.1 ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩)
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)).continuousAt.continuousWithinAt).isOpen_inter_preimage
              (hS.prod hVB) hV2
          have hpt_O12 : (μ0, q10) ∈ O1 ∩ O2 :=
            ⟨⟨⟨hμ0, hq10_VB⟩, by rw [hχ₁_inv μ0 hμ0 u hu qt.1 hqt.1]; exact hqt.1⟩,
             ⟨⟨hμ0, hq10_VB⟩, by dsimp only [q10]; rw [hq1_eq0, hχ₂_inv μ0 hμ0 u hu qt.1 hqt.1]; exact hqt.1⟩⟩
          obtain ⟨S0, V0, hS0, hV0, hμ0S0, hq10V0, hSV_sub⟩ :=
            isOpen_prod_iff.mp (hO1_open.inter hO2_open) μ0 q10 hpt_O12
          have hS0_sub : S0 ⊆ S_μ := fun μ hμ => (hSV_sub (show (μ, q10) ∈ S0 ×ˢ V0 from ⟨hμ, hq10V0⟩)).1.1.1
          have hV0_sub : V0 ⊆ V_B := fun w hw => (hSV_sub (show (μ0, w) ∈ S0 ×ˢ V0 from ⟨hμ0S0, hw⟩)).1.1.2
          have hB1_S0 : ∀ l : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B₁ p.1 u (1 - (l : ℤ)) p.2.1 p.2.2) (S0 ×ˢ g1Tube V0 rZ rTheta) :=
            fun l p hp => AnalyticAt.comp (g := fun x : (ℂ × ℂ) × F1PhasePt => B₁ x.1.1 x.1.2 (1 - (l : ℤ)) x.2.1 x.2.2)
              (f := fun x : ℂ × F1PhasePt => ((x.1, u), x.2))
              ((hBA l).1 ((p.1, u), p.2) ⟨⟨hS0_sub hp.1, hu⟩, ⟨hp.2.1, hV0_sub hp.2.2.1, hp.2.2.2⟩⟩)
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
          have hB2_S0 : ∀ l : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B₂ p.1 u (1 - (l : ℤ)) p.2.1 p.2.2) (S0 ×ˢ g1Tube V0 rZ rTheta) :=
            fun l p hp => AnalyticAt.comp (g := fun x : (ℂ × ℂ) × F1PhasePt => B₂ x.1.1 x.1.2 (1 - (l : ℤ)) x.2.1 x.2.2)
              (f := fun x : ℂ × F1PhasePt => ((x.1, u), x.2))
              ((hBA l).2 ((p.1, u), p.2) ⟨⟨hS0_sub hp.1, hu⟩, ⟨hp.2.1, hV0_sub hp.2.2.1, hp.2.2.2⟩⟩)
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
          have hq1_ana : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => χInv₁ μ u qt.1 i) μ0 := fun i =>
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χInv₁ y.1.1 y.1.2 y.2 i)
              (f := fun μ : ℂ => ((μ, u), qt.1)) ((hχA i).2.2.1 ((μ0, u), qt.1) ⟨⟨hμ0, hu⟩, hV2B hqt.1⟩)
              ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
          have hq2_ana : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => χInv₂ μ u qt.1 i) μ0 := fun i =>
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χInv₂ y.1.1 y.1.2 y.2 i)
              (f := fun μ : ℂ => ((μ, u), qt.1)) ((hχA i).2.2.2 ((μ0, u), qt.1) ⟨⟨hμ0, hu⟩, hV2B hqt.1⟩)
              ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
          have hlam1_S0 : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => lam₁ p.1 u p.2) (S_μ ×ˢ V_B) := fun p hp =>
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam₁ y.1.1 y.1.2 y.2) (f := fun y : ℂ × G1Q => ((y.1, u), y.2))
              (hlam₁A ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩) ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
          have hlam2_S0 : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => lam₂ p.1 u p.2) (S_μ ×ˢ V_B) := fun p hp =>
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam₂ y.1.1 y.1.2 y.2) (f := fun y : ℂ × G1Q => ((y.1, u), y.2))
              (hlam₂A ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩) ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
          have hJ1_S0 : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => J₁ p.1 u p.2) (S_μ ×ˢ V_B) := fun p hp =>
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J₁ y.1.1 y.1.2 y.2) (f := fun y : ℂ × G1Q => ((y.1, u), y.2))
              (hJ₁A ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩) ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
          have hJ2_S0 : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => J₂ p.1 u p.2) (S_μ ×ˢ V_B) := fun p hp =>
            AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J₂ y.1.1 y.1.2 y.2) (f := fun y : ℂ × G1Q => ((y.1, u), y.2))
              (hJ₂A ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩) ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
          have hlam1_comp_A : AnalyticAt ℂ (fun μ => lam₁ μ u (χInv₁ μ u qt.1)) μ0 :=
            AnalyticAt.comp (g := fun p : ℂ × G1Q => lam₁ p.1 u p.2) (f := fun μ => (μ, χInv₁ μ u qt.1))
              (hlam1_S0 (μ0, q10) ⟨hμ0, hq10_VB⟩) (analyticAt_id.prod (AnalyticAt.pi hq1_ana))
          have hlam2_comp_A : AnalyticAt ℂ (fun μ => lam₂ μ u (χInv₂ μ u qt.1)) μ0 :=
            AnalyticAt.comp (g := fun p : ℂ × G1Q => lam₂ p.1 u p.2) (f := fun μ => (μ, χInv₂ μ u qt.1))
              (hlam2_S0 (μ0, χInv₂ μ0 u qt.1) ⟨hμ0, hχInv₂_mem μ0 hμ0 u hu qt.1 hqt.1⟩) (analyticAt_id.prod (AnalyticAt.pi hq2_ana))
          have hJ1_comp_A : AnalyticAt ℂ (fun μ => J₁ μ u (χInv₁ μ u qt.1)) μ0 :=
            AnalyticAt.comp (g := fun p : ℂ × G1Q => J₁ p.1 u p.2) (f := fun μ => (μ, χInv₁ μ u qt.1))
              (hJ1_S0 (μ0, q10) ⟨hμ0, hq10_VB⟩) (analyticAt_id.prod (AnalyticAt.pi hq1_ana))
          have hJ2_comp_A : AnalyticAt ℂ (fun μ => J₂ μ u (χInv₂ μ u qt.1)) μ0 :=
            AnalyticAt.comp (g := fun p : ℂ × G1Q => J₂ p.1 u p.2) (f := fun μ => (μ, χInv₂ μ u qt.1))
              (hJ2_S0 (μ0, χInv₂ μ0 u qt.1) ⟨hμ0, hχInv₂_mem μ0 hμ0 u hu qt.1 hqt.1⟩) (analyticAt_id.prod (AnalyticAt.pi hq2_ana))
          have hlam_comp_jet : g2ParamJetEq N μ0 (fun μ => lam₁ μ u (χInv₁ μ u qt.1)) (fun μ => lam₂ μ u (χInv₂ μ u qt.1)) :=
            sg2dJetEq_comp_q hS hVB hμ0 hlam1_S0 hlam2_S0 (fun q hq => (hFlow_jet u hu q hq).2.1)
              hq1_ana hq2_ana (fun i => ((hFlow_jet u hu qt.1 (hV2B hqt.1)).1 i).2) hq10_VB
          have hJ_comp_jet : g2ParamJetEq N μ0 (fun μ => J₁ μ u (χInv₁ μ u qt.1)) (fun μ => J₂ μ u (χInv₂ μ u qt.1)) :=
            sg2dJetEq_comp_q hS hVB hμ0 hJ1_S0 hJ2_S0 (fun q hq => (hFlow_jet u hu q hq).2.2)
              hq1_ana hq2_ana (fun i => ((hFlow_jet u hu qt.1 (hV2B hqt.1)).1 i).2) hq10_VB
          have ht1_ana : AnalyticAt ℂ (fun μ => (lam₁ μ u (χInv₁ μ u qt.1))⁻¹ * qt.2) μ0 :=
            (hlam1_comp_A.inv (hlam₁0 μ0 hμ0 u hu q10 hq10_VB)).mul analyticAt_const
          have ht2_ana : AnalyticAt ℂ (fun μ => (lam₂ μ u (χInv₂ μ u qt.1))⁻¹ * qt.2) μ0 :=
            (hlam2_comp_A.inv (hlam₂0 μ0 hμ0 u hu _ (hχInv₂_mem μ0 hμ0 u hu qt.1 hqt.1))).mul analyticAt_const
          have ht_inv_jet : g2ParamJetEq N μ0
              (fun μ => (lam₁ μ u (χInv₁ μ u qt.1))⁻¹ * qt.2)
              (fun μ => (lam₂ μ u (χInv₂ μ u qt.1))⁻¹ * qt.2) :=
            sg2dJetEq_mul (hlam1_comp_A.inv (hlam₁0 μ0 hμ0 u hu q10 hq10_VB))
              (hlam2_comp_A.inv (hlam₂0 μ0 hμ0 u hu _ (hχInv₂_mem μ0 hμ0 u hu qt.1 hqt.1)))
              analyticAt_const analyticAt_const
              (sg2dJetEq_inv hlam1_comp_A hlam2_comp_A (hlam₁0 μ0 hμ0 u hu q10 hq10_VB) hlam_comp_jet)
              (fun _ _ => rfl)
          have hJ_inv_jet : g2ParamJetEq N μ0
              (fun μ => (J₁ μ u (χInv₁ μ u qt.1))⁻¹) (fun μ => (J₂ μ u (χInv₂ μ u qt.1))⁻¹) :=
            sg2dJetEq_inv hJ1_comp_A hJ2_comp_A (hJ₁0 μ0 hμ0 u hu q10 hq10_VB) hJ_comp_jet
          -- Term-by-term jet equality for d ∈ Finset.range (r + 1)
          have hTerm : ∀ d ∈ Finset.range (r + 1),
              AnalyticAt ℂ (fun μ => g2HalfFormPullInv (χInv₁ μ u) (lam₁ μ u) (J₁ μ u)
                (g2HigherDropOp (B₁ μ u) (d + 1) (g2HalfFormPull (χ₁ μ u) (lam₁ μ u) (J₁ μ u) (V₁ μ (r - d) u))) qt) μ0 ∧
              AnalyticAt ℂ (fun μ => g2HalfFormPullInv (χInv₂ μ u) (lam₂ μ u) (J₂ μ u)
                (g2HigherDropOp (B₂ μ u) (d + 1) (g2HalfFormPull (χ₂ μ u) (lam₂ μ u) (J₂ μ u) (V₂ μ (r - d) u))) qt) μ0 ∧
              g2ParamJetEq N μ0
                (fun μ => g2HalfFormPullInv (χInv₁ μ u) (lam₁ μ u) (J₁ μ u)
                  (g2HigherDropOp (B₁ μ u) (d + 1) (g2HalfFormPull (χ₁ μ u) (lam₁ μ u) (J₁ μ u) (V₁ μ (r - d) u))) qt)
                (fun μ => g2HalfFormPullInv (χInv₂ μ u) (lam₂ μ u) (J₂ μ u)
                  (g2HigherDropOp (B₂ μ u) (d + 1) (g2HalfFormPull (χ₂ μ u) (lam₂ μ u) (J₂ μ u) (V₂ μ (r - d) u))) qt) := by
            intro d hd
            have hlt : r - d < r + 1 := by omega
            let G₁ : ℂ → G1ModPt → ℂ := fun μ => g2HalfFormPull (χ₁ μ u) (lam₁ μ u) (J₁ μ u) (V₁ μ (r - d) u)
            let G₂ : ℂ → G1ModPt → ℂ := fun μ => g2HalfFormPull (χ₂ μ u) (lam₂ μ u) (J₂ μ u) (V₂ μ (r - d) u)
            have hV1uA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => V₁ p.1 (r - d) u p.2) (S_μ ×ˢ g1ConeDom V_2) := fun p hp =>
              AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => V₁ x.1.1 (r - d) x.1.2 x.2)
                (f := fun x : ℂ × G1ModPt => ((x.1, u), x.2)) (hV₁A (r - d) ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩)
                ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
            have hV2uA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => V₂ p.1 (r - d) u p.2) (S_μ ×ˢ g1ConeDom V_2) := fun p hp =>
              AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => V₂ x.1.1 (r - d) x.1.2 x.2)
                (f := fun x : ℂ × G1ModPt => ((x.1, u), x.2)) (hV₂A (r - d) ((p.1, u), p.2) ⟨⟨hp.1, hu⟩, hp.2⟩)
                ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
            have hG1A : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => G₁ p.1 p.2) (S0 ×ˢ g1ConeDom V0) := by
              intro p hp
              have hpO := (hSV_sub (show (p.1, p.2.1) ∈ S0 ×ˢ V0 from ⟨hp.1, hp.2.1⟩)).1
              have hJat := AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J₁ y.1.1 y.1.2 y.2)
                (f := fun y : ℂ × G1ModPt => ((y.1, u), y.2.1))
                (hJ₁A ((p.1, u), p.2.1) ⟨⟨hpO.1.1, hu⟩, hpO.1.2⟩)
                ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd))
              have hΨat : AnalyticAt ℂ (fun y : ℂ × G1ModPt => (y.1, (χ₁ y.1 u y.2.1, lam₁ y.1 u y.2.1 * y.2.2))) p := by
                refine analyticAt_fst.prod ((AnalyticAt.pi fun k => ?_).prod ?_)
                · exact AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₁ y.1.1 y.1.2 y.2 k)
                    (f := fun y : ℂ × G1ModPt => ((y.1, u), y.2.1))
                    ((hχA k).1 ((p.1, u), p.2.1) ⟨⟨hpO.1.1, hu⟩, hpO.1.2⟩)
                    ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd))
                · exact (AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam₁ y.1.1 y.1.2 y.2)
                    (f := fun y : ℂ × G1ModPt => ((y.1, u), y.2.1))
                    (hlam₁A ((p.1, u), p.2.1) ⟨⟨hpO.1.1, hu⟩, hpO.1.2⟩)
                    ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd))).mul
                    (analyticAt_snd.comp analyticAt_snd)
              have hΨmem : (p.1, (χ₁ p.1 u p.2.1, lam₁ p.1 u p.2.1 * p.2.2)) ∈ S_μ ×ˢ g1ConeDom V_2 :=
                ⟨hpO.1.1, hpO.2, mul_ne_zero (hlam₁0 p.1 hpO.1.1 u hu p.2.1 hpO.1.2) hp.2.2⟩
              exact hJat.mul (AnalyticAt.comp (g := fun y : ℂ × G1ModPt => V₁ y.1 (r - d) u y.2)
                (f := fun y : ℂ × G1ModPt => (y.1, (χ₁ y.1 u y.2.1, lam₁ y.1 u y.2.1 * y.2.2)))
                (hV1uA _ hΨmem) hΨat)
            have hG2A : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => G₂ p.1 p.2) (S0 ×ˢ g1ConeDom V0) := by
              intro p hp
              have hpO := (hSV_sub (show (p.1, p.2.1) ∈ S0 ×ˢ V0 from ⟨hp.1, hp.2.1⟩)).2
              have hJat := AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J₂ y.1.1 y.1.2 y.2)
                (f := fun y : ℂ × G1ModPt => ((y.1, u), y.2.1))
                (hJ₂A ((p.1, u), p.2.1) ⟨⟨hpO.1.1, hu⟩, hpO.1.2⟩)
                ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd))
              have hΨat : AnalyticAt ℂ (fun y : ℂ × G1ModPt => (y.1, (χ₂ y.1 u y.2.1, lam₂ y.1 u y.2.1 * y.2.2))) p := by
                refine analyticAt_fst.prod ((AnalyticAt.pi fun k => ?_).prod ?_)
                · exact AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₂ y.1.1 y.1.2 y.2 k)
                    (f := fun y : ℂ × G1ModPt => ((y.1, u), y.2.1))
                    ((hχA k).2.1 ((p.1, u), p.2.1) ⟨⟨hpO.1.1, hu⟩, hpO.1.2⟩)
                    ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd))
                · exact (AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam₂ y.1.1 y.1.2 y.2)
                    (f := fun y : ℂ × G1ModPt => ((y.1, u), y.2.1))
                    (hlam₂A ((p.1, u), p.2.1) ⟨⟨hpO.1.1, hu⟩, hpO.1.2⟩)
                    ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_fst.comp analyticAt_snd))).mul
                    (analyticAt_snd.comp analyticAt_snd)
              have hΨmem : (p.1, (χ₂ p.1 u p.2.1, lam₂ p.1 u p.2.1 * p.2.2)) ∈ S_μ ×ˢ g1ConeDom V_2 :=
                ⟨hpO.1.1, hpO.2, mul_ne_zero (hlam₂0 p.1 hpO.1.1 u hu p.2.1 hpO.1.2) hp.2.2⟩
              exact hJat.mul (AnalyticAt.comp (g := fun y : ℂ × G1ModPt => V₂ y.1 (r - d) u y.2)
                (f := fun y : ℂ × G1ModPt => (y.1, (χ₂ y.1 u y.2.1, lam₂ y.1 u y.2.1 * y.2.2)))
                (hV2uA _ hΨmem) hΨat)
            have hG_jet : ∀ w ∈ g1ConeDom V0, g2ParamJetEq N μ0 (fun μ => G₁ μ w) (fun μ => G₂ μ w) := by
              intro w hw
              have hwO := (hSV_sub (show (μ0, w.1) ∈ S0 ×ˢ V0 from ⟨hμ0S0, hw.1⟩)).1
              have hJ1w : AnalyticAt ℂ (fun μ => J₁ μ u w.1) μ0 :=
                AnalyticAt.comp (g := fun y : ℂ × G1Q => J₁ y.1 u y.2) (f := fun μ => (μ, w.1))
                  (hJ1_S0 (μ0, w.1) ⟨hμ0, hwO.1.2⟩) (analyticAt_id.prod analyticAt_const)
              have hJ2w : AnalyticAt ℂ (fun μ => J₂ μ u w.1) μ0 :=
                AnalyticAt.comp (g := fun y : ℂ × G1Q => J₂ y.1 u y.2) (f := fun μ => (μ, w.1))
                  (hJ2_S0 (μ0, w.1) ⟨hμ0, hwO.1.2⟩) (analyticAt_id.prod analyticAt_const)
              have hχ1w : ∀ k : Fin 2, AnalyticAt ℂ (fun μ => χ₁ μ u w.1 k) μ0 := fun k =>
                AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₁ y.1.1 y.1.2 y.2 k)
                  (f := fun μ => ((μ, u), w.1)) ((hχA k).1 ((μ0, u), w.1) ⟨⟨hμ0, hu⟩, hwO.1.2⟩)
                  ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
              have hχ2w : ∀ k : Fin 2, AnalyticAt ℂ (fun μ => χ₂ μ u w.1 k) μ0 := fun k =>
                AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₂ y.1.1 y.1.2 y.2 k)
                  (f := fun μ => ((μ, u), w.1)) ((hχA k).2.1 ((μ0, u), w.1) ⟨⟨hμ0, hu⟩, hwO.1.2⟩)
                  ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
              have hlam1w : AnalyticAt ℂ (fun μ => lam₁ μ u w.1) μ0 :=
                AnalyticAt.comp (g := fun y : ℂ × G1Q => lam₁ y.1 u y.2) (f := fun μ => (μ, w.1))
                  (hlam1_S0 (μ0, w.1) ⟨hμ0, hwO.1.2⟩) (analyticAt_id.prod analyticAt_const)
              have hlam2w : AnalyticAt ℂ (fun μ => lam₂ μ u w.1) μ0 :=
                AnalyticAt.comp (g := fun y : ℂ × G1Q => lam₂ y.1 u y.2) (f := fun μ => (μ, w.1))
                  (hlam2_S0 (μ0, w.1) ⟨hμ0, hwO.1.2⟩) (analyticAt_id.prod analyticAt_const)
              have hVcomp_jet := sg2dJetEq_comp_modPt hS (sg2dConeDom_isOpen hV2) hμ0 hV1uA hV2uA
                (fun y hy => ih (r - d) hlt u hu y hy)
                hχ1w hχ2w (hlam1w.mul analyticAt_const) (hlam2w.mul analyticAt_const)
                (fun k => ((hFlow_jet u hu w.1 hwO.1.2).1 k).1)
                (sg2dJetEq_mul hlam1w hlam2w analyticAt_const analyticAt_const (hFlow_jet u hu w.1 hwO.1.2).2.1 (fun _ _ => rfl))
                ⟨hwO.2, mul_ne_zero (hlam₁0 μ0 hμ0 u hu w.1 hwO.1.2) hw.2⟩
              have hVcomp1A : AnalyticAt ℂ (fun μ => V₁ μ (r - d) u (χ₁ μ u w.1, lam₁ μ u w.1 * w.2)) μ0 :=
                AnalyticAt.comp (g := fun p : ℂ × G1ModPt => V₁ p.1 (r - d) u p.2)
                  (f := fun μ => (μ, (χ₁ μ u w.1, lam₁ μ u w.1 * w.2)))
                  (hV1uA (μ0, (χ₁ μ0 u w.1, lam₁ μ0 u w.1 * w.2)) ⟨hμ0, hwO.2, mul_ne_zero (hlam₁0 μ0 hμ0 u hu w.1 hwO.1.2) hw.2⟩)
                  (analyticAt_id.prod ((AnalyticAt.pi hχ1w).prod (hlam1w.mul analyticAt_const)))
              have hwO2 := (hSV_sub (show (μ0, w.1) ∈ S0 ×ˢ V0 from ⟨hμ0S0, hw.1⟩)).2
              have hVcomp2A : AnalyticAt ℂ (fun μ => V₂ μ (r - d) u (χ₂ μ u w.1, lam₂ μ u w.1 * w.2)) μ0 :=
                AnalyticAt.comp (g := fun p : ℂ × G1ModPt => V₂ p.1 (r - d) u p.2)
                  (f := fun μ => (μ, (χ₂ μ u w.1, lam₂ μ u w.1 * w.2)))
                  (hV2uA (μ0, (χ₂ μ0 u w.1, lam₂ μ0 u w.1 * w.2)) ⟨hμ0, hwO2.2, mul_ne_zero (hlam₂0 μ0 hμ0 u hu w.1 hwO2.1.2) hw.2⟩)
                  (analyticAt_id.prod ((AnalyticAt.pi hχ2w).prod (hlam2w.mul analyticAt_const)))
              exact sg2dJetEq_mul hJ1w hJ2w hVcomp1A hVcomp2A (hFlow_jet u hu w.1 hwO.1.2).2.2 hVcomp_jet
            have hH1A := sg2dHigherDropOp_analytic_param hG1 hS0 hV0 hrZ hrTheta (B := fun μ => B₁ μ u) hB1_S0 (d + 1) (g := G₁) hG1A
            have hH2A := sg2dHigherDropOp_analytic_param hG1 hS0 hV0 hrZ hrTheta (B := fun μ => B₂ μ u) hB2_S0 (d + 1) (g := G₂) hG2A
            have hH_jet : ∀ w ∈ g1ConeDom V0,
                g2ParamJetEq N μ0 (fun μ => g2HigherDropOp (B₁ μ u) (d + 1) (G₁ μ) w)
                  (fun μ => g2HigherDropOp (B₂ μ u) (d + 1) (G₂ μ) w) := fun w hw =>
              sg2dJetEq_higherDropOp hG1 hS0 hV0 hrZ hrTheta hμ0S0 hB1_S0 hB2_S0
                (fun l pt hpt => hB_jet u hu l pt ⟨hpt.1, hV0_sub hpt.2.1, hpt.2.2⟩)
                (d + 1) hG1A hG2A hG_jet hw
            have hpt10_mem : (q10, (lam₁ μ0 u q10)⁻¹ * qt.2) ∈ g1ConeDom V0 :=
              ⟨hq10V0, mul_ne_zero (inv_ne_zero (hlam₁0 μ0 hμ0 u hu q10 hq10_VB)) hqt.2⟩
            have hHcomp_jet := sg2dJetEq_comp_modPt hS0 (sg2dConeDom_isOpen hV0) hμ0S0 hH1A hH2A hH_jet
              hq1_ana hq2_ana ht1_ana ht2_ana (fun i => ((hFlow_jet u hu qt.1 (hV2B hqt.1)).1 i).2) ht_inv_jet hpt10_mem
            have hHcomp1A : AnalyticAt ℂ (fun μ => g2HigherDropOp (B₁ μ u) (d + 1) (G₁ μ)
                (χInv₁ μ u qt.1, (lam₁ μ u (χInv₁ μ u qt.1))⁻¹ * qt.2)) μ0 :=
              AnalyticAt.comp (g := fun p : ℂ × G1ModPt => g2HigherDropOp (B₁ p.1 u) (d + 1) (G₁ p.1) p.2)
                (f := fun μ => (μ, (χInv₁ μ u qt.1, (lam₁ μ u (χInv₁ μ u qt.1))⁻¹ * qt.2)))
                (hH1A _ ⟨hμ0S0, hpt10_mem⟩) (analyticAt_id.prod ((AnalyticAt.pi hq1_ana).prod ht1_ana))
            have hpt20_mem : (χInv₂ μ0 u qt.1, (lam₂ μ0 u (χInv₂ μ0 u qt.1))⁻¹ * qt.2) ∈ g1ConeDom V0 :=
              ⟨hq1_eq0 ▸ hq10V0, mul_ne_zero (inv_ne_zero (hlam₂0 μ0 hμ0 u hu _ (hχInv₂_mem μ0 hμ0 u hu qt.1 hqt.1))) hqt.2⟩
            have hHcomp2A : AnalyticAt ℂ (fun μ => g2HigherDropOp (B₂ μ u) (d + 1) (G₂ μ)
                (χInv₂ μ u qt.1, (lam₂ μ u (χInv₂ μ u qt.1))⁻¹ * qt.2)) μ0 :=
              AnalyticAt.comp (g := fun p : ℂ × G1ModPt => g2HigherDropOp (B₂ p.1 u) (d + 1) (G₂ p.1) p.2)
                (f := fun μ => (μ, (χInv₂ μ u qt.1, (lam₂ μ u (χInv₂ μ u qt.1))⁻¹ * qt.2)))
                (hH2A _ ⟨hμ0S0, hpt20_mem⟩) (analyticAt_id.prod ((AnalyticAt.pi hq2_ana).prod ht2_ana))
            have hJ1invA := hJ1_comp_A.inv (hJ₁0 μ0 hμ0 u hu q10 hq10_VB)
            have hJ2invA := hJ2_comp_A.inv (hJ₂0 μ0 hμ0 u hu _ (hχInv₂_mem μ0 hμ0 u hu qt.1 hqt.1))
            exact ⟨hJ1invA.mul hHcomp1A, hJ2invA.mul hHcomp2A,
              sg2dJetEq_mul hJ1invA hJ2invA hHcomp1A hHcomp2A hJ_inv_jet hHcomp_jet⟩
          exact sg2dJetEq_finset_sum _ (fun d hd => (hTerm d hd).1) (fun d hd => (hTerm d hd).2.1)
            (fun d hd => (hTerm d hd).2.2)
        -- Uniform O(|μ - μ0|^{N+1}) bound on the compact star segment K_a ⊆ D_a!
        let K_a : Set ℂ := (fun s : ℝ => (s : ℂ) * a) '' Set.Icc (0 : ℝ) 1
        have hKa : IsCompact K_a := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
        have hKaD : K_a ⊆ D_a := by rintro _ ⟨s, hs, rfl⟩; exact hDaStar a ha s hs
        obtain ⟨rH, hrH, C_F, hCF, _, hFbd⟩ := sg2dJet_uniform_bound hS hDa hμ0 hKa hKaD
          (fun p hp => (hF₁A p hp).sub (hF₂A p hp)) N
          (fun u hu k hk => by
            have hF1u : AnalyticAt ℂ (fun μ : ℂ => F₁ (μ, u)) μ0 :=
              AnalyticAt.comp (g := F₁) (f := fun μ => (μ, u)) (hF₁A (μ0, u) ⟨hμ0, hu⟩) (analyticAt_id.prod analyticAt_const)
            have hF2u : AnalyticAt ℂ (fun μ : ℂ => F₂ (μ, u)) μ0 :=
              AnalyticAt.comp (g := F₂) (f := fun μ => (μ, u)) (hF₂A (μ0, u) ⟨hμ0, hu⟩) (analyticAt_id.prod analyticAt_const)
            change iteratedDeriv k (fun μ => F₁ (μ, u) - F₂ (μ, u)) μ0 = 0
            rw [sg2dIteratedDeriv_sub_zero hF1u hF2u k, hF_jet u hu k hk, sub_self])
        have hm1A_u : AnalyticAt ℂ (fun μ => m₁ μ (r + 1) qt.1 qt.2) μ0 :=
          AnalyticAt.comp (g := fun p : ℂ × G1ModPt => m₁ p.1 (r + 1) p.2.1 p.2.2) (f := fun μ => (μ, qt))
            ((hmA (r + 1)).1 (μ0, qt) ⟨hμ0, hqt⟩) (analyticAt_id.prod analyticAt_const)
        have hm2A_u : AnalyticAt ℂ (fun μ => m₂ μ (r + 1) qt.1 qt.2) μ0 :=
          AnalyticAt.comp (g := fun p : ℂ × G1ModPt => m₂ p.1 (r + 1) p.2.1 p.2.2) (f := fun μ => (μ, qt))
            ((hmA (r + 1)).2 (μ0, qt) ⟨hμ0, hqt⟩) (analyticAt_id.prod analyticAt_const)
        obtain ⟨Cm, hCm, hEm⟩ := sg2dJetEq_to_bigO hm1A_u hm2A_u (hm_jet (r + 1) qt hqt)
        have hV1_u : AnalyticAt ℂ (fun μ => V₁ μ (r + 1) a qt) μ0 :=
          AnalyticAt.comp (g := fun p : (ℂ × ℂ) × G1ModPt => V₁ p.1.1 (r + 1) p.1.2 p.2)
            (f := fun μ => ((μ, a), qt)) (hV₁A (r + 1) ((μ0, a), qt) ⟨⟨hμ0, ha⟩, hqt⟩)
            ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
        have hV2_u : AnalyticAt ℂ (fun μ => V₂ μ (r + 1) a qt) μ0 :=
          AnalyticAt.comp (g := fun p : (ℂ × ℂ) × G1ModPt => V₂ p.1.1 (r + 1) p.1.2 p.2)
            (f := fun μ => ((μ, a), qt)) (hV₂A (r + 1) ((μ0, a), qt) ⟨⟨hμ0, ha⟩, hqt⟩)
            ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
        refine sg2dJetEq_of_bigO hV1_u hV2_u ⟨Cm + ‖a‖ * C_F, by positivity, ?_⟩
        filter_upwards [hEm, Metric.closedBall_mem_nhds μ0 hrH, hS.mem_nhds hμ0] with μ hmB hμrH hμS
        have hrec1 : V₁ μ (r + 1) a qt = m₁ μ (r + 1) qt.1 qt.2 + ∫ s in (0 : ℝ)..1, a * F₁ (μ, (s : ℂ) * a) :=
          hG2b.1.2.1 (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) (m₁ μ) r a qt
        have hrec2 : V₂ μ (r + 1) a qt = m₂ μ (r + 1) qt.1 qt.2 + ∫ s in (0 : ℝ)..1, a * F₂ (μ, (s : ℂ) * a) :=
          hG2b.1.2.1 (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ) (m₂ μ) r a qt
        have hint1 : IntervalIntegrable (fun s : ℝ => a * F₁ (μ, (s : ℂ) * a)) MeasureTheory.volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          intro s hs
          have hc : ContinuousAt (fun x : ℝ => (μ, (x : ℂ) * a)) s :=
            continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          exact (continuousAt_const.mul ((hF₁A _ ⟨hμS, hDaStar a ha s hs⟩).continuousAt.comp hc)).continuousWithinAt
        have hint2 : IntervalIntegrable (fun s : ℝ => a * F₂ (μ, (s : ℂ) * a)) MeasureTheory.volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          intro s hs
          have hc : ContinuousAt (fun x : ℝ => (μ, (x : ℂ) * a)) s :=
            continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          exact (continuousAt_const.mul ((hF₂A _ ⟨hμS, hDaStar a ha s hs⟩).continuousAt.comp hc)).continuousWithinAt
        rw [hrec1, hrec2]
        have hsub_int : (m₁ μ (r + 1) qt.1 qt.2 + ∫ s in (0 : ℝ)..1, a * F₁ (μ, (s : ℂ) * a)) -
            (m₂ μ (r + 1) qt.1 qt.2 + ∫ s in (0 : ℝ)..1, a * F₂ (μ, (s : ℂ) * a)) =
            (m₁ μ (r + 1) qt.1 qt.2 - m₂ μ (r + 1) qt.1 qt.2) +
              ∫ s in (0 : ℝ)..1, (a * F₁ (μ, (s : ℂ) * a) - a * F₂ (μ, (s : ℂ) * a)) := by
          rw [intervalIntegral.integral_sub hint1 hint2]; ring
        rw [hsub_int]
        have hint_le : ‖∫ s in (0 : ℝ)..1, (a * F₁ (μ, (s : ℂ) * a) - a * F₂ (μ, (s : ℂ) * a))‖ ≤
            ‖a‖ * C_F * ‖μ - μ0‖ ^ (N + 1) := by
          have hsub : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
              ‖a * F₁ (μ, (s : ℂ) * a) - a * F₂ (μ, (s : ℂ) * a)‖ ≤ ‖a‖ * C_F * ‖μ - μ0‖ ^ (N + 1) := by
            intro s hs
            rw [Set.uIoc_of_le zero_le_one] at hs
            rw [← mul_sub, norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hFbd μ hμrH ((s : ℂ) * a) ⟨s, Set.Ioc_subset_Icc_self hs, rfl⟩) (norm_nonneg _)
          simpa [sub_zero, norm_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hsub
        calc ‖(m₁ μ (r + 1) qt.1 qt.2 - m₂ μ (r + 1) qt.1 qt.2) +
                ∫ s in (0 : ℝ)..1, (a * F₁ (μ, (s : ℂ) * a) - a * F₂ (μ, (s : ℂ) * a))‖
            ≤ ‖m₁ μ (r + 1) qt.1 qt.2 - m₂ μ (r + 1) qt.1 qt.2‖ +
                ‖∫ s in (0 : ℝ)..1, (a * F₁ (μ, (s : ℂ) * a) - a * F₂ (μ, (s : ℂ) * a))‖ := norm_add_le _ _
          _ ≤ Cm * ‖μ - μ0‖ ^ (N + 1) + ‖a‖ * C_F * ‖μ - μ0‖ ^ (N + 1) := add_le_add hmB hint_le
          _ = (Cm + ‖a‖ * C_F) * ‖μ - μ0‖ ^ (N + 1) := by ring
  -- Conclude for g2TangentEvol = g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (V μ r a)!
  intro a ha r qt hqt
  have hqVB : qt.1 ∈ V_B := hV2B (hV12 hqt.1)
  have hV1aA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => V₁ p.1 r a p.2) (S_μ ×ˢ g1ConeDom V_2) := fun p hp =>
    AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => V₁ x.1.1 r x.1.2 x.2)
      (f := fun x : ℂ × G1ModPt => ((x.1, a), x.2)) (hV₁A r ((p.1, a), p.2) ⟨⟨hp.1, ha⟩, hp.2⟩)
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  have hV2aA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => V₂ p.1 r a p.2) (S_μ ×ˢ g1ConeDom V_2) := fun p hp =>
    AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => V₂ x.1.1 r x.1.2 x.2)
      (f := fun x : ℂ × G1ModPt => ((x.1, a), x.2)) (hV₂A r ((p.1, a), p.2) ⟨⟨hp.1, ha⟩, hp.2⟩)
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  have hχ1a : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => χ₁ μ a qt.1 i) μ0 := fun i =>
    AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₁ y.1.1 y.1.2 y.2 i) (f := fun μ => ((μ, a), qt.1))
      ((hχA i).1 ((μ0, a), qt.1) ⟨⟨hμ0, ha⟩, hqVB⟩) ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have hχ2a : ∀ i : Fin 2, AnalyticAt ℂ (fun μ => χ₂ μ a qt.1 i) μ0 := fun i =>
    AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => χ₂ y.1.1 y.1.2 y.2 i) (f := fun μ => ((μ, a), qt.1))
      ((hχA i).2.1 ((μ0, a), qt.1) ⟨⟨hμ0, ha⟩, hqVB⟩) ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have hlam1a : AnalyticAt ℂ (fun μ => lam₁ μ a qt.1) μ0 :=
    AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam₁ y.1.1 y.1.2 y.2) (f := fun μ => ((μ, a), qt.1))
      (hlam₁A ((μ0, a), qt.1) ⟨⟨hμ0, ha⟩, hqVB⟩) ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have hlam2a : AnalyticAt ℂ (fun μ => lam₂ μ a qt.1) μ0 :=
    AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => lam₂ y.1.1 y.1.2 y.2) (f := fun μ => ((μ, a), qt.1))
      (hlam₂A ((μ0, a), qt.1) ⟨⟨hμ0, ha⟩, hqVB⟩) ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have hJ1a : AnalyticAt ℂ (fun μ => J₁ μ a qt.1) μ0 :=
    AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J₁ y.1.1 y.1.2 y.2) (f := fun μ => ((μ, a), qt.1))
      (hJ₁A ((μ0, a), qt.1) ⟨⟨hμ0, ha⟩, hqVB⟩) ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have hJ2a : AnalyticAt ℂ (fun μ => J₂ μ a qt.1) μ0 :=
    AnalyticAt.comp (g := fun y : (ℂ × ℂ) × G1Q => J₂ y.1.1 y.1.2 y.2) (f := fun μ => ((μ, a), qt.1))
      (hJ₂A ((μ0, a), qt.1) ⟨⟨hμ0, ha⟩, hqVB⟩) ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have hΨ10 : (χ₁ μ0 a qt.1, lam₁ μ0 a qt.1 * qt.2) ∈ g1ConeDom V_2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV1_m, _, _, _, _⟩ := (hFlow μ0 hμ0).1
    exact ⟨(hV1_m a ha qt.1 hqt.1).1, mul_ne_zero (hlam₁0 μ0 hμ0 a ha qt.1 hqVB) hqt.2⟩
  have hΨ20 : (χ₂ μ0 a qt.1, lam₂ μ0 a qt.1 * qt.2) ∈ g1ConeDom V_2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV1_m, _, _, _, _⟩ := (hFlow μ0 hμ0).2
    exact ⟨(hV1_m a ha qt.1 hqt.1).1, mul_ne_zero (hlam₂0 μ0 hμ0 a ha qt.1 hqVB) hqt.2⟩
  have hVcomp_jet := sg2dJetEq_comp_modPt hS (sg2dConeDom_isOpen hV2) hμ0 hV1aA hV2aA
    (fun w hw => hV_jet r a ha w hw)
    hχ1a hχ2a (hlam1a.mul analyticAt_const) (hlam2a.mul analyticAt_const)
    (fun i => ((hFlow_jet a ha qt.1 hqVB).1 i).1)
    (sg2dJetEq_mul hlam1a hlam2a analyticAt_const analyticAt_const (hFlow_jet a ha qt.1 hqVB).2.1 (fun _ _ => rfl))
    hΨ10
  have hVcomp1A : AnalyticAt ℂ (fun μ => V₁ μ r a (χ₁ μ a qt.1, lam₁ μ a qt.1 * qt.2)) μ0 :=
    AnalyticAt.comp (g := fun p : ℂ × G1ModPt => V₁ p.1 r a p.2)
      (f := fun μ => (μ, (χ₁ μ a qt.1, lam₁ μ a qt.1 * qt.2))) (hV1aA _ ⟨hμ0, hΨ10⟩)
      (analyticAt_id.prod ((AnalyticAt.pi hχ1a).prod (hlam1a.mul analyticAt_const)))
  have hVcomp2A : AnalyticAt ℂ (fun μ => V₂ μ r a (χ₂ μ a qt.1, lam₂ μ a qt.1 * qt.2)) μ0 :=
    AnalyticAt.comp (g := fun p : ℂ × G1ModPt => V₂ p.1 r a p.2)
      (f := fun μ => (μ, (χ₂ μ a qt.1, lam₂ μ a qt.1 * qt.2))) (hV2aA _ ⟨hμ0, hΨ20⟩)
      (analyticAt_id.prod ((AnalyticAt.pi hχ2a).prod (hlam2a.mul analyticAt_const)))
  exact sg2dJetEq_mul hJ1a hJ2a hVcomp1A hVcomp2A (hFlow_jet a ha qt.1 hqVB).2.2 hVcomp_jet

/-! ### 4. Part 5: Concrete Nontrivial Witness `H = z t + ξ₁ + z² t` -/

private lemma sg2dDirD_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {L : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f L x) :
    sg2dDirD v f x = L v := by
  simp only [sg2dDirD, hf.fderiv]

private lemma sg2dPart5
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1) (hG2b : T_g_2b_inter_engine_v1) :
    ∃ (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ),
      (∀ a ∈ Metric.ball (0 : ℂ) 2, g2IsTangentSkewOp (g1Tube Set.univ 1 1) (B a)) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) 2) Set.univ Set.univ Set.univ Set.univ
        B χ χInv lam J ∧
      (∀ q : G1Q, g2CoeffB (B 0) q = 1 ∧ g2CoeffV (B 0) 0 q = 1 ∧ g2CoeffV (B 0) 1 q = 0) ∧
      g2TangentEvol B χ χInv lam J g1ModGen 1 1 ![0, 0] 1 ≠ 0 := by
  let H : F1PhasePt → ℂ := fun pt => pt.1 0 * pt.2 0 + pt.2 1 + (pt.1 0) ^ 2 * pt.2 0
  let B0 : F1ZSym := f1OfDrop 1 (f1SkewLift H)
  let B : ℂ → F1ZSym := fun _ => B0
  let χ : ℂ → G1Q → G1Q := fun a q => ![q 0 + a, q 1]
  let χInv : ℂ → G1Q → G1Q := fun a q => ![q 0 - a, q 1]
  let lam : ℂ → G1Q → ℂ := fun a _ => Complex.exp (-a)
  let J : ℂ → G1Q → ℂ := fun _ _ => 1
  let U : Set F1PhasePt := g1Tube Set.univ 1 1
  have hU_open : IsOpen U := sg2dTube_isOpen isOpen_univ
  have hU_conic : f1IsConic U := sg2dTube_isConic
  have hH_ana : AnalyticOnNhd ℂ H U := fun pt _ =>
    (((sg2dCoordYCLM 0).analyticAt pt).mul ((sg2dCoordPCLM 0).analyticAt pt)).add
      ((sg2dCoordPCLM 1).analyticAt pt) |>.add
      ((((sg2dCoordYCLM 0).analyticAt pt).pow 2).mul ((sg2dCoordPCLM 0).analyticAt pt))
  have hH_hom : f1IsHomog 1 U H := fun pt _ c _ => by
    simp only [H, Pi.smul_apply, smul_eq_mul, zpow_one]; ring
  have hSkew := hF1.2.2.2.1 U H hU_open hU_conic hH_ana hH_hom
  -- Explicit exact formulas for f1DY / f1DP of H (valid everywhere on F1PhasePt)
  have hY0_H : f1DY 0 H = fun pt => pt.2 0 + 2 * pt.1 0 * pt.2 0 := by
    funext pt
    have hf1 : HasFDerivAt (fun x : F1PhasePt => x.1 0 * x.2 0)
        (pt.1 0 • sg2dCoordPCLM 0 + pt.2 0 • sg2dCoordYCLM 0) pt :=
      (sg2dCoordYCLM 0).hasFDerivAt.mul (sg2dCoordPCLM 0).hasFDerivAt
    have hf2 : HasFDerivAt (fun x : F1PhasePt => (x.1 0) ^ 2 * x.2 0)
        ((pt.1 0) ^ 2 • sg2dCoordPCLM 0 + pt.2 0 • ((2 * pt.1 0) • sg2dCoordYCLM 0)) pt := by
      have hsq : HasFDerivAt (fun x : F1PhasePt => (x.1 0) ^ 2) ((2 * pt.1 0) • sg2dCoordYCLM 0) pt := by
        have h := ((sg2dCoordYCLM 0).hasFDerivAt (x := pt)).mul (sg2dCoordYCLM 0).hasFDerivAt
        change HasFDerivAt (fun x : F1PhasePt => x.1 0 * x.1 0) _ pt at h
        have hfn : (fun x : F1PhasePt => x.1 0 * x.1 0) = fun x => (x.1 0) ^ 2 := funext fun x => (sq _).symm
        rw [hfn] at h
        have hL : (2 * pt.1 0) • sg2dCoordYCLM 0 =
            (sg2dCoordYCLM 0) pt • sg2dCoordYCLM 0 + (sg2dCoordYCLM 0) pt • sg2dCoordYCLM 0 := by
          exact ContinuousLinearMap.ext fun v => by simp [sg2dCoordYCLM]; ring
        exact hL ▸ h
      exact hsq.mul (sg2dCoordPCLM 0).hasFDerivAt
    have hf : HasFDerivAt H
        ((pt.1 0 • sg2dCoordPCLM 0 + pt.2 0 • sg2dCoordYCLM 0) + sg2dCoordPCLM 1 +
          ((pt.1 0) ^ 2 • sg2dCoordPCLM 0 + pt.2 0 • ((2 * pt.1 0) • sg2dCoordYCLM 0))) pt :=
      (hf1.add (sg2dCoordPCLM 1).hasFDerivAt).add hf2
    rw [sg2dDY_eq, sg2dDirD_apply (sg2dDirY 0) hf]
    simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]; ring
  have hY00_H : f1DY 0 (f1DY 0 H) = fun pt => 2 * pt.2 0 := by
    rw [hY0_H]; funext pt
    have h1 : HasFDerivAt (fun x : F1PhasePt => x.2 0 + 2 * x.1 0 * x.2 0)
        (sg2dCoordPCLM 0 + ((2 * pt.1 0) • sg2dCoordPCLM 0 + pt.2 0 • ((2 : ℂ) • sg2dCoordYCLM 0))) pt :=
      (sg2dCoordPCLM 0).hasFDerivAt.add
        (((sg2dCoordYCLM 0).hasFDerivAt.const_mul 2).mul (sg2dCoordPCLM 0).hasFDerivAt)
    rw [sg2dDY_eq, sg2dDirD_apply (sg2dDirY 0) h1]
    simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]; ring
  have hP_H : ∀ i : Fin 3, f1DP i H = fun pt =>
      if i = 0 then pt.1 0 + (pt.1 0) ^ 2 else if i = 1 then 1 else 0 := by
    intro i; funext pt
    have hf1 : HasFDerivAt (fun x : F1PhasePt => x.1 0 * x.2 0)
        (pt.1 0 • sg2dCoordPCLM 0 + pt.2 0 • sg2dCoordYCLM 0) pt :=
      (sg2dCoordYCLM 0).hasFDerivAt.mul (sg2dCoordPCLM 0).hasFDerivAt
    have hf2 : HasFDerivAt (fun x : F1PhasePt => (x.1 0) ^ 2 * x.2 0)
        ((pt.1 0) ^ 2 • sg2dCoordPCLM 0 + pt.2 0 • ((2 * pt.1 0) • sg2dCoordYCLM 0)) pt := by
      have hsq : HasFDerivAt (fun x : F1PhasePt => (x.1 0) ^ 2) ((2 * pt.1 0) • sg2dCoordYCLM 0) pt := by
        have h := ((sg2dCoordYCLM 0).hasFDerivAt (x := pt)).mul (sg2dCoordYCLM 0).hasFDerivAt
        change HasFDerivAt (fun x : F1PhasePt => x.1 0 * x.1 0) _ pt at h
        have hfn : (fun x : F1PhasePt => x.1 0 * x.1 0) = fun x => (x.1 0) ^ 2 := funext fun x => (sq _).symm
        rw [hfn] at h
        have hL : (2 * pt.1 0) • sg2dCoordYCLM 0 =
            (sg2dCoordYCLM 0) pt • sg2dCoordYCLM 0 + (sg2dCoordYCLM 0) pt • sg2dCoordYCLM 0 := by
          exact ContinuousLinearMap.ext fun v => by simp [sg2dCoordYCLM]; ring
        exact hL ▸ h
      exact hsq.mul (sg2dCoordPCLM 0).hasFDerivAt
    have hf : HasFDerivAt H
        ((pt.1 0 • sg2dCoordPCLM 0 + pt.2 0 • sg2dCoordYCLM 0) + sg2dCoordPCLM 1 +
          ((pt.1 0) ^ 2 • sg2dCoordPCLM 0 + pt.2 0 • ((2 * pt.1 0) • sg2dCoordYCLM 0))) pt :=
      (hf1.add (sg2dCoordPCLM 1).hasFDerivAt).add hf2
    rw [sg2dDP_eq, sg2dDirD_apply (sg2dDirP i) hf]
    rcases sg2dFin3_cases i with rfl | rfl | rfl <;>
      simp [sg2dDirP, sg2dCoordYCLM, sg2dCoordPCLM]
  have hY_negH : ∀ i : Fin 3, f1DY i (f1NegMom H) = fun pt =>
      if i = 0 then -(pt.2 0 + 2 * pt.1 0 * pt.2 0) else 0 := by
    intro i; funext pt
    have hneg : f1NegMom H = fun x => (-1 : ℂ) * H x := funext fun x => by
      simp only [f1NegMom, H, Pi.neg_apply]; ring
    rw [hneg]
    have hH_fd : HasFDerivAt H
        ((pt.1 0 • sg2dCoordPCLM 0 + pt.2 0 • sg2dCoordYCLM 0) + sg2dCoordPCLM 1 +
          ((pt.1 0) ^ 2 • sg2dCoordPCLM 0 + pt.2 0 • ((2 * pt.1 0) • sg2dCoordYCLM 0))) pt := by
      have hf1 : HasFDerivAt (fun x : F1PhasePt => x.1 0 * x.2 0)
          (pt.1 0 • sg2dCoordPCLM 0 + pt.2 0 • sg2dCoordYCLM 0) pt :=
        (sg2dCoordYCLM 0).hasFDerivAt.mul (sg2dCoordPCLM 0).hasFDerivAt
      have hf2 : HasFDerivAt (fun x : F1PhasePt => (x.1 0) ^ 2 * x.2 0)
          ((pt.1 0) ^ 2 • sg2dCoordPCLM 0 + pt.2 0 • ((2 * pt.1 0) • sg2dCoordYCLM 0)) pt := by
        have hsq : HasFDerivAt (fun x : F1PhasePt => (x.1 0) ^ 2) ((2 * pt.1 0) • sg2dCoordYCLM 0) pt := by
          have h := ((sg2dCoordYCLM 0).hasFDerivAt (x := pt)).mul (sg2dCoordYCLM 0).hasFDerivAt
          change HasFDerivAt (fun x : F1PhasePt => x.1 0 * x.1 0) _ pt at h
          have hfn : (fun x : F1PhasePt => x.1 0 * x.1 0) = fun x => (x.1 0) ^ 2 := funext fun x => (sq _).symm
          rw [hfn] at h
          have hL : (2 * pt.1 0) • sg2dCoordYCLM 0 =
              (sg2dCoordYCLM 0) pt • sg2dCoordYCLM 0 + (sg2dCoordYCLM 0) pt • sg2dCoordYCLM 0 := by
            exact ContinuousLinearMap.ext fun v => by simp [sg2dCoordYCLM]; ring
          exact hL ▸ h
        exact hsq.mul (sg2dCoordPCLM 0).hasFDerivAt
      exact (hf1.add (sg2dCoordPCLM 1).hasFDerivAt).add hf2
    rw [sg2dDY_eq, sg2dDirD_apply (sg2dDirY i) (hH_fd.const_mul (-1))]
    rcases sg2dFin3_cases i with rfl | rfl | rfl
    · simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]; ring
    · simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]
    · simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]
  have hP0Y0_negH : f1DP 0 (f1DY 0 (f1NegMom H)) = fun pt => -(1 + 2 * pt.1 0) := by
    rw [hY_negH 0]; simp only [↓reduceIte]; funext pt
    have hf : HasFDerivAt (fun x : F1PhasePt => -(x.2 0 + 2 * x.1 0 * x.2 0))
        (-(sg2dCoordPCLM 0 + ((2 * pt.1 0) • sg2dCoordPCLM 0 + pt.2 0 • ((2 : ℂ) • sg2dCoordYCLM 0)))) pt :=
      ((sg2dCoordPCLM 0).hasFDerivAt.add
        (((sg2dCoordYCLM 0).hasFDerivAt.const_mul 2).mul (sg2dCoordPCLM 0).hasFDerivAt)).neg
    rw [sg2dDP_eq, sg2dDirD_apply (sg2dDirP 0) hf]
    simp [sg2dDirP, sg2dCoordYCLM, sg2dCoordPCLM]
  have hSkew1 : ∀ pt : F1PhasePt, f1SkewLift H 1 pt.1 pt.2 = (1 / 2 : ℂ) + pt.1 0 := by
    intro pt
    unfold f1SkewLift f1DropAdjoint f1DropQ0 f1MultiSum
    simp only [one_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_zero, Nat.sub_self, zero_sub]
    have h0term : f1Piece (fun r y p => if r = 0 then H (y, p) else 0) 0 = H := funext fun x => by
      simp [f1Piece]
    have h1term : f1Piece (fun r y p => if r = 0 then H (y, p) else 0) 1 = fun _ => 0 := funext fun x => by
      simp [f1Piece]
    have hIter0 : ∀ α : Fin 3 → ℕ, f1IterP α (f1IterY α (f1NegMom (fun _ : F1PhasePt => (0 : ℂ)))) pt = 0 := by
      intro α
      have hneg0 : f1NegMom (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun _ => rfl
      rw [hneg0]
      have hD0 : ∀ (v : F1PhasePt) (k : ℕ), (sg2dDirD v)^[k] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        intro v k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ', Function.comp_apply, ih]; funext x; simp [sg2dDirD]
      unfold f1IterP f1IterY; simp only [sg2dDY_eq, sg2dDP_eq, hD0]
    simp only [h0term, h1term, hIter0, mul_zero, add_zero]
    simp only [f1IterP, f1IterY, f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, Nat.factorial_one,
      Function.iterate_zero, Function.iterate_one, id_eq]
    have hY1 : f1DY 1 (f1NegMom H) = fun _ => 0 := by rw [hY_negH 1]; funext x; simp
    have hY2 : f1DY 2 (f1NegMom H) = fun _ => 0 := by rw [hY_negH 2]; funext x; simp
    have hDP0_const : ∀ i : Fin 3, f1DP i (fun _ : F1PhasePt => (0 : ℂ)) pt = 0 := fun i => by simp [f1DP]
    rw [hY1, hY2, hDP0_const 1, hDP0_const 2, hP0Y0_negH]
    ring
  have hSkew2 : ∀ pt : F1PhasePt, f1SkewLift H 2 pt.1 pt.2 = 0 := by
    intro pt
    have hNeg2 : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = 2 →
        f1IterP α (f1IterY α (f1NegMom H)) pt = 0 := by
      intro α hα
      have hD0 : ∀ (v : F1PhasePt) (k : ℕ), (sg2dDirD v)^[k] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        intro v k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ', Function.comp_apply, ih]; funext x; simp [sg2dDirD]
      have hKillP : ∀ (g : F1PhasePt → ℂ), g = (fun _ => 0) → f1IterP α g pt = 0 := by
        intro g hg; rw [hg]; unfold f1IterP; simp only [sg2dDP_eq, hD0]
      have hY_d0 : ∀ j : Fin 3, j ≠ 0 → f1DY j (fun z : F1PhasePt => -(z.2 0 + 2 * z.1 0 * z.2 0)) = fun _ => 0 := by
        intro j hj; funext x
        have hf : HasFDerivAt (fun z : F1PhasePt => -(z.2 0 + 2 * z.1 0 * z.2 0))
            (-(sg2dCoordPCLM 0 + ((2 * x.1 0) • sg2dCoordPCLM 0 + x.2 0 • ((2 : ℂ) • sg2dCoordYCLM 0)))) x :=
          ((sg2dCoordPCLM 0).hasFDerivAt.add
            (((sg2dCoordYCLM 0).hasFDerivAt.const_mul 2).mul (sg2dCoordPCLM 0).hasFDerivAt)).neg
        rw [sg2dDY_eq, sg2dDirD_apply (sg2dDirY j) hf]
        rcases sg2dFin3_cases j with rfl | rfl | rfl
        · exact False.elim (hj rfl)
        · simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]
        · simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]
      have hcases : α 0 = 2 ∧ α 1 = 0 ∧ α 2 = 0 ∨
          α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 0 ∨ α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 1 ∨
          α 0 = 0 ∧ α 1 = 2 ∧ α 2 = 0 ∨ α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∨ α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 2 := by omega
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · unfold f1IterP f1IterY
        rw [h0, h1, h2]; simp only [Function.iterate_zero, id_eq]
        have hY02 : (f1DY 0)^[2] (f1NegMom H) = fun x => -(2 * x.2 0) := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hY_negH 0]
          simp only [↓reduceIte]; funext x
          have hf : HasFDerivAt (fun z : F1PhasePt => -(z.2 0 + 2 * z.1 0 * z.2 0))
              (-(sg2dCoordPCLM 0 + ((2 * x.1 0) • sg2dCoordPCLM 0 + x.2 0 • ((2 : ℂ) • sg2dCoordYCLM 0)))) x :=
            ((sg2dCoordPCLM 0).hasFDerivAt.add
              (((sg2dCoordYCLM 0).hasFDerivAt.const_mul 2).mul (sg2dCoordPCLM 0).hasFDerivAt)).neg
          rw [sg2dDY_eq, sg2dDirD_apply (sg2dDirY 0) hf]
          simp [sg2dDirY, sg2dCoordYCLM, sg2dCoordPCLM]; ring
        rw [hY02, Function.iterate_succ_apply', Function.iterate_one]
        have hP0_1 : f1DP 0 (fun x : F1PhasePt => -(2 * x.2 0)) = fun _ => -(2 : ℂ) := by
          funext x
          have hf : HasFDerivAt (fun z : F1PhasePt => -(2 * z.2 0)) (-((2 : ℂ) • sg2dCoordPCLM 0)) x :=
            ((sg2dCoordPCLM 0).hasFDerivAt.const_mul 2).neg
          rw [sg2dDP_eq, sg2dDirD_apply (sg2dDirP 0) hf]
          simp [sg2dDirP, sg2dCoordPCLM]
        rw [hP0_1]; simp [f1DP]
      · refine hKillP _ ?_
        unfold f1IterY; rw [h0, h1, h2]; simp only [Function.iterate_zero, Function.iterate_one, id_eq, hY_negH 0, ↓reduceIte]
        exact hY_d0 1 (by decide)
      · refine hKillP _ ?_
        unfold f1IterY; rw [h0, h1, h2]; simp only [Function.iterate_zero, Function.iterate_one, id_eq, hY_negH 0, ↓reduceIte]
        exact hY_d0 2 (by decide)
      · refine hKillP _ ?_
        unfold f1IterY; rw [h0, h1, h2]; simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply']
        have hY1 : f1DY 1 (f1NegMom H) = fun _ => 0 := by rw [hY_negH 1]; funext x; simp
        rw [hY1]; funext x; simp [f1DY]
      · refine hKillP _ ?_
        unfold f1IterY; rw [h0, h1, h2]; simp only [Function.iterate_zero, Function.iterate_one, id_eq]
        have hY1 : f1DY 1 (f1NegMom H) = fun _ => 0 := by rw [hY_negH 1]; funext x; simp
        rw [hY1]; funext x; simp [f1DY]
      · refine hKillP _ ?_
        unfold f1IterY; rw [h0, h1, h2]; simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply']
        have hY2 : f1DY 2 (f1NegMom H) = fun _ => 0 := by rw [hY_negH 2]; funext x; simp
        rw [hY2]; funext x; simp [f1DY]
    unfold f1SkewLift f1DropAdjoint f1DropQ0
    have h0term : f1Piece (fun r y p => if r = 0 then H (y, p) else 0) 0 = H := funext fun x => by simp [f1Piece]
    have hIter0 : ∀ (r : ℕ) (α : Fin 3 → ℕ), r ≠ 0 →
        f1IterP α (f1IterY α (f1NegMom (f1Piece (fun r y p => if r = 0 then H (y, p) else 0) r))) pt = 0 := by
      intro r α hr
      have hr0 : f1NegMom (f1Piece (fun r y p => if r = 0 then H (y, p) else 0) r) = fun _ => 0 := funext fun x => by
        simp [f1NegMom, f1Piece, hr]
      rw [hr0]
      have hD0 : ∀ (v : F1PhasePt) (k : ℕ), (sg2dDirD v)^[k] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        intro v k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ', Function.comp_apply, ih]; funext x; simp [sg2dDirD]
      unfold f1IterP f1IterY; simp only [sg2dDY_eq, sg2dDP_eq, hD0]
    have hsum0 : ∑ r ∈ Finset.range 3, f1MultiSum (2 - r) (fun α =>
        ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (f1Piece (fun r y p => if r = 0 then H (y, p) else 0) r))) pt) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hr0 : r = 0
      · subst hr0; rw [h0term, Nat.sub_zero]
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have hsum2 : a0 + a1 + (2 - a0 - a1) = 2 := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; omega
        dsimp only
        rw [hNeg2 ![a0, a1, 2 - a0 - a1] (by simpa using hsum2), mul_zero]
      · unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only
        rw [hIter0 r _ hr0, mul_zero]
    rw [hsum0]; simp
  have hcoeff : ∀ q : G1Q, g2CoeffB B0 q = 1 ∧ g2CoeffV B0 0 q = 1 ∧ g2CoeffV B0 1 q = 0 := by
    intro q
    have hB0_1 : f1ZPiece B0 1 = fun pt => f1SkewLift H 0 pt.1 pt.2 := funext fun pt => by
      unfold f1ZPiece B0 f1OfDrop; simp
    have hEqH : Set.EqOn (f1ZPiece B0 1) H U := fun pt hpt => by rw [hB0_1]; exact hSkew.2.1 pt hpt
    have hpt0 : (![0, q 0, q 1], ![1, 0, 0]) ∈ U := sg2dEmbed_mem_tube zero_lt_one zero_lt_one trivial
    have hs01 : (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) 1 = 0 := by decide
    have hs10 : (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) 0 = 0 := by decide
    refine ⟨?_, ?_, ?_⟩
    · unfold g2CoeffB g1SymTaylorCoeff
      simp only [Nat.cast_zero, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul,
        Function.iterate_zero, Function.iterate_one, id_eq, sg2dDY_eq]
      rw [sg2dDirD_congr (sg2dDirY 0) hU_open hEqH hpt0, ← sg2dDY_eq, hY0_H]; simp
    · unfold g2CoeffV g1SymTaylorCoeff
      simp only [Nat.cast_zero, sub_zero, Pi.single_eq_same, hs01,
        Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul,
        Function.iterate_zero, Function.iterate_one, id_eq, sg2dDP_eq]
      rw [sg2dDirD_congr (sg2dDirP 1) hU_open hEqH hpt0, ← sg2dDP_eq, hP_H 1]; simp
    · unfold g2CoeffV g1SymTaylorCoeff
      simp only [Nat.cast_zero, sub_zero, Pi.single_eq_same, hs10,
        Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul,
        Function.iterate_zero, Function.iterate_one, id_eq, sg2dDP_eq]
      rw [sg2dDirD_congr (sg2dDirP 2) hU_open hEqH hpt0, ← sg2dDP_eq, hP_H 2]; simp
  -- Assemble all 4 conjuncts of Part 5!
  refine ⟨B, χ, χInv, lam, J, ?_, ?_, hcoeff, ?_⟩
  · -- (5.1) g2IsTangentSkewOp U (B a)
    intro _ _
    have hToDrop : f1ToDrop 1 B0 = f1SkewLift H := by
      funext r y p; unfold f1ToDrop B0 f1OfDrop
      have h1 : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      simp [h1]
    have hZ_ana : f1ZIsAnalytic 1 U B0 := by
      refine ⟨fun deg hd y p => by unfold B0 f1OfDrop; simp [not_le.mpr hd],
        hSkew.1.1, hSkew.1.2.1, ?_, ?_⟩
      · intro l; rw [hToDrop]; exact hSkew.1.2.2.1 l
      · intro K hK hKU; rw [hToDrop]; exact hSkew.1.2.2.2 K hK hKU
    have hZ_skew : f1ZEqOn U (f1ZAdjoint 1 B0) (f1ZSmul (-1) B0) := by
      intro deg pt hpt
      unfold f1ZAdjoint f1ZSmul
      rw [hToDrop]
      unfold B0 f1OfDrop
      by_cases hd : deg ≤ 1
      · simp only [hd, ↓reduceIte]
        rw [hSkew.2.2 (1 - deg).toNat pt hpt]; ring
      · simp [hd]
    have hZ_van : ∀ pt ∈ U ∩ g1Lambda0Set, f1Principal 1 B0 pt = 0 := by
      intro pt hpt
      unfold f1Principal B0 f1OfDrop
      simp only [le_refl, ↓reduceIte, sub_self, Int.toNat_zero, hSkew.2.1 pt hpt.1]
      rcases hpt.2 with ⟨hz, hx1, _, _⟩
      simp [H, hz, hx1]
    exact ⟨hZ_ana, hZ_skew, hZ_van⟩
  · -- (5.2) g2IsTangentConeFlow
    have hdiv0 : ∀ q : G1Q, g2DivV B0 q = 0 := by
      intro q; unfold g2DivV
      have h0 : (fun qt : G1ModPt => g2CoeffV B0 0 qt.1) = fun _ => 1 := funext fun qt => (hcoeff qt.1).2.1
      have h1 : (fun qt : G1ModPt => g2CoeffV B0 1 qt.1) = fun _ => 0 := funext fun qt => (hcoeff qt.1).2.2
      rw [h0, h1]; simp [g1ModDq]
    refine ⟨Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), ?_,
      isOpen_univ, isOpen_univ, isOpen_univ, isOpen_univ, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl,
      ?_, ?_, ?_, ?_,
      fun _ _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ => ⟨trivial, trivial⟩,
      ?_, ?_, ?_, ?_⟩
    · intro a ha s hs
      rw [Metric.mem_ball, dist_zero_right] at ha ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      calc s * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖a‖ := one_mul _
        _ < 2 := ha
    · intro i p _
      rcases sg2dFin2_cases i with rfl | rfl
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => aq.2 0 + aq.1) p
        exact (((sg2dBaseQCLM 0).analyticAt p.2).comp analyticAt_snd).add analyticAt_fst
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => aq.2 1) p
        exact ((sg2dBaseQCLM 1).analyticAt p.2).comp analyticAt_snd
    · intro i p _
      rcases sg2dFin2_cases i with rfl | rfl
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => aq.2 0 - aq.1) p
        exact (((sg2dBaseQCLM 0).analyticAt p.2).comp analyticAt_snd).sub analyticAt_fst
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => aq.2 1) p
        exact ((sg2dBaseQCLM 1).analyticAt p.2).comp analyticAt_snd
    · intro p _
      have hexpA : AnalyticAt ℂ Complex.exp (-p.1) :=
        Complex.differentiable_exp.differentiableOn.analyticAt Filter.univ_mem
      exact (hexpA.comp analyticAt_id.neg).comp analyticAt_fst
    · intro p _; exact analyticAt_const
    · intro a _ q _
      refine ⟨trivial, trivial, ?_, ?_⟩
      · ext i; rcases sg2dFin2_cases i with rfl | rfl <;> simp [χ, χInv]
      · ext i; rcases sg2dFin2_cases i with rfl | rfl <;> simp [χ, χInv]
    · intro a _ q _
      refine ⟨Complex.exp_ne_zero _, one_ne_zero, ?_⟩
      have hJmat : g2JacQ (χ a) q = 1 := by
        ext i j
        unfold g2JacQ
        rcases sg2dFin2_cases i with rfl | rfl <;> rcases sg2dFin2_cases j with rfl | rfl
        · have hf : HasFDerivAt (fun x : G1Q => x 0 + a) (sg2dBaseQCLM 0) q :=
            (sg2dBaseQCLM 0).hasFDerivAt.add_const a
          change fderiv ℂ (fun x : G1Q => x 0 + a) q (Pi.single 0 1) = 1
          rw [hf.fderiv]; simp [sg2dBaseQCLM]
        · have hf : HasFDerivAt (fun x : G1Q => x 0 + a) (sg2dBaseQCLM 0) q :=
            (sg2dBaseQCLM 0).hasFDerivAt.add_const a
          change fderiv ℂ (fun x : G1Q => x 0 + a) q (Pi.single 1 1) = 0
          rw [hf.fderiv]; simp [sg2dBaseQCLM]
        · have hf : HasFDerivAt (fun x : G1Q => x 1) (sg2dBaseQCLM 1) q := (sg2dBaseQCLM 1).hasFDerivAt
          change fderiv ℂ (fun x : G1Q => x 1) q (Pi.single 0 1) = 0
          rw [hf.fderiv]; simp [sg2dBaseQCLM]
        · have hf : HasFDerivAt (fun x : G1Q => x 1) (sg2dBaseQCLM 1) q := (sg2dBaseQCLM 1).hasFDerivAt
          change fderiv ℂ (fun x : G1Q => x 1) q (Pi.single 1 1) = 1
          rw [hf.fderiv]; simp [sg2dBaseQCLM]
      rw [hJmat, Matrix.det_one]; simp [J]
    · intro q _
      refine ⟨?_, by simp [lam], rfl⟩
      ext i; rcases sg2dFin2_cases i with rfl | rfl <;> simp [χ]
    · intro a _ q _
      obtain ⟨hb, hv0, hv1⟩ := hcoeff q
      have hd0 := hdiv0 q
      refine ⟨fun k => ?_, ?_, ?_⟩
      · rcases sg2dFin2_cases k with rfl | rfl
        · have hdL : deriv (fun u : ℂ => q 0 + u) a = 1 := ((hasDerivAt_id a).const_add (q 0)).deriv
          have hf : HasFDerivAt (fun x : G1Q => x 0 + a) (sg2dBaseQCLM 0) q :=
            (sg2dBaseQCLM 0).hasFDerivAt.add_const a
          change deriv (fun u : ℂ => q 0 + u) a =
            g2CoeffV B0 0 q * fderiv ℂ (fun x : G1Q => x 0 + a) q (Pi.single 0 1) +
            g2CoeffV B0 1 q * fderiv ℂ (fun x : G1Q => x 0 + a) q (Pi.single 1 1)
          rw [hdL, hv0, hv1, hf.fderiv]; simp [sg2dBaseQCLM]
        · have hf : HasFDerivAt (fun x : G1Q => x 1) (sg2dBaseQCLM 1) q := (sg2dBaseQCLM 1).hasFDerivAt
          change deriv (fun _ : ℂ => q 1) a =
            g2CoeffV B0 0 q * fderiv ℂ (fun x : G1Q => x 1) q (Pi.single 0 1) +
            g2CoeffV B0 1 q * fderiv ℂ (fun x : G1Q => x 1) q (Pi.single 1 1)
          rw [deriv_const, hv0, hv1, hf.fderiv]; simp [sg2dBaseQCLM]
      · have hdL : HasDerivAt (fun u : ℂ => Complex.exp (-u)) (-Complex.exp (-a)) a := by
          have h1 := (Complex.hasDerivAt_exp (-a)).comp a (hasDerivAt_id a).neg
          change HasDerivAt (fun u : ℂ => Complex.exp (-u)) _ a at h1
          simpa using h1
        change deriv (fun u : ℂ => Complex.exp (-u)) a = _
        rw [hdL.deriv, hb, hv0, hv1]
        simp [lam]
      · change deriv (fun _ : ℂ => (1 : ℂ)) a = _
        rw [deriv_const, hd0]
        simp [J]
  · -- (5.4) Exact computation: g2TangentEvol ... 1 1 ![0, 0] 1 = (1/4) * (exp 1 - 1) ≠ 0!
    have hHD1 : ∀ qt : G1ModPt, qt.2 ≠ 0 → g2HigherDropOp B0 1 (fun _ => 1) qt = (4 * qt.2)⁻¹ := by
      intro qt hqt2
      have hQ_const : ∀ b0 b1 : ℕ, g1ModIterQ ![b0, b1] (fun _ : G1ModPt => (1 : ℂ)) =
          fun _ => if b0 = 0 ∧ b1 = 0 then 1 else 0 := by
        intro b0 b1
        unfold g1ModIterQ
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2dModDq_eq]
        have hD_const : ∀ (v : G1ModPt) (k : ℕ) (c : ℂ),
            (sg2dDirD v)^[k] (fun _ : G1ModPt => c) = fun _ => if k = 0 then c else 0 := by
          intro v k
          induction k with
          | zero => intro c; rfl
          | succ k ih =>
            intro c
            rw [Function.iterate_succ_apply', ih c]
            funext x; simp [sg2dDirD]
        rw [hD_const (sg2dDirQ 0) b0 1, hD_const (sg2dDirQ 1) b1]
        funext x; by_cases h0 : b0 = 0 <;> by_cases h1 : b1 = 0 <;> simp [h0, h1]
      have hB0_1 : Set.EqOn (f1ZPiece B0 1) H U := fun pt hpt => by
        unfold f1ZPiece B0 f1OfDrop; simp [hSkew.2.1 pt hpt]
      have hB0_0 : f1ZPiece B0 0 = fun pt => (1 / 2 : ℂ) + pt.1 0 := funext fun pt => by
        unfold f1ZPiece B0 f1OfDrop; simp [hSkew1 pt]
      have hB0_m1 : f1ZPiece B0 (-1) = fun _ => 0 := funext fun pt => by
        unfold f1ZPiece B0 f1OfDrop
        have h1 : (-1 : ℤ) ≤ 1 := by omega
        simp [h1, hSkew2 pt]
      have hpt0 : (![0, qt.1 0, qt.1 1], ![1, 0, 0]) ∈ U := sg2dEmbed_mem_tube zero_lt_one zero_lt_one trivial
      have hc02 : g1SymTaylorCoeff 1 B0 0 2 ![0, 0] qt.1 = 1 := by
        unfold g1SymTaylorCoeff
        simp only [Nat.cast_zero, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Nat.factorial_two, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, mul_one,
          Function.iterate_zero, id_eq, sg2dDY_eq]
        rw [sg2dDirD_iter_congr (sg2dDirY 0) 2 hU_open hB0_1 hpt0, Function.iterate_succ_apply',
          Function.iterate_one, ← sg2dDY_eq, hY00_H]
        norm_num
      have hc11 : g1SymTaylorCoeff 1 B0 1 1 ![0, 0] qt.1 = 1 := by
        unfold g1SymTaylorCoeff
        simp only [Nat.cast_one, sub_self, Matrix.cons_val_zero, Matrix.cons_val_one,
          Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul,
          Function.iterate_zero, Function.iterate_one, id_eq, hB0_0]
        have hf : HasFDerivAt (fun x : F1PhasePt => (1 / 2 : ℂ) + x.1 0) (sg2dCoordYCLM 0)
            (![0, qt.1 0, qt.1 1], ![1, 0, 0]) :=
          (sg2dCoordYCLM 0).hasFDerivAt.const_add (1 / 2 : ℂ)
        rw [sg2dDY_eq, sg2dDirD_apply (sg2dDirY 0) hf]
        simp [sg2dDirY, sg2dCoordYCLM]
      have hc20 : g1SymTaylorCoeff 1 B0 2 0 ![0, 0] qt.1 = 0 := by
        unfold g1SymTaylorCoeff
        have hdeg : (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 := by norm_num
        rw [hdeg, hB0_m1]
        simp
      have hW_02 : (g1WeylZ^[2] (fun x : G1ModPt => x.2 ^ (1 : ℤ) * (1 : ℂ))) qt = -(4 * qt.2)⁻¹ := by
        have hWopen : IsOpen (g1ConeDom (Set.univ : Set G1Q)) := sg2dConeDom_isOpen isOpen_univ
        rw [hG1.2.1.2.2.2.2 (g1ConeDom Set.univ) (fun _ => 1) 2 1 hWopen (fun _ h => h.2)
          (fun _ _ => analyticAt_const) qt ⟨trivial, hqt2⟩]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g1ModIterT,
          Function.iterate_zero, id_eq]
        have hT1 : g1ModDt (fun _ : G1ModPt => (1 : ℂ)) qt = 0 := by simp [g1ModDt]
        have hT2 : g1ModDt (g1ModDt (fun _ : G1ModPt => (1 : ℂ))) qt = 0 := by
          have : g1ModDt (fun _ : G1ModPt => (1 : ℂ)) = fun _ => 0 := funext fun _ => by simp [g1ModDt]
          rw [this]; simp [g1ModDt]
        rw [Function.iterate_one, Function.iterate_succ_apply', Function.iterate_one, hT1, hT2]
        simp only [g1FallingFact, one_mul, Nat.choose_zero_right,
          Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
        have hpow : qt.2 ^ ((1 : ℤ) - ((2 : ℕ) : ℤ)) = qt.2⁻¹ := by
          have : (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 := by norm_num
          rw [this, zpow_neg_one]
        rw [hpow]
        field_simp [hqt2]; ring
      have hW_11 : (g1WeylZ^[1] (fun x : G1ModPt => x.2 ^ (0 : ℤ) * (1 : ℂ))) qt = (2 * qt.2)⁻¹ := by
        rw [Function.iterate_one]
        have h1 : (fun x : G1ModPt => x.2 ^ (0 : ℤ) * (1 : ℂ)) = fun _ => 1 := funext fun _ => by simp
        rw [h1]; unfold g1WeylZ; simp [g1ModDt]
      have hW0_plain : ∀ h : ℕ, (g1WeylZ^[h] (fun _ : G1ModPt => (0 : ℂ))) qt = 0 := by
        intro h
        have hiter : ∀ k : ℕ, g1WeylZ^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk]; funext x; simp [g1WeylZ, g1ModDt]
        rw [hiter]
      unfold g2HigherDropOp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hQ_const]
      simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
        show (2 : ℕ) = 0 ↔ False from by decide, show (1 : ℕ) = 0 ↔ False from by decide,
        and_true, and_false, ↓reduceIte, mul_zero, hW0_plain, add_zero, zero_add,
        Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, hc02, hc11, hc20, hW_02, hW_11, one_mul, zero_mul]
      field_simp [hqt2]; ring
    have hV1_eq : ∀ qt : G1ModPt, qt.2 ≠ 0 →
        g2InteractionPrefix B χ χInv lam J g1ModGen 1 1 1 qt =
          (4 * qt.2)⁻¹ * (1 - Complex.exp (-1)) := by
      intro qt hqt2
      rw [hG2b.1.2.1 B χ χInv lam J g1ModGen 0 1 qt]
      have hg0 : g1ModGen 1 qt.1 qt.2 = 0 := by simp [g1ModGen]
      rw [hg0, zero_add]
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (1 : ℂ) * ∑ d ∈ Finset.range 1,
            g2HalfFormPullInv (χInv ((s : ℂ) * 1)) (lam ((s : ℂ) * 1)) (J ((s : ℂ) * 1))
              (g2HigherDropOp (B ((s : ℂ) * 1)) (d + 1)
                (g2HalfFormPull (χ ((s : ℂ) * 1)) (lam ((s : ℂ) * 1)) (J ((s : ℂ) * 1))
                  (g2InteractionPrefix B χ χInv lam J g1ModGen (0 - d) (0 - d) ((s : ℂ) * 1)))) qt =
            (4 * qt.2)⁻¹ * Complex.exp (-(s : ℂ)) := by
        intro s _
        simp only [Finset.sum_range_one, Nat.sub_zero, one_mul]
        have hpull1 : g2HalfFormPull (χ ((s : ℂ) * 1)) (lam ((s : ℂ) * 1)) (J ((s : ℂ) * 1))
            (g2InteractionPrefix B χ χInv lam J g1ModGen 0 0 ((s : ℂ) * 1)) = fun _ => 1 := funext fun _ => by
          simp [g2HalfFormPull, g2InteractionPrefix, g1ModGen, J]
        rw [hpull1]
        unfold g2HalfFormPullInv
        have hne : (lam ((s : ℂ) * 1) (χInv ((s : ℂ) * 1) qt.1))⁻¹ * qt.2 ≠ 0 :=
          mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) hqt2
        rw [hHD1 _ hne]
        simp only [J, lam, mul_one, inv_one, one_mul]
        have hexp0 : Complex.exp (-(s : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hqt2, hexp0]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ))) (Complex.exp (-(x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => -(u : ℂ)) (-1 : ℂ) x := Complex.ofRealCLM.hasDerivAt.neg
        have h2 := ((Complex.hasDerivAt_exp (-(x : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
        change HasDerivAt (fun u : ℝ => Complex.exp (-(u : ℂ))) _ x at h2
        have h3 := h2.neg
        change HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ))) _ x at h3
        simpa [smul_eq_mul] using h3
      have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (-(s : ℂ))) MeasureTheory.volume 0 1 :=
        (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, neg_zero, Complex.exp_zero]; ring
    unfold g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
    dsimp only
    rw [hV1_eq (χ 1 ![0, 0], lam 1 ![0, 0] * 1) (mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero)]
    simp only [J, lam, one_mul, mul_one]
    have hval : (4 * Complex.exp (-1))⁻¹ * (1 - Complex.exp (-1)) = (4 : ℂ)⁻¹ * (Complex.exp 1 - 1) := by
      rw [Complex.exp_neg]
      have he1 : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
      field_simp [he1]
    rw [hval]
    have hne1 : Complex.exp 1 - 1 ≠ 0 := by
      have hreal : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hneR : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hreal)
      intro heq
      have hcast : ((Real.exp 1 - 1 : ℝ) : ℂ) = 0 := by
        simpa [Complex.ofReal_exp] using heq
      exact hneR (Complex.ofReal_eq_zero.mp hcast)
    exact mul_ne_zero (inv_ne_zero (by norm_num)) hne1

/-- Constructive Stage-2d proof of `T_g_2d_jets_and_witness_v1` (Parts 4 and 5 of Lemma G.2). -/
theorem S_g_2d_jets_and_witness_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG2b : T_g_2b_inter_engine_v1) :
    T_g_2d_jets_and_witness_v1 := by
  refine ⟨?_, sg2dPart5 hF1 hG1 hG2b⟩
  intro S_μ D_a V_0 V_1 V_2 V_B rZ rTheta B₁ B₂ χ₁ χInv₁ χ₂ χInv₂ lam₁ J₁ lam₂ J₂ m₁ m₂ N μ0
    hS hμ0 hDaConv hrZ hrTheta _ hB_skew hBA hFlow hχA hlam₁A hlam₂A hJ₁A hJ₂A hmA hB_jet hFlow_jet hm_jet
  exact sg2dPart4 hG1 hG2b hS hμ0 hDaConv hrZ hrTheta hB_skew hBA hFlow hχA hlam₁A hlam₂A
    hJ₁A hJ₂A hmA hB_jet hFlow_jet hm_jet

end ProjectiveTwistorEinsteinGerms.Cards
