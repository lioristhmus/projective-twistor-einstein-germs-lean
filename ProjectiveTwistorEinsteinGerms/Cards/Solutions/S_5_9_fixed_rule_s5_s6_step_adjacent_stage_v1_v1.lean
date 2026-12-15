module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_step_tractor_affine_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_hessian_primitive_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_light_stage_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s6_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_tractor_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_exact_sequence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-A Card A7 (`S_5_9_family_s5_s6_step_v1_v1`)

Constructs the family-uniform S-5 pre-constant density `d_pre`, the holomorphic constant scalar
correction `c_corr p`, the corrected density `d_next`, and the V2 strict canonical standard
tractor readout `R_next` over `V' ⊆ closure V' ⊆ V`, strictly without Cartan witness `W` or
nonlinear Einstein solvers.
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature ActualFullRiemannJets Amplitude
open ActualSpinTaylor Metric Matrix Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open CoordinateCovariantJets (Slots)
open scoped NNReal Topology BigOperators

private class P59A7Ctx : Prop where
  f_hHolo : T_5_9_family_holo_tools_v1
  f_hTrAffV2 : T_5_4_strict_step_tractor_affine_v2
  f_hSMult : T_5_7_strict_contact_multiplier_v1
  f_hHPrim : T_5_ft13_hessian_primitive_v1
  f_hLinCurv : T_5_ft13_linearized_curvature_v1
  f_hBase : T_5_ft14_base_stage_v1
  f_hRead : T_5_ft14_light_stage_readout_v1
  f_hJC : T_5_ft14_step_jet_calculus_v1
  f_hS5Den : T_5_ft14_step_s5_density_v1
  f_hS6Unc : T_5_ft14_step_s6_unconditional_v1
  f_hTrAff1 : T_5_ft14_step_tractor_affine_v1
  f_hNineDen : T_5_ft5_nine_density_v1
  f_hJBasic : T_5_jet_coeff_basic
  f_hJLift : T_5_jet_lift
  f_hPDeriv : T_5_poly_pderiv_hom
  f_hSymEx : T_5_symbol_exact_sequence
  f_hTCB : T_6_3_taylor_coeff_bound
  f_hAmpD : T_6_amp_coeff_spatial_deriv
  f_hJTrunc : T_6_jet_coeff_trunc_formula
  f_hTrLift : T_6_jet_trunc_lift
  f_hTrRes : T_6_jet_trunc_residue
  f_hTrTr : T_6_jet_trunc_truncate
  f_hSpRev : T_c_1_spatial_radial_eval
  f_hOsg : T_holo_osgood
  f_hSerD : T_holo_series_differentiable

private abbrev hHolo [h : P59A7Ctx] : T_5_9_family_holo_tools_v1 := h.f_hHolo
private abbrev hTrAffV2 [h : P59A7Ctx] : T_5_4_strict_step_tractor_affine_v2 := h.f_hTrAffV2
private abbrev hSMult [h : P59A7Ctx] : T_5_7_strict_contact_multiplier_v1 := h.f_hSMult
private abbrev hHPrim [h : P59A7Ctx] : T_5_ft13_hessian_primitive_v1 := h.f_hHPrim
private abbrev hLinCurv [h : P59A7Ctx] : T_5_ft13_linearized_curvature_v1 := h.f_hLinCurv
private abbrev hBase [h : P59A7Ctx] : T_5_ft14_base_stage_v1 := h.f_hBase
private abbrev hRead [h : P59A7Ctx] : T_5_ft14_light_stage_readout_v1 := h.f_hRead
private abbrev hJC [h : P59A7Ctx] : T_5_ft14_step_jet_calculus_v1 := h.f_hJC
private abbrev hS5Den [h : P59A7Ctx] : T_5_ft14_step_s5_density_v1 := h.f_hS5Den
private abbrev hS6Unc [h : P59A7Ctx] : T_5_ft14_step_s6_unconditional_v1 := h.f_hS6Unc
private abbrev hTrAff1 [h : P59A7Ctx] : T_5_ft14_step_tractor_affine_v1 := h.f_hTrAff1
private abbrev hNineDen [h : P59A7Ctx] : T_5_ft5_nine_density_v1 := h.f_hNineDen
private abbrev hJBasic [h : P59A7Ctx] : T_5_jet_coeff_basic := h.f_hJBasic
private abbrev hJLift [h : P59A7Ctx] : T_5_jet_lift := h.f_hJLift
private abbrev hPDeriv [h : P59A7Ctx] : T_5_poly_pderiv_hom := h.f_hPDeriv
private abbrev hSymEx [h : P59A7Ctx] : T_5_symbol_exact_sequence := h.f_hSymEx
private abbrev hTCB [h : P59A7Ctx] : T_6_3_taylor_coeff_bound := h.f_hTCB
private abbrev hAmpD [h : P59A7Ctx] : T_6_amp_coeff_spatial_deriv := h.f_hAmpD
private abbrev hJTrunc [h : P59A7Ctx] : T_6_jet_coeff_trunc_formula := h.f_hJTrunc
private abbrev hTrLift [h : P59A7Ctx] : T_6_jet_trunc_lift := h.f_hTrLift
private abbrev hTrRes [h : P59A7Ctx] : T_6_jet_trunc_residue := h.f_hTrRes
private abbrev hTrTr [h : P59A7Ctx] : T_6_jet_trunc_truncate := h.f_hTrTr
private abbrev hSpRev [h : P59A7Ctx] : T_c_1_spatial_radial_eval := h.f_hSpRev
private abbrev hOsg [h : P59A7Ctx] : T_holo_osgood := h.f_hOsg
private abbrev hSerD [h : P59A7Ctx] : T_holo_series_differentiable := h.f_hSerD

/-! ## Section 1: Elementary jet, metric, and curvature-analyticity helpers -/

private theorem p59s7_jetLift_eq_sum [P59A7Ctx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (hJBasic M).2.2.1 a k hk

private theorem p59s7_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem p59s7_jetCoeffLift_one [P59A7Ctx] (N : ℕ) :
    jetCoeffLift N (1 : JetAlgebra N) = 1 := by
  apply (hJBasic (N + 1)).2.2.2.2.2
  intro k _
  rw [(hJLift N).2.1]
  have h1N : (1 : JetAlgebra N) = algebraMap ℂ (JetAlgebra N) 1 := (map_one _).symm
  have h1S : (1 : JetAlgebra (N + 1)) = algebraMap ℂ (JetAlgebra (N + 1)) 1 := (map_one _).symm
  rw [h1N, h1S, (hJBasic N).2.2.2.1, (hJBasic (N + 1)).2.2.2.1]

private theorem p59s7_residue_highestGenerator (N : ℕ) :
    residue (N + 1) (highestGenerator N) = 0 := by
  rw [highestGenerator, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero N)]

private theorem p59s7_jetTrunc_highest_mul
    [P59A7Ctx]
    (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * g ε) =
      highestGenerator N * algebraMap ℂ (JetAlgebra (N + 1)) (g 0) := by
  have hpow_lift : jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1)) = highestGenerator N := by
    have hlift : jetLift (N + 1) (highestGenerator N) = fun ε : ℂ => ε ^ (N + 1) := by
      funext ε
      rw [p59s7_jetLift_eq_sum]
      have hc : ∀ l : ℕ, jetCoeff (N + 1) (highestGenerator N) l = if l = N + 1 then 1 else 0 :=
        fun l => by rw [highestGenerator]; exact (hJBasic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl
      simp_rw [hc]
      rw [Finset.sum_eq_single (N + 1)]
      · simp
      · intro l _ hl; simp [hl]
      · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (N + 1))) hm
    rw [← hlift, hTrLift]
  have hkill : highestGenerator N * parameter (N + 1) = 0 := by
    show parameter (N + 1) ^ (N + 1) * parameter (N + 1) = 0
    rw [← pow_succ]; exact parameter_pow_succ (N + 1)
  have hpowA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  rw [hJC.1.2.2.2.2.2.2.1 (N + 1) hpowA hg, hpow_lift]
  have hg_exp : jetTrunc (N + 1) g =
      ∑ l ∈ Finset.range (N + 2),
        algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g l) * parameter (N + 1) ^ l := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
  rw [hg_exp, Finset.mul_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (N + 1),
      highestGenerator N *
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
          parameter (N + 1) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      calc highestGenerator N *
            (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ (k + 1))
          = (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ k) * (highestGenerator N * parameter (N + 1)) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hkill, mul_zero]
  rw [hrest, zero_add, pow_zero, mul_one]; simp [ampTaylorCoeff]

private theorem p59s7_jetCoeff_highest_mul
    [P59A7Ctx] (N : ℕ) (c : ℂ) (l : ℕ) :
    jetCoeff (N + 1) (highestGenerator N * algebraMap ℂ (JetAlgebra (N + 1)) c) l =
      if l = N + 1 then c else 0 := by
  have hsm : highestGenerator N * algebraMap ℂ (JetAlgebra (N + 1)) c = c • highestGenerator N := by
    rw [mul_comm, Algebra.smul_def]
  rw [hsm, (hJBasic (N + 1)).2.1, highestGenerator, (hJBasic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl]
  split_ifs <;> ring

private theorem p59s7_metric_norm_le_one (a b : Index) : ‖FixedTangent.metric a b‖ ≤ 1 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    norm_num [FixedTangent.metric, FixedTangent.epsilonLower]

private theorem p59s7_metricInverse_norm_le_one (a b : Index) : ‖FixedTangent.metricInverse a b‖ ≤ 1 := by
  rw [FixedTangent.metricInverse_eq_metric]; exact p59s7_metric_norm_le_one a b

private theorem p59s7_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have hsq : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext a b
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      norm_num [Matrix.mul_apply, Fintype.sum_prod_type, FixedTangent.metric, FixedTangent.epsilonLower]
  intro h0
  have hd := congrArg Matrix.det hsq
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd
  exact zero_ne_one hd

private theorem p59s7_analyticAt_slice_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ × E → F} {x : E}
    (hf : AnalyticAt ℂ f (0, x)) : AnalyticAt ℂ (fun ε : ℂ => f (ε, x)) 0 :=
  AnalyticAt.comp (g := f) (f := fun ε : ℂ => (ε, x)) hf (analyticAt_id.prod analyticAt_const)

private theorem p59s7_analyticAt_slice_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {b : F} (hf : AnalyticAt ℂ f (a, b)) :
    AnalyticAt ℂ (fun y : F => f (a, y)) b :=
  AnalyticAt.comp (g := f) (f := fun y : F => (a, y)) hf (analyticAt_const.prod analyticAt_id)

private theorem p59s7_analyticAt_comp_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : F → G} {a : E} {b : F} (hf : AnalyticAt ℂ f b) :
    AnalyticAt ℂ (fun q : E × F => f q.2) (a, b) :=
  AnalyticAt.comp (g := f) (f := Prod.snd) hf analyticAt_snd

private theorem p59s7_eta_trace_sum :
    ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * FixedTangent.metric a b = 4 := by
  simp only [FixedTangent.metricInverse_eq_metric]
  have hrow : ∀ a : Index, ∑ b : Index, FixedTangent.metric a b * FixedTangent.metric a b = 1 := by
    intro a; rcases a with ⟨a1, a2⟩
    fin_cases a1 <;> fin_cases a2 <;>
      simp [Fintype.sum_prod_type, FixedTangent.metric, FixedTangent.epsilonLower]
  simp [hrow]

private theorem p59s7_metricPair_eq_sum (u v : MPt) :
    metricPair FixedTangent.metric u v =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * u a * v b := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem p59s7_metricPair_eq_eval (x : MPt) :
    metricPair FixedTangent.metric x x = MvPolynomial.eval x ft13EtaQuadPoly := by
  rw [p59s7_metricPair_eq_sum, ft13EtaQuadPoly]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem p59s7_metricPair_line (x₀ k : MPt) (t : ℂ) :
    metricPair FixedTangent.metric (x₀ + t • k) (x₀ + t • k) =
      metricPair FixedTangent.metric x₀ x₀ +
        2 * metricPair FixedTangent.metric x₀ k * t +
        metricPair FixedTangent.metric k k * t ^ 2 := by
  rw [p59s7_metricPair_eq_sum, p59s7_metricPair_eq_sum, p59s7_metricPair_eq_sum, p59s7_metricPair_eq_sum]
  have hsplit : ∀ a b : Index,
      FixedTangent.metric a b * (x₀ + t • k) a * (x₀ + t • k) b =
        FixedTangent.metric a b * x₀ a * x₀ b +
          (FixedTangent.metric a b * x₀ a * k b + FixedTangent.metric a b * k a * x₀ b) * t +
          FixedTangent.metric a b * k a * k b * t ^ 2 := fun a b => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsym : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * k a * x₀ b) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x₀ a * k b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [FixedTangent.metric_symmetric b a]; ring
  simp_rw [Finset.sum_add_distrib]; rw [hsym]; ring

private theorem p59s7_metricPair_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → MPt} {p : E} (hx : ∀ a : Index, AnalyticAt ℂ (fun v => x v a) p) :
    AnalyticAt ℂ (fun v => metricPair FixedTangent.metric (x v) (x v)) p := by
  have heq : (fun v => metricPair FixedTangent.metric (x v) (x v)) =
      fun v => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x v a * x v b :=
    funext fun v => p59s7_metricPair_eq_sum (x v) (x v)
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (analyticAt_const.fun_mul (hx a)).fun_mul (hx b)

private theorem p59s7_metricPair_fderiv_zero :
    fderiv ℂ (fun x : MPt => metricPair FixedTangent.metric x x) 0 = 0 := by
  have hfd : HasFDerivAt (fun x : MPt => metricPair FixedTangent.metric x x) (0 : MPt →L[ℂ] ℂ) 0 := by
    have heq : (fun x : MPt => metricPair FixedTangent.metric x x) =
        fun x => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x a * x b :=
      funext fun x => p59s7_metricPair_eq_sum x x
    rw [heq]
    have h0 : (0 : MPt →L[ℂ] ℂ) = ∑ _a : Index, ∑ _b : Index, (0 : MPt →L[ℂ] ℂ) := by simp
    rw [h0]
    refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
    have h1 : HasFDerivAt (fun x : MPt => FixedTangent.metric a b * x a)
        (FixedTangent.metric a b • (ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ)) 0 :=
      (ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).hasFDerivAt.const_mul (FixedTangent.metric a b)
    have h2 : HasFDerivAt (fun x : MPt => x b) (ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ) 0 :=
      (ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).hasFDerivAt
    convert h1.fun_mul h2 using 1; ext v; simp
  exact hfd.fderiv

private theorem p59s7_pderiv_X (c a : Index) :
    MvPolynomial.pderiv c (MvPolynomial.X a : D5Poly) = if a = c then 1 else 0 := by
  rw [MvPolynomial.pderiv_X, Pi.single_apply]

private theorem p59s7_pderiv_etaQuadPoly (c : Index) :
    d5PD c ft13EtaQuadPoly =
      (2 : ℂ) • ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b := by
  change MvPolynomial.pderiv c ft13EtaQuadPoly = _
  unfold ft13EtaQuadPoly
  rw [map_sum]
  have hterm : ∀ a b : Index,
      MvPolynomial.pderiv c
          (MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a * MvPolynomial.X b) =
        (if b = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a else 0) +
        (if a = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X b else 0) := by
    intro a b
    rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C, p59s7_pderiv_X, p59s7_pderiv_X]
    simp only [smul_eq_mul, mul_zero, add_zero]
    split_ifs <;> ring
  simp only [map_sum, hterm, Finset.sum_add_distrib]
  have h1 : (∑ a : Index, ∑ b : Index,
        if b = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a else 0) =
      ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [FixedTangent.metric_symmetric b c]
  have h2 : (∑ a : Index, ∑ b : Index,
        if a = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X b else 0) =
      ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]

private theorem p59s7_metricPair_hess [P59A7Ctx] (x : MPt) (a b : Index) :
    ft13AnalyticHess (fun y => metricPair FixedTangent.metric y y) x a b = 2 * FixedTangent.metric a b := by
  have hfun : (fun y : MPt => metricPair FixedTangent.metric y y) =
      fun y => MvPolynomial.eval y ft13EtaQuadPoly := funext p59s7_metricPair_eq_eval
  have hinner : (fun y : MPt => fderiv ℂ (fun z => metricPair FixedTangent.metric z z) y (Pi.single b 1)) =
      fun y => MvPolynomial.eval y (d5PD b ft13EtaQuadPoly) := funext fun y => by
    rw [hfun]; exact hHPrim.2.2.2.2.2.2.2.2.2.2.2.1 ft13EtaQuadPoly y b
  unfold ft13AnalyticHess
  rw [hinner, hHPrim.2.2.2.2.2.2.2.2.2.2.2.1 (d5PD b ft13EtaQuadPoly) x a, p59s7_pderiv_etaQuadPoly b,
    map_smul, map_sum]
  have hterm : ∀ k : Index,
      d5PD a (MvPolynomial.C (FixedTangent.metric b k) * MvPolynomial.X k) =
        if k = a then MvPolynomial.C (FixedTangent.metric b k) else 0 := by
    intro k
    change MvPolynomial.pderiv a (MvPolynomial.C (FixedTangent.metric b k) * MvPolynomial.X k) = _
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, p59s7_pderiv_X]
    simp only [smul_eq_mul, mul_zero, add_zero]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    FixedTangent.metric_symmetric b a, MvPolynomial.smul_eval, MvPolynomial.eval_C]

private theorem p59s7_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (i : Index) :
    coordPartial i f x = fderiv ℂ f x (Pi.single i 1) :=
  ActualSpinTaylor.coordPartial_eq_fderiv f x hf i

private theorem p59s7_coordPartial_second_eq_hess {U : Set MPt} (hU : IsOpen U) {f : MPt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {x : MPt} (hx : x ∈ U) (a b : Index) :
    coordPartial a (coordPartial b f) x = ft13AnalyticHess f x a b := by
  have hev : coordPartial b f =ᶠ[𝓝 x] fun y => fderiv ℂ f y (Pi.single b 1) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      p59s7_coordPartial_eq_fderiv (hf y hy).differentiableAt b
  have hdb : DifferentiableAt ℂ (fun y => fderiv ℂ f y (Pi.single b 1)) x :=
    (((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ) : MPt)).analyticAt _).comp
      (hf x hx).fderiv).differentiableAt
  rw [p59s7_coordPartial_eq_fderiv (hdb.congr_of_eventuallyEq hev) a, hev.fderiv_eq]; rfl

private theorem p59s7_label_diff {k : ℕ} {a : GenerationInput k} (hIn : IsGenerationInput a) :
    DifferentiableOn ℂ a.label a.base := by
  rcases hIn.2.2.2.2.2 with hk0 | hBnd
  · subst hk0
    have hconst : a.label = fun _ => a.label 0 := funext fun p => congrArg a.label (Subsingleton.elim p 0)
    rw [hconst]; exact differentiableOn_const _
  · obtain ⟨_, _, _, _, _, _, hLabD, _, _⟩ := hBnd
    exact hLabD

private theorem p59s7_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ
      (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((MultiParameterNativeJets.analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (MultiParameterNativeJets.analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum; intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem p59s7_riemann_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero =>
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun m _ => (reg _ m).fun_mul (p59s7_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih
      (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem p59s7_ricci_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
        (p59s7_riemann_joint g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j]))

private theorem p59s7_trace_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun y : P × Point => generationEinsteinTrace (g y.1) y.2) u := by
  apply AnalyticAt.div_const
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a b).fun_mul
        (p59s7_ricci_joint g u reg det a b)

private theorem p59s7_schouten_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationTraceFreeSchouten (g y.1) y.2 a b) u := by
  unfold generationTraceFreeSchouten
  exact ((p59s7_ricci_joint g u reg det a b).fun_sub
    ((p59s7_trace_joint g u reg det).fun_mul (reg a b))).div_const

private theorem p59s7_lightConstBundle_analytic {M : ℕ} (C : GenerationStage M) :
    FT14LightBundleAnalytic C ft14LightConstBundle :=
  ⟨fun _ _ _ _ => ⟨analyticAt_const, fun _ _ => analyticAt_const⟩,
   fun _ _ _ _ => ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩⟩

private theorem p59s7_density_zero_ne_zero_of_readout [P59A7Ctx]
    {M : ℕ} {C : GenerationStage M} {R : SourceStageReadout} (hSR : IsSourceStageReadout C R)
    {x : MPt} (hx : x ∈ ball (0 : MPt) R.pointRadius) : R.lift.density 0 x ≠ 0 := by
  obtain ⟨-, -, hRaw, -, -⟩ := hSR
  obtain ⟨-, hAux, -, hDen, -⟩ := hRaw
  have hDet : (R.lift.auxMetric 0 x).det ≠ 0 := (hAux x hx).1
  intro hd0
  have hzero : R.lift.auxMetric 0 x = 0 := by
    ext a b
    have hEq := congrArg (residue M) ((hDen x hx).2 a b)
    rw [hTrRes, hTrRes, hd0] at hEq; simpa using hEq
  rw [hzero] at hDet; exact hDet Matrix.det_zero

private theorem p59s7_trialDensityHyp
    [P59A7Ctx]
    {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) (next : GenerationStage (N + 1))
    {r_pt : ℝ} (hSR : IsSourceStageReadout C R) (hle : r_pt ≤ R.pointRadius) :
    FT14LightStageDensityHyp { next with density := fun x => jetCoeffLift N (C.density x) }
      r_pt (ft4LiftedDensity C) := by
  intro x hx
  have hxR : x ∈ ball (0 : MPt) R.pointRadius := ball_subset_ball hle hx
  obtain ⟨hdA, hdT⟩ := hNineDen.2.2.2.2 hSR x hxR
  have hd0 : ft4LiftedDensity C 0 x = R.lift.density 0 x := by
    show jetLift (N + 1) (jetCoeffLift N (C.density x)) 0 = R.lift.density 0 x
    rw [hJC.1.1, p59s7_residue_jetCoeffLift]
    have hres := congrArg (residue N) (hSR.2.2.1.2.2.2.1 x hxR).1
    rwa [hTrRes] at hres
  exact ⟨hdA, hd0 ▸ p59s7_density_zero_ne_zero_of_readout hSR hxR, hdT.symm⟩

private theorem p59s7_dMid_joint_analytic
    [P59A7Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev) :
    AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => ft4LiftedDensity (S_prev v.1).1 v.2.1 v.2.2)
      (V ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) rPt)) ∧
    ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) rPt, ft4LiftedDensity (S_prev p).1 0 x = 1 := by
  rcases hS with ⟨hV_open, _, _, _, _, _, _, _, _, _, _, _, hDenFlat, _, _, _, _, _, hDenDiff, _, _⟩
  let W : Set (GenerationParam k × ℂ × MPt) := V ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) rPt)
  have hdiff : DifferentiableOn ℂ
      (fun v : GenerationParam k × ℂ × MPt =>
        ∑ l ∈ Finset.range (N + 1), jetCoeff N ((S_prev v.1).1.density v.2.2) l * v.2.1 ^ l) W := by
    have hpx : Differentiable ℂ (fun v : GenerationParam k × ℂ × MPt => (v.1, v.2.2)) :=
      differentiable_fst.prodMk
        (differentiable_snd.comp (f := fun v : GenerationParam k × ℂ × MPt => v.2) differentiable_snd)
    have heps : Differentiable ℂ (fun v : GenerationParam k × ℂ × MPt => v.2.1) :=
      differentiable_fst.comp (f := fun v : GenerationParam k × ℂ × MPt => v.2) differentiable_snd
    refine DifferentiableOn.fun_sum fun l hl => ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 : DifferentiableOn ℂ
        (fun v : GenerationParam k × ℂ × MPt => jetCoeff N ((S_prev v.1).1.density v.2.2) l) W :=
      fun v hv => DifferentiableWithinAt.comp
        (g := fun u : GenerationParam k × MPt => jetCoeff N ((S_prev u.1).1.density u.2) l)
        (f := fun u : GenerationParam k × ℂ × MPt => (u.1, u.2.2))
        v (hDenDiff l hlN (v.1, v.2.2) ⟨hv.1, hv.2.2⟩) hpx.differentiableAt.differentiableWithinAt
        (fun _ hu => ⟨hu.1, hu.2.2⟩)
    exact fun v hv => (h1 v hv).fun_mul ((heps.pow l).differentiableAt.differentiableWithinAt)
  have heq : (fun v : GenerationParam k × ℂ × MPt => ft4LiftedDensity (S_prev v.1).1 v.2.1 v.2.2) =
      fun v => ∑ l ∈ Finset.range (N + 1), jetCoeff N ((S_prev v.1).1.density v.2.2) l * v.2.1 ^ l := by
    funext v; unfold ft4LiftedDensity
    rw [p59s7_jetLift_eq_sum (N + 1), Finset.sum_range_succ]
    have htop : jetCoeff (N + 1) (jetCoeffLift N ((S_prev v.1).1.density v.2.2)) (N + 1) = 0 := by
      rw [(hJLift N).2.1, (hJBasic N).2.2.1 _ (N + 1) (Nat.lt_succ_self N)]
    rw [htop, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [(hJLift N).2.1]
  refine ⟨?_, fun p hp x hx => ?_⟩
  · rw [heq]; exact hOsg _ W _ (hV_open.prod (isOpen_ball.prod isOpen_ball)) hdiff
  · unfold ft4LiftedDensity
    show jetLift (N + 1) (jetCoeffLift N ((S_prev p).1.density x)) 0 = 1
    rw [p59s7_jetLift_eq_sum (N + 1)]
    have h0 : ∑ l ∈ Finset.range (N + 2),
        jetCoeff (N + 1) (jetCoeffLift N ((S_prev p).1.density x)) l * (0 : ℂ) ^ l =
        jetCoeff (N + 1) (jetCoeffLift N ((S_prev p).1.density x)) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0; rw [zero_pow hl0, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [h0, (hJLift N).2.1]
    have hres0 : jetCoeff N ((S_prev p).1.density x) 0 = residue N ((S_prev p).1.density x) := by
      have h := congrArg (residue N) (coefficientPolynomial_represents N ((S_prev p).1.density x))
      rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero] at h; exact h
    rw [hres0, (hDenFlat p hp x hx).1]

private theorem p59s7_ampCoeff_analyticAt_of_joint
    [P59A7Ctx]
    {F : ℂ → MPt → ℂ} {x : MPt} (hF : AnalyticAt ℂ (fun q : ℂ × MPt => F q.1 q.2) (0, x)) (m : ℕ) :
    AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => F ε y) m) x := by
  obtain ⟨s, hs, hsub⟩ := Filter.eventually_iff_exists_mem.mp hF.eventually_analyticAt
  obtain ⟨U, hUs, hU_op, hUx⟩ := _root_.mem_nhds_iff.mp hs
  obtain ⟨δu, hδu, hball⟩ := Metric.isOpen_iff.mp hU_op (0, x) hUx
  have hana : AnalyticOnNhd ℂ (fun q : ℂ × MPt => F q.1 q.2) (ball (0 : ℂ) δu ×ˢ ball x δu) :=
    fun q hq => hsub q (hUs (hball (max_lt (mem_ball.mp hq.1) (mem_ball.mp hq.2))))
  exact (hAmpD MPt (ball x δu) δu (fun q => F q.1 q.2) isOpen_ball hδu hana).1 m x (mem_ball_self hδu)

/-! ## Section 2: Joint analyticity of `g_mid`, `A_mid`, and fiberwise `Hess₀` class-zero property -/

private theorem p59s7_gMid_and_Amid_joint
    [P59A7Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_n r_n r_pt_n r_dir_n ρ₀_n : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {next_g : GenerationParam k → GenerationStage (N + 1)}
    (hP : IsP59RepairPresentation P)
    (hVc : IsCompact (closure V')) (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hNg : IsFamilyUniformGraphData P V δ_n r_n r_pt_n r_dir_n ρ₀_n next_g)
    (hr_pt_n_le : r_pt_n ≤ rPt) :
    let d_mid : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_mid : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false)) (d_mid p)
    let A_mid : GenerationParam k → MPt → Index → Index → ℂ := fun p x b c =>
      -ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_mid p ε) x b c) (N + 1)
    ∃ V₁ : Set (GenerationParam k),
      IsOpen V₁ ∧ closure V' ⊆ V₁ ∧ IsCompact (closure V₁) ∧ closure V₁ ⊆ V ∧
      (∀ p ∈ V₁, ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
        AnalyticAt ℂ (fun q : ℂ × MPt => g_mid p q.1 q.2 a₁ b₁) (0, x)) ∧
      (∀ p ∈ V₁, ∀ x ∈ ball (0 : MPt) r_pt_n, g_mid p 0 x = FixedTangent.metric) ∧
      (∀ p ∈ V₁, ∀ b c : Index, AnalyticOnNhd ℂ (fun x => A_mid p x b c) (ball (0 : MPt) r_pt_n)) ∧
      ∀ b c : Index,
        AnalyticOnNhd ℂ (fun v : GenerationParam k × MPt => A_mid v.1 v.2 b c)
          (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4)) := by
  dsimp only
  have hV_open : IsOpen V := hS.1
  have hr_pt_n : 0 < r_pt_n := hNg.2.1
  have hr_dir_n : 1 < r_dir_n := hNg.2.2.1
  have hr1_pos : 0 < 3 * r_pt_n / 4 := by linarith
  have hr1_lt : 3 * r_pt_n / 4 < r_pt_n := by linarith
  obtain ⟨V₁, hV₁_open, hV'V₁, hV₁V, hV₁_comp⟩ := hHolo.1 hVc hV_open hV'sub
  obtain ⟨hd_ana, hd0⟩ := p59s7_dMid_joint_analytic hS
  have hd_ana' : AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => ft4LiftedDensity (S_prev v.1).1 v.2.1 v.2.2)
      (V ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) r_pt_n)) :=
    hd_ana.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (ball_subset_ball hr_pt_n_le)))
  have hflat_n : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ q : K5Dir,
      residue (N + 1) ((next_g p).graph (false, false) x q) = ft2FlatScalar (false, false) x q :=
    fun p hp x hx q => (hNg.2.2.2.2.1 p hp).2.2.2.2.2.2.2.1 (false, false) x hx q
  obtain ⟨η₁, hη₁_pos, _, hdet_all, hg_ana⟩ := hHolo.2.2.2.2.2.2.2
    hV_open hV₁_open hV₁_comp hV₁V hr1_pos hr1_lt hr_dir_n one_pos
    (hNg.2.2.2.2.2.2 (false, false)) hflat_n hd_ana'
    (fun p hp x hx => hd0 p hp x (ball_subset_ball hr_pt_n_le hx))
  have hV₁_sub : V₁ ⊆ V := subset_closure.trans hV₁V
  have hfib_g : ∀ p ∈ V₁,
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
        AnalyticAt ℂ (fun q : ℂ × MPt =>
          ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
            (ft4LiftedDensity (S_prev p).1) q.1 q.2 a₁ b₁) (0, x)) ∧
      (∀ x ∈ ball (0 : MPt) r_pt_n,
        ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1) 0 x = FixedTangent.metric) := by
    intro p hp
    have hpV := hV₁_sub hp
    have hDen := p59s7_trialDensityHyp (S_prev p).1 (S_prev p).2 (next_g p)
      (hS.2.2.2.2.2.2.2.2.1 p hpV).1.1.1.1 (hr_pt_n_le.trans (hS.2.2.2.2.2.2.2.2.2.1 p hpV).1)
    obtain ⟨Rm, hRm⟩ := hRead.1 { next_g p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
      (ft4LiftedDensity (S_prev p).1) ft14LightConstBundle hP.1 (hNg.2.2.2.2.1 p hpV) hDen
      (p59s7_lightConstBundle_analytic _)
    have hraw := hRm.2.2.2.2.2.2.1
    have hpr := hRm.1
    refine ⟨fun x hx a₁ b₁ => ?_, fun x hx => ?_⟩
    · have ha := (hRm.2.2.2.2.2.2.2.2.2.1.2.2.2.1 x (hpr.symm ▸ hx)).2 a₁ b₁
      rwa [hraw] at ha
    · have hf := hRm.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx
        (by rw [hd0 p hpV x (ball_subset_ball hr_pt_n_le hx), one_pow])
      rwa [hraw] at hf
  have hfib_A : ∀ p ∈ V₁, ∀ b c : Index,
      AnalyticOnNhd ℂ (fun x => -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1) ε) x b c) (N + 1)) (ball (0 : MPt) r_pt_n) := fun p hp b c x hx =>
    (p59s7_ampCoeff_analyticAt_of_joint
      (p59s7_schouten_joint _ (0, x) ((hfib_g p hp).1 x hx)
        (by rw [(hfib_g p hp).2 x hx]; exact p59s7_metric_det_ne_zero) b c) (N + 1)).neg
  have hjoint_A : ∀ b c : Index,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × MPt => -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift (next_g v.1).graph e (false, false))
          (ft4LiftedDensity (S_prev v.1).1) ε) v.2 b c) (N + 1))
        (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4)) := by
    intro b c
    let g_fam : (GenerationParam k × ℂ) → MetricField := fun q =>
      ft5RawOfAux (fun e => ft4GraphLift (next_g q.1).graph e (false, false))
        (ft4LiftedDensity (S_prev q.1).1) q.2
    have hsch_ana : AnalyticOnNhd ℂ
        (fun w : ℂ × GenerationParam k × MPt =>
          generationTraceFreeSchouten (g_fam (w.2.1, w.1)) w.2.2 b c)
        (ball (0 : ℂ) η₁ ×ˢ (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4))) := by
      intro w hw
      have hreg : ∀ a₁ b₁ : Index, AnalyticAt ℂ
          (fun y : (GenerationParam k × ℂ) × MPt => g_fam y.1 y.2 a₁ b₁) ((w.2.1, w.1), w.2.2) := fun a₁ b₁ =>
        AnalyticAt.comp
          (g := fun v : GenerationParam k × ℂ × MPt =>
            ft5RawOfAux (fun e => ft4GraphLift (next_g v.1).graph e (false, false))
              (ft4LiftedDensity (S_prev v.1).1) v.2.1 v.2.2 a₁ b₁)
          (f := fun y : (GenerationParam k × ℂ) × MPt => (y.1.1, y.1.2, y.2))
          (hg_ana a₁ b₁ (w.2.1, w.1, w.2.2) ⟨hw.2.1, hw.1, hw.2.2⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod
            ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
      have hdet : (g_fam (w.2.1, w.1) w.2.2).det ≠ 0 := by
        obtain ⟨hd_ne, _, hB_ne⟩ := hdet_all w.2.1 hw.2.1 w.1 hw.1 w.2.2 hw.2.2
        unfold g_fam ft5RawOfAux trialMetricOfGraph
        rw [Matrix.det_smul, Matrix.det_nonsing_inv]
        refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd_ne))) ?_
        rw [Ring.inverse_eq_inv']; exact inv_ne_zero hB_ne
      exact AnalyticAt.comp
        (g := fun y : (GenerationParam k × ℂ) × MPt => generationTraceFreeSchouten (g_fam y.1) y.2 b c)
        (f := fun u : ℂ × GenerationParam k × MPt => ((u.2.1, u.1), u.2.2))
        (p59s7_schouten_joint g_fam ((w.2.1, w.1), w.2.2) hreg hdet b c)
        (((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst).prod
          (analyticAt_snd.comp analyticAt_snd))
    exact ((hAmpD (GenerationParam k × MPt) (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4)) η₁
      (fun w : ℂ × GenerationParam k × MPt => generationTraceFreeSchouten (g_fam (w.2.1, w.1)) w.2.2 b c)
      (hV₁_open.prod isOpen_ball) hη₁_pos hsch_ana).1 (N + 1)).neg
  exact ⟨V₁, hV₁_open, hV'V₁, hV₁_comp, hV₁V, fun p hp => (hfib_g p hp).1,
    fun p hp => (hfib_g p hp).2, hfib_A, hjoint_A⟩

private theorem p59s7_hom_coeff (m : ℕ) (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

private theorem p59s7_hom_pderiv (r : ℕ) (a : Index) (F : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous r (MvPowerSeries.pderiv a F) =
      d5PD a (appendixCSpatialHomogeneous (r + 1) F) := by
  change _ = MvPolynomial.pderiv a _
  ext d
  have hs : (d + Finsupp.single a 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [MvPolynomial.coeff_pderiv, p59s7_hom_coeff, p59s7_hom_coeff, MvPowerSeries.coeff_pderiv, hs]
  by_cases h : d.degree = r <;> simp [h]

private theorem p59s7_hom_mem (n : ℕ) (F : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous n F ∈ d5Hom n := by
  change MvPolynomial.IsHomogeneous (appendixCSpatialHomogeneous n F) n
  intro d hd
  change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = n
  rw [← Finsupp.degree_eq_weight_one]
  by_contra neq
  exact hd (by rw [p59s7_hom_coeff, ite_eq_right neq])

private theorem p59s7_taylor_const_mul (c : ℂ) (g : Point → ℂ) (hg : AnalyticAt ℂ g 0)
    (h : AnalyticAt ℂ (fun x => c * g x) 0) :
    taylor (fun x => c * g x) h = c • taylor g hg := by
  rw [taylor_germ_eq (fun x => c * g x) ((fun _ => c) * g) h (analyticAt_const.mul hg)
      (Eventually.of_forall fun _ => rfl),
    taylor_mul _ _ analyticAt_const hg, taylor_constant, MvPowerSeries.smul_eq_C_mul]

private theorem p59s7_hess0_mem_symTF
    [P59A7Ctx]
    {r : ℕ} {P : D5Poly} (hP : P ∈ d5Hom (r + 2)) :
    d5Hess0 P ∈ d5SymTF r := by
  have hhess_hom : ∀ a b : Index, d5Hess P a b ∈ d5Hom r := fun a b =>
    (hPDeriv (r + 1) a (d5PD b P) (hPDeriv (r + 2) b P hP).1).1
  have hlap_hom : d5Lap P ∈ d5Hom r := by
    change ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • d5Hess P a b ∈ d5Hom r
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hhess_hom a b)
  unfold d5SymTF
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Submodule.mem_iInf, Submodule.mem_comap]
    intro a b
    exact Submodule.sub_mem _ (hhess_hom a b)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hlap_hom))
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply]
    intro a b; show d5Hess0 P a b - d5Hess0 P b a = 0
    change (d5PD a (d5PD b P) - (1 / 4 : ℂ) • (FixedTangent.metric a b • d5Lap P)) -
      (d5PD b (d5PD a P) - (1 / 4 : ℂ) • (FixedTangent.metric b a • d5Lap P)) = 0
    rw [hHPrim.1 a b P, FixedTangent.metric_symmetric a b, sub_self]
  · rw [LinearMap.mem_ker]
    change ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b •
      (d5Hess P a b - (1 / 4 : ℂ) • (FixedTangent.metric a b • d5Lap P)) = 0
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    have h4 : ∑ a : Index, ∑ b : Index,
        (FixedTangent.metricInverse a b * ((1 / 4 : ℂ) * FixedTangent.metric a b)) = 1 := by
      have hpull : (∑ a : Index, ∑ b : Index,
          (FixedTangent.metricInverse a b * ((1 / 4 : ℂ) * FixedTangent.metric a b))) =
          (1 / 4 : ℂ) * ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * FixedTangent.metric a b := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hpull, p59s7_eta_trace_sum]; norm_num
    rw [h4, one_smul]; exact sub_self (d5Lap P)

private theorem p59s7_taylor_hess0_eq {U : Set MPt} (hU : IsOpen U) (h0 : (0 : MPt) ∈ U)
    {f : MPt → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {A : MPt → Index → Index → ℂ} (hA : ∀ a b, AnalyticOnNhd ℂ (fun x => A x a b) U)
    (heq : ∀ x ∈ U, ∀ a b, ft13AnalyticHess0 f x a b = A x a b) (r : ℕ) :
    let P_r : D5Poly := appendixCSpatialHomogeneous (r + 2) (taylor f (hf 0 h0))
    (∀ a b : Index, d5Hess0 P_r a b = appendixCSpatialHomogeneous r (taylor (fun x => A x a b) (hA a b 0 h0))) ∧
    ∀ (hlap : AnalyticAt ℂ (ft13AnalyticLap f) 0),
      d5Lap P_r = appendixCSpatialHomogeneous r (taylor (ft13AnalyticLap f) hlap) := by
  dsimp only
  have hf0 : AnalyticAt ℂ f 0 := hf 0 h0
  have hfd_ana : ∀ b : Index, AnalyticAt ℂ (fun y => fderiv ℂ f y (Pi.single b 1)) 0 := fun b =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ) : MPt)).analyticAt _).comp hf0.fderiv
  have hhess_ana : ∀ a b : Index, AnalyticAt ℂ (fun y => ft13AnalyticHess f y a b) 0 := fun a b =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ) : MPt)).analyticAt _).comp (hfd_ana b).fderiv
  have hhess_t : ∀ a b : Index, taylor (fun y => ft13AnalyticHess f y a b) (hhess_ana a b) =
      MvPowerSeries.pderiv a (MvPowerSeries.pderiv b (taylor f hf0)) := fun a b => by
    show taylor (fun y => fderiv ℂ (fun z => fderiv ℂ f z (Pi.single b 1)) y (Pi.single a 1)) (hhess_ana a b) = _
    rw [taylor_direction _ (hfd_ana b) a, taylor_direction f hf0 b]
  have hhess_hom : ∀ a b : Index,
      d5Hess (appendixCSpatialHomogeneous (r + 2) (taylor f hf0)) a b =
        appendixCSpatialHomogeneous r (taylor (fun y => ft13AnalyticHess f y a b) (hhess_ana a b)) := fun a b => by
    rw [hhess_t a b, p59s7_hom_pderiv r a, p59s7_hom_pderiv (r + 1) b]; rfl
  have hlap_t : ∀ (hlap_ana : AnalyticAt ℂ (ft13AnalyticLap f) 0),
      d5Lap (appendixCSpatialHomogeneous (r + 2) (taylor f hf0)) =
        appendixCSpatialHomogeneous r (taylor (ft13AnalyticLap f) hlap_ana) := by
    intro hlap_ana
    have htrIn : ∀ a : Index, AnalyticAt ℂ (fun y => ∑ b : Index, FixedTangent.metricInverse a b * ft13AnalyticHess f y a b) 0 :=
      fun a => Finset.univ.analyticAt_fun_sum fun b _ => analyticAt_const.fun_mul (hhess_ana a b)
    have hsum_eq : taylor (ft13AnalyticLap f) hlap_ana =
        ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • taylor (fun y => ft13AnalyticHess f y a b) (hhess_ana a b) := by
      show taylor (fun y => ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * ft13AnalyticHess f y a b) hlap_ana = _
      rw [taylor_finset_sum Finset.univ _ htrIn]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [taylor_finset_sum Finset.univ _ (fun b => analyticAt_const.fun_mul (hhess_ana a b))]
      exact Finset.sum_congr rfl fun b _ => p59s7_taylor_const_mul _ _ (hhess_ana a b) _
    rw [hsum_eq, map_sum]
    change ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • d5Hess (appendixCSpatialHomogeneous (r + 2) (taylor f hf0)) a b =
      ∑ a : Index, appendixCSpatialHomogeneous r _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, hhess_hom a b]
  have hlap_ana : AnalyticAt ℂ (ft13AnalyticLap f) 0 :=
    Finset.univ.analyticAt_fun_sum fun a _ => Finset.univ.analyticAt_fun_sum fun b _ =>
      analyticAt_const.fun_mul (hhess_ana a b)
  refine ⟨fun a b => ?_, hlap_t⟩
  have hgerm : (fun y => ft13AnalyticHess0 f y a b) =ᶠ[𝓝 (0 : MPt)] fun y => A y a b :=
    Filter.eventually_of_mem (hU.mem_nhds h0) fun y hy => heq y hy a b
  have h0_ana : AnalyticAt ℂ (fun y => ft13AnalyticHess0 f y a b) 0 :=
    (hhess_ana a b).fun_sub ((analyticAt_const.fun_mul hlap_ana).fun_mul analyticAt_const)
  rw [← taylor_germ_eq _ _ h0_ana (hA a b 0 h0) hgerm]
  have hsub_t : taylor (fun y => ft13AnalyticHess0 f y a b) h0_ana =
      taylor (fun y => ft13AnalyticHess f y a b) (hhess_ana a b) -
        ((1 / 4 : ℂ) * FixedTangent.metric a b) • taylor (ft13AnalyticLap f) hlap_ana := by
    have heq' : (fun y => ft13AnalyticHess0 f y a b) =
        (fun y => ft13AnalyticHess f y a b) -
          (fun _ => (1 / 4 : ℂ) * FixedTangent.metric a b) * ft13AnalyticLap f := funext fun y => by
      simp [ft13AnalyticHess0]; ring
    rw [taylor_germ_eq _ _ h0_ana ((hhess_ana a b).sub (analyticAt_const.mul hlap_ana))
        (Eventually.of_forall fun y => congrFun heq' y),
      taylor_sub _ _ (hhess_ana a b) (analyticAt_const.mul hlap_ana),
      taylor_mul _ _ analyticAt_const hlap_ana, taylor_constant, ← MvPowerSeries.smul_eq_C_mul]
  rw [hsub_t, map_sub, map_smul, ← hhess_hom a b, ← hlap_t hlap_ana]
  change d5Hess _ a b - (1 / 4 : ℂ) • (FixedTangent.metric a b • d5Lap _) = _
  rw [smul_smul]

private theorem p59s7_fiber_s5_class_zero
    [P59A7Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {δ_n r_n r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n : ℝ}
    {C : GenerationStage N} {R : SourceStageReadout}
    {trial next : GenerationStage (N + 1)}
    {H : K5Chart → K5Chart → P9Pt → ℂ}
    {sch : (m : ℕ) → d5SymTF (m - 2)}
    {rec : (m : ℕ) → D5W m}
    (hP : IsP59RepairPresentation P)
    (hSR : IsSourceStageReadout C R)
    (hδ_n : 0 < δ_n) (hr_n1 : 1 < r_n) (hr_n3 : r_n < (3 : ℝ))
    (hr_pt_n_pos : 0 < r_pt_n) (hr_pt_n_le_t : r_pt_n ≤ r_pt_t) (hr_pt_n_le_R : r_pt_n ≤ R.pointRadius)
    (hNextOv : next.overlap = supplementTubeOverlap δ_n r_n)
    (hOvSub : ∀ i j, next.overlap i j ⊆ trial.overlap i j)
    (hGraph_t : FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t)
    (hGraph_n : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (hRestr_nt : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) (min r_dir_t r_dir_n),
      restriction N (next.graph i x q) = restriction N (trial.graph i x q))
    (hDenFlat : ∀ᶠ x in 𝓝 (0 : MPt), residue N (C.density x) = 1)
    (hd_mid0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ft4LiftedDensity C 0 x = 1)
    (hTrialSch0 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false)) (ft4LiftedDensity C) ε) x a₁ b₁) = 0)
    (hSch : ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N (ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false)) (ft4LiftedDensity C)) m (sch m) ∧
      d5SymbolD m (Submodule.Quotient.mk (sch m) : D5Q m) = 0)
    (hH_cg : ∀ i j, H i j ∈ k5CubicGauge (next.overlap j i))
    (hH_pt : ∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
      next.point i j z d - trial.point i j z d = -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N)
    (hH_sum : ∀ i j, ∀ w ∈ next.overlap j i,
      HasSum (fun m : ℕ => P.liftCorrection (m + 2)
        (-d5L (m + 2) (Submodule.Quotient.mk (sch (m + 2)) : D5Q (m + 2)) +
          d5Iota (m + 2) (((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) - rec (m + 2))) i j w) (H i j w))
    (hMidAna : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt =>
        ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) q.1 q.2 a₁ b₁) (0, x))
    (hMidFlat : ∀ x ∈ ball (0 : MPt) r_pt_n,
      ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) 0 x = FixedTangent.metric)
    (hAmidAna : ∀ b c : Index, AnalyticOnNhd ℂ
      (fun x => -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) ε) x b c) (N + 1))
      (ball (0 : MPt) r_pt_n)) :
    let g_mid := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C)
    let A_mid : MPt → Index → Index → ℂ := fun x b c =>
      -ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) (N + 1)
    (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) = 0) ∧
    (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) q.1 q.2 a₁ b₁) (0, x)) ∧
    (∀ x ∈ ball (0 : MPt) r_pt_n,
      trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) 0 x = FixedTangent.metric) ∧
    ∃ A_poly : (r : ℕ) → d5SymTF r,
      (∀ (r : ℕ) (a₁ b₁ : Index),
        (A_poly r).1 a₁ b₁ =
          appendixCSpatialHomogeneous r (taylor (fun x => A_mid x a₁ b₁) (hAmidAna a₁ b₁ 0 (mem_ball_self hr_pt_n_pos)))) ∧
      (∀ (r : ℕ) (a₁ b₁ : Index) (x : MPt),
        MvPolynomial.eval x ((A_poly r).1 a₁ b₁) = ampTaylorCoeff (fun t : ℂ => A_mid (t • x) a₁ b₁) r) ∧
      ∀ r : ℕ, (Submodule.Quotient.mk (A_poly r) : D5Q (r + 2)) = 0 := by
  dsimp only
  let d_mid := ft4LiftedDensity C
  let A_next : ℂ → MetricField := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
  let g_mid := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_mid
  let A_mid : MPt → Index → Index → ℂ := fun x b c =>
    -ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) (N + 1)
  let Δc : (m : ℕ) → D5C (m + 2) := fun m =>
    -d5L (m + 2) (Submodule.Quotient.mk (sch (m + 2)) : D5Q (m + 2)) +
      d5Iota (m + 2) (((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) - rec (m + 2))
  have hOb : ∀ m : ℕ, d5Obstruction (m + 2) (Δc m) = -(Submodule.Quotient.mk (sch (m + 2)) : D5Q (m + 2)) := by
    intro m
    have hEx := hSymEx (m + 2) (by omega)
    have hy : (Submodule.Quotient.mk (sch (m + 2)) : D5Q (m + 2)) ∈ LinearMap.ker (d5SymbolD (m + 2)) :=
      (hSch (m + 2) (by omega)).2
    rw [← hEx.2.2.2.2.2.2.1] at hy
    obtain ⟨x₀, hx₀⟩ := hy
    have hex : ∃ x : D5C (m + 2), d5Record (m + 2) x = 0 ∧
        d5Obstruction (m + 2) x = (Submodule.Quotient.mk (sch (m + 2)) : D5Q (m + 2)) := by
      refine ⟨x₀ - d5Iota (m + 2) (d5Record (m + 2) x₀),
        by rw [map_sub, hEx.2.2.2.2.2.2.2.2.1]; exact sub_self (d5Record (m + 2) x₀), ?_⟩
      have hk : d5Iota (m + 2) (d5Record (m + 2) x₀) ∈ LinearMap.ker (d5Obstruction (m + 2)) := by
        rw [← hEx.2.2.2.2.2.1]; exact LinearMap.mem_range_self _ _
      rw [map_sub, LinearMap.mem_ker.mp hk, sub_zero, hx₀]
    have hspec := Classical.epsilon_spec hex
    have hker : ∀ u : D5W (m + 2), d5Iota (m + 2) u ∈ LinearMap.ker (d5Obstruction (m + 2)) := fun u => by
      rw [← hEx.2.2.2.2.2.1]; exact LinearMap.mem_range_self _ u
    dsimp only [Δc]; rw [map_add, map_neg, LinearMap.mem_ker.mp (hker _), add_zero]
    exact congrArg Neg.neg hspec.2
  have hDenMid : FT14LightStageDensityHyp { next with density := fun x => jetCoeffLift N (C.density x) }
      r_pt_n d_mid := p59s7_trialDensityHyp C R next hSR hr_pt_n_le_R
  obtain ⟨den_p, d_p, hDen_p, _, hRestr_p, hSch_p, _, _⟩ :=
    hS5Den P hP.1 3 hPDeriv (hP.2.2.2.1 hPDeriv) C.density d_mid trial next H Δc sch
      hδ_n hr_n1 (by norm_num; exact hr_n3) hr_pt_n_le_t hNextOv hOvSub hGraph_t hGraph_n hRestr_nt
      (fun x hx => ⟨(hDenMid x hx).1, (hDenMid x hx).2.2.symm⟩) hDenFlat hTrialSch0 hSch hOb
      hH_cg hH_pt (fun i j _ w hw => hH_sum i j w hw)
  have hA_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => A_next q.1 q.2 a₁ b₁) (0, x) := by
    intro x hx a₁ b₁
    have hmul : AnalyticAt ℂ (fun q : ℂ × MPt => d_mid q.1 q.2 ^ 2 * g_mid q.1 q.2 a₁ b₁) (0, x) :=
      ((hDenMid x hx).1.pow 2).fun_mul (hMidAna x hx a₁ b₁)
    refine hmul.congr ?_
    filter_upwards [(hDenMid x hx).1.continuousAt.eventually_ne (show d_mid (0, x).1 (0, x).2 ≠ (0 : ℂ) from by dsimp only [d_mid]; rw [hd_mid0 x hx]; exact one_ne_zero)] with q hq
    show d_mid q.1 q.2 ^ 2 * ((d_mid q.1 q.2 ^ 2)⁻¹ * A_next q.1 q.2 a₁ b₁) = A_next q.1 q.2 a₁ b₁
    field_simp [hq]
  have hA_flat : ∀ x ∈ ball (0 : MPt) r_pt_n, A_next 0 x = FixedTangent.metric := fun x hx => by
    have h := hMidFlat x hx
    unfold g_mid ft5RawOfAux at h
    rw [hd_mid0 x hx, one_pow, inv_one, one_smul] at h; exact h
  let f_p : MPt → ℂ := fun x => ampTaylorCoeff (fun ε => d_p ε x - d_mid ε x) (N + 1)
  have hf_p_ana : AnalyticOnNhd ℂ f_p (ball (0 : MPt) r_pt_n) := fun x hx =>
    p59s7_ampCoeff_analyticAt_of_joint ((hDen_p x hx).1.fun_sub (hDenMid x hx).1) (N + 1)
  let d_tmp : ℂ → MPt → ℂ := fun ε x => d_mid ε x + ε ^ (N + 1) * f_p x
  let g_tmp : ℂ → MetricField := fun ε x => (d_tmp ε x ^ 2)⁻¹ • A_next ε x
  let g_p : ℂ → MetricField := fun ε x => (d_p ε x ^ 2)⁻¹ • A_next ε x
  have hd_tmp_eq_p : ∀ x ∈ ball (0 : MPt) r_pt_n,
      jetTrunc (N + 1) (fun ε => d_tmp ε x) = jetTrunc (N + 1) (fun ε => d_p ε x) := by
    intro x hx
    have h1 : AnalyticAt ℂ (fun ε => d_mid ε x) 0 :=
      p59s7_analyticAt_slice_fst (hDenMid x hx).1
    have h2 : AnalyticAt ℂ (fun ε => d_p ε x) 0 :=
      p59s7_analyticAt_slice_fst (hDen_p x hx).1
    have htrN : jetTrunc N (fun ε => d_p ε x) = jetTrunc N (fun ε => d_mid ε x) := by
      rw [← hTrTr N (N + 1) (Nat.le_succ N), ← hTrTr N (N + 1) (Nat.le_succ N),
        ← (hDen_p x hx).2.2, ← (hDenMid x hx).2.2]
      exact (hRestr_p x hx).trans ((hJLift N).1 (C.density x)).symm
    apply (hJBasic (N + 1)).2.2.2.2.2
    intro k hk
    have hpow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
    dsimp only [d_tmp]
    rw [hJC.1.2.2.2.2.2.1 (N + 1) h1 (hpow.fun_mul analyticAt_const),
      p59s7_jetTrunc_highest_mul N analyticAt_const, (hJBasic (N + 1)).1, p59s7_jetCoeff_highest_mul]
    rw [hJTrunc (N + 1) _ k, ite_eq_left hk, hJTrunc (N + 1) _ k, ite_eq_left hk]
    by_cases hkN : k = N + 1
    · subst hkN; rw [ite_eq_left rfl]
      have h1n : AnalyticAt ℂ (fun ε => -d_mid ε x) 0 := h1.neg
      have hsub := congrArg (fun z => jetCoeff (N + 1) z (N + 1))
        (hJC.1.2.2.2.2.2.1 (N + 1) h2 h1n)
      have hneg := congrArg (fun z => jetCoeff (N + 1) z (N + 1)) (hJC.1.2.2.2.2.2.2.2.1 (N + 1) h1)
      have hadd := (hJBasic (N + 1)).1 (jetTrunc (N + 1) (fun ε => d_p ε x))
        (jetTrunc (N + 1) (fun ε => -d_mid ε x)) (N + 1)
      rw [hadd, hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl,
        hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl,
        hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl] at hsub
      rw [hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl, ← neg_one_smul ℂ _, (hJBasic (N + 1)).2.1,
        hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl] at hneg
      have hfp : f_p x = ampTaylorCoeff (fun ε => d_p ε x) (N + 1) -
          ampTaylorCoeff (fun ε => d_mid ε x) (N + 1) := by
        change ampTaylorCoeff (fun ε => d_p ε x + (-d_mid ε x)) (N + 1) = _
        rw [hsub, hneg]; ring
      rw [hfp]; ring
    · rw [ite_eq_right hkN, add_zero]
      have hk_le : k ≤ N := by omega
      have htr_k := congrArg (fun z => jetCoeff N z k) htrN
      rw [hJTrunc N _ k, ite_eq_left hk_le, hJTrunc N _ k, ite_eq_left hk_le] at htr_k
      exact htr_k.symm
  have hd_tmp_ana : ∀ x ∈ ball (0 : MPt) r_pt_n, AnalyticAt ℂ (fun q : ℂ × MPt => d_tmp q.1 q.2) (0, x) :=
    fun x hx => (hDenMid x hx).1.fun_add
      ((analyticAt_fst.pow (N + 1)).fun_mul (p59s7_analyticAt_comp_snd (hf_p_ana x hx)))
  have hgt_conf := hLinCurv.2.1 (U := ball (0 : MPt) r_pt_n) (N := N + 1)
    (fun x hx => (hDen_p x hx).1) hd_tmp_ana hA_ana hA_ana
    (fun x hx => by
      have h0 := congrArg (residue (N + 1)) (hd_tmp_eq_p x hx)
      rw [hTrRes, hTrRes] at h0
      have htmp0 : d_tmp 0 x = 1 := by
        dsimp only [d_tmp, d_mid]
        rw [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero, hd_mid0 x hx]
      exact (htmp0.symm.trans h0).symm)
    hA_flat hd_tmp_eq_p (fun _ _ _ _ => rfl)
  have hgt_curv := hLinCurv.1 isOpen_ball (N := N + 1) hgt_conf.1 hgt_conf.2.1
    hgt_conf.2.2.1 hgt_conf.2.2.2.1
  have hSch_tmp0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_tmp ε) x b c) = 0 := fun x hx b c =>
    (hgt_curv.2.2.2.2.1 x hx b c).1.trans (hSch_p x hx b c)
  have hpure := hLinCurv.2.2.1 isOpen_ball (N := N) (fun x hx => (hDenMid x hx).1)
    (fun x hx => hf_p_ana x hx) hA_ana hd_mid0 hA_flat
  have hMidSch0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) = 0 := fun x hx b c =>
    (hpure.1 x hx b c).1.symm.trans (by rw [← hTrTr N (N + 1) (Nat.le_succ N), hSch_tmp0 x hx b c, map_zero])
  have hHess0_eq : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index, ft13AnalyticHess0 f_p x b c = A_mid x b c := by
    intro x hx b c
    have hcoeff := (hpure.1 x hx b c).2
    have hcp : ∀ u v : Index, coordPartial u (coordPartial v f_p) x = ft13AnalyticHess f_p x u v :=
      fun u v => p59s7_coordPartial_second_eq_hess isOpen_ball hf_p_ana hx u v
    simp only [hcp] at hcoeff
    have h1 : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_tmp ε) x b c) 0 :=
      p59s7_analyticAt_slice_fst (p59s7_schouten_joint g_tmp (0, x) (hgt_conf.2.1 x hx)
        (by
          have h0 : g_tmp 0 x = FixedTangent.metric := by
            show (d_tmp 0 x ^ 2)⁻¹ • A_next 0 x = _
            dsimp only [d_tmp, d_mid]
            rw [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero, hd_mid0 x hx, one_pow, inv_one, one_smul, hA_flat x hx]
          show (g_tmp 0 x).det ≠ 0; rw [h0]; exact p59s7_metric_det_ne_zero) b c)
    have h2 : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) 0 :=
      p59s7_analyticAt_slice_fst (p59s7_schouten_joint g_mid (0, x) (hMidAna x hx)
        (by show (g_mid 0 x).det ≠ 0; dsimp only [g_mid, d_mid]; rw [hMidFlat x hx]; exact p59s7_metric_det_ne_zero) b c)
    have h2n : AnalyticAt ℂ (fun ε => -generationTraceFreeSchouten (g_mid ε) x b c) 0 := h2.neg
    have hsub := congrArg (fun z => jetCoeff (N + 1) z (N + 1)) (hJC.1.2.2.2.2.2.1 (N + 1) h1 h2n)
    have hneg := congrArg (fun z => jetCoeff (N + 1) z (N + 1)) (hJC.1.2.2.2.2.2.2.2.1 (N + 1) h2)
    rw [hSch_tmp0 x hx b c, zero_add, hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl,
      hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl] at hsub
    rw [hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl, ← neg_one_smul ℂ _, (hJBasic (N + 1)).2.1,
      hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl] at hneg
    have hdiff : ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_tmp ε) x b c -
        generationTraceFreeSchouten (g_mid ε) x b c) (N + 1) = A_mid x b c := by
      change ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_tmp ε) x b c +
        (-generationTraceFreeSchouten (g_mid ε) x b c)) (N + 1) = _
      rw [hsub, hneg]; dsimp only [A_mid]; ring
    exact hcoeff.symm.trans hdiff
  let P_poly : ℕ → D5Poly := fun r =>
    appendixCSpatialHomogeneous (r + 2) (taylor f_p (hf_p_ana 0 (mem_ball_self hr_pt_n_pos)))
  let A_poly : (r : ℕ) → d5SymTF r := fun r =>
    ⟨d5Hess0 (P_poly r), p59s7_hess0_mem_symTF (p59s7_hom_mem (r + 2) _)⟩
  have hAp_eq : ∀ (r : ℕ) (a₁ b₁ : Index),
      (A_poly r).1 a₁ b₁ = appendixCSpatialHomogeneous r
        (taylor (fun x => A_mid x a₁ b₁) (hAmidAna a₁ b₁ 0 (mem_ball_self hr_pt_n_pos))) := fun r a₁ b₁ =>
    (p59s7_taylor_hess0_eq isOpen_ball (mem_ball_self hr_pt_n_pos) hf_p_ana hAmidAna hHess0_eq r).1 a₁ b₁
  refine ⟨hMidSch0, hA_ana, hA_flat, A_poly, hAp_eq, fun r a₁ b₁ x => ?_, fun r => ?_⟩
  · rw [hAp_eq r a₁ b₁]; exact hSpRev _ (hAmidAna a₁ b₁ 0 (mem_ball_self hr_pt_n_pos)) r x
  · rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, d5HessImage, Submodule.mem_map]
    exact ⟨P_poly r, p59s7_hom_mem (r + 2) _, rfl⟩

/-! ## Section 3: Canonical `Hess₀` primitive `f_canon` (fiberwise on full `r_pt_n` & jointly analytic on `r_pt_n / 2`) -/

private theorem p59s7_f_canon_fiber_props
    [P59A7Ctx]
    {r_pt_n : ℝ} (hr_pt_n : 0 < r_pt_n)
    {A : MPt → Index → Index → ℂ}
    (hA_ana : ∀ a b : Index, AnalyticOnNhd ℂ (fun x => A x a b) (ball (0 : MPt) r_pt_n))
    {A_poly : (r : ℕ) → d5SymTF r}
    (hAp_t : ∀ (r : ℕ) (a b : Index),
      (A_poly r).1 a b = appendixCSpatialHomogeneous r
        (taylor (fun x => A x a b) (hA_ana a b 0 (mem_ball_self hr_pt_n))))
    (hAp_ev : ∀ (r : ℕ) (a b : Index) (x : MPt),
      MvPolynomial.eval x ((A_poly r).1 a b) = ampTaylorCoeff (fun t : ℂ => A (t • x) a b) r)
    (hAp_cls : ∀ r : ℕ, (Submodule.Quotient.mk (A_poly r) : D5Q (r + 2)) = 0) :
    let f_canon : MPt → ℂ := fun x => ∑' r : ℕ, MvPolynomial.eval x (ft13Hess0PrimitivePoly r (A_poly r).1)
    AnalyticOnNhd ℂ f_canon (ball (0 : MPt) r_pt_n) ∧
    f_canon 0 = 0 ∧
    fderiv ℂ f_canon 0 = 0 ∧
    ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a b : Index, ft13AnalyticHess0 f_canon x a b = A x a b := by
  dsimp only
  obtain ⟨f_fib, hf_ana, hf0, hfd0, hf_hess0⟩ :=
    hHPrim.2.2.2.2.2.2.2.2.2.2.2.2.1 hr_pt_n A hA_ana A_poly hAp_ev hAp_cls
  let c₀ : ℂ := (1 / 8 : ℂ) * ft13AnalyticLap f_fib 0
  let g : MPt → ℂ := fun x => f_fib x - c₀ * metricPair FixedTangent.metric x x
  have hmp_ana : ∀ x : MPt, AnalyticAt ℂ (fun y : MPt => metricPair FixedTangent.metric y y) x := fun x =>
    p59s7_metricPair_analyticAt fun b => (ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).analyticAt x
  have hg_ana : AnalyticOnNhd ℂ g (ball (0 : MPt) r_pt_n) := fun x hx =>
    (hf_ana x hx).fun_sub (analyticAt_const.fun_mul (hmp_ana x))
  have hg0 : g 0 = 0 := by simp [g, hf0, metricPair]
  have hgd0 : fderiv ℂ g 0 = 0 := by
    have h1 : HasFDerivAt f_fib (0 : MPt →L[ℂ] ℂ) 0 :=
      hfd0 ▸ (hf_ana 0 (mem_ball_self hr_pt_n)).differentiableAt.hasFDerivAt
    have hmp0 : HasFDerivAt (fun x : MPt => metricPair FixedTangent.metric x x) (0 : MPt →L[ℂ] ℂ) 0 :=
      p59s7_metricPair_fderiv_zero ▸ (hmp_ana 0).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun x : MPt => c₀ * metricPair FixedTangent.metric x x) (0 : MPt →L[ℂ] ℂ) 0 := by
      have hsm0 : c₀ • (0 : MPt →L[ℂ] ℂ) = 0 := by ext v; simp
      exact hsm0 ▸ hmp0.const_mul c₀
    simpa using (h1.fun_sub h2).fderiv
  have hg_hess : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a b : Index,
      ft13AnalyticHess g x a b = ft13AnalyticHess f_fib x a b - (2 * c₀) * FixedTangent.metric a b := by
    intro x hx a b
    have hfd_eq : ∀ y ∈ ball (0 : MPt) r_pt_n,
        fderiv ℂ g y (Pi.single b 1) =
          fderiv ℂ f_fib y (Pi.single b 1) -
            c₀ * fderiv ℂ (fun z : MPt => metricPair FixedTangent.metric z z) y (Pi.single b 1) := by
      intro y hy
      have h1 := (hf_ana y hy).differentiableAt.hasFDerivAt
      have h2 := (hmp_ana y).differentiableAt.hasFDerivAt.const_mul c₀
      have hsub := (h1.fun_sub h2).fderiv
      change fderiv ℂ g y (Pi.single b 1) = _
      rw [hsub]; simp
    have hev : (fun y => fderiv ℂ g y (Pi.single b 1)) =ᶠ[𝓝 x]
        fun y => fderiv ℂ f_fib y (Pi.single b 1) -
          c₀ * fderiv ℂ (fun z : MPt => metricPair FixedTangent.metric z z) y (Pi.single b 1) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hfd_eq
    have hd1 : DifferentiableAt ℂ (fun y => fderiv ℂ f_fib y (Pi.single b 1)) x :=
      (((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ) : MPt)).analyticAt _).comp (hf_ana x hx).fderiv).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => fderiv ℂ (fun z : MPt => metricPair FixedTangent.metric z z) y (Pi.single b 1)) x :=
      (((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ) : MPt)).analyticAt _).comp (hmp_ana x).fderiv).differentiableAt
    unfold ft13AnalyticHess
    rw [hev.fderiv_eq, (hd1.hasFDerivAt.fun_sub (hd2.hasFDerivAt.const_mul c₀)).fderiv]
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    have hmh := p59s7_metricPair_hess x a b
    unfold ft13AnalyticHess at hmh; rw [hmh]; ring
  have hg_lap : ∀ x ∈ ball (0 : MPt) r_pt_n, ft13AnalyticLap g x = ft13AnalyticLap f_fib x - ft13AnalyticLap f_fib 0 := by
    intro x hx; unfold ft13AnalyticLap
    simp_rw [hg_hess x hx, mul_sub, Finset.sum_sub_distrib]
    have hconst : ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * (2 * c₀ * FixedTangent.metric a b) =
        ft13AnalyticLap f_fib 0 := by
      have hpull : (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * (2 * c₀ * FixedTangent.metric a b)) =
          (2 * c₀) * ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * FixedTangent.metric a b := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hpull, p59s7_eta_trace_sum]; dsimp only [c₀]; ring
    rw [hconst]; rfl
  have hg_lap0 : ft13AnalyticLap g 0 = 0 := by rw [hg_lap 0 (mem_ball_self hr_pt_n), sub_self]
  have hg_hess0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a b : Index, ft13AnalyticHess0 g x a b = A x a b := by
    intro x hx a b; unfold ft13AnalyticHess0
    rw [hg_hess x hx a b, hg_lap x hx, ← hf_hess0 x hx a b]; unfold ft13AnalyticHess0; dsimp only [c₀]; ring
  let Tg := taylor g (hg_ana 0 (mem_ball_self hr_pt_n))
  let Q : ℕ → D5Poly := fun k => appendixCSpatialHomogeneous k Tg
  have hQ0 : Q 0 = 0 := by
    apply MvPolynomial.funext; intro x
    rw [map_zero, hSpRev g (hg_ana 0 (mem_ball_self hr_pt_n)) 0 x]
    simp [ampTaylorCoeff, hg0]
  have hQ1 : Q 1 = 0 := by
    apply MvPolynomial.funext; intro x
    rw [map_zero, hSpRev g (hg_ana 0 (mem_ball_self hr_pt_n)) 1 x]
    have hsm : HasDerivAt (fun t : ℂ => t • x) x 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const x
    have hgd := ((hg_ana 0 (mem_ball_self hr_pt_n)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hsm (zero_smul ℂ x).symm).deriv
    rw [ampTaylorCoeff, iteratedDeriv_one]
    change ((Nat.factorial 1 : ℂ))⁻¹ • deriv (g ∘ fun t : ℂ => t • x) 0 = 0
    rw [hgd, hgd0]; simp
  have hQ_succ2 : ∀ r : ℕ, Q (r + 2) = ft13Hess0PrimitivePoly r (A_poly r).1 := by
    intro r
    have hQhom : Q (r + 2) ∈ d5Hom (r + 2) := p59s7_hom_mem (r + 2) Tg
    obtain ⟨hQh0, hQlap_t⟩ := p59s7_taylor_hess0_eq isOpen_ball (mem_ball_self hr_pt_n) hg_ana hA_ana hg_hess0 r
    have hQh0_eq : d5Hess0 (Q (r + 2)) = (A_poly r).1 := funext fun a => funext fun b =>
      (hQh0 a b).trans (hAp_t r a b).symm
    have hQlap_eq : d5Lap (Q (r + 2)) = ft13Hess0LapPoly r (A_poly r).1 := by
      by_cases hr : r = 0
      · subst hr; simp only [ft13Hess0LapPoly, ↓reduceIte]
        have hlap_ana : AnalyticAt ℂ (ft13AnalyticLap g) 0 := by
          unfold ft13AnalyticLap ft13AnalyticHess
          refine Finset.univ.analyticAt_fun_sum fun a _ => Finset.univ.analyticAt_fun_sum fun b _ =>
            analyticAt_const.fun_mul (((ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ) : MPt)).analyticAt _).comp
              (((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ) : MPt)).analyticAt _).comp
                (hg_ana 0 (mem_ball_self hr_pt_n)).fderiv).fderiv)
        rw [hQlap_t hlap_ana]
        apply MvPolynomial.funext; intro x
        rw [map_zero, hSpRev _ hlap_ana 0 x]; simp [ampTaylorCoeff, hg_lap0]
      · rw [hHPrim.2.2.2.2.2.2.1 hr hQhom, hQh0_eq]; simp [ft13Hess0LapPoly, hr]
    have hfull : ∀ a b : Index,
        d5Hess (Q (r + 2)) a b = (A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1) := fun a b => by
      have hsub : d5Hess0 (Q (r + 2)) a b = d5Hess (Q (r + 2)) a b - (1 / 4 : ℂ) • (FixedTangent.metric a b • d5Lap (Q (r + 2))) := rfl
      rw [hQh0_eq, hQlap_eq] at hsub; exact eq_add_of_sub_eq hsub.symm
    unfold ft13Hess0PrimitivePoly
    have heul := hHPrim.2.2.1 hQhom
    have hsum : (∑ a : Index, ∑ b : Index, MvPolynomial.X a * MvPolynomial.X b *
        ((A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1))) =
        ((r + 1 : ℂ) * (r + 2 : ℂ)) • Q (r + 2) := by
      rw [← heul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hfull a b]
    rw [hsum, smul_smul]
    have hnz : ((r + 1 : ℂ) * (r + 2 : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero r) (by exact_mod_cast Nat.succ_ne_zero (r + 1))
    rw [inv_mul_cancel₀ hnz, one_smul]
  have hg_eq_canon : ∀ x ∈ ball (0 : MPt) r_pt_n,
      g x = ∑' r : ℕ, MvPolynomial.eval x (ft13Hess0PrimitivePoly r (A_poly r).1) := by
    intro x hx
    have hxn : ‖x‖ < r_pt_n := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    let s : ℝ := (‖x‖ + r_pt_n) / 2
    let s' : ℝ := (s + r_pt_n) / 2
    have hxs : ‖x‖ < s := by dsimp [s]; linarith
    have hs : 0 < s := (norm_nonneg x).trans_lt hxs
    have hss' : s < s' := by dsimp [s, s']; linarith
    have hs'r : s' < r_pt_n := by dsimp [s, s']; linarith
    have hline : DifferentiableOn ℂ (fun t : ℂ => g (t • x)) (ball 0 (s' / s)) := by
      have hsm : Differentiable ℂ (fun t : ℂ => t • x) :=
        differentiable_pi.mpr fun a => differentiable_id.fun_mul (differentiable_const (x a))
      refine hg_ana.differentiableOn.comp hsm.differentiableOn fun t ht => ?_
      rw [Metric.mem_ball, dist_zero_right] at ht ⊢; rw [norm_smul]
      have h1 : ‖t‖ * ‖x‖ ≤ (s' / s) * s := mul_le_mul ht.le hxs.le (norm_nonneg x) (div_pos (hs.trans hss') hs).le
      rw [div_mul_cancel₀ s' hs.ne'] at h1; exact h1.trans_lt hs'r
    have hT := Complex.hasSum_taylorSeries_on_ball hline
      (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact (one_lt_div hs).mpr hss')
    rw [one_smul] at hT
    have hSumQ : HasSum (fun k => MvPolynomial.eval x (Q k)) (g x) := hT.congr_fun fun k => by
      rw [hSpRev g (hg_ana 0 (mem_ball_self hr_pt_n)) k x]
      simp only [sub_zero, one_pow, ampTaylorCoeff, smul_eq_mul, one_mul]
    have hSum2 : HasSum (fun r => MvPolynomial.eval x (Q (r + 2))) (g x) := by
      have hsh := (hasSum_nat_add_iff' 2 (f := fun k => MvPolynomial.eval x (Q k))).mpr hSumQ
      simpa [Finset.sum_range_succ, hQ0, hQ1] using hsh
    have hSumF : HasSum (fun r => MvPolynomial.eval x (ft13Hess0PrimitivePoly r (A_poly r).1)) (g x) :=
      hSum2.congr_fun fun r => by rw [hQ_succ2 r]
    exact hSumF.tsum_eq.symm
  have hgerm_eq : ∀ x ∈ ball (0 : MPt) r_pt_n,
      (fun y => ∑' r : ℕ, MvPolynomial.eval y (ft13Hess0PrimitivePoly r (A_poly r).1)) =ᶠ[𝓝 x] g := fun x hx =>
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hg_eq_canon y hy).symm
  refine ⟨fun x hx => (hg_ana x hx).congr (hgerm_eq x hx).symm,
    (hg_eq_canon 0 (mem_ball_self hr_pt_n)).symm.trans hg0,
    (hgerm_eq 0 (mem_ball_self hr_pt_n)).fderiv_eq.trans hgd0,
    fun x hx a b => ?_⟩
  have hev_fd : (fun y => fderiv ℂ (fun z => ∑' r : ℕ, MvPolynomial.eval z (ft13Hess0PrimitivePoly r (A_poly r).1)) y (Pi.single b 1)) =ᶠ[𝓝 x]
      fun y => fderiv ℂ g y (Pi.single b 1) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy =>
      congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b 1)) (hgerm_eq y hy).fderiv_eq
  have hev_h : ∀ u v : Index,
      ft13AnalyticHess (fun z => ∑' r : ℕ, MvPolynomial.eval z (ft13Hess0PrimitivePoly r (A_poly r).1)) x u v =
        ft13AnalyticHess g x u v := fun u v => by
    have hev_v : (fun y => fderiv ℂ (fun z => ∑' r : ℕ, MvPolynomial.eval z (ft13Hess0PrimitivePoly r (A_poly r).1)) y (Pi.single v 1)) =ᶠ[𝓝 x]
        fun y => fderiv ℂ g y (Pi.single v 1) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy =>
        congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single v 1)) (hgerm_eq y hy).fderiv_eq
    unfold ft13AnalyticHess
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single u 1)) hev_v.fderiv_eq
  unfold ft13AnalyticHess0 ft13AnalyticLap
  simp_rw [hev_h]
  exact hg_hess0 x hx a b

private theorem p59s7_f_canon_joint_analytic
    [P59A7Ctx]
    {k : ℕ} {V₁ V₂ : Set (GenerationParam k)} {r_pt_n : ℝ}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hV₂c : IsCompact (closure V₂)) (hV₂V₁ : closure V₂ ⊆ V₁)
    (hr_pt_n : 0 < r_pt_n)
    {A_mid : GenerationParam k → MPt → Index → Index → ℂ}
    (hA_joint : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : GenerationParam k × MPt => A_mid v.1 v.2 a b)
      (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4)))
    {A_poly : GenerationParam k → (r : ℕ) → d5SymTF r}
    (hAp_t : ∀ p, ∀ hp : p ∈ V₁, ∀ (r : ℕ) (a b : Index),
      (A_poly p r).1 a b = appendixCSpatialHomogeneous r
        (taylor (fun x => A_mid p x a b)
          (p59s7_analyticAt_slice_snd (hA_joint a b (p, 0) ⟨hp, mem_ball_self (by linarith)⟩))))
    (hAp_ev : ∀ p ∈ V₁, ∀ (r : ℕ) (a b : Index) (x : MPt),
      MvPolynomial.eval x ((A_poly p r).1 a b) = ampTaylorCoeff (fun t : ℂ => A_mid p (t • x) a b) r) :
    AnalyticOnNhd ℂ
      (fun v : GenerationParam k × MPt =>
        ∑' r : ℕ, MvPolynomial.eval v.2 (ft13Hess0PrimitivePoly r (A_poly v.1 r).1))
      (V₂ ×ˢ ball (0 : MPt) (r_pt_n / 2)) := by
  have hr1 : 0 < 3 * r_pt_n / 4 := by linarith
  have hr2 : 0 < r_pt_n / 2 := by linarith
  let s' : ℝ := 5 * r_pt_n / 8
  have hs'lt : s' < 3 * r_pt_n / 4 := by dsimp [s']; linarith
  let rc : ℝ := 9 / 8
  have hrc_pos : 0 < rc := by norm_num [rc]
  have hV₂sub : V₂ ⊆ V₁ := subset_closure.trans hV₂V₁
  let U₂ : Set (GenerationParam k × MPt) := V₂ ×ˢ ball (0 : MPt) (r_pt_n / 2)
  have hU₂ : IsOpen U₂ := hV₂.prod isOpen_ball
  -- Step 1: Joint differentiability of `(p, x) ↦ eval x ((A_poly p r).1 a b)` and `eval x (d5PD c ((A_poly p r).1 a b))`
  have hFA_diff : ∀ (r : ℕ) (a b : Index),
      DifferentiableOn ℂ (fun v : GenerationParam k × MPt => MvPolynomial.eval v.2 ((A_poly v.1 r).1 a b)) U₂ := by
    intro r a b
    have hcomp_diff : DifferentiableOn ℂ
        (fun w : ℂ × GenerationParam k × MPt => A_mid w.2.1 (w.1 • w.2.2) a b)
        (ball (0 : ℂ) (5 / 4 : ℝ) ×ˢ U₂) := by
      have hmap : Differentiable ℂ (fun w : ℂ × GenerationParam k × MPt => (w.2.1, w.1 • w.2.2)) :=
        (differentiable_fst.comp differentiable_snd).prodMk
          (differentiable_fst.fun_smul (differentiable_snd.comp differentiable_snd))
      refine (hA_joint a b).differentiableOn.comp hmap.differentiableOn fun w hw => ⟨hV₂sub hw.2.1, ?_⟩
      rw [mem_ball_zero_iff, norm_smul]
      have ht : ‖w.1‖ < 5 / 4 := mem_ball_zero_iff.mp hw.1
      have hx : ‖w.2.2‖ < r_pt_n / 2 := mem_ball_zero_iff.mp hw.2.2
      have hmul : ‖w.1‖ * ‖w.2.2‖ < (5 / 4 : ℝ) * (r_pt_n / 2) :=
        mul_lt_mul'' ht hx (norm_nonneg _) (norm_nonneg _)
      linarith
    have hcomp_ana : AnalyticOnNhd ℂ
        (fun w : ℂ × GenerationParam k × MPt => A_mid w.2.1 (w.1 • w.2.2) a b)
        (ball (0 : ℂ) (5 / 4 : ℝ) ×ˢ U₂) :=
      hOsg _ _ _ (isOpen_ball.prod hU₂) hcomp_diff
    have hamp := ((hAmpD (GenerationParam k × MPt) U₂ (5 / 4 : ℝ)
      (fun w : ℂ × GenerationParam k × MPt => A_mid w.2.1 (w.1 • w.2.2) a b)
      hU₂ (by norm_num) hcomp_ana).1 r).differentiableOn
    exact hamp.congr fun v hv => hAp_ev v.1 (hV₂sub hv.1) r a b v.2
  have hFDA_diff : ∀ (r : ℕ) (a b c : Index),
      DifferentiableOn ℂ (fun v : GenerationParam k × MPt => MvPolynomial.eval v.2 (d5PD c ((A_poly v.1 r).1 a b))) U₂ := by
    intro r a b c
    have hd := hHolo.2.2.1 hV₂ isOpen_ball (hFA_diff r a b) (Pi.single c 1)
    exact hd.congr fun v _ => (hHPrim.2.2.2.2.2.2.2.2.2.2.2.1 ((A_poly v.1 r).1 a b) v.2 c).symm
  -- Step 2: Uniform bounds `M_A`, `M_DA` on compact `closure V₂ ×ˢ closedBall 0 s'`
  let DA : Index → Index → Index → GenerationParam k × MPt → ℂ := fun a b c v =>
    fderiv ℂ (fun y => A_mid v.1 y a b) v.2 (Pi.single c 1)
  have hDA_diff : ∀ a b c : Index, DifferentiableOn ℂ (DA a b c) (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4)) :=
    fun a b c => hHolo.2.2.1 hV₁ isOpen_ball (hA_joint a b).differentiableOn (Pi.single c 1)
  have hsub_K : closure V₂ ×ˢ closedBall (0 : MPt) s' ⊆ V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4) :=
    Set.prod_mono hV₂V₁ (closedBall_subset_ball hs'lt)
  have hMA_ex : ∀ ab : Index × Index, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closure V₂, ∀ y ∈ closedBall (0 : MPt) s',
      ‖A_mid p y ab.1 ab.2‖ ≤ M := fun ab =>
    hHolo.2.1 hV₂c (isCompact_closedBall 0 s') hsub_K (hA_joint ab.1 ab.2).continuousOn
  choose M2 hM2_0 hM2_bd using hMA_ex
  let M_A : ℝ := ∑ ab : Index × Index, M2 ab
  have hMA0 : 0 ≤ M_A := Finset.sum_nonneg fun ab _ => hM2_0 ab
  have hMA_bd : ∀ a b, ∀ p ∈ closure V₂, ∀ y ∈ closedBall (0 : MPt) s', ‖A_mid p y a b‖ ≤ M_A := fun a b p hp y hy =>
    (hM2_bd (a, b) p hp y hy).trans (Finset.single_le_sum (fun ab _ => hM2_0 ab) (Finset.mem_univ (a, b)))
  have hMDA_ex : ∀ abc : Index × Index × Index, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closure V₂, ∀ y ∈ closedBall (0 : MPt) s',
      ‖DA abc.1 abc.2.1 abc.2.2 (p, y)‖ ≤ M := fun abc =>
    hHolo.2.1 hV₂c (isCompact_closedBall 0 s') hsub_K (hDA_diff abc.1 abc.2.1 abc.2.2).continuousOn
  choose M3 hM3_0 hM3_bd using hMDA_ex
  let M_DA : ℝ := ∑ abc : Index × Index × Index, M3 abc
  have hMDA0 : 0 ≤ M_DA := Finset.sum_nonneg fun abc _ => hM3_0 abc
  have hMDA_bd : ∀ a b c, ∀ p ∈ closure V₂, ∀ y ∈ closedBall (0 : MPt) s', ‖DA a b c (p, y)‖ ≤ M_DA := fun a b c p hp y hy =>
    (hM3_bd (a, b, c) p hp y hy).trans (Finset.single_le_sum (fun abc _ => hM3_0 abc) (Finset.mem_univ (a, b, c)))
  -- Step 3: Geometric Cauchy bounds on `F_A` and `F_DA` on `U₂`
  have htx_in : ∀ {x : MPt}, x ∈ ball (0 : MPt) (r_pt_n / 2) → ∀ t ∈ closedBall (0 : ℂ) rc,
      t • x ∈ closedBall (0 : MPt) s' := fun {x} hx t ht => by
    rw [mem_closedBall_zero_iff, norm_smul]
    have htn : ‖t‖ ≤ rc := mem_closedBall_zero_iff.mp ht
    have hxn : ‖x‖ < r_pt_n / 2 := mem_ball_zero_iff.mp hx
    have hmul : ‖t‖ * ‖x‖ ≤ rc * (r_pt_n / 2) := mul_le_mul htn hxn.le (norm_nonneg x) hrc_pos.le
    dsimp [rc, s'] at hmul ⊢; linarith
  have hFA_bd : ∀ (r : ℕ) (a b : Index) (v : GenerationParam k × MPt), v ∈ U₂ →
      ‖MvPolynomial.eval v.2 ((A_poly v.1 r).1 a b)‖ ≤ M_A * (rc⁻¹) ^ r := by
    intro r a b v hv
    rw [hAp_ev v.1 (hV₂sub hv.1) r a b v.2]
    have hline : ∀ t ∈ closedBall (0 : ℂ) rc,
        AnalyticAt ℂ (fun s : ℂ => A_mid v.1 (s • v.2) a b) t := fun t ht =>
      AnalyticAt.comp (g := fun u : GenerationParam k × MPt => A_mid u.1 u.2 a b)
        (f := fun s : ℂ => (v.1, s • v.2))
        (hA_joint a b (v.1, t • v.2) ⟨hV₂sub hv.1, closedBall_subset_ball hs'lt (htx_in hv.2 t ht)⟩)
        (analyticAt_const.prod (analyticAt_id.fun_smul analyticAt_const))
    have hb := hTCB ℂ (fun s : ℂ => A_mid v.1 (s • v.2) a b) rc M_A hrc_pos
      (fun t ht => (hline t (ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
      (fun t ht => hMA_bd a b v.1 (subset_closure hv.1) (t • v.2) (htx_in hv.2 t (mem_closedBall_zero_iff.mpr ht.le))) r
    exact hb.trans_eq (by rw [inv_pow]; ring)
  have hFDA_bd : ∀ (r : ℕ) (a b c : Index) (v : GenerationParam k × MPt), v ∈ U₂ →
      ‖MvPolynomial.eval v.2 (d5PD c ((A_poly v.1 r).1 a b))‖ ≤ (rc * M_DA) * (rc⁻¹) ^ r := by
    intro r a b c v hv
    cases r with
    | zero =>
      have h0 : d5PD c ((A_poly v.1 0).1 a b) = 0 := by
        rw [hAp_t v.1 (hV₂sub hv.1) 0 a b]
        change MvPolynomial.pderiv c _ = 0
        ext d
        rw [MvPolynomial.coeff_pderiv]
        change ((appendixCSpatialHomogeneous 0 _).coeff _) * _ = 0
        rw [p59s7_hom_coeff]
        have hdeg : (d + Finsupp.single c 1).degree ≠ 0 := by
          rw [map_add, Finsupp.degree_single]; omega
        rw [ite_eq_right hdeg, zero_mul]
      rw [h0, map_zero, norm_zero]; positivity
    | succ k' =>
      have hp1 : v.1 ∈ V₁ := hV₂sub hv.1
      have hA0 : AnalyticAt ℂ (fun x => A_mid v.1 x a b) 0 :=
        p59s7_analyticAt_slice_snd (hA_joint a b (v.1, 0) ⟨hp1, mem_ball_self hr1⟩)
      have hDA0 : AnalyticAt ℂ (fun x => DA a b c (v.1, x)) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single c (1 : ℂ) : MPt)).analyticAt _).comp hA0.fderiv
      have hpd_eq : d5PD c ((A_poly v.1 (k' + 1)).1 a b) =
          appendixCSpatialHomogeneous k' (taylor (fun x => DA a b c (v.1, x)) hDA0) := by
        rw [hAp_t v.1 hp1 (k' + 1) a b, ← p59s7_hom_pderiv k' c, ← taylor_direction (fun x => A_mid v.1 x a b) hA0 c]
      rw [hpd_eq, hSpRev _ hDA0 k' v.2]
      have hDA_ana : AnalyticOnNhd ℂ (DA a b c) (V₁ ×ˢ ball (0 : MPt) (3 * r_pt_n / 4)) :=
        hOsg _ _ _ (hV₁.prod isOpen_ball) (hDA_diff a b c)
      have hline : ∀ t ∈ closedBall (0 : ℂ) rc, AnalyticAt ℂ (fun s : ℂ => DA a b c (v.1, s • v.2)) t := fun t ht =>
        AnalyticAt.comp (g := DA a b c) (f := fun s : ℂ => (v.1, s • v.2))
          (hDA_ana (v.1, t • v.2) ⟨hp1, closedBall_subset_ball hs'lt (htx_in hv.2 t ht)⟩)
          (analyticAt_const.prod (analyticAt_id.fun_smul analyticAt_const))
      have hb := hTCB ℂ (fun s : ℂ => DA a b c (v.1, s • v.2)) rc M_DA hrc_pos
        (fun t ht => (hline t (ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
        (fun t ht => hMDA_bd a b c v.1 (subset_closure hv.1) (t • v.2) (htx_in hv.2 t (mem_closedBall_zero_iff.mpr ht.le))) k'
      refine hb.trans_eq ?_
      rw [pow_succ, inv_pow]; field_simp [hrc_pos.ne']
  -- Step 4: Term differentiability & uniform geometric bound on `eval v.2 (ft13Hess0PrimitivePoly r (A_poly v.1 r).1)`
  have hterm_diff : ∀ r : ℕ, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt => MvPolynomial.eval v.2 (ft13Hess0PrimitivePoly r (A_poly v.1 r).1)) U₂ := by
    intro r
    have hx_diff : ∀ a : Index, DifferentiableOn ℂ (fun v : GenerationParam k × MPt => v.2 a) U₂ := fun a =>
      ((differentiable_apply a : Differentiable ℂ (fun y : MPt => y a)).comp differentiable_snd).differentiableOn
    have hlap_diff : DifferentiableOn ℂ
        (fun v : GenerationParam k × MPt => MvPolynomial.eval v.2 (ft13Hess0LapPoly r (A_poly v.1 r).1)) U₂ := by
      unfold ft13Hess0LapPoly
      split_ifs
      · simpa only [map_zero] using differentiableOn_const (0 : ℂ)
      · simp only [MvPolynomial.smul_eval, map_sum, map_mul, MvPolynomial.eval_X]
        refine (DifferentiableOn.fun_sum fun b _ => (hx_diff b).fun_mul ?_).const_mul _
        have hdiv_eq : (fun v : GenerationParam k × MPt => MvPolynomial.eval v.2 (d5Div (A_poly v.1 r).1 b)) =
            fun v => ∑ a : Index, ∑ c : Index, FixedTangent.metricInverse a c *
              MvPolynomial.eval v.2 (d5PD c ((A_poly v.1 r).1 a b)) := funext fun v => by
          change MvPolynomial.eval v.2 (∑ a : Index, ∑ c : Index, FixedTangent.metricInverse a c • d5PD c ((A_poly v.1 r).1 a b)) = _
          simp only [map_sum, MvPolynomial.smul_eval]
        rw [hdiv_eq]
        exact DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun c _ =>
          (hFDA_diff r a b c).const_mul _
    unfold ft13Hess0PrimitivePoly
    simp only [MvPolynomial.smul_eval, map_sum, map_mul, map_add, MvPolynomial.eval_X]
    refine (DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun b _ =>
      ((hx_diff a).fun_mul (hx_diff b)).fun_mul ((hFA_diff r a b).fun_add ((hlap_diff.const_mul _).const_mul _))).const_mul _
  let ρ : ℝ := r_pt_n / 2
  let C_big : ℝ := (16 * ρ ^ 2 + 512 * ρ ^ 3) * (M_A + rc * M_DA)
  have hterm_bd : ∀ (r : ℕ) (v : GenerationParam k × MPt), v ∈ U₂ →
      ‖MvPolynomial.eval v.2 (ft13Hess0PrimitivePoly r (A_poly v.1 r).1)‖ ≤ C_big * (rc⁻¹) ^ r := by
    intro r v hv
    have hyn : ‖v.2‖ ≤ ρ := (mem_ball_zero_iff.mp hv.2).le
    have hyc : ∀ a : Index, ‖v.2 a‖ ≤ ρ := fun a => (norm_le_pi_norm v.2 a).trans hyn
    have hcard : (Fintype.card Index : ℝ) = 4 := by norm_num
    let uA : ℝ := M_A * (rc⁻¹) ^ r
    let uD : ℝ := (rc * M_DA) * (rc⁻¹) ^ r
    have huA0 : 0 ≤ uA := by positivity
    have huD0 : 0 ≤ uD := by positivity
    have hlap_bd : ‖MvPolynomial.eval v.2 (ft13Hess0LapPoly r (A_poly v.1 r).1)‖ ≤ 128 * ρ * uD := by
      unfold ft13Hess0LapPoly
      split_ifs with hr
      · rw [map_zero, norm_zero]; positivity
      · rw [MvPolynomial.smul_eval, norm_mul, map_sum]
        have hfac : ‖(4 : ℂ) / (3 * (r : ℂ))‖ ≤ 2 := by
          have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
          rw [norm_div, norm_mul, Complex.norm_natCast, show ‖(4 : ℂ)‖ = 4 by norm_num,
            show ‖(3 : ℂ)‖ = 3 by norm_num, div_le_iff₀ (by positivity)]
          linarith
        have hsum_bd : ‖∑ b : Index, MvPolynomial.eval v.2 (MvPolynomial.X b * d5Div (A_poly v.1 r).1 b)‖ ≤ 64 * ρ * uD := by
          calc _ ≤ ∑ b : Index, ‖MvPolynomial.eval v.2 (MvPolynomial.X b * d5Div (A_poly v.1 r).1 b)‖ := norm_sum_le _ _
            _ ≤ ∑ _b : Index, (ρ * (16 * uD)) := Finset.sum_le_sum fun b _ => by
                rw [map_mul, MvPolynomial.eval_X, norm_mul]
                have hdiv_bd : ‖MvPolynomial.eval v.2 (d5Div (A_poly v.1 r).1 b)‖ ≤ 16 * uD := by
                  change ‖MvPolynomial.eval v.2 (∑ a : Index, ∑ c : Index, FixedTangent.metricInverse a c • d5PD c ((A_poly v.1 r).1 a b))‖ ≤ _
                  simp only [map_sum, MvPolynomial.smul_eval]
                  calc _ ≤ ∑ a : Index, ∑ c : Index, ‖FixedTangent.metricInverse a c * MvPolynomial.eval v.2 (d5PD c ((A_poly v.1 r).1 a b))‖ :=
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                    _ ≤ ∑ _a : Index, ∑ _c : Index, uD := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => by
                        rw [norm_mul]
                        exact (mul_le_mul (p59s7_metricInverse_norm_le_one a c) (hFDA_bd r a b c v hv) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                    _ = 16 * uD := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
                exact mul_le_mul (hyc b) hdiv_bd (norm_nonneg _) hr2.le
            _ = 64 * ρ * uD := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
        exact (mul_le_mul hfac hsum_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hfac_p : ‖((r + 1 : ℂ) * (r + 2 : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul]
      have h1 : (1 : ℝ) ≤ ‖(r + 1 : ℂ)‖ := by
        rw [show (r : ℂ) + 1 = ((r + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos r
      have h2 : (1 : ℝ) ≤ ‖(r + 2 : ℂ)‖ := by
        rw [show (r : ℂ) + 2 = ((r + 2 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]; exact_mod_cast (show 1 ≤ r + 2 by omega)
      exact inv_le_one_of_one_le₀ (by nlinarith)
    unfold ft13Hess0PrimitivePoly
    rw [MvPolynomial.smul_eval, norm_mul, map_sum]
    have hbig : ‖∑ a : Index, MvPolynomial.eval v.2 (∑ b : Index,
        MvPolynomial.X a * MvPolynomial.X b *
          ((A_poly v.1 r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly v.1 r).1)))‖ ≤
        C_big * (rc⁻¹) ^ r := by
      simp only [map_sum]
      calc _ ≤ ∑ a : Index, ∑ b : Index, ‖MvPolynomial.eval v.2 (MvPolynomial.X a * MvPolynomial.X b *
              ((A_poly v.1 r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly v.1 r).1)))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _a : Index, ∑ _b : Index, (ρ ^ 2 * (uA + 32 * ρ * uD)) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            simp only [map_mul, map_add, MvPolynomial.smul_eval, MvPolynomial.eval_X, norm_mul]
            have hxy : ‖v.2 a‖ * ‖v.2 b‖ ≤ ρ ^ 2 := (mul_le_mul (hyc a) (hyc b) (norm_nonneg _) hr2.le).trans_eq (by ring)
            have hin : ‖MvPolynomial.eval v.2 ((A_poly v.1 r).1 a b) +
                (1 / 4 : ℂ) * (FixedTangent.metric a b * MvPolynomial.eval v.2 (ft13Hess0LapPoly r (A_poly v.1 r).1))‖ ≤
                uA + 32 * ρ * uD := by
              have h2 : ‖(1 / 4 : ℂ) * (FixedTangent.metric a b * MvPolynomial.eval v.2 (ft13Hess0LapPoly r (A_poly v.1 r).1))‖ ≤ 32 * ρ * uD := by
                rw [norm_mul, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
                have hm := mul_le_mul (p59s7_metric_norm_le_one a b) hlap_bd (norm_nonneg _) zero_le_one
                nlinarith
              exact (norm_add_le _ _).trans (add_le_add (hFA_bd r a b v hv) h2)
            exact mul_le_mul hxy hin (norm_nonneg _) (by positivity)
        _ = 16 * ρ ^ 2 * uA + 512 * ρ ^ 3 * uD := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
        _ ≤ C_big * (rc⁻¹) ^ r := by
            have h1 : 16 * ρ ^ 2 * uA + 512 * ρ ^ 3 * uD ≤ (16 * ρ ^ 2 + 512 * ρ ^ 3) * (uA + uD) := by
              have h1a : 0 ≤ ρ ^ 2 * uD := by positivity
              have h1b : 0 ≤ ρ ^ 3 * uA := by positivity
              linarith
            exact h1.trans_eq (by dsimp [C_big, uA, uD]; ring)
    exact (mul_le_of_le_one_left (norm_nonneg _) hfac_p).trans hbig
  have hlbs : ∀ v ∈ U₂, ∃ e > 0, Metric.ball v e ⊆ U₂ ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ r, ∀ w ∈ Metric.ball v e, ‖MvPolynomial.eval w.2 (ft13Hess0PrimitivePoly r (A_poly w.1 r).1)‖ ≤ u r := by
    intro v hv
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp hU₂ v hv
    refine ⟨e, he, hsub, fun r => C_big * (rc⁻¹) ^ r,
      (summable_geometric_of_lt_one (by positivity) (by norm_num [rc])).mul_left C_big,
      fun r w hw => hterm_bd r w (hsub hw)⟩
  exact hOsg _ U₂ _ hU₂ (hSerD (GenerationParam k × MPt) ℕ U₂ _ hU₂ hterm_diff hlbs).1

private theorem p59s7_preDensity_props
    [P59A7Ctx]
    {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) (next : GenerationStage (N + 1))
    {r_pt_n : ℝ} (_hr_pt_n : 0 < r_pt_n)
    (hSR : IsSourceStageReadout C R) (hle_R : r_pt_n ≤ R.pointRadius)
    (hDenFlat : ∀ᶠ x in 𝓝 (0 : MPt), residue N (C.density x) = 1)
    (hd_mid0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ft4LiftedDensity C 0 x = 1)
    (hMidAna : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt =>
        ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) q.1 q.2 a₁ b₁) (0, x))
    (hMidFlat : ∀ x ∈ ball (0 : MPt) r_pt_n,
      ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) 0 x = FixedTangent.metric)
    (hMidSch0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) ε) x b c) = 0)
    (hAuxAna : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) q.1 q.2 a₁ b₁) (0, x))
    (hAuxFlat : ∀ x ∈ ball (0 : MPt) r_pt_n,
      trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) 0 x = FixedTangent.metric)
    {f : MPt → ℂ} (hf_ana : AnalyticOnNhd ℂ f (ball (0 : MPt) r_pt_n))
    (hf0 : f 0 = 0) (hfd0 : fderiv ℂ f 0 = 0)
    (hf_hess0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      ft13AnalyticHess0 f x b c = -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) (ft4LiftedDensity C) ε) x b c) (N + 1)) :
    let den_pre : MPt → JetAlgebra (N + 1) := fun x =>
      jetCoeffLift N (C.density x) + highestGenerator N * algebraMap ℂ _ (f x)
    let d_pre : ℂ → MPt → ℂ := fun ε x => ft4LiftedDensity C ε x + ε ^ (N + 1) * f x
    let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
    FT14LightStageDensityHyp { next with density := den_pre } r_pt_n d_pre ∧
    (∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1) ∧
    (∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C.density x) ∧
    (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0) ∧
    den_pre 0 = jetCoeffLift N (C.density 0) ∧
    ∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
      jetCoeffLift N (generationJetDerivative N C.density 0 v) := by
  dsimp only
  let d_mid := ft4LiftedDensity C
  let g_mid := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_mid
  let den_pre : MPt → JetAlgebra (N + 1) := fun x =>
    jetCoeffLift N (C.density x) + highestGenerator N * algebraMap ℂ _ (f x)
  let d_pre : ℂ → MPt → ℂ := fun ε x => d_mid ε x + ε ^ (N + 1) * f x
  let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
  have hDenMid := p59s7_trialDensityHyp C R next hSR hle_R
  have hDenPre : FT14LightStageDensityHyp { next with density := den_pre } r_pt_n d_pre := by
    intro x hx
    obtain ⟨hdA, hd0, hdT⟩ := hDenMid x hx
    have hfA : AnalyticAt ℂ (fun q : ℂ × MPt => q.1 ^ (N + 1) * f q.2) (0, x) :=
      (analyticAt_fst.pow (N + 1)).fun_mul (p59s7_analyticAt_comp_snd (hf_ana x hx))
    refine ⟨hdA.fun_add hfA, by dsimp only [d_pre, d_mid]; rw [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero]; exact hd0, ?_⟩
    have h1 : AnalyticAt ℂ (fun ε => d_mid ε x) 0 := p59s7_analyticAt_slice_fst hdA
    have hpow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
    show den_pre x = jetTrunc (N + 1) (fun ε => d_mid ε x + ε ^ (N + 1) * f x)
    rw [hJC.1.2.2.2.2.2.1 (N + 1) h1 (hpow.fun_mul analyticAt_const),
      p59s7_jetTrunc_highest_mul N analyticAt_const, ← hdT]
  have hResPre : ∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1 :=
    hDenFlat.mono fun x hx => by
      dsimp only [den_pre]
      rw [map_add, map_mul, p59s7_residue_jetCoeffLift, p59s7_residue_highestGenerator, zero_mul, add_zero, hx]
  have hRestrPre : ∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C.density x := fun x _ => by
    dsimp only [den_pre]
    rw [map_add, map_mul, (hJLift N).1, highestGenerator, map_pow, restriction_parameter,
      parameter_pow_succ, zero_mul, add_zero]
  have hSchPre : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0 := by
    have hpure := hLinCurv.2.2.1 isOpen_ball (N := N) (fun x hx => (hDenMid x hx).1)
      (fun x hx => hf_ana x hx) hAuxAna hd_mid0 hAuxFlat
    intro x hx b c
    have h1 : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) 0 := by
      have hgA : ∀ a₁ b₁, AnalyticAt ℂ (fun q : ℂ × MPt => g_pre q.1 q.2 a₁ b₁) (0, x) := fun a₁ b₁ =>
        (((hDenPre x hx).1.pow 2).fun_inv (pow_ne_zero 2 (hDenPre x hx).2.1)).fun_mul (hAuxAna x hx a₁ b₁)
      have hg0 : g_pre 0 x = FixedTangent.metric := by
        show (d_pre 0 x ^ 2)⁻¹ • trialMetricOfGraph _ 0 x = _
        dsimp only [d_pre, d_mid]
        rw [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero, hd_mid0 x hx, one_pow, inv_one, one_smul, hAuxFlat x hx]
      exact p59s7_analyticAt_slice_fst (p59s7_schouten_joint g_pre (0, x) hgA
        (by show (g_pre 0 x).det ≠ 0; rw [hg0]; exact p59s7_metric_det_ne_zero) b c)
    have h2 : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) 0 :=
      p59s7_analyticAt_slice_fst (p59s7_schouten_joint g_mid (0, x) (hMidAna x hx)
        (by show (g_mid 0 x).det ≠ 0; dsimp only [g_mid, d_mid]; rw [hMidFlat x hx]; exact p59s7_metric_det_ne_zero) b c)
    apply (hJBasic (N + 1)).2.2.2.2.2
    intro k hk
    rw [hJTrunc (N + 1) _ k, ite_eq_left hk, ← map_zero (algebraMap ℂ (JetAlgebra (N + 1))), (hJBasic (N + 1)).2.2.2.1 0 k, ite_self]
    by_cases hkN : k = N + 1
    · subst hkN
      have hcp : ∀ u v : Index, coordPartial u (coordPartial v f) x = ft13AnalyticHess f x u v :=
        fun u v => p59s7_coordPartial_second_eq_hess isOpen_ball hf_ana hx u v
      have hshift := (hpure.1 x hx b c).2
      simp only [hcp] at hshift
      have hsh_eq : ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_pre ε) x b c -
          generationTraceFreeSchouten (g_mid ε) x b c) (N + 1) =
          -ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) (N + 1) :=
        hshift.trans (hf_hess0 x hx b c)
      have h2n : AnalyticAt ℂ (fun ε => -generationTraceFreeSchouten (g_mid ε) x b c) 0 := h2.neg
      have hsub := congrArg (fun z => jetCoeff (N + 1) z (N + 1)) (hJC.1.2.2.2.2.2.1 (N + 1) h1 h2n)
      have hneg := congrArg (fun z => jetCoeff (N + 1) z (N + 1)) (hJC.1.2.2.2.2.2.2.2.1 (N + 1) h2)
      rw [(hJBasic (N + 1)).1, hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl,
        hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl, hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl] at hsub
      rw [hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl, ← neg_one_smul ℂ _, (hJBasic (N + 1)).2.1,
        hJTrunc (N + 1) _ (N + 1), ite_eq_left le_rfl] at hneg
      have hlin : ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_pre ε) x b c -
          generationTraceFreeSchouten (g_mid ε) x b c) (N + 1) =
          ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) (N + 1) -
            ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) (N + 1) := by
        change ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_pre ε) x b c +
          (-generationTraceFreeSchouten (g_mid ε) x b c)) (N + 1) = _
        rw [hsub, hneg]; ring
      linear_combination hsh_eq - hlin
    · have hk_le : k ≤ N := by omega
      have htr := congrArg (fun z => jetCoeff N z k) ((hpure.1 x hx b c).1.trans (hMidSch0 x hx b c))
      rw [hJTrunc N _ k, ite_eq_left hk_le, ← map_zero (algebraMap ℂ (JetAlgebra N)), (hJBasic N).2.2.2.1 0 k, ite_self] at htr
      exact htr
  have hPre0 : den_pre 0 = jetCoeffLift N (C.density 0) := by
    dsimp only [den_pre]; rw [hf0, map_zero, mul_zero, add_zero]
  have hGradPre : ∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
      jetCoeffLift N (generationJetDerivative N C.density 0 v) := by
    intro v
    have hcoeff_ev : ∀ l : ℕ, (fun y => jetCoeff (N + 1) (den_pre y) l) =
        fun y => jetCoeff N (C.density y) l + if l = N + 1 then f y else 0 := fun l => funext fun y => by
      dsimp only [den_pre]
      rw [(hJBasic (N + 1)).1, (hJLift N).2.1, p59s7_jetCoeff_highest_mul]
    have hfd_eq : ∀ l ∈ Finset.range (N + 2),
        fderiv ℂ (fun y => jetCoeff (N + 1) (den_pre y) l) 0 v =
          if l = N + 1 then 0 else fderiv ℂ (fun y => jetCoeff N (C.density y) l) 0 v := by
      intro l _
      rw [hcoeff_ev l]
      by_cases hl : l = N + 1
      · subst hl
        have hzero : ∀ y : MPt, jetCoeff N (C.density y) (N + 1) = 0 :=
          fun y => (hJBasic N).2.2.1 (C.density y) (N + 1) (Nat.lt_succ_self N)
        simp only [↓reduceIte, hzero, zero_add]
        rw [hfd0]; rfl
      · simp [hl]
    apply (hJBasic (N + 1)).2.2.2.2.2
    intro k hk
    have hsum_coeff : ∀ (M : ℕ) (c : ℕ → ℂ) (k : ℕ), k ≤ M →
        jetCoeff M (∑ l ∈ Finset.range (M + 1), parameter M ^ l * algebraMap ℂ (JetAlgebra M) (c l)) k = c k := by
      intro M c k' hk'
      have hlin : ∀ (s : Finset ℕ) (g : ℕ → JetAlgebra M),
          jetCoeff M (∑ l ∈ s, g l) k' = ∑ l ∈ s, jetCoeff M (g l) k' := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simpa using (hJBasic M).2.2.2.1 0 k'
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, (hJBasic M).1, ih]
      rw [hlin]
      have hterm : ∀ l ∈ Finset.range (M + 1),
          jetCoeff M (parameter M ^ l * algebraMap ℂ (JetAlgebra M) (c l)) k' =
            if k' = l then c l else 0 := fun l hl => by
        have hsm : parameter M ^ l * algebraMap ℂ (JetAlgebra M) (c l) = c l • parameter M ^ l := by
          rw [mul_comm, Algebra.smul_def]
        rw [hsm, (hJBasic M).2.1, (hJBasic M).2.2.2.2.1 l k' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))]
    unfold generationJetDerivative
    rw [(hJLift N).2.1, hsum_coeff (N + 1) _ k hk, hfd_eq k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    by_cases hkN : k = N + 1
    · subst hkN; rw [ite_eq_left rfl, (hJBasic N).2.2.1 _ (N + 1) (Nat.lt_succ_self N)]
    · rw [ite_eq_right hkN, hsum_coeff N _ k (by omega)]
  exact ⟨hDenPre, hResPre, hRestrPre, hSchPre, hPre0, hGradPre⟩

/-! ## Section 4: Density change, η-quadratic defect invariance, and fiberwise S-5/S-6/V2 packing -/

private theorem p59s7_nextDensityHyp
    [P59A7Ctx]
    {N : ℕ} (next : GenerationStage (N + 1)) {r_pt : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ) (c_corr : ℂ)
    (hPre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre) :
    FT14LightStageDensityHyp
      { next with
        density := fun x =>
          den_pre x + highestGenerator N * algebraMap ℂ _ (c_corr * metricPair FixedTangent.metric x x) }
      r_pt
      (fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)) := by
  intro x hx
  obtain ⟨hdA, hd0, hdT⟩ := hPre x hx
  have hquadA : AnalyticAt ℂ (fun p : ℂ × MPt => c_corr * metricPair FixedTangent.metric p.2 p.2) (0, x) :=
    analyticAt_const.fun_mul (p59s7_metricPair_analyticAt fun b =>
      AnalyticAt.comp (g := fun y : MPt => y b) (f := Prod.snd)
        ((ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).analyticAt x) analyticAt_snd)
  have htermA : AnalyticAt ℂ (fun p : ℂ × MPt => p.1 ^ (N + 1) * (c_corr * metricPair FixedTangent.metric p.2 p.2)) (0, x) :=
    (analyticAt_fst.pow (N + 1)).fun_mul hquadA
  refine ⟨hdA.fun_add htermA, by simp [zero_pow (Nat.succ_ne_zero N), hd0], ?_⟩
  have h1 : AnalyticAt ℂ (fun ε => d_pre ε x) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε : ℂ => (ε, x)) hdA
      (analyticAt_id.prod analyticAt_const)
  have h2 : AnalyticAt ℂ (fun ε => ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)) 0 :=
    (analyticAt_id.pow (N + 1)).fun_mul analyticAt_const
  show den_pre x + highestGenerator N * algebraMap ℂ _ (c_corr * metricPair FixedTangent.metric x x) =
    jetTrunc (N + 1) (fun ε => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x))
  rw [hJC.1.2.2.2.2.2.1 (N + 1) h1 h2, p59s7_jetTrunc_highest_mul N analyticAt_const, ← hdT]

private theorem p59s7_canonicalReadout_change_density
    [P59A7Ctx]
    {N : ℕ} {P : GenerationPresentation} (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (den_pre den_next : MPt → JetAlgebra (N + 1)) (d_pre d_next : ℂ → MPt → ℂ)
    (B : FT14LightRawBundle) (R_base : SourceStageReadout)
    (hP : IsGenerationPresentation P) (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen_pre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre)
    (hCan : FT14CanonicalReadoutData { next with density := den_next } r_pt r_dir ρ₀ d_next B R_base) :
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
    let K_base : SourceStageReadout := { R_base with lift := { R_base.lift with density := d_pre, rawMetric := g_pre } }
    FT14CanonicalReadoutData before0 r_pt r_dir ρ₀ d_pre B K_base := by
  intro before0 g_pre K_base
  have hCan0 := hCan
  obtain ⟨hpr, hdr, hdom, hgr, _, haux, _, hraw, hrd, hSR, hAn, _, _, hhit0, hpt0, hfun⟩ := hCan
  obtain ⟨hr_pos, hd_gt, hInc, hAnRaw, hPt⟩ := hSR
  obtain ⟨hG, hNine, hAct, _, _, hRay⟩ := hInc
  obtain ⟨hAnG, hAnProj, hAnAux, hAnRay, hAnBase, hAnOv, hAnCh⟩ := hAn
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  refine ⟨hpr, hdr, hdom, hgr, rfl, haux, rfl, hraw, hrd, ?_, ?_, ?_, ?_, hhit0, hpt0, hfun⟩
  · refine ⟨hr_pos, hd_gt, ⟨hG, hNine, hAct, ?_, fun _ _ _ _ => rfl, hRay⟩, ?_, hPt⟩
    · intro x hx; rw [hpr] at hx; obtain ⟨hdA, hd0, hdT⟩ := hDen_pre x hx
      refine ⟨hdT, fun a b => ?_⟩
      have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), d_pre ε x ≠ 0 :=
        (p59s7_analyticAt_slice_fst hdA).continuousAt.eventually_ne hd0
      refine hJC.1.2.1 (N + 1) (hd_ev.mono fun ε hε => ?_)
      show R_base.lift.auxMetric ε x a b = d_pre ε x ^ 2 * g_pre ε x a b
      rw [haux]; dsimp only [g_pre, ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]; field_simp [hε]
    · intro x hx; rw [hpr] at hx; obtain ⟨hdA, hd0, _⟩ := hDen_pre x hx
      refine ⟨hdA, fun a b => ((hdA.pow 2).fun_inv (pow_ne_zero 2 hd0)).fun_mul ?_⟩
      rw [← haux]; exact hAnAux x (by rw [hpr]; exact hx) a b
  · refine ⟨hAnG, hAnProj, hAnAux, hAnRay, fun i z hz => ⟨(hAnBase i z hz).1, ?_⟩, hAnOv, hAnCh⟩
    have hz_ch : z ∈ next.chart i := by
      rcases hz with (h1 | h1) | h2
      · exact h1
      · rw [Set.mem_iUnion] at h1; obtain ⟨j, hj⟩ := h1; exact (hGraph.1.2.1 i j).2 hj
      · rw [Set.mem_iUnion] at h2; obtain ⟨j, w, hw, heq⟩ := h2; rw [hraw] at heq
        have heq' : z = k5Transition j i w := heq.trans (hres_pt.2 j i w hw)
        have hres_w : (fun q => residue (N + 1) (next.point j i w q)) = k5Transition j i w := by
          rw [← hres_pt.2 j i w hw]; funext q; exact (hJC.1.1 (N + 1) _).symm
        have hmem : k5Transition j i w ∈ next.overlap i j := by
          rw [← hres_w]; exact (hGraph.1.2.2.2.2.2.1 j i w hw).1
        rw [heq']; exact (hGraph.1.2.1 i j).2 hmem
    have hpt_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt := by
      rw [hpt0 i z hz_ch]; have hbd := (hGraph.2.2.2.2.2.2.2.2.2.2.1 i z hz_ch).2.2
      rw [mem_ball_zero_iff]; have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
      nlinarith [norm_nonneg (ft2RayDir i z)]
    exact (hDen_pre _ hpt_in).1
  · intro ε x a b; dsimp only [K_base, g_pre, ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]; rw [hJC.2.2.1]
  · intro x hx hd1; dsimp only [K_base, g_pre, ft5RawOfAux]
    rw [hd1, inv_one, one_smul, ← haux]
    exact hJC.2.2.2.2.2.2.1 { next with density := den_next } d_next B R_base hGraph hCan0 hx

private theorem p59s7_defect_invariant_etaQuad
    [P59A7Ctx]
    {N : ℕ} {P : GenerationPresentation} (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (den_pre den_next : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ) (c_corr : ℂ)
    (R_base : SourceStageReadout) (B_pre B_next : FT14LightRawBundle)
    (hP : IsGenerationPresentation P) (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen_pre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre)
    (hCan : FT14CanonicalReadoutData { next with density := den_next } r_pt r_dir ρ₀
      (fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x))
      ft14LightConstBundle R_base)
    (hc_eq : B_next.c = B_pre.c)
    (hc_ana : ∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => B_pre.c v.1 i j v.2) (0, z) ∧ B_pre.c 0 i j z = k5Multiplier i j z)
    (hDef_pre :
      let K_base : SourceStageReadout :=
        { R_base with lift := { R_base.lift with
            density := d_pre,
            rawMetric := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre } }
      let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
      ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
        jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) :
    let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
    ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect R_next.lift ε i j z q) = 0 := by
  intro R_next i j z hz q
  let d_next : ℂ → MPt → ℂ := fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
  let K_base : SourceStageReadout :=
    { R_base with lift := { R_base.lift with
        density := d_pre,
        rawMetric := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre } }
  let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  have hw_k5 : z ∈ k5Overlap i j := hres_pt.1 i j z hz
  have hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
  have hw_ch : k5Transition i j z ∈ next.chart j := by
    have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
      rw [← hφ0]; funext m; exact (hJC.1.1 (N + 1) _).symm
    have hmem : k5Transition i j z ∈ next.overlap j i := by
      rw [← hres_w]; exact (hGraph.1.2.2.2.2.2.1 i j z hz).1
    exact (hGraph.1.2.1 j i).2 hmem
  have hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase next R_base j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
  have hφA : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0 :=
    AnalyticAt.pi fun m => by
      have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz m
      rw [hCan.2.2.2.2.2.2.2.1] at hpt
      exact p59s7_analyticAt_slice_fst hpt.1
  have hxiA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2 a) (0, 0) :=
    fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) 0 (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀)).1 a
  have hxjA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2 a) (0, 0) := fun a =>
    AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => R_base.lift.rayPoint q.1 j q.2.1 q.2.2 a)
      (f := fun v : ℂ × ℂ => (v.1, ft4PolyTransition next.point v.1 i j z, v.2))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε : ℂ => ft4PolyTransition next.point ε i j z)
        (f := Prod.fst) hφA analyticAt_fst).prod analyticAt_snd))
  have hτA : AnalyticAt ℂ (fun ε => R_base.lift.hitTime ε i j z) 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hτ0 : R_base.lift.hitTime 0 i j z = ft2HitTime i j z := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
  have hτ0_in : R_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
    rw [hτ0, mem_ball_zero_iff]; exact hGraph.2.2.2.2.2.2.2.2.2.2.2 i j z hz
  have hFA : ∀ r s : Fin 2, AnalyticAt ℂ
      (fun ε => R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z r s) 0 := fun r s =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.fundamental v.1 i v.2 z r s)
      (f := fun ε : ℂ => (ε, R_base.lift.hitTime ε i j z))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _ (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 r s)
      (analyticAt_id.prod hτA)
  have hcA : AnalyticAt ℂ (fun ε => B_pre.c ε i j z) 0 :=
    p59s7_analyticAt_slice_fst (hc_ana i j z hz).1
  let f : MPt → ℂ := fun x => c_corr * metricPair FixedTangent.metric x x
  let L_f : RawSourceOpticalLift := { K.lift with density := fun _ x => f x }
  have hx0_i_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
    (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
      hGraph hCan hz_ch (mem_ball_self hρ₀)).2
  have hx0_j_in : R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt := by
    rw [hφ0]
    exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
      hGraph hCan hw_ch (mem_ball_self hρ₀)).2
  have hdef_split : (fun ε => finiteSourceOpticalDefect R_next.lift ε i j z q) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => finiteSourceOpticalDefect K.lift ε i j z q +
        ε ^ (N + 1) * finiteSourceOpticalDefect L_f ε i j z q := by
    have hxi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (R_base.lift.rayPoint ε i z) 0 :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxiA).eventually_analyticAt).mono fun ε hε => p59s7_analyticAt_slice_snd hε
    have hxj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxjA).eventually_analyticAt).mono fun ε hε => p59s7_analyticAt_slice_snd hε
    have hxi0_A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε i z 0) 0 :=
      p59s7_analyticAt_slice_fst (AnalyticAt.pi hxiA)
    have hxj0_A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) 0 :=
      p59s7_analyticAt_slice_fst (AnalyticAt.pi hxjA)
    have hdi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (d_pre ε) (R_base.lift.rayPoint ε i z 0) :=
      ((continuousAt_id.prodMk hxi0_A.continuousAt).eventually
        (hDen_pre _ hx0_i_in).1.eventually_analyticAt).mono fun ε hε => p59s7_analyticAt_slice_snd hε
    have hdj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (d_pre ε)
        (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) :=
      ((continuousAt_id.prodMk hxj0_A.continuousAt).eventually
        (hDen_pre _ hx0_j_in).1.eventually_analyticAt).mono fun ε hε => p59s7_analyticAt_slice_snd hε
    filter_upwards [hxi_ev, hxj_ev, hdi_ev, hdj_ev] with ε hxiε hxjε hdiε hdjε
    have hf_diff : ∀ y : MPt, DifferentiableAt ℂ f y := fun y =>
      (analyticAt_const.fun_mul
        (p59s7_metricPair_analyticAt (fun a => (ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).analyticAt y))).differentiableAt
    have hst_split : ∀ (m : K5Chart) (w : P9Pt),
        DifferentiableAt ℂ (R_base.lift.rayPoint ε m w) 0 → DifferentiableAt ℂ (d_pre ε) (R_base.lift.rayPoint ε m w 0) →
        ∀ r : Fin 2, finiteSourceState R_next.lift ε m w r =
          finiteSourceState K.lift ε m w r + ε ^ (N + 1) * finiteSourceState L_f ε m w r := by
      intro m w hxw hdw r; fin_cases r
      · change R_base.lift.density ε (R_base.lift.rayPoint ε m w 0) = _; rw [hCan.2.2.2.2.1]; rfl
      · change deriv (fun t => R_base.lift.density ε (R_base.lift.rayPoint ε m w t)) 0 = _
        have heq : (fun t => R_base.lift.density ε (R_base.lift.rayPoint ε m w t)) =
            fun t => d_pre ε (R_base.lift.rayPoint ε m w t) + ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w t) :=
          funext fun t => by rw [hCan.2.2.2.2.1]
        rw [heq]
        exact ((hdw.comp 0 hxw).hasDerivAt.add (((hf_diff _).comp 0 hxw).hasDerivAt.const_mul (ε ^ (N + 1)))).deriv
    have hsi := hst_split i z hxiε.differentiableAt hdiε.differentiableAt
    have hsj := hst_split j (ft4PolyTransition next.point ε i j z) hxjε.differentiableAt hdjε.differentiableAt
    have hM_eq : finiteSourceOpticalMatrix R_next.lift ε i j z = finiteSourceOpticalMatrix K.lift ε i j z := by
      unfold finiteSourceOpticalMatrix
      change !![1, 0; 0, B_next.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z =
        !![1, 0; 0, B_pre.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z
      rw [hc_eq]
    show finiteSourceState R_next.lift ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix R_next.lift ε i j z).mulVec (finiteSourceState R_next.lift ε i z)) q =
      (finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix K.lift ε i j z).mulVec (finiteSourceState K.lift ε i z)) q) +
      ε ^ (N + 1) * (finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix L_f ε i j z).mulVec (finiteSourceState L_f ε i z)) q)
    rw [hM_eq, hsj q]
    have hML_eq : finiteSourceOpticalMatrix L_f ε i j z = finiteSourceOpticalMatrix K.lift ε i j z := rfl
    rw [hML_eq]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsi 0, hsi 1]; ring
  have hMA : ∀ r s : Fin 2, AnalyticAt ℂ
      (fun ε => (!![1, 0; 0, B_pre.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z) r s) 0 := fun r s => by
    fin_cases r <;> fin_cases s
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 0)
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 1)
  have hK_defA : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) 0 := by
    have hdi2 : AnalyticAt ℂ (fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 i z v.2)) (0, 0) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 i z v.2))
        (hDen_pre _ hx0_i_in).1 (analyticAt_fst.prod (AnalyticAt.pi hxiA))
    have hdj2 : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)) (0, 0) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
        (hDen_pre _ hx0_j_in).1 (analyticAt_fst.prod (AnalyticAt.pi hxjA))
    have hsiA : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState K.lift ε i z r) 0 := fun r => by
      fin_cases r
      · exact p59s7_analyticAt_slice_fst hdi2
      · exact p59s7_analyticAt_slice_fst (hJC.2.1.2.1 hdi2)
    have hsjA : ∀ r : Fin 2, AnalyticAt ℂ
        (fun ε => finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) r) 0 := fun r => by
      fin_cases r
      · exact p59s7_analyticAt_slice_fst hdj2
      · exact p59s7_analyticAt_slice_fst (hJC.2.1.2.1 hdj2)
    exact (hsjA q).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun s _ => (hMA q s).fun_mul (hsiA s))
  have hLf_defA : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L_f ε i j z q) 0 := by
    have hfi2 : AnalyticAt ℂ (fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 i z v.2)) (0, 0) :=
      analyticAt_const.fun_mul (p59s7_metricPair_analyticAt hxiA)
    have hfj2 : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)) (0, 0) :=
      analyticAt_const.fun_mul (p59s7_metricPair_analyticAt hxjA)
    have hsiA : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState L_f ε i z r) 0 := fun r => by
      fin_cases r
      · exact p59s7_analyticAt_slice_fst hfi2
      · exact p59s7_analyticAt_slice_fst (hJC.2.1.2.1 hfi2)
    have hsjA : ∀ r : Fin 2, AnalyticAt ℂ
        (fun ε => finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) r) 0 := fun r => by
      fin_cases r
      · exact p59s7_analyticAt_slice_fst hfj2
      · exact p59s7_analyticAt_slice_fst (hJC.2.1.2.1 hfj2)
    exact (hsjA q).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun s _ => (hMA q s).fun_mul (hsiA s))
  have hLf_zero : finiteSourceOpticalDefect L_f 0 i j z q = 0 := by
    let x₀ : MPt := ft2RayBase i z; let k : MPt := ft2RayDir i z; let τ₀ : ℂ := ft2HitTime i j z
    have hnull : metricPair FixedTangent.metric k k = 0 := hJC.2.2.2.2.1 i z
    let A0 : ℂ := c_corr * metricPair FixedTangent.metric x₀ x₀
    let B0 : ℂ := 2 * c_corr * metricPair FixedTangent.metric x₀ k
    have hf_line : ∀ t : ℂ, f (x₀ + t • k) = A0 + B0 * t := fun t => by
      dsimp only [f, A0, B0]; rw [p59s7_metricPair_line x₀ k t, hnull, zero_mul, add_zero]; ring
    have hray_i_ev : (fun t => f (R_base.lift.rayPoint 0 i z t)) =ᶠ[𝓝 (0 : ℂ)] fun t => A0 + B0 * t :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun t ht => by
        dsimp only
        rw [(hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
          hGraph hCan hz_ch ht).1]
        exact hf_line t
    have hland0 : ft2RayBase j (k5Transition i j z) = x₀ + τ₀ • k := by
      have hl := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
      funext a; have hr := congrArg (residue (N + 1)) (hl a)
      rw [hTrRes, hTrRes, hCan.2.2.2.2.2.2.2.1] at hr
      have hL := (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch hτ0_in).1
      have hR := (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).1
      change R_base.lift.rayPoint 0 i z (R_base.lift.hitTime 0 i j z) a =
        R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 a at hr
      rw [hφ0, hR, hL, hτ0] at hr; simpa [ft2RayPoint, x₀, k, τ₀] using hr.symm
    have hray_j_ev : (fun t => f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) t)) =ᶠ[𝓝 (0 : ℂ)]
        fun t => A0 + B0 * (τ₀ + k5Multiplier i j z * t) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun t ht => by
        dsimp only
        rw [hφ0, (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
          hGraph hCan hw_ch ht).1]
        have hpt_eq : ft2RayPoint j (k5Transition i j z) t = x₀ + (τ₀ + k5Multiplier i j z * t) • k := by
          unfold ft2RayPoint; rw [hland0, hJC.2.2.2.2.2.1 i j z hw_k5, smul_smul, add_assoc, ← add_smul, mul_comm]
        rw [hpt_eq]; exact hf_line _
    have hF0 : R_base.lift.fundamental 0 i (R_base.lift.hitTime 0 i j z) z = !![1, τ₀; 0, 1] := by
      have h := hJC.2.2.2.2.2.2.2.2.2.2.2 { next with density := den_next } d_next
        ft14LightConstBundle R_base hGraph hCan hz_ch hτ0_in
      dsimp only [τ₀]; rw [hτ0] at h ⊢; exact h
    have hsi0 : finiteSourceState L_f 0 i z 0 = A0 := by
      show f (R_base.lift.rayPoint 0 i z 0) = A0
      simpa using hray_i_ev.self_of_nhds
    have hsi1 : finiteSourceState L_f 0 i z 1 = B0 := by
      show deriv (fun t => f (R_base.lift.rayPoint 0 i z t)) 0 = B0
      rw [hray_i_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => A0 + B0 * t) B0 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul B0).const_add A0
      exact hd.deriv
    have hsj0 : finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) 0 = A0 + B0 * τ₀ := by
      show f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0) = A0 + B0 * τ₀
      simpa using hray_j_ev.self_of_nhds
    have hsj1 : finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) 1 = k5Multiplier i j z * B0 := by
      show deriv (fun t => f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) t)) 0 = _
      rw [hray_j_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => A0 + B0 * (τ₀ + k5Multiplier i j z * t)) (B0 * k5Multiplier i j z) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℂ)).const_mul (k5Multiplier i j z)).const_add τ₀).const_mul B0).const_add A0
      rw [hd.deriv, mul_comm]
    show finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) q -
      ((!![1, 0; 0, B_pre.c 0 i j z] * R_base.lift.fundamental 0 i (R_base.lift.hitTime 0 i j z) z).mulVec
        (finiteSourceState L_f 0 i z)) q = 0
    rw [hF0, (hc_ana i j z hz).2]
    fin_cases q
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hsj0, hsi0, hsi1, mul_comm B0 τ₀]
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hsj1, hsi0, hsi1]
  have hpowA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  rw [hJC.1.2.1 (N + 1) hdef_split, hJC.1.2.2.2.2.2.1 (N + 1) hK_defA (hpowA.fun_mul hLf_defA),
    hDef_pre i j z hz q, zero_add, p59s7_jetTrunc_highest_mul N hLf_defA, hLf_zero, map_zero, mul_zero]

private theorem p59s7_fiber_pack
    [P59A7Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {δ_t r_t r_pt_t r_dir_t ρ₀_t δ_n r_n r_pt_n r_dir_n ρ₀_n : ℝ}
    {C : GenerationStage N} {R : SourceStageReadout}
    {zeroLift trial next_g : GenerationStage (N + 1)}
    {T_read : SourceStageReadout}
    {H : K5Chart → K5Chart → P9Pt → ℂ}
    {den_pre : MPt → JetAlgebra (N + 1)} {d_pre : ℂ → MPt → ℂ} {c_corr : ℂ}
    (hP : IsP59RepairPresentation P) (hp_base : p ∈ a.base)
    (hFullInv : IsFT14MoserStageInvariant P a p C R)
    (hδ_t : 0 < δ_t) (hr_t1 : 1 < r_t)
    (hδ_n : 0 < δ_n) (hδ_le : δ_n ≤ δ_t) (hr_n1 : 1 < r_n) (hr_n_le : r_n ≤ r_t) (hr_t3 : r_t < (3 : ℝ))
    (hr_pt_t_le : r_pt_t ≤ R.pointRadius) (hr_pt_n_le : r_pt_n ≤ r_pt_t)
    (hTrCh : trial.chart = (fun _ => k5Tube δ_t r_t)) (hTrOv : trial.overlap = supplementTubeOverlap δ_t r_t)
    (hNxCh : next_g.chart = (fun _ => k5Tube δ_n r_n)) (hNxOv : next_g.overlap = supplementTubeOverlap δ_n r_n)
    (hGraph_t : FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t)
    (hGraph_n : FT14LightStageGraphHyp P next_g r_pt_n r_dir_n ρ₀_n)
    (hTrCG : ∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i))
    (hNextCG : ∀ i j m, next_g.logCoeff i j m ∈ k5CubicGauge (next_g.overlap j i))
    (hDen_t_ana : ∀ x ∈ ball (0 : MPt) r_pt_t, AnalyticAt ℂ (fun q : ℂ × MPt => ft4LiftedDensity C q.1 q.2) (0, x))
    (hDen_t_flat : ∀ x ∈ ball (0 : MPt) r_pt_t, ft4LiftedDensity C 0 x = 1)
    (hRestr_t : ∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
      restriction N (trial.graph i x q) = C.graph i x q)
    (hRestr_n : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_n,
      restriction N (next_g.graph i x q) = C.graph i x q)
    (hNorm4_t : ∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
      trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hNorm4_n : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Bool,
      next_g.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hFields :
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false)) (ft4LiftedDensity C)
      ∀ m, next_g.trialSchouten m = ft3TrialSchoutenOf N g_trial m ∧
        next_g.opticalClass m = Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) ∧
        next_g.trialRecord m = trialCoefficientRecord g_trial (N + 1) (m - 2))
    (hT_can : FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift N (C.density x) }
      r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T_read)
    (hRep :
      let trial1 : GenerationStage (N + 1) :=
        { trial with
          density := fun x => jetCoeffLift N (C.density x)
          cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T_read.lift ε i z q) }
      Sec5StepRepair P a p C ⟨next_g, sec5JunkReadout, zeroLift, trial1, T_read, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hTrRead :
      let trial1 : GenerationStage (N + 1) :=
        { trial with
          density := fun x => jetCoeffLift N (C.density x)
          cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T_read.lift ε i z q) }
      Sec5StepTrialReadout C ⟨next_g, sec5JunkReadout, zeroLift, trial1, T_read, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hTrCurv :
      let trial1 : GenerationStage (N + 1) :=
        { trial with
          density := fun x => jetCoeffLift N (C.density x)
          cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T_read.lift ε i z q) }
      Sec5StepTrialCurvature ⟨next_g, sec5JunkReadout, zeroLift, trial1, T_read, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hCorrAtl :
      let trial1 : GenerationStage (N + 1) :=
        { trial with
          density := fun x => jetCoeffLift N (C.density x)
          cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T_read.lift ε i z q) }
      Sec5StepCorrectedAtlas P a p C ⟨next_g, sec5JunkReadout, zeroLift, trial1, T_read, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hH_cg : ∀ i j, H i j ∈ k5CubicGauge (next_g.overlap j i))
    (hH_pt : ∀ i j, ∀ z ∈ next_g.overlap i j, ∀ d : Fin 5,
      next_g.point i j z d - trial.point i j z d = -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N)
    (hH_sum : ∀ i j, ∀ w ∈ next_g.overlap j i,
      HasSum (fun m : ℕ => P.liftCorrection (m + 2)
        (-d5L (m + 2) (next_g.opticalClass (m + 2)) +
          d5Iota (m + 2) (((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) - next_g.trialRecord (m + 2))) i j w) (H i j w))
    (hDen_pre : FT14LightStageDensityHyp { next_g with density := den_pre } r_pt_n d_pre)
    (hFlatDen_pre : ∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1)
    (hRestrDen_pre : ∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C.density x)
    (hSchouten_pre : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next_g.graph e (false, false)) d_pre ε) x b c) = 0)
    (hDenPre0 : den_pre 0 = jetCoeffLift N (C.density 0))
    (hGradPre : ∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
      jetCoeffLift N (generationJetDerivative N C.density 0 v))
    (hc_corr : c_corr = ((if N = 0 then a.label p else 0) -
      ampTaylorCoeff (fun ε => generationEinsteinTrace
        (ft5RawOfAux (fun e => ft4GraphLift next_g.graph e (false, false)) d_pre ε) 0) (N + 1)) / 12) :
    let den_next : MPt → JetAlgebra (N + 1) := fun x =>
      den_pre x + highestGenerator N * algebraMap ℂ _ (c_corr * metricPair FixedTangent.metric x x)
    let d_next : ℂ → MPt → ℂ := fun ε x =>
      d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
    let g_next := ft5RawOfAux (fun e => ft4GraphLift next_g.graph e (false, false)) d_next
    ∃ O : Sec5StepOutput N,
      O.next.chart = next_g.chart ∧ O.next.overlap = next_g.overlap ∧
      O.next.logCoeff = next_g.logCoeff ∧ O.next.point = next_g.point ∧
      O.next.graph = next_g.graph ∧ O.next.density = den_next ∧
      O.nextReadout.pointRadius = r_pt_n ∧ O.nextReadout.directionRadius = r_dir_n ∧
      O.nextReadout.lift.rawMetric = g_next ∧ O.nextReadout.lift.density = d_next ∧
      IsFT14MoserStageInvariant P a p O.next O.nextReadout ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) O.next O.nextReadout ∧
      IsSec5Step P a p C O ∧
      IsAnalyticSourceReadout O.trial O.trialReadout ∧
      IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
      IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
      (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
      (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j) ∧
      O.zeroLift = zeroLift ∧ O.trial.graph = trial.graph ∧ O.trialReadout = T_read ∧
      HasSec5StageTrialTheorem55Hyp P O.trial O.trialReadout r_pt_t r_dir_t ρ₀_t r_t (ft4LiftedDensity C) ∧
      O.next.opticalClass = next_g.opticalClass := by
  dsimp only
  let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false)) (ft4LiftedDensity C)
  let g_pre := ft5RawOfAux (fun e => ft4GraphLift next_g.graph e (false, false)) d_pre
  let den_next : MPt → JetAlgebra (N + 1) := fun x =>
    den_pre x + highestGenerator N * algebraMap ℂ _ (c_corr * metricPair FixedTangent.metric x x)
  let d_next : ℂ → MPt → ℂ := fun ε x =>
    d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
  let g_next := ft5RawOfAux (fun e => ft4GraphLift next_g.graph e (false, false)) d_next
  let before0 : GenerationStage (N + 1) := { next_g with density := den_pre }
  let next0d : GenerationStage (N + 1) := { next_g with density := den_next }
  let trial1 : GenerationStage (N + 1) :=
    { trial with
      density := fun x => jetCoeffLift N (C.density x)
      cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T_read.lift ε i z q) }
  have hT_raw : T_read.lift.rawMetric = g_trial := hT_can.2.2.2.2.2.2.1
  have hS5_def : ∀ K_base : SourceStageReadout,
      FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre ft14LightConstBundle K_base →
      ∃ c_pre : ℂ → K5Chart → K5Chart → P9Pt → ℂ,
        (∀ i j, ∀ z ∈ next_g.overlap i j,
          AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧ c_pre 0 i j z = k5Multiplier i j z) ∧
        let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
        let K := ft14LightRebundle B_pre (ft4PolyTransition next_g.point) K_base
        ∀ i j, ∀ z ∈ next_g.overlap i j, ∀ q : Fin 2,
          jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0 := fun K_base hKb => by
    obtain ⟨hc, _, hdef⟩ := hSMult.2.2.2.2 next_g den_pre d_pre hP.1 hGraph_n hNextCG hDen_pre hSchouten_pre K_base hKb
    exact ⟨strictContactMultiplier next_g, hc, hdef⟩
  have hSch_g : ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
      d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0 := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have h1 := hTrCurv.1 m'
    have h2 := hTrCurv.2.2.2 (m' + 2) (by omega)
    rw [hT_raw, (hFields (m' + 2)).1] at h1
    rw [(hFields (m' + 2)).2.1] at h2
    exact ⟨h1, h2⟩
  have hS4_core : Sec5StepCorrectedAtlasCore P a p C
      ⟨{ next_g with
          trialSchouten := ft3TrialSchoutenOf N g_trial,
          trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
        sec5JunkReadout, zeroLift, trial, sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
    refine ⟨fun i j hij z hz => ?_, hCorrAtl.2.1, hCorrAtl.2.2.1, hCorrAtl.2.2.2.1,
      hCorrAtl.2.2.2.2.1, hCorrAtl.2.2.2.2.2⟩
    have h := hCorrAtl.1 i j hij z hz
    refine h.congr_fun fun r => ?_
    rw [(hFields (r + 2)).2.1, (hFields (r + 2)).2.2]
  have hS6 := hS6Unc.1 P 3 a hP.1 hP.2.2.2.1 p hp_base N C R hFullInv δ_t δ_n r_t r_n zeroLift trial next_g H
    r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n T_read den_pre d_pre hδ_n hδ_le hr_n1 hr_n_le
    (by norm_num; exact hr_t3) hr_pt_t_le hr_pt_n_le hTrCh hTrOv hNxCh hNxOv hRep hGraph_t hRestr_t hNorm4_t hT_can
    (by have h := hTrRead.2.2.1; rwa [hT_raw] at h) hSch_g hH_cg hH_pt
    (fun i j w hw => ((hH_sum i j w hw).congr_fun fun m => by rw [(hFields (m + 2)).2.1, (hFields (m + 2)).2.2]).tsum_eq.symm)
    hS4_core hGraph_n hRestr_n hNorm4_n hDen_pre hFlatDen_pre hRestrDen_pre hSchouten_pre hDenPre0 hGradPre hS5_def
  obtain ⟨hRic_next0, hRec_next0, hGram_next0⟩ := hS6
  have hRic_next : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (g_next ε) x b c) =
      jetTrunc (N + 1) (fun ε => (ε * a.label p) * g_next ε x b c) := by
    simpa only [d_next, g_next, hc_corr] using hRic_next0
  have hRec_next : ∀ r a₁ j : ℕ,
      jetTrunc (N + 1) (fun ε => residuePlusComp r (germPlusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
        parameter (N + 1) * algebraMap ℂ _ (residuePlusComp r (generationPlus (a.input p) r) a₁ j) ∧
      jetTrunc (N + 1) (fun ε => residueMinusComp r (germMinusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
        parameter (N + 1) * algebraMap ℂ _ (residueMinusComp r (generationMinus (a.input p) r) a₁ j) := by
    simpa only [d_next, g_next, hc_corr] using hRec_next0
  have hGram_next : ∀ a₁ b₁ : Index,
      jetTrunc (N + 1) (fun ε => g_next ε 0 a₁ b₁) = metricOver (JetAlgebra (N + 1)) a₁ b₁ := by
    simpa only [d_next, g_next, hc_corr] using hGram_next0
  -- Canonical readouts `K` (beforeConstant) and `R_next` (next)
  obtain ⟨K0, hK0⟩ := hRead.1 before0 d_pre ft14LightConstBundle hP.1 hGraph_n hDen_pre
    (p59s7_lightConstBundle_analytic before0)
  obtain ⟨hc_pre, hStrictMult_K, hK_def⟩ :=
    hSMult.2.2.2.2 next_g den_pre d_pre hP.1 hGraph_n hNextCG hDen_pre hSchouten_pre K0 hK0
  let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := strictContactMultiplier next_g }
  have hBun_pre : FT14LightBundleAnalytic next_g B_pre :=
    ⟨fun i j z hz => ⟨(hc_pre i j z hz).1, fun _ _ => analyticAt_const⟩, (p59s7_lightConstBundle_analytic next_g).2⟩
  let K : SourceStageReadout := ft14LightRebundle B_pre (ft4PolyTransition next_g.point) K0
  let before1 : GenerationStage (N + 1) :=
    { before0 with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState K.lift ε i z q) }
  have hK_reb := hTrAff1.1 before1 K0 B_pre (ft4PolyTransition next_g.point)
    hK0.2.2.2.2.2.2.2.2.2.1 hK0.2.2.2.2.2.2.2.2.2.2.1
    (fun ε i j z => by simp only [hK0.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl) hBun_pre
  have hK_raw : K.lift.rawMetric = g_pre := hK0.2.2.2.2.2.2.1
  have hDen_next : FT14LightStageDensityHyp next0d r_pt_n d_next :=
    p59s7_nextDensityHyp next_g den_pre d_pre c_corr hDen_pre
  obtain ⟨R0, hR0⟩ := hRead.1 next0d d_next ft14LightConstBundle hP.1 hGraph_n hDen_next
    (p59s7_lightConstBundle_analytic next0d)
  let K_base : SourceStageReadout := { R0 with lift := { R0.lift with density := d_pre, rawMetric := g_pre } }
  have hKb_can := p59s7_canonicalReadout_change_density next_g den_pre den_next d_pre d_next
    ft14LightConstBundle R0 hP.1 hGraph_n hDen_pre hR0
  obtain ⟨hc_pre2, _, hKb_def⟩ :=
    hSMult.2.2.2.2 next_g den_pre d_pre hP.1 hGraph_n hNextCG hDen_pre hSchouten_pre K_base hKb_can
  have hRic_R0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R0.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * a.label p) * R0.lift.rawMetric ε x b c') := fun x hx b c' => by
    rw [hR0.2.2.2.2.2.2.1]; exact hRic_next x hx b c'
  obtain ⟨B_next, hBc, -, hRn_sr, hRn_an, hRn_strictMult2, hRn_strictTr2, hRn_strictAff2⟩ :=
    hTrAffV2 (a.label p) next0d d_next R0 hP.1 hGraph_n hNextCG hDen_next hR0 hRic_R0
  have hRn_def := p59s7_defect_invariant_etaQuad next_g den_pre den_next d_pre c_corr R0
    B_pre B_next hP.1 hGraph_n hDen_pre hR0 hBc hc_pre2 hKb_def
  let R_next : SourceStageReadout := ft14LightRebundle B_next (ft4PolyTransition next_g.point) R0
  let next1 : GenerationStage (N + 1) :=
    { next0d with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
  have hDenNext0 : den_next 0 = 1 := by
    have hm0 : metricPair FixedTangent.metric 0 0 = 0 := by simp [metricPair]
    dsimp only [den_next]
    rw [hm0, mul_zero, map_zero, mul_zero, add_zero, hDenPre0, hFullInv.1.1.2.2.2.2.1, p59s7_jetCoeffLift_one]
  have hDNext0Trunc : jetTrunc (N + 1) (fun ε => R_next.lift.density ε 0) = 1 := by
    dsimp only [R_next, ft14LightRebundle]
    rw [hR0.2.2.2.2.1, ← (hDen_next 0 (mem_ball_self hGraph_n.2.2.1)).2.2]; exact hDenNext0
  have hCorrNext : IsCorrectedSourceStage (a.label p) (a.input p) next1 R_next := by
    refine ⟨hRn_sr, ⟨hRn_sr.2.2.1, hDNext0Trunc, hRn_def⟩, hRn_strictTr2.1.1, hRn_strictAff2.1.1, hDenNext0, ?_, ?_⟩
    · intro x hx b c; dsimp only [R_next, ft14LightRebundle] at hx ⊢
      rw [hR0.1] at hx; rw [hR0.2.2.2.2.2.2.1]; exact hRic_next x hx b c
    · intro r' a₁ j; dsimp only [R_next, ft14LightRebundle]
      rw [hR0.2.2.2.2.2.2.1]; exact hRec_next r' a₁ j
  have hMkNext : IsSec5ReadoutMarked (N + 1) R_next :=
    ⟨Filter.Eventually.of_forall fun q a₁ b₁ => hR0.2.2.2.2.2.2.2.2.2.2.2.1 q.1 q.2 a₁ b₁,
     fun a₁ b₁ => by dsimp only [R_next, ft14LightRebundle]; rw [hR0.2.2.2.2.2.2.1]; exact hGram_next a₁ b₁⟩
  let O0 : Sec5StepOutput N := ⟨next1, R_next, zeroLift, trial1, T_read, before1, K⟩
  have h5' : Sec5StepBeforeConstantCore C O0 :=
    ⟨hK_reb.1, fun _ _ => ⟨Subset.rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, hK_def, hDenPre0, hGradPre⟩
  have h6' : Sec5StepConstantCorrectionCore a p O0 :=
    ⟨hCorrNext, fun x => by
      show den_next x = den_pre x + highestGenerator N * algebraMap ℂ _
        (((if N = 0 then a.label p else 0) - ampTaylorCoeff (fun ε => generationEinsteinTrace (K.lift.rawMetric ε) 0) (N + 1)) /
          12 * metricPair FixedTangent.metric x x)
      rw [hK_raw, ← hc_corr], hMkNext⟩
  have hRep0 : Sec5StepRepair P a p C O0 := hRep
  have hTrRead0 : Sec5StepTrialReadout C O0 := hTrRead
  have hTrCurv0 : Sec5StepTrialCurvature O0 := hTrCurv
  have hCorrAtl0 : Sec5StepCorrectedAtlas P a p C O0 := hCorrAtl
  obtain ⟨hFullStep, hFullMk⟩ := hBase.2.2.2.2.1 hRep0 hTrRead0 hTrCurv0 hCorrAtl0 h5' h6'
  let Ofin : Sec5StepOutput N := ft3FillStoredFields C O0
  have hres_n := hJC.2.2.2.1 next_g hP.1 hGraph_n.1 hGraph_n.2.1 hGraph_n.2.2.2.1 hGraph_n.2.2.2.2.2.1
  have hFlatPtNext : ∀ i j, ∀ z ∈ Ofin.next.overlap i j,
      (fun q => residue (N + 1) (Ofin.next.point i j z q)) = k5Transition i j z := fun i j z hz => by
    rw [← hres_n.2 i j z hz]; funext q; exact (hJC.1.1 (N + 1) _).symm
  have hFlatDenNext : ∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (Ofin.next.density x) = 1 :=
    hFlatDen_pre.mono fun x hx => by
      change residue (N + 1) (den_pre x + highestGenerator N * algebraMap ℂ _ (c_corr * metricPair FixedTangent.metric x x)) = 1
      rw [map_add, map_mul, p59s7_residue_highestGenerator, zero_mul, add_zero, hx]
  have hFlatGNext : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
      residue (N + 1) (Ofin.next.graph i x q) = ft2FlatScalar i x q :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hGraph_n.2.2.1)) fun x hx i q =>
      hGraph_n.2.2.2.2.2.2.2.1 i x hx q
  have hNorm4Next : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
      Ofin.next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hGraph_n.2.2.1)) fun x hx => hNorm4_n x hx
  have hT55_hyp : HasSec5StageTrialTheorem55Hyp P Ofin.trial Ofin.trialReadout r_pt_t r_dir_t ρ₀_t r_t (ft4LiftedDensity C) := by
    refine ⟨hP.1, hGraph_t, hTrCG, ?_, hDen_t_flat, ?_, hTrRead.2.2.1, hr_t1, δ_t, hδ_t, fun i => by change k5Tube δ_t r_t ⊆ trial.chart i; rw [hTrCh]⟩
    · intro x hx
      refine ⟨hDen_t_ana x hx, by rw [hDen_t_flat x hx]; exact one_ne_zero, ?_⟩
      change jetCoeffLift N (C.density x) = jetTrunc (N + 1) (fun ε => jetLift (N + 1) (jetCoeffLift N (C.density x)) ε)
      exact (hTrLift (N + 1) _).symm
    · refine ⟨hT_can.1, hT_can.2.1, hT_can.2.2.1, hT_can.2.2.2.1, hT_can.2.2.2.2.1,
        hT_can.2.2.2.2.2.1, hT_can.2.2.2.2.2.2.1, hT_can.2.2.2.2.2.2.2.1, hT_can.2.2.2.2.2.2.2.2.1,
        ?_, ?_,
        hT_can.2.2.2.2.2.2.2.2.2.2.2.1, hT_can.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hT_can.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hT_can.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hT_can.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · have h := hT_can.2.2.2.2.2.2.2.2.2.1
        unfold IsSourceStageReadout IsRawIncidenceOpticalReadout at h ⊢
        exact h
      · have h := hT_can.2.2.2.2.2.2.2.2.2.2.1
        unfold IsAnalyticSourceReadout readoutRayBase readoutRayEvalBase at h ⊢
        exact h
  exact ⟨Ofin, rfl, rfl, rfl, rfl, rfl, rfl, hR0.1, hR0.2.1, hR0.2.2.2.2.2.2.1, hR0.2.2.2.2.1,
    ⟨hFullStep.1, hFlatPtNext, hFlatDenNext, hFlatGNext, hNorm4Next, hRn_an, hFullMk⟩,
    ⟨hCorrNext, hRn_strictMult2, hRn_strictTr2, hRn_strictAff2⟩,
    hFullStep, hT_can.2.2.2.2.2.2.2.2.2.2.1, hK_reb.2, hStrictMult_K, fun _ => rfl, fun _ _ => rfl,
    rfl, rfl, rfl, hT55_hyp, rfl⟩

/-! ## Section 5: Main family-uniform assembly (`p59s7_main` & `S_5_9_family_s5_s6_step_v1_v1`) -/

private theorem p59s7_main
    [P59A7Ctx] :
    T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1 := by
  intro k N P a V V' δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t δ_n r_n r_pt_n r_dir_n ρ₀_n
    S_prev zeroLift trial next_g T_read H hP hIn hV' hVc hV'sub hS hTr hNg
    hδ_n_le _hδ_t_le hr_n_le _hr_t_le hr_t3 hr_pt_n_le hr_pt_t_le hRestr_t hRestr_n
  dsimp only
  intro hFibAll
  have hr_pt_n : 0 < r_pt_n := hNg.2.1
  have hr_dir_n : 1 < r_dir_n := hNg.2.2.1
  have hr_pt_n_le_R : r_pt_n ≤ rPt := hr_pt_n_le.trans hr_pt_t_le
  have hr_n3 : r_n < (3 : ℝ) := hr_n_le.trans_lt hr_t3
  -- Step 1: Nested precompact opens `closure V' ⊆ V₃ ⊆ closure V₃ ⊆ V₂ ⊆ closure V₂ ⊆ V₁ ⊆ closure V₁ ⊆ V`
  obtain ⟨V₁, hV₁, hV'V₁, hV₁c, hV₁V, hFibG_ana, hFibG_flat, hFibA_ana, hJointA_ana⟩ :=
    p59s7_gMid_and_Amid_joint hP hVc hV'sub hS hNg hr_pt_n_le_R
  obtain ⟨V₂, hV₂, hV'V₂, hV₂V₁, hV₂c⟩ := hHolo.1 hVc hV₁ hV'V₁
  obtain ⟨V₃, hV₃, hV'V₃, hV₃V₂, hV₃c⟩ := hHolo.1 hVc hV₂ hV'V₂
  have hV₁_sub : V₁ ⊆ V := subset_closure.trans hV₁V
  have hV₂_sub : V₂ ⊆ V₁ := subset_closure.trans hV₂V₁
  have hV₃_sub : V₃ ⊆ V₂ := subset_closure.trans hV₃V₂
  have hV'_V₃ : V' ⊆ V₃ := subset_closure.trans hV'V₃
  have hV'_V₁ : V' ⊆ V₁ := hV'_V₃.trans (hV₃_sub.trans hV₂_sub)
  have hV'_V : V' ⊆ V := hV'_V₁.trans hV₁_sub
  obtain ⟨hdMid_ana, hdMid0⟩ := p59s7_dMid_joint_analytic hS
  -- Step 2: Fiberwise class-zero `A_poly p r` over `V₁` and canonical `Hess₀` primitive `f_canon`
  have hCls_ex : ∀ p : GenerationParam k, ∃ A_poly : (r : ℕ) → d5SymTF r,
      ∀ hp : p ∈ V₁,
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
          jetTrunc N (fun ε => generationTraceFreeSchouten
            (ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
              (ft4LiftedDensity (S_prev p).1) ε) x b c) = 0) ∧
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Index,
          AnalyticAt ℂ (fun q : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift (next_g p).graph e (false, false)) q.1 q.2 a₁ b₁) (0, x)) ∧
        (∀ x ∈ ball (0 : MPt) r_pt_n,
          trialMetricOfGraph (fun e => ft4GraphLift (next_g p).graph e (false, false)) 0 x = FixedTangent.metric) ∧
        (∀ (r : ℕ) (a₁ b₁ : Index),
          (A_poly r).1 a₁ b₁ = appendixCSpatialHomogeneous r
            (taylor (fun x => -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
              (ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
                (ft4LiftedDensity (S_prev p).1) ε) x a₁ b₁) (N + 1)) (hFibA_ana p hp a₁ b₁ 0 (mem_ball_self hr_pt_n)))) ∧
        (∀ (r : ℕ) (a₁ b₁ : Index) (x : MPt),
          MvPolynomial.eval x ((A_poly r).1 a₁ b₁) = ampTaylorCoeff (fun t : ℂ =>
            -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
              (ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
                (ft4LiftedDensity (S_prev p).1) ε) (t • x) a₁ b₁) (N + 1)) r) ∧
        ∀ r : ℕ, (Submodule.Quotient.mk (A_poly r) : D5Q (r + 2)) = 0 := by
    intro p
    by_cases hp : p ∈ V₁
    · have hpV := hV₁_sub hp
      obtain ⟨hF, hT_can, hRep, hTrRead, hTrCurv, _, hH_cg, hH_pt, hH_sum⟩ := hFibAll p hpV
      have hT_raw := hT_can.2.2.2.2.2.2.1
      have hSch : ∀ m, 2 ≤ m →
          ft3TrialSchoutenReadout N (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)) m
            (ft3TrialSchoutenOf N (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)) m) ∧
          d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)) m) : D5Q m) = 0 := by
        intro m hm; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        have h1 := hTrCurv.1 m'; have h2 := hTrCurv.2.2.2 (m' + 2) (by omega)
        rw [hT_raw, (hF (m' + 2)).1] at h1; rw [(hF (m' + 2)).2.1] at h2; exact ⟨h1, h2⟩
      obtain ⟨hMidSch0, hAuxA, hAuxF, A_poly, hAp_t, hAp_ev, hAp_cls⟩ :=
        p59s7_fiber_s5_class_zero (a := a) (p := p)
          (rec := fun m => trialCoefficientRecord (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)) (N + 1) (m - 2))
          hP (hS.2.2.2.2.2.2.2.2.1 p hpV).1.1.1.1
          hNg.1.1 hNg.1.2.1 hr_n3 hr_pt_n hr_pt_n_le
          (hr_pt_n_le_R.trans (hS.2.2.2.2.2.2.2.2.2.1 p hpV).1)
          (hNg.1.2.2.1 p hpV).2 hRep.2.2.1 (hTr.2.2.2.2.1 p hpV) (hNg.2.2.2.2.1 p hpV)
          (fun x hx i q hq => (hRestr_n p hpV x hx i q (ball_subset_ball (min_le_right _ _) hq)).trans
            (hRestr_t p hpV x (ball_subset_ball hr_pt_n_le hx) i q (ball_subset_ball (min_le_left _ _) hq)).symm)
          (hS.2.2.2.2.2.2.2.2.1 p hpV).1.2.2.1
          (fun x hx => hdMid0 p hpV x (ball_subset_ball hr_pt_n_le_R hx))
          (by have h := hTrRead.2.2.1; rwa [hT_raw] at h) hSch hH_cg hH_pt
          (fun i j w hw => (hH_sum i j w hw).congr_fun fun m => by rw [(hF (m + 2)).2.1, (hF (m + 2)).2.2])
          (hFibG_ana p hp) (hFibG_flat p hp) (hFibA_ana p hp)
      exact ⟨A_poly, fun _ => ⟨hMidSch0, hAuxA, hAuxF, hAp_t, hAp_ev, hAp_cls⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose A_poly hA_poly using hCls_ex
  let f_canon : GenerationParam k → MPt → ℂ := fun p x =>
    ∑' r : ℕ, MvPolynomial.eval x (ft13Hess0PrimitivePoly r (A_poly p r).1)
  have hf_fib : ∀ p ∈ V₁, AnalyticOnNhd ℂ (f_canon p) (ball (0 : MPt) r_pt_n) ∧ f_canon p 0 = 0 ∧
      fderiv ℂ (f_canon p) 0 = 0 ∧ ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
        ft13AnalyticHess0 (f_canon p) x b c = -ampTaylorCoeff (fun ε => generationTraceFreeSchouten
          (ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false))
            (ft4LiftedDensity (S_prev p).1) ε) x b c) (N + 1) := fun p hp =>
    p59s7_f_canon_fiber_props hr_pt_n (hFibA_ana p hp) (hA_poly p hp).2.2.2.1
      (hA_poly p hp).2.2.2.2.1 (hA_poly p hp).2.2.2.2.2
  have hf_joint : AnalyticOnNhd ℂ (fun v : GenerationParam k × MPt => f_canon v.1 v.2)
      (V₂ ×ˢ ball (0 : MPt) (r_pt_n / 2)) :=
    p59s7_f_canon_joint_analytic hV₁ hV₂ hV₂c hV₂V₁ hr_pt_n hJointA_ana
      (fun p hp r a₁ b₁ => (hA_poly p hp).2.2.2.1 r a₁ b₁)
      (fun p hp => (hA_poly p hp).2.2.2.2.1)
  -- Step 3: Joint analyticity of `d_pre`, `g_pre`, holomorphic `c_corr`, and joint analyticity of `d_next`, `g_next`
  let d_pre : GenerationParam k → ℂ → MPt → ℂ := fun p ε x =>
    ft4LiftedDensity (S_prev p).1 ε x + ε ^ (N + 1) * f_canon p x
  let den_pre : GenerationParam k → MPt → JetAlgebra (N + 1) := fun p x =>
    jetCoeffLift N ((S_prev p).1.density x) + highestGenerator N * algebraMap ℂ _ (f_canon p x)
  let g_pre : GenerationParam k → ℂ → MetricField := fun p =>
    ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false)) (d_pre p)
  have hdPre_ana : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt => d_pre v.1 v.2.1 v.2.2)
      (V₂ ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) (r_pt_n / 2))) := by
    intro v hv
    have h1 := hdMid_ana v ⟨hV₁_sub (hV₂_sub hv.1), hv.2.1, ball_subset_ball ((half_lt_self hr_pt_n).le.trans hr_pt_n_le_R) hv.2.2⟩
    have h2 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt => u.2.1 ^ (N + 1) * f_canon u.1 u.2.2) v :=
      ((analyticAt_fst.comp analyticAt_snd).pow (N + 1)).fun_mul
        (AnalyticAt.comp (g := fun w : GenerationParam k × MPt => f_canon w.1 w.2)
          (f := fun u : GenerationParam k × ℂ × MPt => (u.1, u.2.2))
          (hf_joint (v.1, v.2.2) ⟨hv.1, hv.2.2⟩)
          (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)))
    exact h1.fun_add h2
  have hdPre0 : ∀ p ∈ V₂, ∀ x ∈ ball (0 : MPt) (r_pt_n / 2), d_pre p 0 x = 1 := fun p hp x hx => by
    simp [d_pre, zero_pow (Nat.succ_ne_zero N),
      hdMid0 p (hV₁_sub (hV₂_sub hp)) x (ball_subset_ball ((half_lt_self hr_pt_n).le.trans hr_pt_n_le_R) hx)]
  have hflat_n2 : ∀ p ∈ V₂, ∀ x ∈ ball (0 : MPt) (r_pt_n / 2), ∀ q : K5Dir,
      residue (N + 1) ((next_g p).graph (false, false) x q) = ft2FlatScalar (false, false) x q :=
    fun p hp x hx q => (hNg.2.2.2.2.1 p (hV₁_sub (hV₂_sub hp))).2.2.2.2.2.2.2.1 (false, false) x
      (ball_subset_ball (half_lt_self hr_pt_n).le hx) q
  obtain ⟨η₃, hη₃_pos, _, hdet_pre, hgPre_ana⟩ := hHolo.2.2.2.2.2.2.2 hV₂ hV₃ hV₃c hV₃V₂
    (by linarith : 0 < r_pt_n / 4) (by linarith : r_pt_n / 4 < r_pt_n / 2) hr_dir_n one_pos
    (fun l hl => (hNg.2.2.2.2.2.2 (false, false) l hl).mono
      (Set.prod_mono (hV₂_sub.trans hV₁_sub) (Set.prod_mono (ball_subset_ball (half_lt_self hr_pt_n).le) Subset.rfl)))
    hflat_n2 hdPre_ana hdPre0
  let c_corr : GenerationParam k → ℂ := fun p =>
    ((if N = 0 then a.label p else 0) - ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre p ε) 0) (N + 1)) / 12
  have hcCorr_ana : AnalyticOnNhd ℂ c_corr V₃ := by
    have htr_ana : AnalyticOnNhd ℂ (fun w : ℂ × GenerationParam k => generationEinsteinTrace (g_pre w.2 w.1) 0)
        (ball (0 : ℂ) η₃ ×ˢ V₃) := by
      intro w hw
      let g_fam : (GenerationParam k × ℂ) → MetricField := fun q => g_pre q.1 q.2
      have hreg : ∀ a₁ b₁, AnalyticAt ℂ (fun y : (GenerationParam k × ℂ) × MPt => g_fam y.1 y.2 a₁ b₁) ((w.2, w.1), 0) :=
        fun a₁ b₁ => AnalyticAt.comp
          (g := fun v : GenerationParam k × ℂ × MPt => g_pre v.1 v.2.1 v.2.2 a₁ b₁)
          (f := fun y : (GenerationParam k × ℂ) × MPt => (y.1.1, y.1.2, y.2))
          (hgPre_ana a₁ b₁ (w.2, w.1, 0) ⟨hw.2, hw.1, mem_ball_self (by linarith)⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
      have hdet : (g_fam (w.2, w.1) 0).det ≠ 0 := by
        obtain ⟨hd_ne, _, hB_ne⟩ := hdet_pre w.2 hw.2 w.1 hw.1 0 (mem_ball_self (by linarith))
        unfold g_fam g_pre ft5RawOfAux trialMetricOfGraph
        rw [Matrix.det_smul, Matrix.det_nonsing_inv]
        refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd_ne))) ?_
        rw [Ring.inverse_eq_inv']; exact inv_ne_zero hB_ne
      exact AnalyticAt.comp
        (g := fun y : (GenerationParam k × ℂ) × MPt => generationEinsteinTrace (g_fam y.1) y.2)
        (f := fun u : ℂ × GenerationParam k => ((u.2, u.1), (0 : MPt)))
        (p59s7_trace_joint g_fam ((w.2, w.1), 0) hreg hdet)
        ((analyticAt_snd.prod analyticAt_fst).prod analyticAt_const)
    have htr_c : DifferentiableOn ℂ (fun p => ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre p ε) 0) (N + 1)) V₃ :=
      ((hAmpD (GenerationParam k) V₃ η₃ (fun w : ℂ × GenerationParam k => generationEinsteinTrace (g_pre w.2 w.1) 0)
        hV₃ hη₃_pos htr_ana).1 (N + 1)).differentiableOn
    have hlab : DifferentiableOn ℂ (fun p => if N = 0 then a.label p else (0 : ℂ)) V₃ := by
      split_ifs
      · exact (p59s7_label_diff hIn).mono ((hV₃_sub.trans (hV₂_sub.trans hV₁_sub)).trans hS.2.1)
      · exact differentiableOn_const 0
    have hc_diff : DifferentiableOn ℂ c_corr V₃ :=
      ((hlab.fun_sub htr_c).fun_mul (differentiableOn_const ((12 : ℂ)⁻¹))).congr fun p _ => by
        dsimp only [c_corr]; rw [div_eq_mul_inv]
    exact hOsg _ V₃ c_corr hV₃ hc_diff
  let d_next : GenerationParam k → ℂ → MPt → ℂ := fun p ε x =>
    d_pre p ε x + ε ^ (N + 1) * (c_corr p * metricPair FixedTangent.metric x x)
  let den_next : GenerationParam k → MPt → JetAlgebra (N + 1) := fun p x =>
    den_pre p x + highestGenerator N * algebraMap ℂ _ (c_corr p * metricPair FixedTangent.metric x x)
  have hdNext_ana : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt => d_next v.1 v.2.1 v.2.2)
      (V₃ ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) (r_pt_n / 2))) := by
    intro v hv
    have h1 := hdPre_ana v ⟨hV₃_sub hv.1, hv.2.1, hv.2.2⟩
    have hmp : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt => metricPair FixedTangent.metric u.2.2 u.2.2) v :=
      p59s7_metricPair_analyticAt fun a₁ =>
        AnalyticAt.comp (g := fun y : MPt => y a₁) (f := fun u : GenerationParam k × ℂ × MPt => u.2.2)
          ((ContinuousLinearMap.proj a₁ : MPt →L[ℂ] ℂ).analyticAt v.2.2) (analyticAt_snd.comp analyticAt_snd)
    have h2 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
        u.2.1 ^ (N + 1) * (c_corr u.1 * metricPair FixedTangent.metric u.2.2 u.2.2)) v :=
      ((analyticAt_fst.comp analyticAt_snd).pow (N + 1)).fun_mul
        ((AnalyticAt.comp (g := c_corr) (f := Prod.fst) (hcCorr_ana v.1 hv.1) analyticAt_fst).fun_mul hmp)
    exact h1.fun_add h2
  have hdNext0 : ∀ p ∈ V₃, ∀ x ∈ ball (0 : MPt) (r_pt_n / 2), d_next p 0 x = 1 := fun p hp x hx => by
    simp [d_next, zero_pow (Nat.succ_ne_zero N), hdPre0 p (hV₃_sub hp) x hx]
  obtain ⟨η_out, hη_out_pos, hη_out_le, _, hgNext_ana⟩ := hHolo.2.2.2.2.2.2.2 hV₃ hV' hVc hV'V₃
    (by linarith : 0 < r_pt_n / 4) (by linarith : r_pt_n / 4 < r_pt_n / 2) hr_dir_n one_pos
    (fun l hl => (hNg.2.2.2.2.2.2 (false, false) l hl).mono
      (Set.prod_mono (hV₃_sub.trans (hV₂_sub.trans hV₁_sub)) (Set.prod_mono (ball_subset_ball (half_lt_self hr_pt_n).le) Subset.rfl)))
    (fun p hp x hx q => hflat_n2 p (hV₃_sub hp) x hx q) hdNext_ana hdNext0
  -- Step 4: Fiberwise V2 strict S-5/S-6 step output on `V'`
  have hO_ex : ∀ p : GenerationParam k, ∃ O : Sec5StepOutput N,
      ∀ hp : p ∈ V',
        O.next.chart = (next_g p).chart ∧ O.next.overlap = (next_g p).overlap ∧
        O.next.logCoeff = (next_g p).logCoeff ∧ O.next.point = (next_g p).point ∧
        O.next.graph = (next_g p).graph ∧ O.next.density = den_next p ∧
        O.nextReadout.pointRadius = r_pt_n ∧ O.nextReadout.directionRadius = r_dir_n ∧
        O.nextReadout.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift (next_g p).graph e (false, false)) (d_next p) ∧
        O.nextReadout.lift.density = d_next p ∧
        IsFT14MoserStageInvariant P a p O.next O.nextReadout ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) O.next O.nextReadout ∧
        IsSec5Step P a p (S_prev p).1 O ∧
        IsAnalyticSourceReadout O.trial O.trialReadout ∧
        IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
        IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
        (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
        (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j) ∧
        O.zeroLift = zeroLift p ∧ O.trial.graph = (trial p).graph ∧ O.trialReadout = T_read p ∧
        HasSec5StageTrialTheorem55Hyp P O.trial O.trialReadout r_pt_t r_dir_t ρ₀_t r_t (ft4LiftedDensity (S_prev p).1) ∧
        O.next.opticalClass = (next_g p).opticalClass := by
    intro p
    by_cases hp : p ∈ V'
    · have hp1 : p ∈ V₁ := hV'_V₁ hp; have hpV : p ∈ V := hV'_V hp
      obtain ⟨hF, hT_can, hRep, hTrRead, hTrCurv, hCorrAtl, hH_cg, hH_pt, hH_sum⟩ := hFibAll p hpV
      obtain ⟨hDen_pre, hFlatDen_pre, hRestrDen_pre, hSchouten_pre, hDenPre0, hGradPre⟩ :=
        p59s7_preDensity_props (S_prev p).1 (S_prev p).2 (next_g p) hr_pt_n
          (hS.2.2.2.2.2.2.2.2.1 p hpV).1.1.1.1 (hr_pt_n_le_R.trans (hS.2.2.2.2.2.2.2.2.2.1 p hpV).1)
          (hS.2.2.2.2.2.2.2.2.1 p hpV).1.2.2.1 (fun x hx => hdMid0 p hpV x (ball_subset_ball hr_pt_n_le_R hx))
          (hFibG_ana p hp1) (hFibG_flat p hp1) (hA_poly p hp1).1 (hA_poly p hp1).2.1 (hA_poly p hp1).2.2.1
          (hf_fib p hp1).1 (hf_fib p hp1).2.1 (hf_fib p hp1).2.2.1 (hf_fib p hp1).2.2.2
      obtain ⟨O, hO⟩ := p59s7_fiber_pack hP (hS.2.1 hpV) (hS.2.2.2.2.2.2.2.2.1 p hpV).1
        hTr.1.1 hTr.1.2.1
        hNg.1.1 hδ_n_le hNg.1.2.1 hr_n_le hr_t3
        (hr_pt_t_le.trans (hS.2.2.2.2.2.2.2.2.2.1 p hpV).1) hr_pt_n_le
        (hTr.1.2.2.1 p hpV).1 (hTr.1.2.2.1 p hpV).2 (hNg.1.2.2.1 p hpV).1 (hNg.1.2.2.1 p hpV).2
        (hTr.2.2.2.2.1 p hpV) (hNg.2.2.2.2.1 p hpV)
        (hTr.1.2.2.2.2.2.1 p hpV) (hNg.1.2.2.2.2.2.1 p hpV)
        (fun x hx => (hdMid_ana (p, 0, x) ⟨hpV, mem_ball_self one_pos, ball_subset_ball hr_pt_t_le hx⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl)
        (fun x hx => hdMid0 p hpV x (ball_subset_ball hr_pt_t_le hx))
        (hRestr_t p hpV) (hRestr_n p hpV) (hTr.2.2.2.2.2.1 p hpV) (hNg.2.2.2.2.2.1 p hpV)
        hF hT_can hRep hTrRead hTrCurv hCorrAtl hH_cg hH_pt hH_sum
        hDen_pre hFlatDen_pre hRestrDen_pre hSchouten_pre hDenPre0 hGradPre rfl
      exact ⟨O, fun _ => hO⟩
    · exact ⟨sec5JunkOutput N, fun h => absurd h hp⟩
  choose O hO using hO_ex
  -- Step 5: Assemble `IsFamilyUniformStageData` at order `N + 1` on `V'` with `rPt_out = r_pt_n / 4` and `η_out`
  have hrPt_out : 0 < r_pt_n / 4 := by linarith
  have hrPt_out_le : r_pt_n / 4 ≤ r_pt_n := by linarith
  have hDenDiff_out : ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt => jetCoeff (N + 1) ((O v.1).next.density v.2) l)
      (V' ×ˢ ball (0 : MPt) (r_pt_n / 4)) := by
    intro l hl
    have heq : ∀ v ∈ V' ×ˢ ball (0 : MPt) (r_pt_n / 4),
        jetCoeff (N + 1) ((O v.1).next.density v.2) l =
          jetCoeff N ((S_prev v.1).1.density v.2) l +
            if l = N + 1 then f_canon v.1 v.2 + c_corr v.1 * metricPair FixedTangent.metric v.2 v.2 else 0 := by
      intro v hv
      rw [(hO v.1 hv.1).2.2.2.2.2.1]
      dsimp only [den_next, den_pre]
      rw [(hJBasic (N + 1)).1, (hJBasic (N + 1)).1, (hJLift N).2.1, p59s7_jetCoeff_highest_mul,
        p59s7_jetCoeff_highest_mul]
      split_ifs <;> ring
    have hprev_d : DifferentiableOn ℂ (fun v : GenerationParam k × MPt => jetCoeff N ((S_prev v.1).1.density v.2) l)
        (V' ×ˢ ball (0 : MPt) (r_pt_n / 4)) := by
      by_cases hlN : l ≤ N
      · exact (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hlN).mono
          (Set.prod_mono hV'_V (ball_subset_ball (hrPt_out_le.trans hr_pt_n_le_R)))
      · have hgt : N < l := by omega
        have h0 : (fun v : GenerationParam k × MPt => jetCoeff N ((S_prev v.1).1.density v.2) l) = fun _ => 0 :=
          funext fun v => (hJBasic N).2.2.1 _ l hgt
        rw [h0]; exact differentiableOn_const 0
    have htop_d : DifferentiableOn ℂ (fun v : GenerationParam k × MPt =>
        if l = N + 1 then f_canon v.1 v.2 + c_corr v.1 * metricPair FixedTangent.metric v.2 v.2 else 0)
        (V' ×ˢ ball (0 : MPt) (r_pt_n / 4)) := by
      split_ifs
      · have hf' : DifferentiableOn ℂ (fun v : GenerationParam k × MPt => f_canon v.1 v.2)
            (V' ×ˢ ball (0 : MPt) (r_pt_n / 4)) :=
          hf_joint.differentiableOn.mono (Set.prod_mono (hV'_V₃.trans hV₃_sub) (ball_subset_ball (by linarith)))
        have hc' : DifferentiableOn ℂ (fun v : GenerationParam k × MPt => c_corr v.1)
            (V' ×ˢ ball (0 : MPt) (r_pt_n / 4)) :=
          (hcCorr_ana.differentiableOn.mono hV'_V₃).comp differentiableOn_fst fun _ hv => hv.1
        have hmp' : DifferentiableOn ℂ (fun v : GenerationParam k × MPt => metricPair FixedTangent.metric v.2 v.2)
            (V' ×ˢ ball (0 : MPt) (r_pt_n / 4)) :=
          fun v _ => (p59s7_metricPair_analyticAt fun a₁ =>
            p59s7_analyticAt_comp_snd ((ContinuousLinearMap.proj a₁ : MPt →L[ℂ] ℂ).analyticAt v.2)).differentiableAt.differentiableWithinAt
        exact hf'.fun_add (hc'.fun_mul hmp')
      · exact differentiableOn_const 0
    exact (hprev_d.fun_add htop_d).congr heq
  refine ⟨O, r_pt_n / 4, η_out, hrPt_out, hrPt_out_le, hη_out_pos, ?_,
    fun p hp => ⟨(hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.1, (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hO p hp).2.2.2.2.1, (hO p hp).2.2.2.2.2.2.1, (hO p hp).2.2.2.2.2.2.2.1,
      (fun x hx => by
        rw [(hO p hp).2.2.2.2.2.1]; dsimp only [den_next, den_pre]
        rw [map_add, map_add, map_mul, map_mul, p59s7_residue_jetCoeffLift, p59s7_residue_highestGenerator,
          zero_mul, zero_mul, add_zero, add_zero]
        exact (hS.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hV'_V hp) x (ball_subset_ball hr_pt_n_le_R hx)).1),
      (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hO p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (fun x hx i q hq => by
        rw [(hO p hp).2.2.2.2.1]
        rw [(hO p hp).2.2.2.2.2.2.1] at hx
        rw [(hO p hp).2.2.2.2.2.2.2.1] at hq
        exact hRestr_n p (hV'_V hp) x hx i q hq),
      (fun x => by
        rw [(hO p hp).2.2.2.2.2.1]
        dsimp only [den_next, den_pre]
        simp only [map_add, map_mul, restriction_highestGenerator, zero_mul, add_zero, (hJLift N).1])⟩⟩
  refine ⟨hV', hV'_V.trans hS.2.1, hNg.1.1, hNg.1.2.1, hr_n3, hrPt_out, hr_dir_n, hη_out_pos,
    fun p hp => ⟨(hO p hp).2.2.2.2.2.2.2.2.2.2.1, (hO p hp).2.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun p hp => ⟨by rw [(hO p hp).2.2.2.2.2.2.1]; exact hrPt_out_le,
      by rw [(hO p hp).2.2.2.2.2.2.2.1]⟩,
    fun p hp => ⟨fun i => by rw [(hO p hp).1, (hNg.1.2.2.1 p (hV'_V hp)).1],
      fun i j => by rw [(hO p hp).2.1, (hNg.1.2.2.1 p (hV'_V hp)).2]⟩,
    fun _ p hp => ⟨by rw [(hO p hp).1, (hNg.1.2.2.1 p (hV'_V hp)).1],
      by rw [(hO p hp).2.1, (hNg.1.2.2.1 p (hV'_V hp)).2]⟩,
    fun p hp x hx => ⟨?_, ?_⟩,
    fun p hp x hx i q => by
      rw [(hO p hp).2.2.2.2.1]
      exact (hNg.2.2.2.2.1 p (hV'_V hp)).2.2.2.2.2.2.2.1 i x (ball_subset_ball hrPt_out_le hx) q,
    fun p hp x hx a₁ b₁ => by
      rw [(hO p hp).2.2.2.2.1]
      exact hNg.2.2.2.2.2.1 p (hV'_V hp) x (ball_subset_ball hrPt_out_le hx) a₁ b₁,
    fun i j m hm => ((hNg.1.2.2.2.2.2.2.2.1 i j m hm).mono (Set.prod_mono hV'_V Subset.rfl)).congr fun v hv => by
      rw [(hO v.1 hv.1).2.2.1],
    fun i j q l hl => ((hNg.1.2.2.2.2.2.2.2.2 i j q l hl).mono (Set.prod_mono hV'_V Subset.rfl)).congr fun v hv => by
      rw [(hO v.1 hv.1).2.2.2.1],
    fun i l hl => ((hNg.2.2.2.2.2.2 i l hl).mono
      (Set.prod_mono hV'_V (Set.prod_mono (ball_subset_ball hrPt_out_le) Subset.rfl))).congr fun v hv => by
      rw [(hO v.1 hv.1).2.2.2.2.1],
    hDenDiff_out, ?_, ?_⟩
  · rw [(hO p hp).2.2.2.2.2.1]; dsimp only [den_next, den_pre]
    rw [map_add, map_add, map_mul, map_mul, p59s7_residue_jetCoeffLift, p59s7_residue_highestGenerator,
      zero_mul, zero_mul, add_zero, add_zero]
    exact (hS.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hV'_V hp) x (ball_subset_ball (hrPt_out_le.trans hr_pt_n_le_R) hx)).1
  · rw [(hO p hp).2.2.2.2.2.2.2.2.2.1]
    exact hdNext0 p (hV'_V₃ hp) x (ball_subset_ball (by linarith) hx)
  · intro a₁ b₁ v hv
    refine (hgNext_ana a₁ b₁ v hv).congr ?_
    filter_upwards [(hV'.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with u hu
    rw [(hO u.1 hu.1).2.2.2.2.2.2.2.2.1]
  · intro v hv
    have hsub : V' ×ˢ (ball (0 : ℂ) η_out ×ˢ ball (0 : MPt) (r_pt_n / 4)) ⊆
        V₃ ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) (r_pt_n / 2)) :=
      Set.prod_mono hV'_V₃ (Set.prod_mono (ball_subset_ball hη_out_le) (ball_subset_ball (by linarith)))
    refine (hdNext_ana v (hsub hv)).congr ?_
    filter_upwards [(hV'.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with u hu
    rw [(hO u.1 hu.1).2.2.2.2.2.2.2.2.2.1]

@[expose] public section

theorem S_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1_v1
    (h_traff2 : T_5_4_strict_step_tractor_affine_v2)
    (h_smult : T_5_7_strict_contact_multiplier_v1)
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_hprim : T_5_ft13_hessian_primitive_v1)
    (h_lcurv : T_5_ft13_linearized_curvature_v1)
    (h_base : T_5_ft14_base_stage_v1)
    (h_read : T_5_ft14_light_stage_readout_v1)
    (h_jc : T_5_ft14_step_jet_calculus_v1)
    (h_s5den : T_5_ft14_step_s5_density_v1)
    (h_s6unc : T_5_ft14_step_s6_unconditional_v1)
    (h_traff1 : T_5_ft14_step_tractor_affine_v1)
    (h_nineden : T_5_ft5_nine_density_v1)
    (h_jbasic : T_5_jet_coeff_basic)
    (h_jlift : T_5_jet_lift)
    (h_pderiv : T_5_poly_pderiv_hom)
    (h_symex : T_5_symbol_exact_sequence)
    (h_tcb : T_6_3_taylor_coeff_bound)
    (h_ampd : T_6_amp_coeff_spatial_deriv)
    (h_jtrunc : T_6_jet_coeff_trunc_formula)
    (h_trlift : T_6_jet_trunc_lift)
    (h_trres : T_6_jet_trunc_residue)
    (h_trtr : T_6_jet_trunc_truncate)
    (h_sprev : T_c_1_spatial_radial_eval)
    (h_osg : T_holo_osgood)
    (h_serd : T_holo_series_differentiable) :
    T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1 := by
  have : P59A7Ctx := ⟨h_holo, h_traff2, h_smult, h_hprim, h_lcurv, h_base, h_read, h_jc, h_s5den, h_s6unc, h_traff1, h_nineden, h_jbasic, h_jlift, h_pderiv, h_symex, h_tcb, h_ampd, h_jtrunc, h_trlift, h_trres, h_trtr, h_sprev, h_osg, h_serd⟩
  exact @p59s7_main _

end

end ProjectiveTwistorEinsteinGerms.Cards

end
