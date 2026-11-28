module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open Metric Matrix Set Filter
open scoped Topology BigOperators

private class FT13LinCurvCtx : Prop where
  u1 : T_5_jet_coeff_basic
  u2 : T_6_amp_coeff_spatial_deriv
  u3 : T_6_jet_coeff_trunc_formula
  u4 : T_6_jet_trunc_lift
  u5 : T_6_jet_trunc_ring_hom

private abbrev C_5_jet_coeff_basic [h : FT13LinCurvCtx] : T_5_jet_coeff_basic := h.u1
private abbrev C_6_amp_coeff_spatial_deriv [h : FT13LinCurvCtx] : T_6_amp_coeff_spatial_deriv := h.u2
private abbrev C_6_jet_coeff_trunc_formula [h : FT13LinCurvCtx] : T_6_jet_coeff_trunc_formula := h.u3
private abbrev C_6_jet_trunc_lift [h : FT13LinCurvCtx] : T_6_jet_trunc_lift := h.u4
private abbrev C_6_jet_trunc_ring_hom [h : FT13LinCurvCtx] : T_6_jet_trunc_ring_hom := h.u5

/-! ## Part 0: Private polynomial symbol identities (inlined from Weyl-Killing algebra) -/

private theorem lc_trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, FixedTangent.metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

private theorem lc_ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, FixedTangent.metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

private theorem lc_lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, FixedTangent.metricInverse a c • MvPolynomial.pderiv a (MvPolynomial.pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [lc_trace_apply]
  rfl

private theorem lc_delta (c b : Index) :
    ∑ a, FixedTangent.metricInverse a c * FixedTangent.metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun FixedTangent.metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_symmetric a c]

private theorem lc_deltaR (a b : Index) :
    ∑ d, FixedTangent.metricInverse a d * FixedTangent.metric b d = if a = b then 1 else 0 := by
  rw [← lc_delta a b]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_symmetric a d,
    FixedTangent.metric_symmetric b d]

private theorem lc_contract1 (F : Index → D5Poly) (b : Index) :
    ∑ a, ∑ d, FixedTangent.metricInverse a d • (FixedTangent.metric b d • F a) = F b := by
  simp_rw [smul_smul, ← Finset.sum_smul, lc_deltaR]
  simp

private theorem lc_contract2 (F : Index → D5Poly) (c : Index) :
    ∑ a, ∑ d, FixedTangent.metricInverse a d • (FixedTangent.metric a c • F d) = F c := by
  simp_rw [smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, lc_delta]
  simp

private theorem lc_contract3 (x : D5Poly) :
    ∑ a, ∑ d, FixedTangent.metricInverse a d • (FixedTangent.metric a d • x) = (4 : ℂ) • x := by
  simp_rw [smul_smul, ← Finset.sum_smul, lc_deltaR]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ]
  norm_num

private theorem lc_trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [lc_trace_apply]
  exact lc_contract3 p

private theorem lc_ricci_eta (g : D5Poly) :
    d5LinRicci (d5EtaMul g) = -(d5Hess g) - (1 / 2 : ℂ) • d5EtaMul (d5Lap g) := by
  funext b c
  rw [lc_ricci_apply]
  show _ = -(MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) -
    (1 / 2 : ℂ) • (FixedTangent.metric b c • d5Lap g)
  have hR : ∀ a d, FixedTangent.metricInverse a d • d5LinRiemann (d5EtaMul g) a b c d =
      (1 / 2 : ℂ) •
        (FixedTangent.metricInverse a d • (FixedTangent.metric b d • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) +
          FixedTangent.metricInverse a d • (FixedTangent.metric a c • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) -
          FixedTangent.metricInverse a d • (FixedTangent.metric b c • MvPolynomial.pderiv a (MvPolynomial.pderiv d g)) -
          FixedTangent.metricInverse a d • (FixedTangent.metric a d • MvPolynomial.pderiv b (MvPolynomial.pderiv c g))) := by
    intro a d
    show FixedTangent.metricInverse a d • ((1 / 2 : ℂ) •
      (MvPolynomial.pderiv a (MvPolynomial.pderiv c (FixedTangent.metric b d • g)) +
        MvPolynomial.pderiv b (MvPolynomial.pderiv d (FixedTangent.metric a c • g)) -
        MvPolynomial.pderiv a (MvPolynomial.pderiv d (FixedTangent.metric b c • g)) -
        MvPolynomial.pderiv b (MvPolynomial.pderiv c (FixedTangent.metric a d • g)))) = _
    simp only [Derivation.map_smul]
    rw [smul_comm (FixedTangent.metricInverse a d) (1 / 2 : ℂ)]
    simp only [smul_add, smul_sub]
  have e3 : ∑ a, ∑ d, FixedTangent.metricInverse a d •
      (FixedTangent.metric b c • MvPolynomial.pderiv a (MvPolynomial.pderiv d g)) =
        FixedTangent.metric b c • d5Lap g := by
    rw [lc_lap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _
  simp_rw [hR, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ d, FixedTangent.metricInverse a d •
      (FixedTangent.metric b d • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) =
        MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    lc_contract1 (fun a => MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) b
  have e2 : ∑ a, ∑ d, FixedTangent.metricInverse a d •
      (FixedTangent.metric a c • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) =
        MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    lc_contract2 (fun d => MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) c
  have e4 : ∑ a, ∑ d, FixedTangent.metricInverse a d •
      (FixedTangent.metric a d • MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) =
        (4 : ℂ) • MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    lc_contract3 _
  rw [e1, e2, e3, e4]
  module

private theorem lc_schouten_eta (g : D5Poly) :
    d5Schouten (d5EtaMul g) = (-(1 / 2) : ℂ) • d5Hess g := by
  show (1 / 2 : ℂ) • (d5LinRicci (d5EtaMul g) -
    (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci (d5EtaMul g)))) = (-(1 / 2) : ℂ) • d5Hess g
  have htr : d5Trace (d5Hess g) = d5Lap g := rfl
  rw [lc_ricci_eta]
  simp only [map_sub, map_neg, map_smul, htr, lc_trace_eta]
  module

private theorem lc_weyl_eta (g : D5Poly) : d5LinWeyl (d5EtaMul g) = 0 := by
  show d5LinRiemann (d5EtaMul g) - d5KN (d5Schouten (d5EtaMul g)) = 0
  rw [lc_schouten_eta]
  funext a b c d
  show (1 / 2 : ℂ) •
      (MvPolynomial.pderiv a (MvPolynomial.pderiv c (FixedTangent.metric b d • g)) +
        MvPolynomial.pderiv b (MvPolynomial.pderiv d (FixedTangent.metric a c • g)) -
        MvPolynomial.pderiv a (MvPolynomial.pderiv d (FixedTangent.metric b c • g)) -
        MvPolynomial.pderiv b (MvPolynomial.pderiv c (FixedTangent.metric a d • g))) -
      (FixedTangent.metric a d • ((-(1 / 2) : ℂ) • MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) -
        FixedTangent.metric b d • ((-(1 / 2) : ℂ) • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) -
        FixedTangent.metric a c • ((-(1 / 2) : ℂ) • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) +
        FixedTangent.metric b c • ((-(1 / 2) : ℂ) • MvPolynomial.pderiv a (MvPolynomial.pderiv d g))) = 0
  simp only [Derivation.map_smul]
  module

/-! ## Part 1: Amplitude Taylor & JetAlgebra calculus -/

private theorem lc_jetTrunc_eq_iff [FT13LinCurvCtx] (M : ℕ) (f g : ℂ → ℂ) :
    jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k := by
  constructor
  · intro h k hk
    have hc := congrArg (fun a => jetCoeff M a k) h
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hc
    simpa only [hk, ↓reduceIte] using hc
  · intro h
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
    simpa only [hk, ↓reduceIte] using h k hk

private theorem lc_jetTrunc_zero_iff [FT13LinCurvCtx] (M : ℕ) (f : ℂ → ℂ) :
    jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0 := by
  have h0 : (0 : JetAlgebra M) = jetTrunc M (fun _ => (0 : ℂ)) := by
    rw [(C_6_jet_trunc_ring_hom M (fun _ => 0) (fun _ => 0)
      analyticAt_const analyticAt_const).2.2 0, map_zero]
  rw [h0, lc_jetTrunc_eq_iff]
  constructor
  · intro h k hk
    have hzk := h k hk
    have h0k : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
      have hc := C_6_jet_coeff_trunc_formula M (fun _ : ℂ => (0 : ℂ)) k
      rw [← h0, show (0 : JetAlgebra M) = algebraMap ℂ (JetAlgebra M) 0 from (map_zero _).symm,
        (C_5_jet_coeff_basic M).2.2.2.1 0 k] at hc
      simp only [hk, ↓reduceIte, ite_self] at hc
      exact hc.symm
    exact hzk.trans h0k
  · intro h k hk
    have h0k : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
      have hc := C_6_jet_coeff_trunc_formula M (fun _ : ℂ => (0 : ℂ)) k
      rw [← h0, show (0 : JetAlgebra M) = algebraMap ℂ (JetAlgebra M) 0 from (map_zero _).symm,
        (C_5_jet_coeff_basic M).2.2.2.1 0 k] at hc
      simp only [hk, ↓reduceIte, ite_self] at hc
      exact hc.symm
    exact (h k hk).trans h0k.symm

private theorem lc_ampTaylorCoeff_zero_fun [FT13LinCurvCtx] (k : ℕ) :
    ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
  have h := (lc_jetTrunc_zero_iff k (fun _ : ℂ => (0 : ℂ))).mp
    (by rw [(C_6_jet_trunc_ring_hom k (fun _ => 0) (fun _ => 0)
      analyticAt_const analyticAt_const).2.2 0, map_zero])
  exact h k le_rfl

private theorem lc_ampTaylorCoeff_const [FT13LinCurvCtx] (c : ℂ) (k : ℕ) :
    ampTaylorCoeff (fun _ : ℂ => c) k = if k = 0 then c else 0 := by
  have h := C_6_jet_coeff_trunc_formula k (fun _ : ℂ => c) k
  rw [(C_6_jet_trunc_ring_hom k (fun _ => c) (fun _ => c)
      analyticAt_const analyticAt_const).2.2 c,
    (C_5_jet_coeff_basic k).2.2.2.1 c k] at h
  simp only [le_refl, ↓reduceIte] at h
  exact h.symm

private theorem lc_ampTaylorCoeff_zero (f : ℂ → ℂ) :
    ampTaylorCoeff f 0 = f 0 := by
  simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

private theorem lc_ampTaylorCoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (k : ℕ) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  show ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ => 1) =
    ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k g 0 (fun _ => 1)
  rw [(h.iteratedFDeriv ℂ k).eq_of_nhds]

private theorem lc_ampTaylorCoeff_add [FT13LinCurvCtx] {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε + g ε) k = ampTaylorCoeff f k + ampTaylorCoeff g k := by
  have h1 := C_6_jet_coeff_trunc_formula k (fun ε => f ε + g ε) k
  rw [(C_6_jet_trunc_ring_hom k f g hf hg).1,
    (C_5_jet_coeff_basic k).1, C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at h1
  simp only [le_refl, ↓reduceIte] at h1
  exact h1.symm

private theorem lc_ampTaylorCoeff_const_mul [FT13LinCurvCtx] (c : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  have h1 := C_6_jet_coeff_trunc_formula k (fun ε => c * f ε) k
  rw [(C_6_jet_trunc_ring_hom k (fun _ => c) f analyticAt_const hf).2.1,
    (C_6_jet_trunc_ring_hom k (fun _ => c) f analyticAt_const hf).2.2 c,
    ← Algebra.smul_def, (C_5_jet_coeff_basic k).2.1, C_6_jet_coeff_trunc_formula] at h1
  simp only [le_refl, ↓reduceIte] at h1
  exact h1.symm

private theorem lc_ampTaylorCoeff_neg [FT13LinCurvCtx] {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => -f ε) k = -ampTaylorCoeff f k := by
  have h := lc_ampTaylorCoeff_const_mul (-1 : ℂ) hf k
  simpa only [neg_one_mul] using h

private theorem lc_ampTaylorCoeff_sub [FT13LinCurvCtx] {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
  have h := lc_ampTaylorCoeff_add hf hg.fun_neg k
  rw [lc_ampTaylorCoeff_neg hg k] at h
  simpa only [sub_eq_add_neg] using h

private theorem lc_ampTaylorCoeff_div_const [FT13LinCurvCtx] {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε / c) k = ampTaylorCoeff f k / c := by
  have h := lc_ampTaylorCoeff_const_mul c⁻¹ hf k
  simpa only [div_eq_inv_mul] using h

private theorem lc_ampTaylorCoeff_sum [FT13LinCurvCtx] {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => ∑ i ∈ s, F i ε) k = ∑ i ∈ s, ampTaylorCoeff (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact lc_ampTaylorCoeff_zero_fun k
  | @insert a t ha ih =>
      have hFa : AnalyticAt ℂ (F a) 0 := hF a (Finset.mem_insert_self a t)
      have hFt : ∀ i ∈ t, AnalyticAt ℂ (F i) 0 :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hSum : AnalyticAt ℂ (fun ε => ∑ i ∈ t, F i ε) 0 :=
        Finset.analyticAt_fun_sum t (fun i hi => hFt i hi)
      have heq : (fun ε => ∑ i ∈ insert a t, F i ε) = fun ε => F a ε + ∑ i ∈ t, F i ε := by
        funext ε; exact Finset.sum_insert ha
      rw [heq, lc_ampTaylorCoeff_add hFa hSum k, ih hFt, Finset.sum_insert ha]

private theorem lc_jetCoeff_sum [FT13LinCurvCtx] {ι : Type} (M : ℕ) (s : Finset ι)
    (F : ι → JetAlgebra M) (k : ℕ) :
    jetCoeff M (∑ i ∈ s, F i) k = ∑ i ∈ s, jetCoeff M (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [show (0 : JetAlgebra M) = algebraMap ℂ (JetAlgebra M) 0 from (map_zero _).symm,
        (C_5_jet_coeff_basic M).2.2.2.1 0 k, ite_self]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, (C_5_jet_coeff_basic M).1, ih, Finset.sum_insert ha]

private theorem lc_jetAlgebra_eq_sum [FT13LinCurvCtx] (M : ℕ) (a : JetAlgebra M) :
    a = ∑ j ∈ Finset.range (M + 1), jetCoeff M a j • parameter M ^ j := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro k hk
  rw [lc_jetCoeff_sum]
  calc
    jetCoeff M a k = ∑ j ∈ Finset.range (M + 1), if k = j then jetCoeff M a j else 0 := by
      rw [Finset.sum_ite_eq (Finset.range (M + 1)) k (fun j => jetCoeff M a j)]
      simp only [Finset.mem_range, Nat.lt_succ_iff, hk, ↓reduceIte]
    _ = ∑ j ∈ Finset.range (M + 1), jetCoeff M (jetCoeff M a j • parameter M ^ j) k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(C_5_jet_coeff_basic M).2.1,
        (C_5_jet_coeff_basic M).2.2.2.2.1 j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      split_ifs <;> ring

private theorem lc_analyticAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (c : ℂ) :
    AnalyticAt ℂ (fun y => f y / c) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul analyticAt_const

private theorem lc_analyticAt_id_pow (m : ℕ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ m) 0 :=
  analyticAt_id.pow m

private theorem lc_jetLift_eq_sum [FT13LinCurvCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem lc_ampTaylorCoeff_pow_id [FT13LinCurvCtx] (m k : ℕ) :
    ampTaylorCoeff (fun ε : ℂ => ε ^ m) k = if k = m then 1 else 0 := by
  let M : ℕ := max m k
  have hm : m ≤ M := le_max_left m k
  have hk : k ≤ M := le_max_right m k
  have hlift : jetLift M (parameter M ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
    rw [lc_jetLift_eq_sum M (parameter M ^ m) ε, Finset.sum_eq_single m]
    · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m m hm]
      simp only [↓reduceIte, one_mul]
    · intro l _ hl
      rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m l hm]
      simp only [hl, ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
  have htr : jetTrunc M (fun ε : ℂ => ε ^ m) = parameter M ^ m := by
    rw [← hlift, C_6_jet_trunc_lift]
  have hc := congrArg (fun b => jetCoeff M b k) htr
  rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic M).2.2.2.2.1 m k hm] at hc
  simpa only [hk, ↓reduceIte] using hc

private theorem lc_parameter_pow_eq_zero (M m : ℕ) (hm : M < m) :
    parameter M ^ m = 0 := by
  have hs : M + 1 + (m - (M + 1)) = m := by omega
  rw [← hs, pow_add, parameter_pow_succ, zero_mul]

private theorem lc_jetTrunc_pow_id [FT13LinCurvCtx] (M m : ℕ) :
    jetTrunc M (fun ε : ℂ => ε ^ m) = parameter M ^ m := by
  by_cases hm : m ≤ M
  · have hlift : jetLift M (parameter M ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
      rw [lc_jetLift_eq_sum M (parameter M ^ m) ε, Finset.sum_eq_single m]
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m m hm]
        simp only [↓reduceIte, one_mul]
      · intro l _ hl
        rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m l hm]
        simp only [hl, ↓reduceIte, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
    rw [← hlift, C_6_jet_trunc_lift]
  · rw [lc_parameter_pow_eq_zero M m (by omega), lc_jetTrunc_zero_iff]
    intro k hk
    rw [lc_ampTaylorCoeff_pow_id m k]
    have hne : k ≠ m := by omega
    simp only [hne, ↓reduceIte]

private theorem lc_ampTaylorCoeff_mul [FT13LinCurvCtx] {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε * g ε) k =
      ∑ j ∈ Finset.range (k + 1), ampTaylorCoeff f j * ampTaylorCoeff g (k - j) := by
  have htr : jetTrunc k (fun ε => f ε * g ε) = jetTrunc k f * jetTrunc k g :=
    (C_6_jet_trunc_ring_hom k f g hf hg).2.1
  have hlhs := C_6_jet_coeff_trunc_formula k (fun ε => f ε * g ε) k
  simp only [le_refl, ↓reduceIte] at hlhs
  rw [← hlhs, htr]
  conv_lhs =>
    rw [lc_jetAlgebra_eq_sum k (jetTrunc k f), lc_jetAlgebra_eq_sum k (jetTrunc k g)]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  rw [lc_jetCoeff_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [lc_jetCoeff_sum]
  have hfj : jetCoeff k (jetTrunc k f) j = ampTaylorCoeff f j := by
    rw [C_6_jet_coeff_trunc_formula]; simp only [hjk, ↓reduceIte]
  have hgkj : jetCoeff k (jetTrunc k g) (k - j) = ampTaylorCoeff g (k - j) := by
    rw [C_6_jet_coeff_trunc_formula]; simp only [Nat.sub_le, ↓reduceIte]
  rw [Finset.sum_eq_single (k - j)]
  · rw [(C_5_jet_coeff_basic k).2.1, Nat.add_sub_of_le hjk,
      (C_5_jet_coeff_basic k).2.2.2.2.1 k k le_rfl]
    simp only [↓reduceIte, mul_one, hfj, hgkj]
  · intro l hl hne
    rw [(C_5_jet_coeff_basic k).2.1]
    by_cases hle : j + l ≤ k
    · rw [(C_5_jet_coeff_basic k).2.2.2.2.1 (j + l) k hle]
      have hne' : k ≠ j + l := by omega
      simp only [hne', ↓reduceIte, mul_zero]
    · rw [lc_parameter_pow_eq_zero k (j + l) (by omega),
        show (0 : JetAlgebra k) = algebraMap ℂ _ 0 from (map_zero _).symm,
        (C_5_jet_coeff_basic k).2.2.2.1 0 k, ite_self, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

private theorem lc_ampTaylorCoeff_mul_of_vanish_left [FT13LinCurvCtx] {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) {N : ℕ}
    (hvan : ∀ k, k ≤ N → ampTaylorCoeff f k = 0) :
    (∀ k, k ≤ N → ampTaylorCoeff (fun ε => f ε * g ε) k = 0) ∧
    ampTaylorCoeff (fun ε => f ε * g ε) (N + 1) = ampTaylorCoeff f (N + 1) * g 0 := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [lc_ampTaylorCoeff_mul hf hg k]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hvan j (by have := Finset.mem_range.mp hj; omega), zero_mul]
  · rw [lc_ampTaylorCoeff_mul hf hg (N + 1), Finset.sum_eq_single (N + 1)]
    · rw [Nat.sub_self, lc_ampTaylorCoeff_zero]
    · intro j hj hne
      rw [hvan j (by have := Finset.mem_range.mp hj; omega), zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))

private theorem lc_ampTaylorCoeff_mul_shift [FT13LinCurvCtx] {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf₁ : AnalyticAt ℂ f₁ 0) (hf₂ : AnalyticAt ℂ f₂ 0)
    (hg₁ : AnalyticAt ℂ g₁ 0) (hg₂ : AnalyticAt ℂ g₂ 0) {N : ℕ}
    (hf : ∀ k, k ≤ N → ampTaylorCoeff f₂ k = ampTaylorCoeff f₁ k)
    (hg : ∀ k, k ≤ N → ampTaylorCoeff g₂ k = ampTaylorCoeff g₁ k) :
    (∀ k, k ≤ N → ampTaylorCoeff (fun ε => f₂ ε * g₂ ε) k =
      ampTaylorCoeff (fun ε => f₁ ε * g₁ ε) k) ∧
    ampTaylorCoeff (fun ε => f₂ ε * g₂ ε - f₁ ε * g₁ ε) (N + 1) =
      ampTaylorCoeff (fun ε => f₂ ε - f₁ ε) (N + 1) * g₁ 0 +
        f₁ 0 * ampTaylorCoeff (fun ε => g₂ ε - g₁ ε) (N + 1) := by
  have hfd : ∀ k, k ≤ N → ampTaylorCoeff (fun ε => f₂ ε - f₁ ε) k = 0 := fun k hk => by
    rw [lc_ampTaylorCoeff_sub hf₂ hf₁ k, hf k hk, sub_self]
  have hgd : ∀ k, k ≤ N → ampTaylorCoeff (fun ε => g₂ ε - g₁ ε) k = 0 := fun k hk => by
    rw [lc_ampTaylorCoeff_sub hg₂ hg₁ k, hg k hk, sub_self]
  have hg0 : g₂ 0 = g₁ 0 := by
    have h0 := hg 0 (Nat.zero_le N)
    rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h0
  have hdecomp : (fun ε => f₂ ε * g₂ ε - f₁ ε * g₁ ε) =
      fun ε => (f₂ ε - f₁ ε) * g₂ ε + (g₂ ε - g₁ ε) * f₁ ε := by
    funext ε; ring
  have h1 := lc_ampTaylorCoeff_mul_of_vanish_left (hf₂.fun_sub hf₁) hg₂ hfd
  have h2 := lc_ampTaylorCoeff_mul_of_vanish_left (hg₂.fun_sub hg₁) hf₁ hgd
  refine ⟨fun k hk => ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [← lc_ampTaylorCoeff_sub (hf₂.fun_mul hg₂) (hf₁.fun_mul hg₁) k, hdecomp,
      lc_ampTaylorCoeff_add ((hf₂.fun_sub hf₁).fun_mul hg₂) ((hg₂.fun_sub hg₁).fun_mul hf₁) k,
      h1.1 k hk, h2.1 k hk, add_zero]
  · rw [hdecomp, lc_ampTaylorCoeff_add ((hf₂.fun_sub hf₁).fun_mul hg₂) ((hg₂.fun_sub hg₁).fun_mul hf₁) (N + 1),
      h1.2, h2.2, hg0]
    ring

private theorem lc_ampTaylorCoeff_mul_id [FT13LinCurvCtx] {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    ampTaylorCoeff (fun t => t * f t) (m + 1) = ampTaylorCoeff f m := by
  have hid : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  rw [lc_ampTaylorCoeff_mul hid hf (m + 1), Finset.sum_eq_single 1]
  · have h1 : ampTaylorCoeff (fun t : ℂ => t) 1 = 1 := by
      have h := lc_ampTaylorCoeff_pow_id 1 1
      simpa only [pow_one, ↓reduceIte] using h
    rw [h1, one_mul, Nat.add_sub_cancel]
  · intro j hj hne
    have hj_coeff : ampTaylorCoeff (fun t : ℂ => t) j = 0 := by
      have h := lc_ampTaylorCoeff_pow_id 1 j
      simpa only [pow_one, hne, ↓reduceIte] using h
    rw [hj_coeff, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private theorem lc_ampTaylorCoeff_pow_shift [FT13LinCurvCtx] (N : ℕ) (c : ℂ) :
    (∀ k, k ≤ N → ampTaylorCoeff (fun ε : ℂ => ε ^ (N + 1) * c) k = 0) ∧
    ampTaylorCoeff (fun ε : ℂ => ε ^ (N + 1) * c) (N + 1) = c := by
  have heq : (fun ε : ℂ => ε ^ (N + 1) * c) = fun ε => c * ε ^ (N + 1) := by funext ε; ring
  rw [heq]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [lc_ampTaylorCoeff_const_mul c (lc_analyticAt_id_pow (N + 1)) k,
      lc_ampTaylorCoeff_pow_id (N + 1) k]
    have hne : k ≠ N + 1 := by omega
    simp only [hne, ↓reduceIte, mul_zero]
  · rw [lc_ampTaylorCoeff_const_mul c (lc_analyticAt_id_pow (N + 1)) (N + 1),
      lc_ampTaylorCoeff_pow_id (N + 1) (N + 1)]
    simp only [↓reduceIte, mul_one]

/-! ## Part 2: Jointly analytic spatial derivatives & local product neighborhoods -/

private theorem lc_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a (1 : ℂ)) := by
  have he : ∀ t : ℂ, x + t • Pi.single a (1 : ℂ) = shift x a t := by
    intro t
    funext j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  simpa only [he, coordPartial, DirectionalDerivatives.directional] using
    DirectionalDerivatives.line_deriv_eq_directional hf (Pi.single a (1 : ℂ))

private theorem lc_coordPartial_joint_eq_fderiv {F : ℂ × MPt → ℂ} {p : ℂ × MPt}
    (hF : AnalyticAt ℂ F p) (a : Index) :
    coordPartial a (fun y => F (p.1, y)) p.2 = fderiv ℂ F p ((0 : ℂ), Pi.single a (1 : ℂ)) := by
  have he : ∀ t : ℂ, p + t • ((0 : ℂ), Pi.single a (1 : ℂ)) = (p.1, shift p.2 a t) := by
    intro t
    refine Prod.ext (by simp) ?_
    funext j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  simpa only [he, coordPartial, DirectionalDerivatives.directional] using
    DirectionalDerivatives.line_deriv_eq_directional hF ((0 : ℂ), Pi.single a (1 : ℂ))

private theorem lc_analyticAt_joint_coordPartial {F : ℂ × MPt → ℂ} {p : ℂ × MPt}
    (hF : AnalyticAt ℂ F p) (a : Index) :
    AnalyticAt ℂ (fun q : ℂ × MPt => coordPartial a (fun y => F (q.1, y)) q.2) p := by
  have hdir : AnalyticAt ℂ
      (fun q : ℂ × MPt => fderiv ℂ F q ((0 : ℂ), Pi.single a (1 : ℂ))) p :=
    DirectionalDerivatives.analyticAt_directional hF ((0 : ℂ), Pi.single a (1 : ℂ))
  refine hdir.congr ?_
  filter_upwards [hF.eventually_analyticAt] with q hq
  exact (lc_coordPartial_joint_eq_fderiv hq a).symm

private theorem lc_analyticAt_slice_eps {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) : AnalyticAt ℂ (fun ε : ℂ => F (ε, x)) 0 := by
  have hpair : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  exact hF.comp (g := F) (f := fun ε => (ε, x)) hpair

private theorem lc_analyticAt_slice_x {F : ℂ × MPt → ℂ} {ε : ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (ε, x)) : AnalyticAt ℂ (fun y : MPt => F (ε, y)) x := by
  have hpair : AnalyticAt ℂ (fun y : MPt => (ε, y)) x := analyticAt_const.prod analyticAt_id
  exact hF.comp (g := F) (f := fun y => (ε, y)) hpair

private theorem lc_prod_ball_of_analyticAt {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) :
    ∃ r > 0, AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ ball x r) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  refine ⟨r, hr, fun p hp => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)

private theorem lc_ampTaylorCoeff_analyticAt_x [FT13LinCurvCtx] {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) (k : ℕ) :
    AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x := by
  obtain ⟨r, hr, hOn⟩ := lc_prod_ball_of_analyticAt hF
  exact (C_6_amp_coeff_spatial_deriv MPt (ball x r) r F Metric.isOpen_ball hr hOn).1 k x
    (Metric.mem_ball_self hr)

private theorem lc_ampTaylorCoeff_coordPartial [FT13LinCurvCtx] {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) (a : Index) (k : ℕ) :
    ampTaylorCoeff (fun ε => coordPartial a (fun y => F (ε, y)) x) k =
      coordPartial a (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x := by
  obtain ⟨r, hr, hOn⟩ := lc_prod_ball_of_analyticAt hF
  have hC := C_6_amp_coeff_spatial_deriv MPt (ball x r) r F Metric.isOpen_ball hr hOn
  have hcomm := hC.2 k 1 x (Metric.mem_ball_self hr) ![Pi.single a (1 : ℂ)]
  have hAn_k : AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x :=
    hC.1 k x (Metric.mem_ball_self hr)
  have hrhs : iteratedFDeriv ℂ 1 (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x
      ![Pi.single a (1 : ℂ)] =
      coordPartial a (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x := by
    rw [iteratedFDeriv_one_apply]
    exact (lc_coordPartial_eq_fderiv hAn_k a).symm
  have hlhs_ev : (fun ε => iteratedFDeriv ℂ 1 (fun y => F (ε, y)) x ![Pi.single a (1 : ℂ)]) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => coordPartial a (fun y => F (ε, y)) x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε
    rw [iteratedFDeriv_one_apply]
    have hFy : AnalyticAt ℂ (fun y => F (ε, y)) x :=
      lc_analyticAt_slice_x (hOn (ε, x) ⟨hε, Metric.mem_ball_self hr⟩)
    exact (lc_coordPartial_eq_fderiv hFy a).symm
  rw [← lc_ampTaylorCoeff_congr hlhs_ev k, ← hcomm, hrhs]

private theorem lc_coordPartial_congr {f g : MPt → ℂ} {x : MPt}
    (h : f =ᶠ[𝓝 x] g) (a : Index) : coordPartial a f x = coordPartial a g x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (h.comp_tendsto ht).deriv_eq

private theorem lc_coordPartial_const (c : ℂ) (a : Index) (x : MPt) :
    coordPartial a (fun _ : MPt => c) x = 0 := by
  simp only [coordPartial, deriv_const]

private theorem lc_coordPartial_add {f g : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (a : Index) :
    coordPartial a (fun y => f y + g y) x = coordPartial a f x + coordPartial a g x := by
  rw [lc_coordPartial_eq_fderiv (hf.fun_add hg) a, lc_coordPartial_eq_fderiv hf a,
    lc_coordPartial_eq_fderiv hg a, fderiv_fun_add hf.differentiableAt hg.differentiableAt,
    _root_.add_apply]

private theorem lc_coordPartial_sub {f g : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (a : Index) :
    coordPartial a (fun y => f y - g y) x = coordPartial a f x - coordPartial a g x := by
  rw [lc_coordPartial_eq_fderiv (hf.fun_sub hg) a, lc_coordPartial_eq_fderiv hf a,
    lc_coordPartial_eq_fderiv hg a, fderiv_fun_sub hf.differentiableAt hg.differentiableAt,
    _root_.sub_apply]

private theorem lc_coordPartial_const_mul (c : ℂ) {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a (fun y => c * f y) x = c * coordPartial a f x := by
  rw [lc_coordPartial_eq_fderiv (analyticAt_const.fun_mul hf) a, lc_coordPartial_eq_fderiv hf a,
    fderiv_const_mul hf.differentiableAt, _root_.smul_apply, smul_eq_mul]

private theorem lc_coordPartial_div_const {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (c : ℂ) (a : Index) :
    coordPartial a (fun y => f y / c) x = coordPartial a f x / c := by
  have h := lc_coordPartial_const_mul c⁻¹ hf a
  simpa only [div_eq_inv_mul] using h

private theorem lc_coordPartial_sum {ι : Type} (s : Finset ι) (F : ι → MPt → ℂ) {x : MPt}
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) x) (a : Index) :
    coordPartial a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, coordPartial a (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact lc_coordPartial_const 0 a x
  | @insert i t hi ih =>
      have hFi : AnalyticAt ℂ (F i) x := hF i (Finset.mem_insert_self i t)
      have hFt : ∀ j ∈ t, AnalyticAt ℂ (F j) x :=
        fun j hj => hF j (Finset.mem_insert_of_mem hj)
      have hSum : AnalyticAt ℂ (fun y => ∑ j ∈ t, F j y) x :=
        Finset.analyticAt_fun_sum t (fun j hj => hFt j hj)
      have heq : (fun y => ∑ j ∈ insert i t, F j y) = fun y => F i y + ∑ j ∈ t, F j y := by
        funext y; exact Finset.sum_insert hi
      rw [heq, lc_coordPartial_add hFi hSum a, ih hFt, Finset.sum_insert hi]

private theorem lc_analyticAt_coordPartial {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have hdir := DirectionalDerivatives.analyticAt_directional hf (Pi.single a (1 : ℂ))
  refine hdir.congr ?_
  filter_upwards [hf.eventually_analyticAt] with y hy
  exact (lc_coordPartial_eq_fderiv hy a).symm

private theorem lc_coordPartial_comm {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he (c : Index) : coordPartial c f =ᶠ[𝓝 x]
      DirectionalDerivatives.directional (Pi.single c (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono fun _ hy => lc_coordPartial_eq_fderiv hy c
  calc
    coordPartial a (coordPartial b f) x
        = coordPartial a (DirectionalDerivatives.directional (Pi.single b (1 : ℂ)) f) x :=
          lc_coordPartial_congr (he b) a
    _ = DirectionalDerivatives.directional (Pi.single a (1 : ℂ))
          (DirectionalDerivatives.directional (Pi.single b (1 : ℂ)) f) x :=
          lc_coordPartial_eq_fderiv
            (DirectionalDerivatives.analyticAt_directional hf (Pi.single b (1 : ℂ))) a
    _ = DirectionalDerivatives.directional (Pi.single b (1 : ℂ))
          (DirectionalDerivatives.directional (Pi.single a (1 : ℂ)) f) x :=
          DirectionalDerivatives.directional_commute hf _ _
    _ = coordPartial b (DirectionalDerivatives.directional (Pi.single a (1 : ℂ)) f) x :=
          (lc_coordPartial_eq_fderiv
            (DirectionalDerivatives.analyticAt_directional hf (Pi.single a (1 : ℂ))) b).symm
    _ = coordPartial b (coordPartial a f) x := (lc_coordPartial_congr (he a) b).symm

private theorem lc_analyticAt_iterCoordPartial (w : List Index) {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (ft13IterCoordPartial w f) x := by
  induction w with
  | nil => exact hf
  | cons a l ih => exact lc_analyticAt_coordPartial ih a

private theorem lc_iterCoordPartial_add (w : List Index) {f g : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    ft13IterCoordPartial w (fun y => f y + g y) x =
      ft13IterCoordPartial w f x + ft13IterCoordPartial w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons a l ih =>
      have hev : ft13IterCoordPartial l (fun y => f y + g y) =ᶠ[𝓝 x]
          (fun y => ft13IterCoordPartial l f y + ft13IterCoordPartial l g y) := by
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
        exact ih hfy hgy
      change coordPartial a (ft13IterCoordPartial l (fun y => f y + g y)) x = _
      rw [lc_coordPartial_congr hev a,
        lc_coordPartial_add (lc_analyticAt_iterCoordPartial l hf)
          (lc_analyticAt_iterCoordPartial l hg) a]
      rfl

private theorem lc_iterCoordPartial_sub (w : List Index) {f g : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    ft13IterCoordPartial w (fun y => f y - g y) x =
      ft13IterCoordPartial w f x - ft13IterCoordPartial w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons a l ih =>
      have hev : ft13IterCoordPartial l (fun y => f y - g y) =ᶠ[𝓝 x]
          (fun y => ft13IterCoordPartial l f y - ft13IterCoordPartial l g y) := by
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
        exact ih hfy hgy
      change coordPartial a (ft13IterCoordPartial l (fun y => f y - g y)) x = _
      rw [lc_coordPartial_congr hev a,
        lc_coordPartial_sub (lc_analyticAt_iterCoordPartial l hf)
          (lc_analyticAt_iterCoordPartial l hg) a]
      rfl

private theorem lc_iterCoordPartial_const_mul (w : List Index) (c : ℂ) {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) :
    ft13IterCoordPartial w (fun y => c * f y) x = c * ft13IterCoordPartial w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons a l ih =>
      have hev : ft13IterCoordPartial l (fun y => c * f y) =ᶠ[𝓝 x]
          (fun y => c * ft13IterCoordPartial l f y) := by
        filter_upwards [hf.eventually_analyticAt] with y hfy
        exact ih hfy
      change coordPartial a (ft13IterCoordPartial l (fun y => c * f y)) x = _
      rw [lc_coordPartial_congr hev a,
        lc_coordPartial_const_mul c (lc_analyticAt_iterCoordPartial l hf) a]
      rfl

private theorem lc_iterCoordPartial_div_const (w : List Index) {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) (c : ℂ) :
    ft13IterCoordPartial w (fun y => f y / c) x = ft13IterCoordPartial w f x / c := by
  have h := lc_iterCoordPartial_const_mul w c⁻¹ hf
  simpa only [div_eq_inv_mul] using h

private theorem lc_iterCoordPartial_append (w₁ w₂ : List Index) (f : MPt → ℂ) :
    ft13IterCoordPartial (w₁ ++ w₂) f = ft13IterCoordPartial w₁ (ft13IterCoordPartial w₂ f) := by
  induction w₁ with
  | nil => rfl
  | cons a l ih =>
      show coordPartial a (ft13IterCoordPartial (l ++ w₂) f) =
        coordPartial a (ft13IterCoordPartial l (ft13IterCoordPartial w₂ f))
      rw [ih]

/-! ## Part 3: Polynomial `pderiv` vs analytic `coordPartial` and Taylor projection -/

private theorem lc_analyticAt_eval_poly (P : D5Poly) (x : MPt) :
    AnalyticAt ℂ (fun y : MPt => MvPolynomial.eval y P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add r s ihr ihs => simpa only [map_add] using ihr.fun_add ihs
  | mul_X r i ihr =>
      have hX : AnalyticAt ℂ (fun y : MPt => y i) x :=
        (ContinuousLinearMap.proj (R := ℂ) i : MPt →L[ℂ] ℂ).analyticAt x
      simpa only [map_mul, MvPolynomial.eval_X] using ihr.fun_mul hX

private theorem lc_coordPartial_eval_poly (P : D5Poly) (a : Index) (x : MPt) :
    coordPartial a (fun y => MvPolynomial.eval y P) x =
      MvPolynomial.eval x (MvPolynomial.pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C]
      exact lc_coordPartial_const c a x
  | add p q ihp ihq =>
      simp only [map_add]
      rw [lc_coordPartial_add (lc_analyticAt_eval_poly p x) (lc_analyticAt_eval_poly q x) a, ihp, ihq]
  | mul_X p b ihp =>
      have hAnP : AnalyticAt ℂ (fun y : MPt => MvPolynomial.eval y p) x :=
        lc_analyticAt_eval_poly p x
      have hlineP : HasDerivAt (fun t : ℂ => MvPolynomial.eval (shift x a t) p)
          (coordPartial a (fun y => MvPolynomial.eval y p) x) 0 := by
        have hp' : AnalyticAt ℂ (fun y => MvPolynomial.eval y p) (shift x a 0) := by
          simpa only [shift_zero] using hAnP
        exact (hp'.comp (g := fun y => MvPolynomial.eval y p) (f := shift x a)
          (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt
      have hlineX : HasDerivAt (fun t : ℂ => shift x a t b)
          (if b = a then (1 : ℂ) else 0) 0 := by
        change HasDerivAt (fun t : ℂ => x b + if b = a then t else 0)
          (if b = a then (1 : ℂ) else 0) 0
        by_cases hba : b = a
        · simp only [hba, ↓reduceIte]
          have hid : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id (0 : ℂ)
          simpa only [zero_add] using (hasDerivAt_const (0 : ℂ) (x a)).fun_add hid
        · simp only [hba, ↓reduceIte]
          exact hasDerivAt_const (0 : ℂ) (x b + 0)
      have hmul := hlineP.fun_mul hlineX
      have hderiv : coordPartial a (fun y => MvPolynomial.eval y (p * MvPolynomial.X b)) x =
          coordPartial a (fun y => MvPolynomial.eval y p) x * x b +
            MvPolynomial.eval x p * (if b = a then (1 : ℂ) else 0) := by
        have hd := hmul.deriv
        simp only [shift_zero, map_mul, MvPolynomial.eval_X] at hd ⊢
        exact hd
      have hpdX : MvPolynomial.pderiv a (MvPolynomial.X b : D5Poly) = if b = a then 1 else 0 := by
        rw [MvPolynomial.X, MvPolynomial.pderiv_monomial, Finsupp.single_apply]
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba]
      rw [hderiv, ihp, MvPolynomial.pderiv_mul, hpdX, map_add, map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hba : b = a
      · simp only [hba, ↓reduceIte, map_one, mul_one]
      · simp only [hba, ↓reduceIte, map_zero, mul_zero]

private theorem lc_ampTaylorCoeff_coordPartial_smul [FT13LinCurvCtx] {g : MPt → ℂ} (hg : AnalyticAt ℂ g 0)
    (a : Index) (m : ℕ) (x : MPt) :
    ampTaylorCoeff (fun t : ℂ => coordPartial a g (t • x)) m =
      coordPartial a (fun y => ampTaylorCoeff (fun t : ℂ => g (t • y)) (m + 1)) x := by
  have hsmul_an : AnalyticAt ℂ (fun p : ℂ × MPt => g (p.1 • p.2)) (0, x) := by
    have hsm : AnalyticAt ℂ (fun p : ℂ × MPt => p.1 • p.2) (0, x) :=
      analyticAt_fst.fun_smul analyticAt_snd
    have hg0 : AnalyticAt ℂ g ((0 : ℂ) • x) := by simpa only [zero_smul] using hg
    exact hg0.comp (g := g) (f := fun p : ℂ × MPt => p.1 • p.2) hsm
  have hcomm := lc_ampTaylorCoeff_coordPartial hsmul_an a (m + 1)
  have hshift_eq : ∀ t : ℂ, ∀ s : ℂ, t • shift x a s = shift (t • x) a (t * s) := by
    intro t s
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, shift, mul_add]
    split_ifs <;> ring
  have hev : (fun t : ℂ => coordPartial a (fun y => g (t • y)) x) =ᶠ[𝓝 (0 : ℂ)]
      (fun t : ℂ => t * coordPartial a g (t • x)) := by
    have hcont : ContinuousAt (fun t : ℂ => t • x) (0 : ℂ) :=
      (continuous_id.smul continuous_const).continuousAt
    have htend : Tendsto (fun t : ℂ => t • x) (𝓝 (0 : ℂ)) (𝓝 (0 : MPt)) := by
      simpa only [zero_smul] using hcont.tendsto
    filter_upwards [htend.eventually hg.eventually_analyticAt] with t ht
    have hline : HasDerivAt (fun u : ℂ => g (shift (t • x) a u))
        (coordPartial a g (t • x)) 0 := by
      have ht' : AnalyticAt ℂ g (shift (t • x) a 0) := by simpa only [shift_zero] using ht
      exact (ht'.comp (g := g) (f := shift (t • x) a)
        (FiniteWaveGeometry.analyticAt_shift (t • x) a)).differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun s : ℂ => t * s) t 0 := by
      have hid : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id (0 : ℂ)
      simpa only [mul_one] using hid.const_mul t
    have hcomp := hline.comp_of_eq (0 : ℂ) hmul (mul_zero t).symm
    have hfun : (fun s : ℂ => g (t • shift x a s)) = fun s => g (shift (t • x) a (t * s)) := by
      funext s; rw [hshift_eq t s]
    change deriv (fun s : ℂ => g (t • shift x a s)) 0 = t * coordPartial a g (t • x)
    rw [hfun]
    change deriv ((fun u : ℂ => g (shift (t • x) a u)) ∘ fun s => t * s) 0 = _
    rw [hcomp.deriv, mul_comm]
  have hAn_d : AnalyticAt ℂ (fun t : ℂ => coordPartial a g (t • x)) 0 := by
    have hdg : AnalyticAt ℂ (coordPartial a g) ((0 : ℂ) • x) := by
      simpa only [zero_smul] using lc_analyticAt_coordPartial hg a
    exact hdg.comp (g := coordPartial a g) (f := fun t : ℂ => t • x)
      (analyticAt_id.fun_smul analyticAt_const)
  rw [← hcomm, lc_ampTaylorCoeff_congr hev (m + 1), lc_ampTaylorCoeff_mul_id hAn_d m]

private theorem lc_iterCoordPartial_taylor [FT13LinCurvCtx] {f : MPt → ℂ} (hf : AnalyticAt ℂ f 0)
    (w : List Index) (m : ℕ) (P : D5Poly)
    (hP : ∀ x : MPt, MvPolynomial.eval x P = ampTaylorCoeff (fun t : ℂ => f (t • x)) (w.length + m)) :
    ∀ x : MPt, MvPolynomial.eval x (d5IterPD w P) =
      ampTaylorCoeff (fun t : ℂ => ft13IterCoordPartial w f (t • x)) m := by
  induction w generalizing m with
  | nil =>
      intro x
      simpa only [d5IterPD, List.foldr_nil, ft13IterCoordPartial, List.length_nil, zero_add] using hP x
  | cons a l ih =>
      intro x
      have hlen : (a :: l).length + m = l.length + (m + 1) := by simp only [List.length_cons]; omega
      have hQ : ∀ y : MPt, MvPolynomial.eval y (d5IterPD l P) =
          ampTaylorCoeff (fun t : ℂ => ft13IterCoordPartial l f (t • y)) (m + 1) :=
        ih (m + 1) (by simpa only [hlen] using hP)
      have hAnL : AnalyticAt ℂ (ft13IterCoordPartial l f) 0 :=
        lc_analyticAt_iterCoordPartial l hf
      change MvPolynomial.eval x (MvPolynomial.pderiv a (d5IterPD l P)) =
        ampTaylorCoeff (fun t : ℂ => coordPartial a (ft13IterCoordPartial l f) (t • x)) m
      rw [lc_ampTaylorCoeff_coordPartial_smul hAnL a m x, ← lc_coordPartial_eval_poly]
      exact lc_coordPartial_congr (Filter.Eventually.of_forall hQ) a

private theorem lc_iterCoordPartial_zero_eq_constCoeff [FT13LinCurvCtx] {f : MPt → ℂ} (hf : AnalyticAt ℂ f 0)
    (w : List Index) (P : D5Poly)
    (hP : ∀ x : MPt, MvPolynomial.eval x P = ampTaylorCoeff (fun t : ℂ => f (t • x)) w.length) :
    ft13IterCoordPartial w f 0 = MvPolynomial.constantCoeff (d5IterPD w P) := by
  have h := lc_iterCoordPartial_taylor hf w 0 P (by simpa only [add_zero] using hP) 0
  rw [MvPolynomial.eval_zero, lc_ampTaylorCoeff_zero, zero_smul] at h
  exact h.symm

/-! ## Part 4: Analyticity and linearization of metric curvature & `riemannJet` -/

private theorem lc_eta_det_ne_zero : FixedTangent.metric.det ≠ 0 :=
  (FixedTangent.metricOver_isUnit_det ℂ).ne_zero

private theorem lc_eta_inv :
    (FixedTangent.metric : Matrix Index Index ℂ)⁻¹ = FixedTangent.metricInverse := by
  rw [FixedTangent.metricInverse_eq_metric]
  exact Matrix.inv_eq_right_inv FixedTangent.metric_mul_self

private theorem lc_analyticAt_joint_det {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x)) :
    AnalyticAt ℂ (fun p : ℂ × MPt => (g p.1 p.2).det) (0, x) :=
  AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g p.1 p.2) hg

private theorem lc_analyticAt_joint_inverse {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (a b : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => ordinaryMetricInverse (g p.1) p.2 a b) (0, x) :=
  AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2) hg hdet a b

private theorem lc_analyticAt_joint_metricFirst {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (i b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => metricFirst (g p.1) p.2 i b c) (0, x) :=
  lc_analyticAt_joint_coordPartial (hg b c) i

private theorem lc_analyticAt_joint_lowerConnection {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (b c n : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => lowerConnection (metricFirst (g p.1) p.2) b c n) (0, x) := by
  unfold lowerConnection
  exact lc_analyticAt_div_const (((lc_analyticAt_joint_metricFirst hg b c n).fun_add
    (lc_analyticAt_joint_metricFirst hg c b n)).fun_sub
    (lc_analyticAt_joint_metricFirst hg n b c)) 2

private theorem lc_analyticAt_joint_connection {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (b c m : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 b c m) (0, x) := by
  simp only [connection, Matrix.mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
    (lc_analyticAt_joint_inverse hg hdet m n).fun_mul
      (lc_analyticAt_joint_lowerConnection hg b c n)

private theorem lc_analyticAt_joint_raisedCurvature {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (a b c m : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      raisedCurvature (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a b c m) (0, x) := by
  unfold raisedCurvature
  apply ((lc_analyticAt_joint_coordPartial (lc_analyticAt_joint_connection hg hdet b c m) a).fun_sub
    (lc_analyticAt_joint_coordPartial (lc_analyticAt_joint_connection hg hdet a c m) b)).fun_add
  exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
    ((lc_analyticAt_joint_connection hg hdet a n m).fun_mul
      (lc_analyticAt_joint_connection hg hdet b c n)).fun_sub
    ((lc_analyticAt_joint_connection hg hdet b n m).fun_mul
      (lc_analyticAt_joint_connection hg hdet a c n))

private theorem lc_analyticAt_joint_curvature {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (a b c d : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      curvature (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a b c d) (0, x) := by
  unfold curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun m _ =>
    (hg d m).fun_mul (lc_analyticAt_joint_raisedCurvature hg hdet a b c m)

private theorem lc_analyticAt_joint_ricci {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x) := by
  unfold generationRicci WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (lc_analyticAt_joint_inverse hg hdet a d).fun_mul
        (lc_analyticAt_joint_curvature hg hdet a b c d)

private theorem lc_analyticAt_joint_einsteinTrace {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, x) := by
  unfold generationEinsteinTrace
  exact lc_analyticAt_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (lc_analyticAt_joint_inverse hg hdet a b).fun_mul
        (lc_analyticAt_joint_ricci hg hdet a b)) 4

private theorem lc_analyticAt_joint_traceFreeSchouten {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c) (0, x) := by
  unfold generationTraceFreeSchouten
  exact lc_analyticAt_div_const ((lc_analyticAt_joint_ricci hg hdet b c).fun_sub
    ((lc_analyticAt_joint_einsteinTrace hg hdet).fun_mul (hg b c))) 2

private theorem lc_analyticAt_joint_riemannJet {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => riemannJet (g p.1) r p.2 v) (0, x) := by
  induction r with
  | zero =>
      exact lc_analyticAt_joint_curvature hg hdet
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
      change AnalyticAt ℂ (fun p : ℂ × MPt =>
        coordPartial (v (.inl 0)) (fun y => riemannJet (g p.1) r y (CoordinateCovariantJets.tail v)) p.2 -
          ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
            connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2
              (v (.inl 0)) (CoordinateCovariantJets.tail v s) m *
              riemannJet (g p.1) r p.2 (Function.update (CoordinateCovariantJets.tail v) s m)) (0, x)
      apply (lc_analyticAt_joint_coordPartial (ih (CoordinateCovariantJets.tail v)) (v (.inl 0))).fun_sub
      exact Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (lc_analyticAt_joint_connection hg hdet _ _ m).fun_mul (ih _)

private theorem lc_inverse_jetTrunc_eq [FT13LinCurvCtx] {g₁ g₂ : ℂ → MetricField} {x : MPt} {N : ℕ}
    (hg₁ : ∀ a b, AnalyticAt ℂ (fun ε => g₁ ε x a b) 0)
    (hg₂ : ∀ a b, AnalyticAt ℂ (fun ε => g₂ ε x a b) 0)
    (hdet₁ : (g₁ 0 x).det ≠ 0)
    (heq : ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) :
    ∀ a b, jetTrunc N (fun ε => ordinaryMetricInverse (g₂ ε) x a b) =
      jetTrunc N (fun ε => ordinaryMetricInverse (g₁ ε) x a b) := by
  have h0 : g₂ 0 x = g₁ 0 x := by
    ext a b
    have h := (lc_jetTrunc_eq_iff N _ _).mp (heq a b) 0 (Nat.zero_le N)
    rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h
  have hdet₂ : (g₂ 0 x).det ≠ 0 := by rwa [h0]
  have hI₁ (a b : Index) : AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) x a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g₁ ε x) hg₁ hdet₁ a b
  have hI₂ (a b : Index) : AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) x a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g₂ ε x) hg₂ hdet₂ a b
  have hmul_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      ordinaryMetricInverse (g₂ ε) x * g₂ ε x = 1 ∧
      g₁ ε x * ordinaryMetricInverse (g₁ ε) x = 1 := by
    have h1 := (AnalyticMatrixInverse.analyticAt_det (fun ε => g₂ ε x) hg₂).continuousAt.eventually_ne hdet₂
    have h2 := (AnalyticMatrixInverse.analyticAt_det (fun ε => g₁ ε x) hg₁).continuousAt.eventually_ne hdet₁
    filter_upwards [h1, h2] with ε hε₂ hε₁
    exact ⟨Matrix.nonsing_inv_mul (g₂ ε x) (isUnit_iff_ne_zero.mpr hε₂),
      Matrix.mul_nonsing_inv (g₁ ε x) (isUnit_iff_ne_zero.mpr hε₁)⟩
  intro a b
  have hdiff_ev : (fun ε => ordinaryMetricInverse (g₂ ε) x a b - ordinaryMetricInverse (g₁ ε) x a b) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => -(∑ m : Index, ∑ n : Index,
        ordinaryMetricInverse (g₂ ε) x a m * (g₂ ε x m n - g₁ ε x m n) *
          ordinaryMetricInverse (g₁ ε) x n b)) := by
    filter_upwards [hmul_ev] with ε ⟨hL, hR⟩
    have hmat : ordinaryMetricInverse (g₂ ε) x - ordinaryMetricInverse (g₁ ε) x =
        -(ordinaryMetricInverse (g₂ ε) x * (g₂ ε x - g₁ ε x) * ordinaryMetricInverse (g₁ ε) x) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hL, Matrix.one_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
      abel
    have hab := congrArg (fun M : Matrix Index Index ℂ => M a b) hmat
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Finset.sum_mul] at hab
    rw [hab]
    congr 1
    rw [Finset.sum_comm]
  rw [lc_jetTrunc_eq_iff]
  intro k hk
  apply sub_eq_zero.mp
  rw [← lc_ampTaylorCoeff_sub (hI₂ a b) (hI₁ a b) k, lc_ampTaylorCoeff_congr hdiff_ev k,
    lc_ampTaylorCoeff_neg (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hI₂ a m).fun_mul ((hg₂ m n).fun_sub (hg₁ m n))).fun_mul (hI₁ n b)) k,
    lc_ampTaylorCoeff_sum]
  · simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [lc_ampTaylorCoeff_sum]
    · refine Finset.sum_eq_zero fun n _ => ?_
      have hvan : ∀ j, j ≤ N → ampTaylorCoeff (fun ε => g₂ ε x m n - g₁ ε x m n) j = 0 := by
        intro j hj
        rw [lc_ampTaylorCoeff_sub (hg₂ m n) (hg₁ m n) j,
          (lc_jetTrunc_eq_iff N _ _).mp (heq m n) j hj, sub_self]
      have hre : (fun ε => ordinaryMetricInverse (g₂ ε) x a m * (g₂ ε x m n - g₁ ε x m n) *
          ordinaryMetricInverse (g₁ ε) x n b) =
          fun ε => (g₂ ε x m n - g₁ ε x m n) *
            (ordinaryMetricInverse (g₂ ε) x a m * ordinaryMetricInverse (g₁ ε) x n b) := by
        funext ε; ring
      rw [hre]
      exact (lc_ampTaylorCoeff_mul_of_vanish_left ((hg₂ m n).fun_sub (hg₁ m n))
        ((hI₂ a m).fun_mul (hI₁ n b)) hvan).1 k hk
    · intro n _
      exact ((hI₂ a m).fun_mul ((hg₂ m n).fun_sub (hg₁ m n))).fun_mul (hI₁ n b)
  · intro m _
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((hI₂ a m).fun_mul ((hg₂ m n).fun_sub (hg₁ m n))).fun_mul (hI₁ n b)

private theorem lc_flat_zero_values {U : Set MPt} (hU : IsOpen U) {g : ℂ → MetricField}
    (hg0 : ∀ x ∈ U, g 0 x = FixedTangent.metric) :
    (∀ x ∈ U, ∀ i b c, metricFirst (g 0) x i b c = 0) ∧
    (∀ x ∈ U, ∀ b c n, lowerConnection (metricFirst (g 0) x) b c n = 0) ∧
    (∀ x ∈ U, ∀ b c m, connection (g 0) (ordinaryMetricInverse (g 0)) x b c m = 0) ∧
    (∀ x ∈ U, ∀ a b c m, raisedCurvature (g 0) (ordinaryMetricInverse (g 0)) x a b c m = 0) ∧
    (∀ x ∈ U, ∀ a b c d, curvature (g 0) (ordinaryMetricInverse (g 0)) x a b c d = 0) ∧
    (∀ x ∈ U, ∀ b c, generationRicci (g 0) x b c = 0) ∧
    (∀ x ∈ U, generationEinsteinTrace (g 0) x = 0) := by
  have hfirst : ∀ x ∈ U, ∀ i b c, metricFirst (g 0) x i b c = 0 := by
    intro x hx i b c
    have hev : (fun y => g 0 y b c) =ᶠ[𝓝 x] (fun _ => FixedTangent.metric b c) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hg0 y hy]
    change coordPartial i (fun y => g 0 y b c) x = 0
    rw [lc_coordPartial_congr hev i, lc_coordPartial_const]
  have hlow : ∀ x ∈ U, ∀ b c n, lowerConnection (metricFirst (g 0) x) b c n = 0 := by
    intro x hx b c n
    simp only [lowerConnection, hfirst x hx, add_zero, sub_self, zero_div]
  have hconn : ∀ x ∈ U, ∀ b c m, connection (g 0) (ordinaryMetricInverse (g 0)) x b c m = 0 := by
    intro x hx b c m
    simp only [connection, Matrix.mulVec, dotProduct, hlow x hx, mul_zero, Finset.sum_const_zero]
  have hraised : ∀ x ∈ U, ∀ a b c m,
      raisedCurvature (g 0) (ordinaryMetricInverse (g 0)) x a b c m = 0 := by
    intro x hx a b c m
    unfold raisedCurvature
    have hda : coordPartial a (fun y => connection (g 0) (ordinaryMetricInverse (g 0)) y b c m) x = 0 := by
      have hev : (fun y => connection (g 0) (ordinaryMetricInverse (g 0)) y b c m) =ᶠ[𝓝 x]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hconn y hy b c m
      rw [lc_coordPartial_congr hev a, lc_coordPartial_const]
    have hdb : coordPartial b (fun y => connection (g 0) (ordinaryMetricInverse (g 0)) y a c m) x = 0 := by
      have hev : (fun y => connection (g 0) (ordinaryMetricInverse (g 0)) y a c m) =ᶠ[𝓝 x]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hconn y hy a c m
      rw [lc_coordPartial_congr hev b, lc_coordPartial_const]
    simp only [hda, hdb, hconn x hx, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
  have hcurv : ∀ x ∈ U, ∀ a b c d,
      curvature (g 0) (ordinaryMetricInverse (g 0)) x a b c d = 0 := by
    intro x hx a b c d
    simp only [curvature, hraised x hx, mul_zero, Finset.sum_const_zero]
  have hric : ∀ x ∈ U, ∀ b c, generationRicci (g 0) x b c = 0 := by
    intro x hx b c
    simp only [generationRicci, WaveMetricGeometry.ricci, hcurv x hx, mul_zero, Finset.sum_const_zero]
  have htr : ∀ x ∈ U, generationEinsteinTrace (g 0) x = 0 := by
    intro x hx
    simp only [generationEinsteinTrace, hric x hx, mul_zero, Finset.sum_const_zero, zero_div]
  exact ⟨hfirst, hlow, hconn, hraised, hcurv, hric, htr⟩

private theorem lc_connection_shift [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) {N : ℕ}
    {g₁ g₂ : ℂ → MetricField}
    (hg₁ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x))
    (hg₂ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x))
    (hg₁0 : ∀ x ∈ U, g₁ 0 x = FixedTangent.metric)
    (heq : ∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) :
    let h : MetricField := fun x a b => ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1)
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun y => h y a b) x) ∧
    (∀ x ∈ U, ∀ b c m,
      jetTrunc N (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c m) =
        jetTrunc N (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c m) ∧
      ampTaylorCoeff (fun ε =>
        connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c m -
          connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c m) (N + 1) =
        ∑ n : Index, FixedTangent.metricInverse m n * lowerConnection (metricFirst h x) b c n) := by
  intro h
  have hflat := lc_flat_zero_values hU hg₁0
  have hhAn : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun y => h y a b) x := by
    intro x hx a b
    exact lc_ampTaylorCoeff_analyticAt_x ((hg₂ x hx a b).fun_sub (hg₁ x hx a b)) (N + 1)
  have hdet₁ (x : MPt) (hx : x ∈ U) : (g₁ 0 x).det ≠ 0 := by
    rw [hg₁0 x hx]; exact lc_eta_det_ne_zero
  have hg₂0 (x : MPt) (hx : x ∈ U) : g₂ 0 x = FixedTangent.metric := by
    rw [← hg₁0 x hx]
    ext a b
    have h0 := (lc_jetTrunc_eq_iff N _ _).mp (heq x hx a b) 0 (Nat.zero_le N)
    rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h0
  have hdet₂ (x : MPt) (hx : x ∈ U) : (g₂ 0 x).det ≠ 0 := by
    rw [hg₂0 x hx]; exact lc_eta_det_ne_zero
  have hfirst_eq : ∀ x ∈ U, ∀ i b c,
      (∀ k, k ≤ N → ampTaylorCoeff (fun ε => metricFirst (g₂ ε) x i b c) k =
        ampTaylorCoeff (fun ε => metricFirst (g₁ ε) x i b c) k) ∧
      ampTaylorCoeff (fun ε => metricFirst (g₂ ε) x i b c - metricFirst (g₁ ε) x i b c) (N + 1) =
        metricFirst h x i b c := by
    intro x hx i b c
    refine ⟨fun k hk => ?_, ?_⟩
    · unfold metricFirst
      rw [lc_ampTaylorCoeff_coordPartial (hg₂ x hx b c) i k,
        lc_ampTaylorCoeff_coordPartial (hg₁ x hx b c) i k]
      apply lc_coordPartial_congr _ i
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (lc_jetTrunc_eq_iff N _ _).mp (heq y hy b c) k hk
    · unfold metricFirst
      rw [lc_ampTaylorCoeff_sub
        (lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hg₂ x hx b c) i))
        (lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hg₁ x hx b c) i)) (N + 1),
        lc_ampTaylorCoeff_coordPartial (hg₂ x hx b c) i (N + 1),
        lc_ampTaylorCoeff_coordPartial (hg₁ x hx b c) i (N + 1),
        ← lc_coordPartial_sub (lc_ampTaylorCoeff_analyticAt_x (hg₂ x hx b c) (N + 1))
          (lc_ampTaylorCoeff_analyticAt_x (hg₁ x hx b c) (N + 1)) i]
      apply lc_coordPartial_congr _ i
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (lc_ampTaylorCoeff_sub (lc_analyticAt_slice_eps (hg₂ y hy b c))
        (lc_analyticAt_slice_eps (hg₁ y hy b c)) (N + 1)).symm
  have hlow_eq : ∀ x ∈ U, ∀ b c n,
      (∀ k, k ≤ N → ampTaylorCoeff (fun ε => lowerConnection (metricFirst (g₂ ε) x) b c n) k =
        ampTaylorCoeff (fun ε => lowerConnection (metricFirst (g₁ ε) x) b c n) k) ∧
      ampTaylorCoeff (fun ε => lowerConnection (metricFirst (g₂ ε) x) b c n -
        lowerConnection (metricFirst (g₁ ε) x) b c n) (N + 1) =
        lowerConnection (metricFirst h x) b c n := by
    intro x hx b c n
    have hA2 (i j l : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_metricFirst (hg₂ x hx) i j l)
    have hA1 (i j l : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_metricFirst (hg₁ x hx) i j l)
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [lowerConnection]
      rw [lc_ampTaylorCoeff_div_const (((hA2 b c n).fun_add (hA2 c b n)).fun_sub (hA2 n b c)) 2 k,
        lc_ampTaylorCoeff_div_const (((hA1 b c n).fun_add (hA1 c b n)).fun_sub (hA1 n b c)) 2 k,
        lc_ampTaylorCoeff_sub ((hA2 b c n).fun_add (hA2 c b n)) (hA2 n b c) k,
        lc_ampTaylorCoeff_sub ((hA1 b c n).fun_add (hA1 c b n)) (hA1 n b c) k,
        lc_ampTaylorCoeff_add (hA2 b c n) (hA2 c b n) k,
        lc_ampTaylorCoeff_add (hA1 b c n) (hA1 c b n) k,
        (hfirst_eq x hx b c n).1 k hk, (hfirst_eq x hx c b n).1 k hk, (hfirst_eq x hx n b c).1 k hk]
    · have hsub : (fun ε => lowerConnection (metricFirst (g₂ ε) x) b c n -
          lowerConnection (metricFirst (g₁ ε) x) b c n) =
          fun ε => ((metricFirst (g₂ ε) x b c n - metricFirst (g₁ ε) x b c n) +
            (metricFirst (g₂ ε) x c b n - metricFirst (g₁ ε) x c b n) -
            (metricFirst (g₂ ε) x n b c - metricFirst (g₁ ε) x n b c)) / 2 := by
        funext ε; unfold lowerConnection; ring
      rw [hsub,
        lc_ampTaylorCoeff_div_const
          ((((hA2 b c n).fun_sub (hA1 b c n)).fun_add ((hA2 c b n).fun_sub (hA1 c b n))).fun_sub
            ((hA2 n b c).fun_sub (hA1 n b c))) 2 (N + 1),
        lc_ampTaylorCoeff_sub
          (((hA2 b c n).fun_sub (hA1 b c n)).fun_add ((hA2 c b n).fun_sub (hA1 c b n)))
          ((hA2 n b c).fun_sub (hA1 n b c)) (N + 1),
        lc_ampTaylorCoeff_add ((hA2 b c n).fun_sub (hA1 b c n))
          ((hA2 c b n).fun_sub (hA1 c b n)) (N + 1),
        (hfirst_eq x hx b c n).2, (hfirst_eq x hx c b n).2, (hfirst_eq x hx n b c).2]
      rfl
  refine ⟨hhAn, fun x hx b c m => ?_⟩
  have hinv_eq : ∀ p q, ∀ k, k ≤ N →
      ampTaylorCoeff (fun ε => ordinaryMetricInverse (g₂ ε) x p q) k =
        ampTaylorCoeff (fun ε => ordinaryMetricInverse (g₁ ε) x p q) k := fun p q =>
    (lc_jetTrunc_eq_iff N _ _).mp (lc_inverse_jetTrunc_eq
      (fun i j => lc_analyticAt_slice_eps (hg₁ x hx i j))
      (fun i j => lc_analyticAt_slice_eps (hg₂ x hx i j))
      (hdet₁ x hx) (heq x hx) p q)
  have hI1 (p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg₁ x hx) (hdet₁ x hx) p q)
  have hI2 (p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg₂ x hx) (hdet₂ x hx) p q)
  have hL1 (n : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_lowerConnection (hg₁ x hx) b c n)
  have hL2 (n : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_lowerConnection (hg₂ x hx) b c n)
  have hterm (n : Index) := lc_ampTaylorCoeff_mul_shift (hI1 m n) (hI2 m n) (hL1 n) (hL2 n)
    (hinv_eq m n) (hlow_eq x hx b c n).1
  constructor
  · rw [lc_jetTrunc_eq_iff]
    intro k hk
    simp only [connection, Matrix.mulVec, dotProduct]
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun n _ => (hI2 m n).fun_mul (hL2 n)) k,
      lc_ampTaylorCoeff_sum Finset.univ _ (fun n _ => (hI1 m n).fun_mul (hL1 n)) k]
    exact Finset.sum_congr rfl fun n _ => (hterm n).1 k hk
  · have hsub : (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c m -
        connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c m) =
        fun ε => ∑ n : Index,
          (ordinaryMetricInverse (g₂ ε) x m n * lowerConnection (metricFirst (g₂ ε) x) b c n -
            ordinaryMetricInverse (g₁ ε) x m n * lowerConnection (metricFirst (g₁ ε) x) b c n) := by
      funext ε
      simp only [connection, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
    rw [hsub, lc_ampTaylorCoeff_sum Finset.univ _
      (fun n _ => ((hI2 m n).fun_mul (hL2 n)).fun_sub ((hI1 m n).fun_mul (hL1 n))) (N + 1)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [(hterm n).2, hflat.2.1 x hx b c n, mul_zero, zero_add, (hlow_eq x hx b c n).2]
    change ordinaryMetricInverse (g₁ 0) x m n * _ = _
    simp only [ordinaryMetricInverse, hg₁0 x hx, lc_eta_inv]

/-- Master linearized curvature shift theorem: for any jointly analytic metric families `g₁, g₂`
on open `U` with `g₁ 0 x = η` and `g₂ ≡ g₁ (mod ε^{N+1})`:
* `h(x) := [ε^{N+1}](g₂ - g₁)` is analytic on `U`,
* `curvature`, `generationRicci`, `generationEinsteinTrace`, `generationTraceFreeSchouten` all
  agree mod `ε^{N+1}`,
* their order-`(N + 1)` shifts equal the exact linearized operators `linear (metricSecond h)`,
  `ft13LinRicci h`, `ft13LinEinsteinTrace h`, and `ft13LinSchoutenTF h`,
* and when `0 ∈ U` and `h_poly : D5Tensor` matches the degree-`(m + 2)` radial Taylor polynomial
  of `h`, the degree-`m` radial Taylor polynomial of `ft13LinSchoutenTF h` equals `d5SchoutenTF h_poly`. -/
private theorem ft13_linearized_curvature_shift [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) {N : ℕ}
    {g₁ g₂ : ℂ → MetricField}
    (hg₁ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x))
    (hg₂ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x))
    (hg₁0 : ∀ x ∈ U, g₁ 0 x = FixedTangent.metric)
    (heq : ∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) :
    let h : MetricField := fun x a b => ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1)
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun y => h y a b) x) ∧
    (∀ x ∈ U, ∀ a b c d,
      jetTrunc N (fun ε => curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d) =
        jetTrunc N (fun ε => curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) ∧
      ampTaylorCoeff (fun ε =>
        curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d -
          curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) (N + 1) =
        CoordinateCurvature.linear (metricSecond h x) a b c d) ∧
    (∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationRicci (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationRicci (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε => generationRicci (g₂ ε) x b c - generationRicci (g₁ ε) x b c) (N + 1) =
        ft13LinRicci h x b c) ∧
    (∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) =
        ft13LinEinsteinTrace h x) ∧
    (∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationTraceFreeSchouten (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε =>
        generationTraceFreeSchouten (g₂ ε) x b c - generationTraceFreeSchouten (g₁ ε) x b c) (N + 1) =
        ft13LinSchoutenTF h x b c) ∧
    ((0 : MPt) ∈ U → ∀ (m : ℕ) (h_poly : D5Tensor),
      (∀ a b x, MvPolynomial.eval x (h_poly a b) = ampTaylorCoeff (fun t : ℂ => h (t • x) a b) (m + 2)) →
      ∀ b c x, ampTaylorCoeff (fun t : ℂ => ft13LinSchoutenTF h (t • x) b c) m =
        MvPolynomial.eval x (d5SchoutenTF h_poly b c)) := by
  intro h
  have hflat := lc_flat_zero_values hU hg₁0
  obtain ⟨hhAn, hconn⟩ := lc_connection_shift hU hg₁ hg₂ hg₁0 heq
  have hdet₁ (x : MPt) (hx : x ∈ U) : (g₁ 0 x).det ≠ 0 := by
    rw [hg₁0 x hx]; exact lc_eta_det_ne_zero
  have hg₂0 (x : MPt) (hx : x ∈ U) : g₂ 0 x = FixedTangent.metric := by
    rw [← hg₁0 x hx]
    ext a b
    have h0 := (lc_jetTrunc_eq_iff N _ _).mp (heq x hx a b) 0 (Nat.zero_le N)
    rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h0
  have hdet₂ (x : MPt) (hx : x ∈ U) : (g₂ 0 x).det ≠ 0 := by
    rw [hg₂0 x hx]; exact lc_eta_det_ne_zero
  have hraised : ∀ x ∈ U, ∀ a b c m,
      jetTrunc N (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m) =
        jetTrunc N (fun ε => raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) ∧
      ampTaylorCoeff (fun ε =>
        raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m -
          raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) (N + 1) =
        ∑ n : Index, FixedTangent.metricInverse m n *
          (derivativeLowerConnection (metricSecond h x) a b c n -
            derivativeLowerConnection (metricSecond h x) b a c n) := by
    intro x hx a b c m
    have hG1 (p q r : Index) := lc_analyticAt_joint_connection (hg₁ x hx) (hdet₁ x hx) p q r
    have hG2 (p q r : Index) := lc_analyticAt_joint_connection (hg₂ x hx) (hdet₂ x hx) p q r
    have hG1e (p q r : Index) := lc_analyticAt_slice_eps (hG1 p q r)
    have hG2e (p q r : Index) := lc_analyticAt_slice_eps (hG2 p q r)
    have hderiv_shift (i p q : Index) :
        (∀ k, k ≤ N →
          ampTaylorCoeff (fun ε => coordPartial i (fun y =>
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y p q m) x) k =
          ampTaylorCoeff (fun ε => coordPartial i (fun y =>
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y p q m) x) k) ∧
        ampTaylorCoeff (fun ε =>
          coordPartial i (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y p q m) x -
          coordPartial i (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y p q m) x) (N + 1) =
          ∑ n : Index, FixedTangent.metricInverse m n *
            derivativeLowerConnection (metricSecond h x) i p q n := by
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [lc_ampTaylorCoeff_coordPartial (hG2 p q m) i k,
          lc_ampTaylorCoeff_coordPartial (hG1 p q m) i k]
        apply lc_coordPartial_congr _ i
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (lc_jetTrunc_eq_iff N _ _).mp (hconn y hy p q m).1 k hk
      · rw [lc_ampTaylorCoeff_sub
            (lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hG2 p q m) i))
            (lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hG1 p q m) i)) (N + 1),
          lc_ampTaylorCoeff_coordPartial (hG2 p q m) i (N + 1),
          lc_ampTaylorCoeff_coordPartial (hG1 p q m) i (N + 1),
          ← lc_coordPartial_sub (lc_ampTaylorCoeff_analyticAt_x (hG2 p q m) (N + 1))
            (lc_ampTaylorCoeff_analyticAt_x (hG1 p q m) (N + 1)) i]
        have hev : (fun y => ampTaylorCoeff (fun ε =>
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y p q m) (N + 1) -
            ampTaylorCoeff (fun ε =>
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y p q m) (N + 1)) =ᶠ[𝓝 x]
            (fun y => ∑ n : Index, FixedTangent.metricInverse m n *
              lowerConnection (metricFirst h y) p q n) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          rw [← lc_ampTaylorCoeff_sub
            (lc_analyticAt_slice_eps (lc_analyticAt_joint_connection (hg₂ y hy) (hdet₂ y hy) p q m))
            (lc_analyticAt_slice_eps (lc_analyticAt_joint_connection (hg₁ y hy) (hdet₁ y hy) p q m)) (N + 1)]
          exact (hconn y hy p q m).2
        have hlowAn (n : Index) : AnalyticAt ℂ (fun y => lowerConnection (metricFirst h y) p q n) x :=
          lc_analyticAt_div_const (((lc_analyticAt_coordPartial (hhAn x hx q n) p).fun_add
            (lc_analyticAt_coordPartial (hhAn x hx p n) q)).fun_sub
            (lc_analyticAt_coordPartial (hhAn x hx p q) n)) 2
        have hsumAn : ∀ n ∈ (Finset.univ : Finset Index),
            AnalyticAt ℂ (fun y => FixedTangent.metricInverse m n * lowerConnection (metricFirst h y) p q n) x :=
          fun n _ => analyticAt_const.fun_mul (hlowAn n)
        rw [lc_coordPartial_congr hev i]
        refine (lc_coordPartial_sum Finset.univ
          (fun n y => FixedTangent.metricInverse m n * lowerConnection (metricFirst h y) p q n)
          hsumAn i).trans ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [lc_coordPartial_const_mul (FixedTangent.metricInverse m n) (hlowAn n) i]
        congr 1
        have hm1 (p' q' n' : Index) : AnalyticAt ℂ (fun y => metricFirst h y p' q' n') x :=
          lc_analyticAt_coordPartial (hhAn x hx q' n') p'
        simp only [lowerConnection, derivativeLowerConnection, metricSecond]
        rw [lc_coordPartial_div_const
            (((hm1 p q n).fun_add (hm1 q p n)).fun_sub (hm1 n p q)) 2 i,
          lc_coordPartial_sub ((hm1 p q n).fun_add (hm1 q p n)) (hm1 n p q) i,
          lc_coordPartial_add (hm1 p q n) (hm1 q p n) i]
    have hquad (n : Index) :
        (∀ k, k ≤ N →
          ampTaylorCoeff (fun ε =>
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
              connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
              connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n) k =
          ampTaylorCoeff (fun ε =>
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n -
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n) k) ∧
        ampTaylorCoeff (fun ε =>
          (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
          connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n) -
          (connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n -
          connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n)) (N + 1) = 0 := by
      have hp1 := lc_ampTaylorCoeff_mul_shift (hG1e a n m) (hG2e a n m) (hG1e b c n) (hG2e b c n)
        ((lc_jetTrunc_eq_iff N _ _).mp (hconn x hx a n m).1)
        ((lc_jetTrunc_eq_iff N _ _).mp (hconn x hx b c n).1)
      have hp2 := lc_ampTaylorCoeff_mul_shift (hG1e b n m) (hG2e b n m) (hG1e a c n) (hG2e a c n)
        ((lc_jetTrunc_eq_iff N _ _).mp (hconn x hx b n m).1)
        ((lc_jetTrunc_eq_iff N _ _).mp (hconn x hx a c n).1)
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [lc_ampTaylorCoeff_sub ((hG2e a n m).fun_mul (hG2e b c n)) ((hG2e b n m).fun_mul (hG2e a c n)) k,
          lc_ampTaylorCoeff_sub ((hG1e a n m).fun_mul (hG1e b c n)) ((hG1e b n m).fun_mul (hG1e a c n)) k,
          hp1.1 k hk, hp2.1 k hk]
      · have hre : (fun ε =>
            (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
              connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
              connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n) -
            (connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n -
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n)) =
            fun ε =>
              (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
                connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
                connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n) -
              (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
                connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n -
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
                connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n) := by
          funext ε; ring
        rw [hre, lc_ampTaylorCoeff_sub
            (((hG2e a n m).fun_mul (hG2e b c n)).fun_sub ((hG1e a n m).fun_mul (hG1e b c n)))
            (((hG2e b n m).fun_mul (hG2e a c n)).fun_sub ((hG1e b n m).fun_mul (hG1e a c n))) (N + 1),
          hp1.2, hp2.2, hflat.2.2.1 x hx a n m, hflat.2.2.1 x hx b c n,
          hflat.2.2.1 x hx b n m, hflat.2.2.1 x hx a c n]
        ring
    have hda := hderiv_shift a b c
    have hdb := hderiv_shift b a c
    have hda2 := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hG2 b c m) a)
    have hdb2 := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hG2 a c m) b)
    have hda1 := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hG1 b c m) a)
    have hdb1 := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hG1 a c m) b)
    have hq2 := Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((hG2e a n m).fun_mul (hG2e b c n)).fun_sub ((hG2e b n m).fun_mul (hG2e a c n))
    have hq1 := Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((hG1e a n m).fun_mul (hG1e b c n)).fun_sub ((hG1e b n m).fun_mul (hG1e a c n))
    constructor
    · rw [lc_jetTrunc_eq_iff]
      intro k hk
      unfold raisedCurvature
      rw [lc_ampTaylorCoeff_add (hda2.fun_sub hdb2) hq2 k,
        lc_ampTaylorCoeff_add (hda1.fun_sub hdb1) hq1 k,
        lc_ampTaylorCoeff_sub hda2 hdb2 k, lc_ampTaylorCoeff_sub hda1 hdb1 k,
        hda.1 k hk, hdb.1 k hk,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun n _ =>
          ((hG2e a n m).fun_mul (hG2e b c n)).fun_sub ((hG2e b n m).fun_mul (hG2e a c n))) k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun n _ =>
          ((hG1e a n m).fun_mul (hG1e b c n)).fun_sub ((hG1e b n m).fun_mul (hG1e a c n))) k]
      congr 1
      exact Finset.sum_congr rfl fun n _ => (hquad n).1 k hk
    · have hre : (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m -
          raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) =
          fun ε =>
            ((coordPartial a (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y b c m) x -
              coordPartial a (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y b c m) x) -
             (coordPartial b (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a c m) x -
              coordPartial b (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a c m) x)) +
            ∑ n : Index,
              ((connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
                connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
              connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
                connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n) -
              (connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
                connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n -
              connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
                connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n)) := by
        funext ε
        unfold raisedCurvature
        simp only [Finset.sum_sub_distrib]
        ring
      rw [hre, lc_ampTaylorCoeff_add ((hda2.fun_sub hda1).fun_sub (hdb2.fun_sub hdb1))
          (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            (((hG2e a n m).fun_mul (hG2e b c n)).fun_sub ((hG2e b n m).fun_mul (hG2e a c n))).fun_sub
            (((hG1e a n m).fun_mul (hG1e b c n)).fun_sub ((hG1e b n m).fun_mul (hG1e a c n)))) (N + 1),
        lc_ampTaylorCoeff_sub (hda2.fun_sub hda1) (hdb2.fun_sub hdb1) (N + 1),
        hda.2, hdb.2, lc_ampTaylorCoeff_sum Finset.univ _ (fun n _ =>
          (((hG2e a n m).fun_mul (hG2e b c n)).fun_sub ((hG2e b n m).fun_mul (hG2e a c n))).fun_sub
          (((hG1e a n m).fun_mul (hG1e b c n)).fun_sub ((hG1e b n m).fun_mul (hG1e a c n)))) (N + 1)]
      have hq0 : (∑ n : Index, ampTaylorCoeff (fun ε =>
          (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
          connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n) -
          (connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n -
          connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n)) (N + 1)) = 0 :=
        Finset.sum_eq_zero fun n _ => (hquad n).2
      rw [hq0, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
  have hcurv : ∀ x ∈ U, ∀ a b c d,
      jetTrunc N (fun ε => curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d) =
        jetTrunc N (fun ε => curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) ∧
      ampTaylorCoeff (fun ε =>
        curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d -
          curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) (N + 1) =
        CoordinateCurvature.linear (metricSecond h x) a b c d := by
    intro x hx a b c d
    have hg1e (p q : Index) := lc_analyticAt_slice_eps (hg₁ x hx p q)
    have hg2e (p q : Index) := lc_analyticAt_slice_eps (hg₂ x hx p q)
    have hR1e (m : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_raisedCurvature (hg₁ x hx) (hdet₁ x hx) a b c m)
    have hR2e (m : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_raisedCurvature (hg₂ x hx) (hdet₂ x hx) a b c m)
    have hterm (m : Index) := lc_ampTaylorCoeff_mul_shift (hg1e d m) (hg2e d m) (hR1e m) (hR2e m)
      ((lc_jetTrunc_eq_iff N _ _).mp (heq x hx d m))
      ((lc_jetTrunc_eq_iff N _ _).mp (hraised x hx a b c m).1)
    constructor
    · rw [lc_jetTrunc_eq_iff]
      intro k hk
      unfold curvature
      rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ => (hg2e d m).fun_mul (hR2e m)) k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ => (hg1e d m).fun_mul (hR1e m)) k]
      exact Finset.sum_congr rfl fun m _ => (hterm m).1 k hk
    · have hsub : (fun ε => curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d -
          curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) =
          fun ε => ∑ m : Index,
            (g₂ ε x d m * raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m -
              g₁ ε x d m * raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) := by
        funext ε; unfold curvature; rw [Finset.sum_sub_distrib]
      rw [hsub, lc_ampTaylorCoeff_sum Finset.univ _
        (fun m _ => ((hg2e d m).fun_mul (hR2e m)).fun_sub ((hg1e d m).fun_mul (hR1e m))) (N + 1)]
      calc
        (∑ m : Index, ampTaylorCoeff (fun ε =>
            g₂ ε x d m * raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m -
              g₁ ε x d m * raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) (N + 1))
            = ∑ m : Index, FixedTangent.metric d m *
                ∑ n : Index, FixedTangent.metricInverse m n *
                  (derivativeLowerConnection (metricSecond h x) a b c n -
                    derivativeLowerConnection (metricSecond h x) b a c n) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [(hterm m).2, hflat.2.2.2.1 x hx a b c m, mul_zero, zero_add,
            (hraised x hx a b c m).2, hg₁0 x hx]
        _ = ∑ n : Index, (∑ m : Index, FixedTangent.metric d m * FixedTangent.metricInverse m n) *
              (derivativeLowerConnection (metricSecond h x) a b c n -
                derivativeLowerConnection (metricSecond h x) b a c n) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        _ = derivativeLowerConnection (metricSecond h x) a b c d -
              derivativeLowerConnection (metricSecond h x) b a c d := by
          have hdelta (n : Index) :
              (∑ m : Index, FixedTangent.metric d m * FixedTangent.metricInverse m n) =
                if d = n then 1 else 0 := by
            rw [FixedTangent.metricInverse_eq_metric]
            have h := congrFun (congrFun FixedTangent.metric_mul_self d) n
            simpa only [Matrix.mul_apply, Matrix.one_apply] using h
          simp_rw [hdelta, ite_mul, one_mul, zero_mul]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = CoordinateCurvature.linear (metricSecond h x) a b c d := by
          have hcomm : metricSecond h x a b c d = metricSecond h x b a c d :=
            lc_coordPartial_comm (hhAn x hx c d) a b
          unfold derivativeLowerConnection CoordinateCurvature.linear
          rw [hcomm]
          ring
  have hric : ∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationRicci (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationRicci (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε => generationRicci (g₂ ε) x b c - generationRicci (g₁ ε) x b c) (N + 1) =
        ft13LinRicci h x b c := by
    intro x hx b c
    have hinv_eq (p q : Index) := (lc_jetTrunc_eq_iff N _ _).mp (lc_inverse_jetTrunc_eq
      (fun i j => lc_analyticAt_slice_eps (hg₁ x hx i j))
      (fun i j => lc_analyticAt_slice_eps (hg₂ x hx i j))
      (hdet₁ x hx) (heq x hx) p q)
    have hI1 (p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg₁ x hx) (hdet₁ x hx) p q)
    have hI2 (p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg₂ x hx) (hdet₂ x hx) p q)
    have hC1 (a d : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_curvature (hg₁ x hx) (hdet₁ x hx) a b c d)
    have hC2 (a d : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_curvature (hg₂ x hx) (hdet₂ x hx) a b c d)
    have hterm (a d : Index) := lc_ampTaylorCoeff_mul_shift (hI1 a d) (hI2 a d) (hC1 a d) (hC2 a d)
      (hinv_eq a d) ((lc_jetTrunc_eq_iff N _ _).mp (hcurv x hx a b c d).1)
    constructor
    · rw [lc_jetTrunc_eq_iff]
      intro k hk
      unfold generationRicci WaveMetricGeometry.ricci
      rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d _ => (hI2 a d).fun_mul (hC2 a d)) k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d _ => (hI1 a d).fun_mul (hC1 a d)) k]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun d _ => (hI2 a d).fun_mul (hC2 a d)) k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun d _ => (hI1 a d).fun_mul (hC1 a d)) k]
      exact Finset.sum_congr rfl fun d _ => (hterm a d).1 k hk
    · have hsub : (fun ε => generationRicci (g₂ ε) x b c - generationRicci (g₁ ε) x b c) =
          fun ε => ∑ a : Index, ∑ d : Index,
            (ordinaryMetricInverse (g₂ ε) x a d * curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d -
              ordinaryMetricInverse (g₁ ε) x a d * curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) := by
        funext ε
        unfold generationRicci WaveMetricGeometry.ricci
        simp only [Finset.sum_sub_distrib]
      rw [hsub, lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          ((hI2 a d).fun_mul (hC2 a d)).fun_sub ((hI1 a d).fun_mul (hC1 a d))) (N + 1)]
      unfold ft13LinRicci
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun d _ =>
        ((hI2 a d).fun_mul (hC2 a d)).fun_sub ((hI1 a d).fun_mul (hC1 a d))) (N + 1)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [(hterm a d).2, hflat.2.2.2.2.1 x hx a b c d, mul_zero, zero_add,
        (hcurv x hx a b c d).2]
      change ordinaryMetricInverse (g₁ 0) x a d * _ = _
      simp only [ordinaryMetricInverse, hg₁0 x hx, lc_eta_inv]
  have htr : ∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) =
        ft13LinEinsteinTrace h x := by
    intro x hx
    have hinv_eq (p q : Index) := (lc_jetTrunc_eq_iff N _ _).mp (lc_inverse_jetTrunc_eq
      (fun i j => lc_analyticAt_slice_eps (hg₁ x hx i j))
      (fun i j => lc_analyticAt_slice_eps (hg₂ x hx i j))
      (hdet₁ x hx) (heq x hx) p q)
    have hI1 (p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg₁ x hx) (hdet₁ x hx) p q)
    have hI2 (p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg₂ x hx) (hdet₂ x hx) p q)
    have hR1 (b c : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_ricci (hg₁ x hx) (hdet₁ x hx) b c)
    have hR2 (b c : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_ricci (hg₂ x hx) (hdet₂ x hx) b c)
    have hterm (b c : Index) := lc_ampTaylorCoeff_mul_shift (hI1 b c) (hI2 b c) (hR1 b c) (hR2 b c)
      (hinv_eq b c) ((lc_jetTrunc_eq_iff N _ _).mp (hric x hx b c).1)
    constructor
    · rw [lc_jetTrunc_eq_iff]
      intro k hk
      unfold generationEinsteinTrace
      rw [lc_ampTaylorCoeff_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b _ => (hI2 a b).fun_mul (hR2 a b)) 4 k,
        lc_ampTaylorCoeff_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b _ => (hI1 a b).fun_mul (hR1 a b)) 4 k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b _ => (hI2 a b).fun_mul (hR2 a b)) k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b _ => (hI1 a b).fun_mul (hR1 a b)) k]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun b _ => (hI2 a b).fun_mul (hR2 a b)) k,
        lc_ampTaylorCoeff_sum Finset.univ _ (fun b _ => (hI1 a b).fun_mul (hR1 a b)) k]
      exact Finset.sum_congr rfl fun b _ => (hterm a b).1 k hk
    · have hsub : (fun ε => generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) =
          fun ε => (∑ a : Index, ∑ b : Index,
            (ordinaryMetricInverse (g₂ ε) x a b * generationRicci (g₂ ε) x a b -
              ordinaryMetricInverse (g₁ ε) x a b * generationRicci (g₁ ε) x a b)) / 4 := by
        funext ε
        unfold generationEinsteinTrace
        simp only [Finset.sum_sub_distrib, sub_div]
      rw [hsub, lc_ampTaylorCoeff_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b _ =>
              ((hI2 a b).fun_mul (hR2 a b)).fun_sub ((hI1 a b).fun_mul (hR1 a b))) 4 (N + 1),
        lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b _ =>
              ((hI2 a b).fun_mul (hR2 a b)).fun_sub ((hI1 a b).fun_mul (hR1 a b))) (N + 1)]
      unfold ft13LinEinsteinTrace
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun b _ =>
        ((hI2 a b).fun_mul (hR2 a b)).fun_sub ((hI1 a b).fun_mul (hR1 a b))) (N + 1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(hterm a b).2, hflat.2.2.2.2.2.1 x hx a b, mul_zero, zero_add, (hric x hx a b).2]
      change ordinaryMetricInverse (g₁ 0) x a b * _ = _
      simp only [ordinaryMetricInverse, hg₁0 x hx, lc_eta_inv]
  have hsch : ∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationTraceFreeSchouten (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε =>
        generationTraceFreeSchouten (g₂ ε) x b c - generationTraceFreeSchouten (g₁ ε) x b c) (N + 1) =
        ft13LinSchoutenTF h x b c := by
    intro x hx b c
    have hR1 := lc_analyticAt_slice_eps (lc_analyticAt_joint_ricci (hg₁ x hx) (hdet₁ x hx) b c)
    have hR2 := lc_analyticAt_slice_eps (lc_analyticAt_joint_ricci (hg₂ x hx) (hdet₂ x hx) b c)
    have hT1 := lc_analyticAt_slice_eps (lc_analyticAt_joint_einsteinTrace (hg₁ x hx) (hdet₁ x hx))
    have hT2 := lc_analyticAt_slice_eps (lc_analyticAt_joint_einsteinTrace (hg₂ x hx) (hdet₂ x hx))
    have hg1e := lc_analyticAt_slice_eps (hg₁ x hx b c)
    have hg2e := lc_analyticAt_slice_eps (hg₂ x hx b c)
    have hprod := lc_ampTaylorCoeff_mul_shift hT1 hT2 hg1e hg2e
      ((lc_jetTrunc_eq_iff N _ _).mp (htr x hx).1)
      ((lc_jetTrunc_eq_iff N _ _).mp (heq x hx b c))
    constructor
    · rw [lc_jetTrunc_eq_iff]
      intro k hk
      unfold generationTraceFreeSchouten
      rw [lc_ampTaylorCoeff_div_const (hR2.fun_sub (hT2.fun_mul hg2e)) 2 k,
        lc_ampTaylorCoeff_div_const (hR1.fun_sub (hT1.fun_mul hg1e)) 2 k,
        lc_ampTaylorCoeff_sub hR2 (hT2.fun_mul hg2e) k,
        lc_ampTaylorCoeff_sub hR1 (hT1.fun_mul hg1e) k,
        (lc_jetTrunc_eq_iff N _ _).mp (hric x hx b c).1 k hk, hprod.1 k hk]
    · have hsub : (fun ε => generationTraceFreeSchouten (g₂ ε) x b c -
          generationTraceFreeSchouten (g₁ ε) x b c) =
          fun ε => ((generationRicci (g₂ ε) x b c - generationRicci (g₁ ε) x b c) -
            (generationEinsteinTrace (g₂ ε) x * g₂ ε x b c -
              generationEinsteinTrace (g₁ ε) x * g₁ ε x b c)) / 2 := by
        funext ε; unfold generationTraceFreeSchouten; ring
      rw [hsub, lc_ampTaylorCoeff_div_const ((hR2.fun_sub hR1).fun_sub
          ((hT2.fun_mul hg2e).fun_sub (hT1.fun_mul hg1e))) 2 (N + 1),
        lc_ampTaylorCoeff_sub (hR2.fun_sub hR1) ((hT2.fun_mul hg2e).fun_sub (hT1.fun_mul hg1e)) (N + 1),
        (hric x hx b c).2, hprod.2, hflat.2.2.2.2.2.2 x hx, zero_mul, add_zero,
        (htr x hx).2, hg₁0 x hx]
      rfl
  refine ⟨hhAn, hcurv, hric, htr, hsch, ?_⟩
  intro h0U m h_poly hp b c x
  have h2 (i j p q : Index) :
      ampTaylorCoeff (fun t : ℂ => metricSecond h (t • x) i j p q) m =
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j (h_poly p q))) := by
    have h := lc_iterCoordPartial_taylor (hhAn 0 h0U p q) [i, j] m (h_poly p q)
      (fun y => by simpa only [List.length_cons, List.length_nil, Nat.add_comm] using hp p q y) x
    exact h.symm
  have hAnSec (i j p q : Index) : AnalyticAt ℂ (fun t : ℂ => metricSecond h (t • x) i j p q) 0 := by
    have hAn : AnalyticAt ℂ (fun y => metricSecond h y i j p q) ((0 : ℂ) • x) := by
      rw [zero_smul]
      exact lc_analyticAt_coordPartial (lc_analyticAt_coordPartial (hhAn 0 h0U p q) j) i
    exact hAn.comp (g := fun y => metricSecond h y i j p q) (f := fun t : ℂ => t • x)
      (analyticAt_id.fun_smul analyticAt_const)
  have hLinRiem (a₁ b₁ c₁ d₁ : Index) :
      ampTaylorCoeff (fun t : ℂ => CoordinateCurvature.linear (metricSecond h (t • x)) a₁ b₁ c₁ d₁) m =
        MvPolynomial.eval x (d5LinRiemann h_poly a₁ b₁ c₁ d₁) := by
    unfold CoordinateCurvature.linear
    rw [lc_ampTaylorCoeff_div_const
          ((((hAnSec a₁ c₁ b₁ d₁).fun_add (hAnSec b₁ d₁ a₁ c₁)).fun_sub
            (hAnSec a₁ d₁ b₁ c₁)).fun_sub (hAnSec b₁ c₁ a₁ d₁)) 2 m,
      lc_ampTaylorCoeff_sub
        (((hAnSec a₁ c₁ b₁ d₁).fun_add (hAnSec b₁ d₁ a₁ c₁)).fun_sub (hAnSec a₁ d₁ b₁ c₁))
        (hAnSec b₁ c₁ a₁ d₁) m,
      lc_ampTaylorCoeff_sub
        ((hAnSec a₁ c₁ b₁ d₁).fun_add (hAnSec b₁ d₁ a₁ c₁))
        (hAnSec a₁ d₁ b₁ c₁) m,
      lc_ampTaylorCoeff_add (hAnSec a₁ c₁ b₁ d₁) (hAnSec b₁ d₁ a₁ c₁) m,
      h2 a₁ c₁ b₁ d₁, h2 b₁ d₁ a₁ c₁, h2 a₁ d₁ b₁ c₁, h2 b₁ c₁ a₁ d₁]
    change _ = MvPolynomial.eval x ((1 / 2 : ℂ) •
      (MvPolynomial.pderiv a₁ (MvPolynomial.pderiv c₁ (h_poly b₁ d₁)) +
       MvPolynomial.pderiv b₁ (MvPolynomial.pderiv d₁ (h_poly a₁ c₁)) -
       MvPolynomial.pderiv a₁ (MvPolynomial.pderiv d₁ (h_poly b₁ c₁)) -
       MvPolynomial.pderiv b₁ (MvPolynomial.pderiv c₁ (h_poly a₁ d₁))))
    simp only [MvPolynomial.smul_eval, map_sub, map_add]
    ring
  have hAnRiem (a₁ b₁ c₁ d₁ : Index) :
      AnalyticAt ℂ (fun t : ℂ => CoordinateCurvature.linear (metricSecond h (t • x)) a₁ b₁ c₁ d₁) 0 := by
    unfold CoordinateCurvature.linear
    exact lc_analyticAt_div_const ((((hAnSec a₁ c₁ b₁ d₁).fun_add (hAnSec b₁ d₁ a₁ c₁)).fun_sub
      (hAnSec a₁ d₁ b₁ c₁)).fun_sub (hAnSec b₁ c₁ a₁ d₁)) 2
  have hLinRic (b₁ c₁ : Index) :
      ampTaylorCoeff (fun t : ℂ => ft13LinRicci h (t • x) b₁ c₁) m =
        MvPolynomial.eval x (d5LinRicci h_poly b₁ c₁) := by
    unfold ft13LinRicci
    have houter : ∀ a₁ ∈ (Finset.univ : Finset Index),
        AnalyticAt ℂ (fun t : ℂ => ∑ d₁ : Index,
          FixedTangent.metricInverse a₁ d₁ *
            CoordinateCurvature.linear (metricSecond h (t • x)) a₁ b₁ c₁ d₁) 0 :=
      fun a₁ _ => Finset.analyticAt_fun_sum Finset.univ fun d₁ _ =>
        analyticAt_const.fun_mul (hAnRiem a₁ b₁ c₁ d₁)
    refine (lc_ampTaylorCoeff_sum Finset.univ
      (fun a₁ t => ∑ d₁ : Index,
        FixedTangent.metricInverse a₁ d₁ *
          CoordinateCurvature.linear (metricSecond h (t • x)) a₁ b₁ c₁ d₁)
      houter m).trans ?_
    rw [lc_ricci_apply, map_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    have hinner : ∀ d₁ ∈ (Finset.univ : Finset Index),
        AnalyticAt ℂ (fun t : ℂ =>
          FixedTangent.metricInverse a₁ d₁ *
            CoordinateCurvature.linear (metricSecond h (t • x)) a₁ b₁ c₁ d₁) 0 :=
      fun d₁ _ => analyticAt_const.fun_mul (hAnRiem a₁ b₁ c₁ d₁)
    refine (lc_ampTaylorCoeff_sum Finset.univ
      (fun d₁ t => FixedTangent.metricInverse a₁ d₁ *
        CoordinateCurvature.linear (metricSecond h (t • x)) a₁ b₁ c₁ d₁)
      hinner m).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [lc_ampTaylorCoeff_const_mul (FixedTangent.metricInverse a₁ d₁) (hAnRiem a₁ b₁ c₁ d₁) m,
      hLinRiem, MvPolynomial.smul_eval]
  have hAnRic (b₁ c₁ : Index) : AnalyticAt ℂ (fun t : ℂ => ft13LinRicci h (t • x) b₁ c₁) 0 := by
    unfold ft13LinRicci
    exact Finset.analyticAt_fun_sum Finset.univ fun a₁ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d₁ _ =>
        analyticAt_const.fun_mul (hAnRiem a₁ b₁ c₁ d₁)
  have hLinTr : ampTaylorCoeff (fun t : ℂ => ft13LinEinsteinTrace h (t • x)) m =
      MvPolynomial.eval x (d5Trace (d5LinRicci h_poly)) / 4 := by
    unfold ft13LinEinsteinTrace
    have hnum : AnalyticAt ℂ (fun t : ℂ => ∑ b₁ : Index, ∑ c₁ : Index,
        FixedTangent.metricInverse b₁ c₁ * ft13LinRicci h (t • x) b₁ c₁) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c₁ _ =>
          analyticAt_const.fun_mul (hAnRic b₁ c₁)
    refine (lc_ampTaylorCoeff_div_const hnum 4 m).trans ?_
    rw [lc_trace_apply, map_sum]
    congr 1
    have houter : ∀ b₁ ∈ (Finset.univ : Finset Index),
        AnalyticAt ℂ (fun t : ℂ => ∑ c₁ : Index,
          FixedTangent.metricInverse b₁ c₁ * ft13LinRicci h (t • x) b₁ c₁) 0 :=
      fun b₁ _ => Finset.analyticAt_fun_sum Finset.univ fun c₁ _ =>
        analyticAt_const.fun_mul (hAnRic b₁ c₁)
    refine (lc_ampTaylorCoeff_sum Finset.univ
      (fun b₁ t => ∑ c₁ : Index, FixedTangent.metricInverse b₁ c₁ * ft13LinRicci h (t • x) b₁ c₁)
      houter m).trans ?_
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have hinner : ∀ c₁ ∈ (Finset.univ : Finset Index),
        AnalyticAt ℂ (fun t : ℂ => FixedTangent.metricInverse b₁ c₁ * ft13LinRicci h (t • x) b₁ c₁) 0 :=
      fun c₁ _ => analyticAt_const.fun_mul (hAnRic b₁ c₁)
    refine (lc_ampTaylorCoeff_sum Finset.univ
      (fun c₁ t => FixedTangent.metricInverse b₁ c₁ * ft13LinRicci h (t • x) b₁ c₁)
      hinner m).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [lc_ampTaylorCoeff_const_mul (FixedTangent.metricInverse b₁ c₁) (hAnRic b₁ c₁) m,
      hLinRic, MvPolynomial.smul_eval]
  have hAnTr : AnalyticAt ℂ (fun t : ℂ => ft13LinEinsteinTrace h (t • x)) 0 := by
    unfold ft13LinEinsteinTrace
    exact lc_analyticAt_div_const (Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c₁ _ =>
        analyticAt_const.fun_mul (hAnRic b₁ c₁)) 4
  unfold ft13LinSchoutenTF
  rw [lc_ampTaylorCoeff_div_const ((hAnRic b c).fun_sub (hAnTr.fun_mul analyticAt_const)) 2 m,
    lc_ampTaylorCoeff_sub (hAnRic b c) (hAnTr.fun_mul analyticAt_const) m,
    hLinRic b c]
  have hmul : ampTaylorCoeff (fun t : ℂ => ft13LinEinsteinTrace h (t • x) * FixedTangent.metric b c) m =
      FixedTangent.metric b c * ampTaylorCoeff (fun t : ℂ => ft13LinEinsteinTrace h (t • x)) m := by
    have heq' : (fun t : ℂ => ft13LinEinsteinTrace h (t • x) * FixedTangent.metric b c) =
        fun t => FixedTangent.metric b c * ft13LinEinsteinTrace h (t • x) := by funext t; ring
    rw [heq', lc_ampTaylorCoeff_const_mul _ hAnTr m]
  rw [hmul, hLinTr]
  have hd5 : d5SchoutenTF h_poly =
      (1 / 2 : ℂ) • (d5LinRicci h_poly - (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5LinRicci h_poly))) := by
    show d5TF (d5Schouten h_poly) = _
    unfold d5TF d5Schouten
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      map_smul, map_sub, lc_trace_eta]
    module
  rw [hd5]
  change _ = MvPolynomial.eval x ((1 / 2 : ℂ) •
    (d5LinRicci h_poly b c - (1 / 4 : ℂ) • (FixedTangent.metric b c • d5Trace (d5LinRicci h_poly))))
  simp only [MvPolynomial.smul_eval, map_sub]
  ring

/-! ## Part 5: Conformal shifts `g = (d²)⁻¹ • A` (S-5 & S-6) -/

/-- Exact order-`N` agreement and order-`(N + 1)` metric shift for conformal pairs
`g_i ε x = (d_i ε x ^ 2)⁻¹ • A_i ε x` with `d₁ 0 x = 1` and `A₁ 0 x = η`. -/
private theorem ft13_conformal_metric_shift [FT13LinCurvCtx] {U : Set MPt} {N : ℕ}
    {d₁ d₂ : ℂ → MPt → ℂ} {A₁ A₂ : ℂ → MetricField}
    (hd₁ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x))
    (hd₂ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x))
    (hA₁ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₁ p.1 p.2 a b) (0, x))
    (hA₂ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₂ p.1 p.2 a b) (0, x))
    (hd₁0 : ∀ x ∈ U, d₁ 0 x = 1)
    (hA₁0 : ∀ x ∈ U, A₁ 0 x = FixedTangent.metric)
    (hd_eq : ∀ x ∈ U, jetTrunc N (fun ε => d₂ ε x) = jetTrunc N (fun ε => d₁ ε x))
    (hA_eq : ∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => A₂ ε x a b) = jetTrunc N (fun ε => A₁ ε x a b)) :
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A₁ ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A₂ ε x
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x)) ∧
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x)) ∧
    (∀ x ∈ U, g₁ 0 x = FixedTangent.metric) ∧
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) ∧
    (∀ x ∈ U, ∀ a b, ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1) =
      ampTaylorCoeff (fun ε => A₂ ε x a b - A₁ ε x a b) (N + 1) -
        2 * ampTaylorCoeff (fun ε => d₂ ε x - d₁ ε x) (N + 1) * FixedTangent.metric a b) := by
  intro g₁ g₂
  have hd₂0 : ∀ x ∈ U, d₂ 0 x = 1 := by
    intro x hx
    have h0 := (lc_jetTrunc_eq_iff N _ _).mp (hd_eq x hx) 0 (Nat.zero_le N)
    rw [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero, hd₁0 x hx] at h0
    exact h0
  have hinv1 (x : MPt) (hx : x ∈ U) :
      AnalyticAt ℂ (fun p : ℂ × MPt => (d₁ p.1 p.2 ^ 2)⁻¹) (0, x) := by
    have hsq : AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2 ^ 2) (0, x) := by
      simpa only [sq] using (hd₁ x hx).fun_mul (hd₁ x hx)
    exact hsq.fun_inv (by simp [hd₁0 x hx])
  have hinv2 (x : MPt) (hx : x ∈ U) :
      AnalyticAt ℂ (fun p : ℂ × MPt => (d₂ p.1 p.2 ^ 2)⁻¹) (0, x) := by
    have hsq : AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2 ^ 2) (0, x) := by
      simpa only [sq] using (hd₂ x hx).fun_mul (hd₂ x hx)
    exact hsq.fun_inv (by simp [hd₂0 x hx])
  have hinv_shift : ∀ x ∈ U,
      (∀ k, k ≤ N → ampTaylorCoeff (fun ε => (d₂ ε x ^ 2)⁻¹) k =
        ampTaylorCoeff (fun ε => (d₁ ε x ^ 2)⁻¹) k) ∧
      ampTaylorCoeff (fun ε => (d₂ ε x ^ 2)⁻¹ - (d₁ ε x ^ 2)⁻¹) (N + 1) =
        -2 * ampTaylorCoeff (fun ε => d₂ ε x - d₁ ε x) (N + 1) := by
    intro x hx
    have h1e := lc_analyticAt_slice_eps (hd₁ x hx)
    have h2e := lc_analyticAt_slice_eps (hd₂ x hx)
    have hi1e := lc_analyticAt_slice_eps (hinv1 x hx)
    have hi2e := lc_analyticAt_slice_eps (hinv2 x hx)
    have hev : (fun ε => (d₂ ε x ^ 2)⁻¹ - (d₁ ε x ^ 2)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => (d₂ ε x - d₁ ε x) * (-(d₂ ε x ^ 2)⁻¹ * (d₁ ε x ^ 2)⁻¹ * (d₂ ε x + d₁ ε x))) := by
      have hne1 : ∀ᶠ ε in 𝓝 (0 : ℂ), d₁ ε x ≠ 0 :=
        h1e.continuousAt.eventually_ne (by simp [hd₁0 x hx])
      have hne2 : ∀ᶠ ε in 𝓝 (0 : ℂ), d₂ ε x ≠ 0 :=
        h2e.continuousAt.eventually_ne (by simp [hd₂0 x hx])
      filter_upwards [hne1, hne2] with ε h1ε h2ε
      field_simp
      ring
    have hvan : ∀ k, k ≤ N → ampTaylorCoeff (fun ε => d₂ ε x - d₁ ε x) k = 0 := by
      intro k hk
      rw [lc_ampTaylorCoeff_sub h2e h1e k, (lc_jetTrunc_eq_iff N _ _).mp (hd_eq x hx) k hk, sub_self]
    have hfacAn : AnalyticAt ℂ
        (fun ε => -(d₂ ε x ^ 2)⁻¹ * (d₁ ε x ^ 2)⁻¹ * (d₂ ε x + d₁ ε x)) 0 :=
      (hi2e.fun_neg.fun_mul hi1e).fun_mul (h2e.fun_add h1e)
    have hmul := lc_ampTaylorCoeff_mul_of_vanish_left (h2e.fun_sub h1e) hfacAn hvan
    refine ⟨fun k hk => ?_, ?_⟩
    · apply sub_eq_zero.mp
      rw [← lc_ampTaylorCoeff_sub hi2e hi1e k, lc_ampTaylorCoeff_congr hev k, hmul.1 k hk]
    · rw [lc_ampTaylorCoeff_congr hev (N + 1), hmul.2, hd₁0 x hx, hd₂0 x hx]
      ring
  refine ⟨fun x hx a b => (hinv1 x hx).fun_mul (hA₁ x hx a b),
    fun x hx a b => (hinv2 x hx).fun_mul (hA₂ x hx a b),
    fun x hx => by simp only [g₁, hd₁0 x hx, one_pow, inv_one, one_smul, hA₁0 x hx],
    ?_, ?_⟩
  · intro x hx a b
    rw [lc_jetTrunc_eq_iff]
    intro k hk
    have hprod := lc_ampTaylorCoeff_mul_shift
      (lc_analyticAt_slice_eps (hinv1 x hx)) (lc_analyticAt_slice_eps (hinv2 x hx))
      (lc_analyticAt_slice_eps (hA₁ x hx a b)) (lc_analyticAt_slice_eps (hA₂ x hx a b))
      (hinv_shift x hx).1 ((lc_jetTrunc_eq_iff N _ _).mp (hA_eq x hx a b))
    exact hprod.1 k hk
  · intro x hx a b
    have hprod := lc_ampTaylorCoeff_mul_shift
      (lc_analyticAt_slice_eps (hinv1 x hx)) (lc_analyticAt_slice_eps (hinv2 x hx))
      (lc_analyticAt_slice_eps (hA₁ x hx a b)) (lc_analyticAt_slice_eps (hA₂ x hx a b))
      (hinv_shift x hx).1 ((lc_jetTrunc_eq_iff N _ _).mp (hA_eq x hx a b))
    change ampTaylorCoeff (fun ε => (d₂ ε x ^ 2)⁻¹ * A₂ ε x a b - (d₁ ε x ^ 2)⁻¹ * A₁ ε x a b) (N + 1) = _
    rw [hprod.2, (hinv_shift x hx).2, hd₁0 x hx, hA₁0 x hx]
    ring

private theorem lc_pure_conformal_lin_formulas {f : MPt → ℂ} {x : MPt}
    (hf : AnalyticAt ℂ f x) :
    let h : MetricField := fun y a b => -2 * f y * FixedTangent.metric a b
    (∀ b c, ft13LinRicci h x b c =
      2 * coordPartial b (coordPartial c f) x +
        (∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
          FixedTangent.metric b c) ∧
    (ft13LinEinsteinTrace h x =
      (3 / 2 : ℂ) * ∑ a : Index, ∑ d : Index,
        FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) ∧
    (∀ b c, ft13LinSchoutenTF h x b c =
      coordPartial b (coordPartial c f) x -
        (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
          FixedTangent.metric b c) := by
  intro h
  have hsec (i j a b : Index) :
      metricSecond h x i j a b =
        -2 * FixedTangent.metric a b * coordPartial i (coordPartial j f) x := by
    have h1 : (fun y => metricFirst h y j a b) =ᶠ[𝓝 x]
        (fun y => (-2 * FixedTangent.metric a b) * coordPartial j f y) := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      have heq : (fun z => h z a b) = fun z => (-2 * FixedTangent.metric a b) * f z := by
        funext z; dsimp only [h]; ring
      change coordPartial j (fun z => h z a b) y = _
      rw [heq, lc_coordPartial_const_mul _ hy j]
    change coordPartial i (fun y => metricFirst h y j a b) x = _
    rw [lc_coordPartial_congr h1 i,
      lc_coordPartial_const_mul _ (lc_analyticAt_coordPartial hf j) i]
  have hdelta (c b : Index) :
      (∑ a : Index, FixedTangent.metricInverse a c * FixedTangent.metric a b) =
        if c = b then 1 else 0 := lc_delta c b
  have hdeltaR (a b : Index) :
      (∑ d : Index, FixedTangent.metricInverse a d * FixedTangent.metric b d) =
        if a = b then 1 else 0 := lc_deltaR a b
  have htr_eta : (∑ a : Index, ∑ d : Index,
      FixedTangent.metricInverse a d * FixedTangent.metric a d) = (4 : ℂ) := by
    simp_rw [hdeltaR]
    simp only [↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hric : ∀ b c, ft13LinRicci h x b c =
      2 * coordPartial b (coordPartial c f) x +
        (∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
          FixedTangent.metric b c := by
    intro b c
    unfold ft13LinRicci CoordinateCurvature.linear
    simp_rw [hsec]
    have hsplit (a d : Index) :
        FixedTangent.metricInverse a d *
          ((-2 * FixedTangent.metric b d * coordPartial a (coordPartial c f) x +
            -2 * FixedTangent.metric a c * coordPartial b (coordPartial d f) x -
            -2 * FixedTangent.metric b c * coordPartial a (coordPartial d f) x -
            -2 * FixedTangent.metric a d * coordPartial b (coordPartial c f) x) / 2) =
        (-(FixedTangent.metricInverse a d * FixedTangent.metric b d) *
            coordPartial a (coordPartial c f) x -
          (FixedTangent.metricInverse a d * FixedTangent.metric a c) *
            coordPartial b (coordPartial d f) x) +
        (FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x *
            FixedTangent.metric b c +
          (FixedTangent.metricInverse a d * FixedTangent.metric a d) *
            coordPartial b (coordPartial c f) x) := by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : (∑ a : Index, ∑ d : Index,
        -(FixedTangent.metricInverse a d * FixedTangent.metric b d) *
          coordPartial a (coordPartial c f) x) = -coordPartial b (coordPartial c f) x := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hdeltaR]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have e2 : (∑ a : Index, ∑ d : Index,
        (FixedTangent.metricInverse a d * FixedTangent.metric a c) *
          coordPartial b (coordPartial d f) x) = coordPartial b (coordPartial c f) x := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hdelta]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have e3 : (∑ a : Index, ∑ d : Index,
        FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x *
          FixedTangent.metric b c) =
        (∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
          FixedTangent.metric b c := by
      simp only [Finset.sum_mul]
    have e4 : (∑ a : Index, ∑ d : Index,
        (FixedTangent.metricInverse a d * FixedTangent.metric a d) *
          coordPartial b (coordPartial c f) x) = 4 * coordPartial b (coordPartial c f) x := by
      calc
        _ = (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d * FixedTangent.metric a d) *
              coordPartial b (coordPartial c f) x := by
          simp only [Finset.sum_mul]
        _ = 4 * coordPartial b (coordPartial c f) x := by rw [htr_eta]
    rw [e1, e2, e3, e4]
    ring
  have htr : ft13LinEinsteinTrace h x =
      (3 / 2 : ℂ) * ∑ a : Index, ∑ d : Index,
        FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x := by
    unfold ft13LinEinsteinTrace
    simp_rw [hric, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ b : Index, ∑ c : Index,
        FixedTangent.metricInverse b c * (2 * coordPartial b (coordPartial c f) x)) =
        2 * ∑ b : Index, ∑ c : Index,
          FixedTangent.metricInverse b c * coordPartial b (coordPartial c f) x := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have h2 : (∑ b : Index, ∑ c : Index,
        FixedTangent.metricInverse b c *
          ((∑ a : Index, ∑ d : Index,
            FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
            FixedTangent.metric b c)) =
        4 * ∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x := by
      have hre : (∑ b : Index, ∑ c : Index,
          FixedTangent.metricInverse b c *
            ((∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
              FixedTangent.metric b c)) =
          (∑ b : Index, ∑ c : Index, FixedTangent.metricInverse b c * FixedTangent.metric b c) *
            (∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) := by
        conv_rhs => simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hre, htr_eta]
    rw [h1, h2]
    ring
  refine ⟨hric, htr, fun b c => ?_⟩
  unfold ft13LinSchoutenTF
  rw [hric b c, htr]
  ring

/-- Pure conformal shift (`A₂ = A₁`, `d₂ = d₁ + ε^{N+1} f`):
shifts trace-free Schouten by `+Hess₀(f)` and `generationEinsteinTrace` by `+(3/2) Δ(f)`
at order `N + 1`, preserving all orders `≤ N`. -/
private theorem ft13_pure_conformal_curvature_shift [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) {N : ℕ}
    {d₁ : ℂ → MPt → ℂ} {f : MPt → ℂ} {A : ℂ → MetricField}
    (hd₁ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x))
    (hf : ∀ x ∈ U, AnalyticAt ℂ f x)
    (hA : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x))
    (hd₁0 : ∀ x ∈ U, d₁ 0 x = 1)
    (hA0 : ∀ x ∈ U, A 0 x = FixedTangent.metric) :
    let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * f x
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
    (∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationTraceFreeSchouten (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε =>
        generationTraceFreeSchouten (g₂ ε) x b c - generationTraceFreeSchouten (g₁ ε) x b c) (N + 1) =
        coordPartial b (coordPartial c f) x -
          (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
            FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
            FixedTangent.metric b c) ∧
    (∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε =>
        generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) =
        (3 / 2 : ℂ) * ∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) := by
  intro d₂ g₁ g₂
  have hd₂ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x) := by
    intro x hx
    have hpow : AnalyticAt ℂ (fun p : ℂ × MPt => p.1 ^ (N + 1)) (0, x) :=
      (lc_analyticAt_id_pow (N + 1)).comp (g := fun ε : ℂ => ε ^ (N + 1))
        (f := Prod.fst) analyticAt_fst
    have hfx : AnalyticAt ℂ (fun p : ℂ × MPt => f p.2) (0, x) :=
      (hf x hx).comp (g := f) (f := Prod.snd) analyticAt_snd
    exact (hd₁ x hx).fun_add (hpow.fun_mul hfx)
  have hd_eq : ∀ x ∈ U, jetTrunc N (fun ε => d₂ ε x) = jetTrunc N (fun ε => d₁ ε x) := by
    intro x hx
    rw [lc_jetTrunc_eq_iff]
    intro k hk
    have h1e := lc_analyticAt_slice_eps (hd₁ x hx)
    have hpe : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1) * f x) 0 :=
      (lc_analyticAt_id_pow (N + 1)).fun_mul analyticAt_const
    rw [lc_ampTaylorCoeff_add h1e hpe k, (lc_ampTaylorCoeff_pow_shift N (f x)).1 k hk, add_zero]
  have hconf := ft13_conformal_metric_shift hd₁ hd₂ hA hA hd₁0 hA0 hd_eq (fun _ _ _ _ => rfl)
  have hlin := ft13_linearized_curvature_shift hU hconf.1 hconf.2.1 hconf.2.2.1 hconf.2.2.2.1
  have hh_eq : ∀ x ∈ U, ∀ a b,
      ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1) =
        -2 * f x * FixedTangent.metric a b := by
    intro x hx a b
    rw [hconf.2.2.2.2 x hx a b]
    have hA0' : ampTaylorCoeff (fun ε => A ε x a b - A ε x a b) (N + 1) = 0 := by
      simpa only [sub_self] using lc_ampTaylorCoeff_zero_fun (N + 1)
    have hd_sub : (fun ε => d₂ ε x - d₁ ε x) = fun ε => ε ^ (N + 1) * f x := by
      funext ε; dsimp only [d₂]; ring
    rw [hA0', hd_sub, (lc_ampTaylorCoeff_pow_shift N (f x)).2]
    ring
  have hsec_eq (x : MPt) (hx : x ∈ U) :
      metricSecond (fun y a b => ampTaylorCoeff (fun ε => g₂ ε y a b - g₁ ε y a b) (N + 1)) x =
      metricSecond (fun y a b => -2 * f y * FixedTangent.metric a b) x := by
    funext i j a b
    have h1 : (fun y => metricFirst (fun z p q =>
          ampTaylorCoeff (fun ε => g₂ ε z p q - g₁ ε z p q) (N + 1)) y j a b) =ᶠ[𝓝 x]
        (fun y => metricFirst (fun z p q => -2 * f z * FixedTangent.metric p q) y j a b) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      apply lc_coordPartial_congr _ j
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hh_eq z hz a b
    exact lc_coordPartial_congr h1 i
  refine ⟨fun x hx b c => ⟨(hlin.2.2.2.2.1 x hx b c).1, ?_⟩,
    fun x hx => ⟨(hlin.2.2.2.1 x hx).1, ?_⟩⟩
  · rw [(hlin.2.2.2.2.1 x hx b c).2]
    have heqS : ft13LinSchoutenTF
        (fun y a₁ b₁ => ampTaylorCoeff (fun ε => g₂ ε y a₁ b₁ - g₁ ε y a₁ b₁) (N + 1)) x b c =
        ft13LinSchoutenTF (fun y a₁ b₁ => -2 * f y * FixedTangent.metric a₁ b₁) x b c := by
      unfold ft13LinSchoutenTF ft13LinEinsteinTrace ft13LinRicci
      rw [hsec_eq x hx]
    rw [heqS]
    exact (lc_pure_conformal_lin_formulas (hf x hx)).2.2 b c
  · rw [(hlin.2.2.2.1 x hx).2]
    have heqT : ft13LinEinsteinTrace
        (fun y a₁ b₁ => ampTaylorCoeff (fun ε => g₂ ε y a₁ b₁ - g₁ ε y a₁ b₁) (N + 1)) x =
        ft13LinEinsteinTrace (fun y a₁ b₁ => -2 * f y * FixedTangent.metric a₁ b₁) x := by
      unfold ft13LinEinsteinTrace ft13LinRicci
      rw [hsec_eq x hx]
    rw [heqT]
    exact (lc_pure_conformal_lin_formulas (hf x hx)).2.1

/-- Quadratic conformal shift (`d₂ = d₁ + ε^{N+1} (c * metricPair η x x)`, S-6):
keeps `generationTraceFreeSchouten` unchanged through order `N + 1` and shifts
`generationEinsteinTrace` at order `N + 1` by exactly `+12 * c`! -/
private theorem ft13_quadratic_conformal_shift [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) {N : ℕ}
    {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField} (c : ℂ)
    (hd₁ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x))
    (hA : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x))
    (hd₁0 : ∀ x ∈ U, d₁ 0 x = 1)
    (hA0 : ∀ x ∈ U, A 0 x = FixedTangent.metric) :
    let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * (c * metricPair FixedTangent.metric x x)
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
    (∀ x ∈ U, ∀ b c₁,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x b c₁) =
        jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x b c₁)) ∧
    (∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε =>
        generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) = 12 * c) := by
  intro d₂ g₁ g₂
  let f : MPt → ℂ := fun x => c * metricPair FixedTangent.metric x x
  have hf_eq : ∀ y : MPt, f y = c * ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * y p * y q := by
    intro y
    simp only [f, metricPair, dotProduct, Matrix.mulVec]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hf : ∀ x : MPt, AnalyticAt ℂ f x := by
    intro x
    rw [show f = fun y => c * ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * y p * y q from funext hf_eq]
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        (analyticAt_const.fun_mul ((ContinuousLinearMap.proj (R := ℂ) p : MPt →L[ℂ] ℂ).analyticAt x)).fun_mul
          ((ContinuousLinearMap.proj (R := ℂ) q : MPt →L[ℂ] ℂ).analyticAt x))
  have hfirst (c₁ : Index) (x : MPt) :
      coordPartial c₁ f x = 2 * c * ∑ q : Index, FixedTangent.metric c₁ q * x q := by
    have hline : HasDerivAt (fun t : ℂ => f (shift x c₁ t))
        (2 * c * ∑ q : Index, FixedTangent.metric c₁ q * x q) 0 := by
      have hfun_eq : (fun t : ℂ => f (shift x c₁ t)) =
          fun t => c * ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * shift x c₁ t p * shift x c₁ t q :=
        funext fun t => hf_eq (shift x c₁ t)
      rw [hfun_eq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (p : Index) _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun (q : Index) _ => by
          have hp : HasDerivAt (fun t : ℂ => shift x c₁ t p) (if p = c₁ then 1 else 0) 0 := by
            change HasDerivAt (fun t : ℂ => x p + if p = c₁ then t else 0) (if p = c₁ then 1 else 0) 0
            by_cases hpc : p = c₁
            · simp only [hpc, ↓reduceIte]
              have hid : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id (0 : ℂ)
              simpa only [zero_add] using (hasDerivAt_const (0 : ℂ) (x c₁)).fun_add hid
            · simp only [hpc, ↓reduceIte]
              exact hasDerivAt_const (0 : ℂ) (x p + 0)
          have hq : HasDerivAt (fun t : ℂ => shift x c₁ t q) (if q = c₁ then 1 else 0) 0 := by
            change HasDerivAt (fun t : ℂ => x q + if q = c₁ then t else 0) (if q = c₁ then 1 else 0) 0
            by_cases hqc : q = c₁
            · simp only [hqc, ↓reduceIte]
              have hid : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id (0 : ℂ)
              simpa only [zero_add] using (hasDerivAt_const (0 : ℂ) (x c₁)).fun_add hid
            · simp only [hqc, ↓reduceIte]
              exact hasDerivAt_const (0 : ℂ) (x q + 0)
          exact ((hp.const_mul (FixedTangent.metric p q)).fun_mul hq)
      have hscaled := hsum.const_mul c
      refine hscaled.congr_deriv ?_
      simp only [shift_zero, mul_add, Finset.sum_add_distrib]
      have h1 : (∑ p : Index, ∑ q : Index,
          FixedTangent.metric p q * (if p = c₁ then (1 : ℂ) else 0) * x q) =
          ∑ q : Index, FixedTangent.metric c₁ q * x q := by
        have hre : ∀ p q : Index,
            FixedTangent.metric p q * (if p = c₁ then (1 : ℂ) else 0) * x q =
              if p = c₁ then FixedTangent.metric p q * x q else 0 := by
          intro p q; split_ifs <;> ring
        simp_rw [hre]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ p : Index, ∑ q : Index,
          FixedTangent.metric p q * x p * (if q = c₁ then (1 : ℂ) else 0)) =
          ∑ q : Index, FixedTangent.metric c₁ q * x q := by
        have hre : ∀ p q : Index,
            FixedTangent.metric p q * x p * (if q = c₁ then (1 : ℂ) else 0) =
              if q = c₁ then FixedTangent.metric p q * x p else 0 := by
          intro p q; split_ifs <;> ring
        simp_rw [hre]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [FixedTangent.metric_symmetric p c₁]
      rw [h1, h2]
      ring
    exact hline.deriv
  have hsecond (b c₁ : Index) (x : MPt) :
      coordPartial b (coordPartial c₁ f) x = 2 * c * FixedTangent.metric b c₁ := by
    have hfun : coordPartial c₁ f = fun y => 2 * c * ∑ q : Index, FixedTangent.metric c₁ q * y q :=
      funext (hfirst c₁)
    rw [hfun]
    have hline : HasDerivAt (fun t : ℂ => 2 * c * ∑ q : Index, FixedTangent.metric c₁ q * shift x b t q)
        (2 * c * FixedTangent.metric b c₁) 0 := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (q : Index) _ => by
        have hq : HasDerivAt (fun t : ℂ => shift x b t q) (if q = b then 1 else 0) 0 := by
          change HasDerivAt (fun t : ℂ => x q + if q = b then t else 0) (if q = b then 1 else 0) 0
          by_cases hqb : q = b
          · simp only [hqb, ↓reduceIte]
            have hid : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id (0 : ℂ)
            simpa only [zero_add] using (hasDerivAt_const (0 : ℂ) (x b)).fun_add hid
          · simp only [hqb, ↓reduceIte]
            exact hasDerivAt_const (0 : ℂ) (x q + 0)
        exact hq.const_mul (FixedTangent.metric c₁ q)
      have hscaled := hsum.const_mul (2 * c)
      refine hscaled.congr_deriv ?_
      have hre : ∀ q : Index, FixedTangent.metric c₁ q * (if q = b then (1 : ℂ) else 0) =
          if q = b then FixedTangent.metric c₁ q else 0 := by
        intro q; split_ifs <;> ring
      simp_rw [hre]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, FixedTangent.metric_symmetric c₁ b]
    exact hline.deriv
  have hlap (x : MPt) :
      (∑ a : Index, ∑ d : Index,
        FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) = 8 * c := by
    simp_rw [hsecond]
    have htr_eta : (∑ a : Index, ∑ d : Index,
        FixedTangent.metricInverse a d * FixedTangent.metric a d) = (4 : ℂ) := by
      simp_rw [lc_deltaR]
      simp only [↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    calc
      (∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * (2 * c * FixedTangent.metric a d))
          = (2 * c) * ∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * FixedTangent.metric a d := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = 8 * c := by rw [htr_eta]; ring
  have hpure := ft13_pure_conformal_curvature_shift (N := N) hU hd₁ (fun x _ => hf x) hA hd₁0 hA0
  have hd₂ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x) := by
    intro x hx
    have hpow : AnalyticAt ℂ (fun p : ℂ × MPt => p.1 ^ (N + 1)) (0, x) :=
      (lc_analyticAt_id_pow (N + 1)).comp (g := fun ε : ℂ => ε ^ (N + 1))
        (f := Prod.fst) analyticAt_fst
    have hfx : AnalyticAt ℂ (fun p : ℂ × MPt => f p.2) (0, x) :=
      (hf x).comp (g := f) (f := Prod.snd) analyticAt_snd
    exact (hd₁ x hx).fun_add (hpow.fun_mul hfx)
  have hd_eq : ∀ x ∈ U, jetTrunc N (fun ε => d₂ ε x) = jetTrunc N (fun ε => d₁ ε x) := by
    intro x hx
    rw [lc_jetTrunc_eq_iff]
    intro k hk
    have h1e := lc_analyticAt_slice_eps (hd₁ x hx)
    have hpe : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1) * f x) 0 :=
      (lc_analyticAt_id_pow (N + 1)).fun_mul analyticAt_const
    rw [lc_ampTaylorCoeff_add h1e hpe k, (lc_ampTaylorCoeff_pow_shift N (f x)).1 k hk, add_zero]
  have hconf := ft13_conformal_metric_shift hd₁ hd₂ hA hA hd₁0 hA0 hd_eq (fun _ _ _ _ => rfl)
  refine ⟨fun x hx b c₁ => ?_, fun x hx => ⟨(hpure.2 x hx).1, ?_⟩⟩
  · rw [lc_jetTrunc_eq_iff]
    intro k hk
    by_cases hkN : k ≤ N
    · exact (lc_jetTrunc_eq_iff N _ _).mp (hpure.1 x hx b c₁).1 k hkN
    · have hk1 : k = N + 1 := by omega
      subst hk1
      have hg10 : g₁ 0 x = FixedTangent.metric := hconf.2.2.1 x hx
      have hg20 : g₂ 0 x = FixedTangent.metric := by
        rw [← hg10]
        ext p q
        have h0 := (lc_jetTrunc_eq_iff N _ _).mp (hconf.2.2.2.1 x hx p q) 0 (Nat.zero_le N)
        rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h0
      have hS1 := lc_analyticAt_slice_eps (lc_analyticAt_joint_traceFreeSchouten (g := g₁) (hconf.1 x hx)
        (by rw [hg10]; exact lc_eta_det_ne_zero) b c₁)
      have hS2 := lc_analyticAt_slice_eps (lc_analyticAt_joint_traceFreeSchouten (g := g₂) (hconf.2.1 x hx)
        (by rw [hg20]; exact lc_eta_det_ne_zero) b c₁)
      apply sub_eq_zero.mp
      rw [← lc_ampTaylorCoeff_sub hS2 hS1 (N + 1), (hpure.1 x hx b c₁).2, hsecond b c₁ x, hlap x]
      ring
  · rw [(hpure.2 x hx).2, hlap x]
    ring

/-! ## Part 6: Linearized `riemannJet` and `germRecordPair` / `d5RecordFun` -/

/-- Exact order-`N` agreement and order-`(N + 1)` shift of `ActualFullRiemannJets.riemannJet`
for all orders `r : ℕ`. -/
private theorem ft13_linearized_riemannJet_shift [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) {N : ℕ}
    {g₁ g₂ : ℂ → MetricField}
    (hg₁ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x))
    (hg₂ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x))
    (hg₁0 : ∀ x ∈ U, g₁ 0 x = FixedTangent.metric)
    (heq : ∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) :
    let h : MetricField := fun x a b => ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1)
    ∀ (r : ℕ) (x : MPt), x ∈ U → ∀ (v : CoordinateCovariantJets.Slots r → Index),
      riemannJet (g₁ 0) r x v = 0 ∧
      jetTrunc N (fun ε => riemannJet (g₂ ε) r x v) =
        jetTrunc N (fun ε => riemannJet (g₁ ε) r x v) ∧
      ampTaylorCoeff (fun ε => riemannJet (g₂ ε) r x v - riemannJet (g₁ ε) r x v) (N + 1) =
        ft13IterCoordPartial (List.ofFn (fun i : Fin r => v (.inl i)))
          (fun y => CoordinateCurvature.linear (metricSecond h y)
            (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) x := by
  intro h r
  have hflat := lc_flat_zero_values hU hg₁0
  have hconn := (lc_connection_shift hU hg₁ hg₂ hg₁0 heq).2
  have hlin := ft13_linearized_curvature_shift hU hg₁ hg₂ hg₁0 heq
  have hdet₁ (x : MPt) (hx : x ∈ U) : (g₁ 0 x).det ≠ 0 := by
    rw [hg₁0 x hx]; exact lc_eta_det_ne_zero
  have hg₂0 (x : MPt) (hx : x ∈ U) : g₂ 0 x = FixedTangent.metric := by
    rw [← hg₁0 x hx]
    ext a b
    have h0 := (lc_jetTrunc_eq_iff N _ _).mp (heq x hx a b) 0 (Nat.zero_le N)
    rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h0
  have hdet₂ (x : MPt) (hx : x ∈ U) : (g₂ 0 x).det ≠ 0 := by
    rw [hg₂0 x hx]; exact lc_eta_det_ne_zero
  induction r with
  | zero =>
      intro x hx v
      refine ⟨hflat.2.2.2.2.1 x hx _ _ _ _,
        (hlin.2.1 x hx _ _ _ _).1,
        (hlin.2.1 x hx _ _ _ _).2⟩
  | succ r ih =>
      intro x hx v
      let a : Index := v (.inl 0)
      let w : CoordinateCovariantJets.Slots r → Index := CoordinateCovariantJets.tail v
      have hJ1 (q : CoordinateCovariantJets.Slots r → Index) :=
        lc_analyticAt_joint_riemannJet (hg₁ x hx) (hdet₁ x hx) r q
      have hJ2 (q : CoordinateCovariantJets.Slots r → Index) :=
        lc_analyticAt_joint_riemannJet (hg₂ x hx) (hdet₂ x hx) r q
      have hG1 (p q m : Index) := lc_analyticAt_joint_connection (hg₁ x hx) (hdet₁ x hx) p q m
      have hG2 (p q m : Index) := lc_analyticAt_joint_connection (hg₂ x hx) (hdet₂ x hx) p q m
      have hstep0 : riemannJet (g₁ 0) (r + 1) x v = 0 := by
        change coordPartial a (fun y => riemannJet (g₁ 0) r y w) x -
          ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
            connection (g₁ 0) (ordinaryMetricInverse (g₁ 0)) x a (w s) m *
              riemannJet (g₁ 0) r x (Function.update w s m) = 0
        have hd0 : coordPartial a (fun y => riemannJet (g₁ 0) r y w) x = 0 := by
          have hev : (fun y => riemannJet (g₁ 0) r y w) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
            filter_upwards [hU.mem_nhds hx] with y hy
            exact (ih y hy w).1
          rw [lc_coordPartial_congr hev a, lc_coordPartial_const]
        simp only [hd0, hflat.2.2.1 x hx, zero_mul, Finset.sum_const_zero, sub_self]
      have hquad (s : CoordinateCovariantJets.Slots r) (m : Index) :=
        lc_ampTaylorCoeff_mul_shift
          (lc_analyticAt_slice_eps (hG1 a (w s) m))
          (lc_analyticAt_slice_eps (hG2 a (w s) m))
          (lc_analyticAt_slice_eps (hJ1 (Function.update w s m)))
          (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))
          ((lc_jetTrunc_eq_iff N _ _).mp (hconn x hx a (w s) m).1)
          ((lc_jetTrunc_eq_iff N _ _).mp (ih x hx (Function.update w s m)).2.1)
      have hderiv_eq :
          (∀ k, k ≤ N →
            ampTaylorCoeff (fun ε => coordPartial a (fun y => riemannJet (g₂ ε) r y w) x) k =
              ampTaylorCoeff (fun ε => coordPartial a (fun y => riemannJet (g₁ ε) r y w) x) k) ∧
          ampTaylorCoeff (fun ε =>
            coordPartial a (fun y => riemannJet (g₂ ε) r y w) x -
              coordPartial a (fun y => riemannJet (g₁ ε) r y w) x) (N + 1) =
            ft13IterCoordPartial (List.ofFn (fun i : Fin (r + 1) => v (.inl i)))
              (fun y => CoordinateCurvature.linear (metricSecond h y)
                (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) x := by
        refine ⟨fun k hk => ?_, ?_⟩
        · rw [lc_ampTaylorCoeff_coordPartial (hJ2 w) a k,
            lc_ampTaylorCoeff_coordPartial (hJ1 w) a k]
          apply lc_coordPartial_congr _ a
          filter_upwards [hU.mem_nhds hx] with y hy
          exact (lc_jetTrunc_eq_iff N _ _).mp (ih y hy w).2.1 k hk
        · rw [lc_ampTaylorCoeff_sub
              (lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hJ2 w) a))
              (lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hJ1 w) a)) (N + 1),
            lc_ampTaylorCoeff_coordPartial (hJ2 w) a (N + 1),
            lc_ampTaylorCoeff_coordPartial (hJ1 w) a (N + 1),
            ← lc_coordPartial_sub (lc_ampTaylorCoeff_analyticAt_x (hJ2 w) (N + 1))
              (lc_ampTaylorCoeff_analyticAt_x (hJ1 w) (N + 1)) a]
          have hlist : List.ofFn (fun i : Fin (r + 1) => v (.inl i)) =
              a :: List.ofFn (fun i : Fin r => w (.inl i)) := by
            rw [List.ofFn_succ]; rfl
          rw [hlist]
          change coordPartial a _ x =
            coordPartial a (ft13IterCoordPartial (List.ofFn (fun i : Fin r => w (.inl i)))
              (fun y => CoordinateCurvature.linear (metricSecond h y)
                (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3)))) x
          apply lc_coordPartial_congr _ a
          filter_upwards [hU.mem_nhds hx] with y hy
          rw [← lc_ampTaylorCoeff_sub
            (lc_analyticAt_slice_eps (lc_analyticAt_joint_riemannJet (hg₂ y hy) (hdet₂ y hy) r w))
            (lc_analyticAt_slice_eps (lc_analyticAt_joint_riemannJet (hg₁ y hy) (hdet₁ y hy) r w)) (N + 1)]
          exact (ih y hy w).2.2
      have hd1e := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hJ1 w) a)
      have hd2e := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hJ2 w) a)
      have hq1e := Finset.analyticAt_fun_sum Finset.univ fun (s : CoordinateCovariantJets.Slots r) _ =>
        Finset.analyticAt_fun_sum Finset.univ fun (m : Index) _ =>
          (lc_analyticAt_slice_eps (hG1 a (w s) m)).fun_mul
            (lc_analyticAt_slice_eps (hJ1 (Function.update w s m)))
      have hq2e := Finset.analyticAt_fun_sum Finset.univ fun (s : CoordinateCovariantJets.Slots r) _ =>
        Finset.analyticAt_fun_sum Finset.univ fun (m : Index) _ =>
          (lc_analyticAt_slice_eps (hG2 a (w s) m)).fun_mul
            (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))
      refine ⟨hstep0, ?_, ?_⟩
      · rw [lc_jetTrunc_eq_iff]
        intro k hk
        change ampTaylorCoeff (fun ε =>
            coordPartial a (fun y => riemannJet (g₂ ε) r y w) x -
              ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
                connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a (w s) m *
                  riemannJet (g₂ ε) r x (Function.update w s m)) k =
          ampTaylorCoeff (fun ε =>
            coordPartial a (fun y => riemannJet (g₁ ε) r y w) x -
              ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
                connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a (w s) m *
                  riemannJet (g₁ ε) r x (Function.update w s m)) k
        rw [lc_ampTaylorCoeff_sub hd2e hq2e k, lc_ampTaylorCoeff_sub hd1e hq1e k,
          hderiv_eq.1 k hk,
          lc_ampTaylorCoeff_sum Finset.univ _ (fun s _ =>
            Finset.analyticAt_fun_sum Finset.univ fun m _ =>
              (lc_analyticAt_slice_eps (hG2 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))) k,
          lc_ampTaylorCoeff_sum Finset.univ _ (fun s _ =>
            Finset.analyticAt_fun_sum Finset.univ fun m _ =>
              (lc_analyticAt_slice_eps (hG1 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ1 (Function.update w s m)))) k]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ =>
              (lc_analyticAt_slice_eps (hG2 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))) k,
          lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ =>
              (lc_analyticAt_slice_eps (hG1 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ1 (Function.update w s m)))) k]
        exact Finset.sum_congr rfl fun m _ => (hquad s m).1 k hk
      · have hre : (fun ε => riemannJet (g₂ ε) (r + 1) x v - riemannJet (g₁ ε) (r + 1) x v) =
            fun ε =>
              (coordPartial a (fun y => riemannJet (g₂ ε) r y w) x -
                coordPartial a (fun y => riemannJet (g₁ ε) r y w) x) -
              ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
                (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a (w s) m *
                  riemannJet (g₂ ε) r x (Function.update w s m) -
                 connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a (w s) m *
                  riemannJet (g₁ ε) r x (Function.update w s m)) := by
          funext ε
          change (coordPartial a (fun y => riemannJet (g₂ ε) r y w) x -
              ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
                connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a (w s) m *
                  riemannJet (g₂ ε) r x (Function.update w s m)) -
            (coordPartial a (fun y => riemannJet (g₁ ε) r y w) x -
              ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
                connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a (w s) m *
                  riemannJet (g₁ ε) r x (Function.update w s m)) = _
          simp only [Finset.sum_sub_distrib]
          ring
        have hqdiff : AnalyticAt ℂ (fun ε =>
            ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
              (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a (w s) m *
                riemannJet (g₂ ε) r x (Function.update w s m) -
               connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a (w s) m *
                riemannJet (g₁ ε) r x (Function.update w s m))) 0 :=
          Finset.analyticAt_fun_sum Finset.univ fun s _ =>
            Finset.analyticAt_fun_sum Finset.univ fun m _ =>
              ((lc_analyticAt_slice_eps (hG2 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))).fun_sub
              ((lc_analyticAt_slice_eps (hG1 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ1 (Function.update w s m))))
        rw [hre, lc_ampTaylorCoeff_sub (hd2e.fun_sub hd1e) hqdiff (N + 1), hderiv_eq.2]
        have hq0 : ampTaylorCoeff (fun ε =>
            ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
              (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a (w s) m *
                riemannJet (g₂ ε) r x (Function.update w s m) -
               connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a (w s) m *
                riemannJet (g₁ ε) r x (Function.update w s m))) (N + 1) = 0 := by
          rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun s _ =>
            Finset.analyticAt_fun_sum Finset.univ fun m _ =>
              ((lc_analyticAt_slice_eps (hG2 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))).fun_sub
              ((lc_analyticAt_slice_eps (hG1 a (w s) m)).fun_mul
                (lc_analyticAt_slice_eps (hJ1 (Function.update w s m))))) (N + 1)]
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ =>
            ((lc_analyticAt_slice_eps (hG2 a (w s) m)).fun_mul
              (lc_analyticAt_slice_eps (hJ2 (Function.update w s m)))).fun_sub
            ((lc_analyticAt_slice_eps (hG1 a (w s) m)).fun_mul
              (lc_analyticAt_slice_eps (hJ1 (Function.update w s m))))) (N + 1)]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [(hquad s m).2, hflat.2.2.1 x hx a (w s) m, (ih x hx (Function.update w s m)).1]
          ring
        rw [hq0, sub_zero]

/-! ### Annihilation of `scalarJet` and `d5KN` by `projectionCoordinate` -/

private theorem lc_projectionCoordinate_eq_zero_of_swap {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (J : HighestCurvature.Jet r)
    (sw : Equiv.Perm (HighestSpinor.Slots r))
    (hanti : ∀ (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex),
      FiniteCurvature.chiralCoordinate neg (u ∘ ⇑sw) p J =
        -FiniteCurvature.chiralCoordinate neg u p J) :
    FiniteCurvature.projectionCoordinate neg k J = 0 := by
  unfold FiniteCurvature.projectionCoordinate
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  suffices hsum : (∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
      FiniteCurvature.chiralCoordinate neg (HighestSpinor.canonical k.1 ∘ ⇑σ)
        (Spinor.canonicalSlots k.2 ∘ ⇑τ) J) = 0 by
    rw [hsum, mul_zero]
  have hneg : (∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
      FiniteCurvature.chiralCoordinate neg (HighestSpinor.canonical k.1 ∘ ⇑σ)
        (Spinor.canonicalSlots k.2 ∘ ⇑τ) J) =
      -(∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        FiniteCurvature.chiralCoordinate neg (HighestSpinor.canonical k.1 ∘ ⇑σ)
          (Spinor.canonicalSlots k.2 ∘ ⇑τ) J) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcomp : HighestSpinor.canonical k.1 ∘ ⇑(σ * sw) =
        (HighestSpinor.canonical k.1 ∘ ⇑σ) ∘ ⇑sw := by
      ext s; rfl
    change FiniteCurvature.chiralCoordinate neg (HighestSpinor.canonical k.1 ∘ ⇑σ) _ J =
      -FiniteCurvature.chiralCoordinate neg (HighestSpinor.canonical k.1 ∘ ⇑(σ * sw)) _ J
    rw [hcomp, hanti, neg_neg]
  linear_combination hneg / 2

private theorem lc_projectionCoordinate_kill_metric_03 {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (Q : (Fin r → Index) → Index → Index → ℂ) :
    FiniteCurvature.projectionCoordinate neg k
      (fun v a b c d => FixedTangent.metric a d * Q v b c) = 0 := by
  let sw : Equiv.Perm (HighestSpinor.Slots r) := Equiv.swap (.inr 0) (.inr 3)
  apply lc_projectionCoordinate_eq_zero_of_swap neg k _ sw
  intro u p
  have hsw_inl (i : Fin r) : sw (.inl i) = .inl i := by
    simp [sw, Equiv.swap_apply_def]
  have hsw_0 : sw (.inr 0) = .inr 3 := by simp [sw]
  have hsw_3 : sw (.inr 3) = .inr 0 := by simp [sw]
  have hsw_1 : sw (.inr 1) = .inr 1 := by simp [sw, Equiv.swap_apply_def]
  have hsw_2 : sw (.inr 2) = .inr 2 := by simp [sw, Equiv.swap_apply_def]
  cases neg <;> simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate,
    Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Function.comp_apply, hsw_inl, hsw_0, hsw_1,
    hsw_2, hsw_3, FixedTangent.metric]
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 3)) (u (.inr 0))]
    ring
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 3)) (u (.inr 0))]
    ring

private theorem lc_projectionCoordinate_kill_metric_13 {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (Q : (Fin r → Index) → Index → Index → ℂ) :
    FiniteCurvature.projectionCoordinate neg k
      (fun v a b c d => FixedTangent.metric b d * Q v a c) = 0 := by
  let sw : Equiv.Perm (HighestSpinor.Slots r) := Equiv.swap (.inr 1) (.inr 3)
  apply lc_projectionCoordinate_eq_zero_of_swap neg k _ sw
  intro u p
  have hsw_inl (i : Fin r) : sw (.inl i) = .inl i := by simp [sw, Equiv.swap_apply_def]
  have hsw_0 : sw (.inr 0) = .inr 0 := by simp [sw, Equiv.swap_apply_def]
  have hsw_1 : sw (.inr 1) = .inr 3 := by simp [sw]
  have hsw_2 : sw (.inr 2) = .inr 2 := by simp [sw, Equiv.swap_apply_def]
  have hsw_3 : sw (.inr 3) = .inr 1 := by simp [sw]
  cases neg <;> simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate,
    Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Function.comp_apply, hsw_inl, hsw_0, hsw_1,
    hsw_2, hsw_3, FixedTangent.metric]
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 3)) (u (.inr 1))]
    ring
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 3)) (u (.inr 1))]
    ring

private theorem lc_projectionCoordinate_kill_metric_02 {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (Q : (Fin r → Index) → Index → Index → ℂ) :
    FiniteCurvature.projectionCoordinate neg k
      (fun v a b c d => FixedTangent.metric a c * Q v b d) = 0 := by
  let sw : Equiv.Perm (HighestSpinor.Slots r) := Equiv.swap (.inr 0) (.inr 2)
  apply lc_projectionCoordinate_eq_zero_of_swap neg k _ sw
  intro u p
  have hsw_inl (i : Fin r) : sw (.inl i) = .inl i := by simp [sw, Equiv.swap_apply_def]
  have hsw_0 : sw (.inr 0) = .inr 2 := by simp [sw]
  have hsw_1 : sw (.inr 1) = .inr 1 := by simp [sw, Equiv.swap_apply_def]
  have hsw_2 : sw (.inr 2) = .inr 0 := by simp [sw]
  have hsw_3 : sw (.inr 3) = .inr 3 := by simp [sw, Equiv.swap_apply_def]
  cases neg <;> simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate,
    Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Function.comp_apply, hsw_inl, hsw_0, hsw_1,
    hsw_2, hsw_3, FixedTangent.metric]
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 2)) (u (.inr 0))]
    ring
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 2)) (u (.inr 0))]
    ring

private theorem lc_projectionCoordinate_kill_metric_12 {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (Q : (Fin r → Index) → Index → Index → ℂ) :
    FiniteCurvature.projectionCoordinate neg k
      (fun v a b c d => FixedTangent.metric b c * Q v a d) = 0 := by
  let sw : Equiv.Perm (HighestSpinor.Slots r) := Equiv.swap (.inr 1) (.inr 2)
  apply lc_projectionCoordinate_eq_zero_of_swap neg k _ sw
  intro u p
  have hsw_inl (i : Fin r) : sw (.inl i) = .inl i := by simp [sw, Equiv.swap_apply_def]
  have hsw_0 : sw (.inr 0) = .inr 0 := by simp [sw, Equiv.swap_apply_def]
  have hsw_1 : sw (.inr 1) = .inr 2 := by simp [sw]
  have hsw_2 : sw (.inr 2) = .inr 1 := by simp [sw]
  have hsw_3 : sw (.inr 3) = .inr 3 := by simp [sw, Equiv.swap_apply_def]
  cases neg <;> simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate,
    Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Function.comp_apply, hsw_inl, hsw_0, hsw_1,
    hsw_2, hsw_3, FixedTangent.metric]
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 2)) (u (.inr 1))]
    ring
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [FixedTangent.epsilonLower_swap (u (.inr 2)) (u (.inr 1))]
    ring

private theorem lc_projectionCoordinate_scalarJet {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (Λ : ℂ) :
    FiniteCurvature.projectionCoordinate neg k (FiniteCurvature.scalarJet r Λ) = 0 := by
  cases r with
  | zero =>
      have hdecomp : FiniteCurvature.scalarJet 0 Λ =
          (fun v a b c d => FixedTangent.metric a d * ((Λ / 3) * FixedTangent.metric b c)) -
          (fun v a b c d => FixedTangent.metric b d * ((Λ / 3) * FixedTangent.metric a c)) := by
        funext v a b c d
        simp only [FiniteCurvature.scalarJet, OrderZeroCurvature.scalarPart, Pi.sub_apply]
        ring
      rw [hdecomp, map_sub, lc_projectionCoordinate_kill_metric_03,
        lc_projectionCoordinate_kill_metric_13, sub_self]
  | succ n =>
      simp only [FiniteCurvature.scalarJet, map_zero]

private theorem lc_d5IterPD_add (w : List Index) (P Q : D5Poly) :
    d5IterPD w (P + Q) = d5IterPD w P + d5IterPD w Q := by
  induction w with
  | nil => rfl
  | cons a l ih =>
      simp only [d5IterPD, List.foldr_cons] at ih ⊢
      rw [ih, map_add]

private theorem lc_d5IterPD_sub (w : List Index) (P Q : D5Poly) :
    d5IterPD w (P - Q) = d5IterPD w P - d5IterPD w Q := by
  induction w with
  | nil => rfl
  | cons a l ih =>
      simp only [d5IterPD, List.foldr_cons] at ih ⊢
      rw [ih, map_sub]

private theorem lc_d5IterPD_smul (w : List Index) (c : ℂ) (P : D5Poly) :
    d5IterPD w (c • P) = c • d5IterPD w P := by
  induction w with
  | nil => rfl
  | cons a l ih =>
      simp only [d5IterPD, List.foldr_cons] at ih ⊢
      rw [ih, Derivation.map_smul]

private theorem lc_d5IterPD_append (w₁ w₂ : List Index) (P : D5Poly) :
    d5IterPD (w₁ ++ w₂) P = d5IterPD w₁ (d5IterPD w₂ P) := by
  induction w₁ with
  | nil => rfl
  | cons a l ih =>
      simp only [List.cons_append, d5IterPD, List.foldr_cons] at ih ⊢
      rw [ih]

private theorem lc_projectionCoordinate_d5KN {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (P : D5Tensor) :
    FiniteCurvature.projectionCoordinate neg k
      (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5KN P a b c d))) = 0 := by
  let Q : (Fin r → Index) → Index → Index → ℂ :=
    fun v p q => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (P p q))
  have hdecomp :
      (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5KN P a b c d))) =
      ((fun v a b c d => FixedTangent.metric a d * Q v b c) -
       (fun v a b c d => FixedTangent.metric b d * Q v a c) -
       (fun v a b c d => FixedTangent.metric a c * Q v b d)) +
       (fun v a b c d => FixedTangent.metric b c * Q v a d) := by
    funext v a b c d
    change MvPolynomial.constantCoeff (d5IterPD (List.ofFn v)
      (FixedTangent.metric a d • P b c - FixedTangent.metric b d • P a c -
        FixedTangent.metric a c • P b d + FixedTangent.metric b c • P a d)) = _
    rw [lc_d5IterPD_add, lc_d5IterPD_sub, lc_d5IterPD_sub,
      lc_d5IterPD_smul, lc_d5IterPD_smul, lc_d5IterPD_smul, lc_d5IterPD_smul]
    simp only [map_add, map_sub, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.constantCoeff_C, Pi.add_apply, Pi.sub_apply, Q]
  rw [hdecomp, map_add, map_sub, map_sub,
    lc_projectionCoordinate_kill_metric_03, lc_projectionCoordinate_kill_metric_13,
    lc_projectionCoordinate_kill_metric_02, lc_projectionCoordinate_kill_metric_12]
  ring

private theorem lc_germPlusComp_eq_proj (Λ : ℂ) (g : MetricField) (r a₁ j : ℕ) :
    residuePlusComp r (germPlusRecord Λ g r) a₁ j =
      if h : a₁ ≤ r + 4 ∧ j ≤ r then
        FiniteCurvature.projectionCoordinate false
          (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
          (fun v a b c d => riemannJet g r 0 (Sum.elim v ![a, b, c, d]))
      else 0 := by
  unfold residuePlusComp germPlusRecord germRecordPair FiniteCurvature.sourceProjection
  split_ifs with h
  · let k : Fin ((r + 4) + 1) × Fin (r + 1) :=
      (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
    have hcoeff := (FiniteCurvature.coefficientMap_projection_plus
      (FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0) -
        FiniteCurvature.scalarJet r Λ) k).symm
    change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2 _ = _
    dsimp only
    rw [hcoeff]
    change FiniteCurvature.projectionCoordinate ((0 : Fin 2) != 0) k _ = _
    simp only [bne_self_eq_false, map_sub, lc_projectionCoordinate_scalarJet, sub_zero]
    congr 1
    funext v a b c d
    simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
      TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor]
    have hrefl : (fun i : Index => (LinearEquiv.refl ℂ Point) (Pi.single i (1 : ℂ))) =
        fun i => Pi.single i (1 : ℂ) := rfl
    rw [hrefl, FrameContraction.transform_identity]
  · rfl

private theorem lc_germMinusComp_eq_proj (Λ : ℂ) (g : MetricField) (r a₁ j : ℕ) :
    residueMinusComp r (germMinusRecord Λ g r) a₁ j =
      if h : a₁ ≤ r ∧ j ≤ r + 4 then
        FiniteCurvature.projectionCoordinate true
          (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
          (fun v a b c d => riemannJet g r 0 (Sum.elim v ![a, b, c, d]))
      else 0 := by
  unfold residueMinusComp germMinusRecord germRecordPair FiniteCurvature.sourceProjection
  split_ifs with h
  · let k : Fin ((r + 4) + 1) × Fin (r + 1) :=
      (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
    have hcoeff := (FiniteCurvature.coefficientMap_projection_minus
      (FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0) -
        FiniteCurvature.scalarJet r Λ) k).symm
    change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1 _ = _
    dsimp only
    rw [hcoeff]
    change FiniteCurvature.projectionCoordinate ((1 : Fin 2) != 0) k _ = _
    have h1 : ((1 : Fin 2) != 0) = true := rfl
    rw [h1, map_sub, lc_projectionCoordinate_scalarJet, sub_zero]
    congr 1
    funext v a b c d
    simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
      TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor]
    have hrefl : (fun i : Index => (LinearEquiv.refl ℂ Point) (Pi.single i (1 : ℂ))) =
        fun i => Pi.single i (1 : ℂ) := rfl
    rw [hrefl, FrameContraction.transform_identity]
  · rfl

private theorem lc_d5RecordPlusComp_eq_proj (r a₁ j : ℕ) (h_poly : D5Tensor) :
    residuePlusComp r (d5RecordFun r h_poly).1 a₁ j =
      if h : a₁ ≤ r + 4 ∧ j ≤ r then
        FiniteCurvature.projectionCoordinate false
          (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
          (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinRiemann h_poly a b c d)))
      else 0 := by
  unfold residuePlusComp d5RecordFun Paper.averagedProjection
  simp only [TensorCurvature.components_tensor]
  split_ifs with h
  · let k : Fin ((r + 4) + 1) × Fin (r + 1) :=
      (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
    have hcoeff := (FiniteCurvature.coefficientMap_projection_plus (d5RecordJet r h_poly) k).symm
    change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2 _ = _
    rw [hcoeff]
    change FiniteCurvature.projectionCoordinate ((0 : Fin 2) != 0) k (d5RecordJet r h_poly) = _
    simp only [bne_self_eq_false]
    have hdecomp : d5RecordJet r h_poly =
        (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinRiemann h_poly a b c d))) -
        (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5KN (d5Schouten h_poly) a b c d))) := by
      funext v a b c d
      unfold d5RecordJet d5LinWeyl
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
      rw [lc_d5IterPD_sub, map_sub]
    rw [hdecomp, map_sub, lc_projectionCoordinate_d5KN, sub_zero]
  · rfl

private theorem lc_d5RecordMinusComp_eq_proj (r a₁ j : ℕ) (h_poly : D5Tensor) :
    residueMinusComp r (d5RecordFun r h_poly).2 a₁ j =
      if h : a₁ ≤ r ∧ j ≤ r + 4 then
        FiniteCurvature.projectionCoordinate true
          (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
          (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinRiemann h_poly a b c d)))
      else 0 := by
  unfold residueMinusComp d5RecordFun Paper.averagedProjection
  simp only [TensorCurvature.components_tensor]
  split_ifs with h
  · let k : Fin ((r + 4) + 1) × Fin (r + 1) :=
      (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
    have hcoeff := (FiniteCurvature.coefficientMap_projection_minus (d5RecordJet r h_poly) k).symm
    change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1 _ = _
    rw [hcoeff]
    change FiniteCurvature.projectionCoordinate ((1 : Fin 2) != 0) k (d5RecordJet r h_poly) = _
    have h1 : ((1 : Fin 2) != 0) = true := rfl
    rw [h1]
    have hdecomp : d5RecordJet r h_poly =
        (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinRiemann h_poly a b c d))) -
        (fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5KN (d5Schouten h_poly) a b c d))) := by
      funext v a b c d
      unfold d5RecordJet d5LinWeyl
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
      rw [lc_d5IterPD_sub, map_sub]
    rw [hdecomp, map_sub, lc_projectionCoordinate_d5KN, sub_zero]
  · rfl

private theorem lc_ampTaylorCoeff_chiralCoordinate [FT13LinCurvCtx] {r : ℕ} (neg : Bool)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex)
    (J : ℂ → HighestCurvature.Jet r)
    (hJ : ∀ v a b c d, AnalyticAt ℂ (fun ε => J ε v a b c d) 0) (n : ℕ) :
    AnalyticAt ℂ (fun ε => FiniteCurvature.chiralCoordinate neg u p (J ε)) 0 ∧
    ampTaylorCoeff (fun ε => FiniteCurvature.chiralCoordinate neg u p (J ε)) n =
      FiniteCurvature.chiralCoordinate neg u p (fun v a b c d => ampTaylorCoeff (fun ε => J ε v a b c d) n) := by
  cases neg
  · simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate, Bool.false_eq_true,
      ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    have hAn : AnalyticAt ℂ (fun ε =>
        -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
          FixedTangent.epsilonUpper a' b' * FixedTangent.epsilonUpper c' d' *
            J ε (fun i => (u (.inl i), p i)) (u (.inr 0), a') (u (.inr 1), b')
              (u (.inr 2), c') (u (.inr 3), d')) 0 :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
              analyticAt_const.fun_mul (hJ _ _ _ _ _))
    refine ⟨hAn, ?_⟩
    rw [lc_ampTaylorCoeff_const_mul _ (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
            analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    congr 1
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
            analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
          analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
        analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun d' _ =>
      analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun d' _ => ?_
    exact lc_ampTaylorCoeff_const_mul _ (hJ _ _ _ _ _) n
  · simp only [FiniteCurvature.chiralCoordinate, FiniteCurvature.coordinate, ↓reduceIte,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    have hAn : AnalyticAt ℂ (fun ε =>
        -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
          FixedTangent.epsilonUpper a' b' * FixedTangent.epsilonUpper c' d' *
            J ε (fun i => (p i, u (.inl i))) (a', u (.inr 0)) (b', u (.inr 1))
              (c', u (.inr 2)) (d', u (.inr 3))) 0 :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
              analyticAt_const.fun_mul (hJ _ _ _ _ _))
    refine ⟨hAn, ?_⟩
    rw [lc_ampTaylorCoeff_const_mul _ (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
            analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    congr 1
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun a' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
            analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun b' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
          analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
        analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun d' _ =>
      analyticAt_const.fun_mul (hJ _ _ _ _ _)) n]
    refine Finset.sum_congr rfl fun d' _ => ?_
    exact lc_ampTaylorCoeff_const_mul _ (hJ _ _ _ _ _) n

private theorem lc_ampTaylorCoeff_projectionCoordinate [FT13LinCurvCtx] {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (J : ℂ → HighestCurvature.Jet r)
    (hJ : ∀ v a b c d, AnalyticAt ℂ (fun ε => J ε v a b c d) 0) (n : ℕ) :
    AnalyticAt ℂ (fun ε => FiniteCurvature.projectionCoordinate neg k (J ε)) 0 ∧
    ampTaylorCoeff (fun ε => FiniteCurvature.projectionCoordinate neg k (J ε)) n =
      FiniteCurvature.projectionCoordinate neg k (fun v a b c d => ampTaylorCoeff (fun ε => J ε v a b c d) n) := by
  unfold FiniteCurvature.projectionCoordinate
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have hsumAn : AnalyticAt ℂ (fun ε =>
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        FiniteCurvature.chiralCoordinate neg (HighestSpinor.canonical k.1 ∘ ⇑σ)
          (Spinor.canonicalSlots k.2 ∘ ⇑τ) (J ε)) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun τ _ =>
        (lc_ampTaylorCoeff_chiralCoordinate neg _ _ J hJ n).1
  refine ⟨analyticAt_const.fun_mul hsumAn, ?_⟩
  rw [lc_ampTaylorCoeff_const_mul _ hsumAn n,
    lc_ampTaylorCoeff_sum Finset.univ _ (fun σ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun τ _ =>
        (lc_ampTaylorCoeff_chiralCoordinate neg _ _ J hJ n).1) n]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun τ _ =>
    (lc_ampTaylorCoeff_chiralCoordinate neg _ _ J hJ n).1) n]
  exact Finset.sum_congr rfl fun τ _ =>
    (lc_ampTaylorCoeff_chiralCoordinate neg _ _ J hJ n).2

/-- Master linearized free-record readout theorem: for any jointly analytic metric families
`g₁, g₂` on open `U` with `0 ∈ U`, `g₁ 0 x = η`, `g₂ ≡ g₁ (mod ε^{N+1})`, ANY scalar functions
`Λ₁, Λ₂ : ℂ → ℂ`, and ANY `h_poly : D5Tensor` matching the degree-`(r + 2)` Taylor polynomial
of `h(x) = [ε^{N+1}](g₂ - g₁)` at `0`:
* `germPlusRecord` and `germMinusRecord` agree mod `ε^{N+1}` (independently of `Λ₁, Λ₂`!),
* their order-`(N + 1)` shifts equal `d5RecordFun r h_poly` componentwise! -/
private theorem ft13_linearized_record_shift [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) (h0U : (0 : MPt) ∈ U) {N : ℕ}
    {g₁ g₂ : ℂ → MetricField}
    (hg₁ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x))
    (hg₂ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x))
    (hg₁0 : ∀ x ∈ U, g₁ 0 x = FixedTangent.metric)
    (heq : ∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b))
    (Λ₁ Λ₂ : ℂ → ℂ) (r : ℕ) (h_poly : D5Tensor)
    (hp : ∀ a b x, MvPolynomial.eval x (h_poly a b) =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => g₂ ε (t • x) a b - g₁ ε (t • x) a b) (N + 1)) (r + 2)) :
    ∀ a₁ j : ℕ,
      (jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residuePlusComp r (d5RecordFun r h_poly).1 a₁ j) ∧
      (jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residueMinusComp r (d5RecordFun r h_poly).2 a₁ j) := by
  let h : MetricField := fun x a b => ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1)
  have hhAn : ∀ a b, AnalyticAt ℂ (fun y => h y a b) 0 :=
    (ft13_linearized_curvature_shift hU hg₁ hg₂ hg₁0 heq).1 0 h0U
  have hjet := ft13_linearized_riemannJet_shift hU hg₁ hg₂ hg₁0 heq r 0 h0U
  have hdet₁ : (g₁ 0 0).det ≠ 0 := by rw [hg₁0 0 h0U]; exact lc_eta_det_ne_zero
  have hg₂0 : g₂ 0 0 = FixedTangent.metric := by
    rw [← hg₁0 0 h0U]
    ext a b
    have h0 := (lc_jetTrunc_eq_iff N _ _).mp (heq 0 h0U a b) 0 (Nat.zero_le N)
    rwa [lc_ampTaylorCoeff_zero, lc_ampTaylorCoeff_zero] at h0
  have hdet₂ : (g₂ 0 0).det ≠ 0 := by rw [hg₂0]; exact lc_eta_det_ne_zero
  let J₁ : ℂ → HighestCurvature.Jet r :=
    fun ε v a b c d => riemannJet (g₁ ε) r 0 (Sum.elim v ![a, b, c, d])
  let J₂ : ℂ → HighestCurvature.Jet r :=
    fun ε v a b c d => riemannJet (g₂ ε) r 0 (Sum.elim v ![a, b, c, d])
  have hJ₁An : ∀ v a b c d, AnalyticAt ℂ (fun ε => J₁ ε v a b c d) 0 := fun v a b c d =>
    lc_analyticAt_slice_eps (lc_analyticAt_joint_riemannJet (hg₁ 0 h0U) hdet₁ r (Sum.elim v ![a, b, c, d]))
  have hJ₂An : ∀ v a b c d, AnalyticAt ℂ (fun ε => J₂ ε v a b c d) 0 := fun v a b c d =>
    lc_analyticAt_slice_eps (lc_analyticAt_joint_riemannJet (hg₂ 0 h0U) hdet₂ r (Sum.elim v ![a, b, c, d]))
  have htop_eq : (fun v a b c d => ampTaylorCoeff (fun ε => J₂ ε v a b c d - J₁ ε v a b c d) (N + 1)) =
      fun v a b c d => MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinRiemann h_poly a b c d)) := by
    funext v a b c d
    have hj := (hjet (Sum.elim v ![a, b, c, d])).2.2
    have hlin_an (p q i j' : Index) : AnalyticAt ℂ (fun y => metricSecond h y i j' p q) 0 :=
      lc_analyticAt_coordPartial (lc_analyticAt_coordPartial (hhAn p q) j') i
    have hiter : ft13IterCoordPartial (List.ofFn v)
        (fun y => CoordinateCurvature.linear (metricSecond h y) a b c d) 0 =
        (1 / 2 : ℂ) *
          (ft13IterCoordPartial (List.ofFn v ++ [a, c]) (fun y => h y b d) 0 +
           ft13IterCoordPartial (List.ofFn v ++ [b, d]) (fun y => h y a c) 0 -
           ft13IterCoordPartial (List.ofFn v ++ [a, d]) (fun y => h y b c) 0 -
           ft13IterCoordPartial (List.ofFn v ++ [b, c]) (fun y => h y a d) 0) := by
      unfold CoordinateCurvature.linear
      rw [lc_iterCoordPartial_div_const _
            ((((hlin_an b d a c).fun_add (hlin_an a c b d)).fun_sub
              (hlin_an b c a d)).fun_sub (hlin_an a d b c)) 2,
        lc_iterCoordPartial_sub _
          (((hlin_an b d a c).fun_add (hlin_an a c b d)).fun_sub (hlin_an b c a d))
          (hlin_an a d b c),
        lc_iterCoordPartial_sub _
          ((hlin_an b d a c).fun_add (hlin_an a c b d)) (hlin_an b c a d),
        lc_iterCoordPartial_add _ (hlin_an b d a c) (hlin_an a c b d)]
      have hsec (i j' p q : Index) :
          (fun y => metricSecond h y i j' p q) = ft13IterCoordPartial [i, j'] (fun y => h y p q) := rfl
      simp_rw [hsec, ← lc_iterCoordPartial_append]
      ring
    have hterm (i j' p q : Index) :
        ft13IterCoordPartial (List.ofFn v ++ [i, j']) (fun y => h y p q) 0 =
          MvPolynomial.constantCoeff (d5IterPD (List.ofFn v)
            (MvPolynomial.pderiv i (MvPolynomial.pderiv j' (h_poly p q)))) := by
      rw [lc_iterCoordPartial_zero_eq_constCoeff (hhAn p q) (List.ofFn v ++ [i, j']) (h_poly p q)
        (fun y => by simp only [List.length_append, List.length_ofFn, List.length_cons,
          List.length_nil]; exact hp p q y),
        lc_d5IterPD_append]
      rfl
    have hJ : ampTaylorCoeff (fun ε => J₂ ε v a b c d - J₁ ε v a b c d) (N + 1) =
        ft13IterCoordPartial (List.ofFn v)
          (fun y => CoordinateCurvature.linear (metricSecond h y) a b c d) 0 := by
      have hv0 : (![a, b, c, d] : Fin 4 → Index) 0 = a := rfl
      have hv1 : (![a, b, c, d] : Fin 4 → Index) 1 = b := rfl
      have hv2 : (![a, b, c, d] : Fin 4 → Index) 2 = c := rfl
      have hv3 : (![a, b, c, d] : Fin 4 → Index) 3 = d := rfl
      simp only [Sum.elim_inl, Sum.elim_inr, hv0, hv1, hv2, hv3] at hj
      exact hj
    rw [hJ, hiter, hterm a c b d, hterm b d a c, hterm a d b c, hterm b c a d]
    change _ = MvPolynomial.constantCoeff (d5IterPD (List.ofFn v)
      ((1 / 2 : ℂ) • (MvPolynomial.pderiv a (MvPolynomial.pderiv c (h_poly b d)) +
        MvPolynomial.pderiv b (MvPolynomial.pderiv d (h_poly a c)) -
        MvPolynomial.pderiv a (MvPolynomial.pderiv d (h_poly b c)) -
        MvPolynomial.pderiv b (MvPolynomial.pderiv c (h_poly a d)))))
    rw [lc_d5IterPD_smul, lc_d5IterPD_sub, lc_d5IterPD_sub, lc_d5IterPD_add]
    simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C,
      map_sub, map_add]
  intro a₁ j
  constructor
  · simp_rw [lc_germPlusComp_eq_proj, lc_d5RecordPlusComp_eq_proj]
    split_ifs with hidx
    · let k : Fin ((r + 4) + 1) × Fin (r + 1) :=
        (⟨a₁, Nat.lt_succ_of_le hidx.1⟩, ⟨j, Nat.lt_succ_of_le hidx.2⟩)
      constructor
      · rw [lc_jetTrunc_eq_iff]
        intro n hn
        rw [(lc_ampTaylorCoeff_projectionCoordinate false k J₂ hJ₂An n).2,
          (lc_ampTaylorCoeff_projectionCoordinate false k J₁ hJ₁An n).2]
        congr 1
        funext v a b c d
        exact (lc_jetTrunc_eq_iff N _ _).mp (hjet (Sum.elim v ![a, b, c, d])).2.1 n hn
      · have hsub : (fun ε => FiniteCurvature.projectionCoordinate false k (J₂ ε) -
            FiniteCurvature.projectionCoordinate false k (J₁ ε)) =
            fun ε => FiniteCurvature.projectionCoordinate false k (fun v a b c d =>
              J₂ ε v a b c d - J₁ ε v a b c d) := by
          funext ε; exact (map_sub _ (J₂ ε) (J₁ ε)).symm
        rw [hsub, (lc_ampTaylorCoeff_projectionCoordinate false k
          (fun ε v a b c d => J₂ ε v a b c d - J₁ ε v a b c d)
          (fun v a b c d => (hJ₂An v a b c d).fun_sub (hJ₁An v a b c d)) (N + 1)).2, htop_eq]
    · exact ⟨rfl, by simpa only [sub_self] using lc_ampTaylorCoeff_zero_fun (N + 1)⟩
  · simp_rw [lc_germMinusComp_eq_proj, lc_d5RecordMinusComp_eq_proj]
    split_ifs with hidx
    · let k : Fin ((r + 4) + 1) × Fin (r + 1) :=
        (⟨j, Nat.lt_succ_of_le hidx.2⟩, ⟨a₁, Nat.lt_succ_of_le hidx.1⟩)
      constructor
      · rw [lc_jetTrunc_eq_iff]
        intro n hn
        rw [(lc_ampTaylorCoeff_projectionCoordinate true k J₂ hJ₂An n).2,
          (lc_ampTaylorCoeff_projectionCoordinate true k J₁ hJ₁An n).2]
        congr 1
        funext v a b c d
        exact (lc_jetTrunc_eq_iff N _ _).mp (hjet (Sum.elim v ![a, b, c, d])).2.1 n hn
      · have hsub : (fun ε => FiniteCurvature.projectionCoordinate true k (J₂ ε) -
            FiniteCurvature.projectionCoordinate true k (J₁ ε)) =
            fun ε => FiniteCurvature.projectionCoordinate true k (fun v a b c d =>
              J₂ ε v a b c d - J₁ ε v a b c d) := by
          funext ε; exact (map_sub _ (J₂ ε) (J₁ ε)).symm
        rw [hsub, (lc_ampTaylorCoeff_projectionCoordinate true k
          (fun ε v a b c d => J₂ ε v a b c d - J₁ ε v a b c d)
          (fun v a b c d => (hJ₂An v a b c d).fun_sub (hJ₁An v a b c d)) (N + 1)).2, htop_eq]
    · exact ⟨rfl, by simpa only [sub_self] using lc_ampTaylorCoeff_zero_fun (N + 1)⟩

/-- Conformal invariance of free records at order `N + 1`: changing the conformal factor `d` at
order `N + 1` leaves `germPlusRecord` and `germMinusRecord` completely unchanged through
order `N + 1`, and for simultaneous `(d, A)` shifts the order-`(N + 1)` record shift depends
only on `δA` via `d5RecordFun r hA_poly`! -/
private theorem ft13_conformal_record_invariance [FT13LinCurvCtx] {U : Set MPt} (hU : IsOpen U) (h0U : (0 : MPt) ∈ U) {N : ℕ}
    {d₁ d₂ : ℂ → MPt → ℂ} {A₁ A₂ : ℂ → MetricField}
    (hd₁ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x))
    (hd₂ : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x))
    (hA₁ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₁ p.1 p.2 a b) (0, x))
    (hA₂ : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₂ p.1 p.2 a b) (0, x))
    (hd₁0 : ∀ x ∈ U, d₁ 0 x = 1)
    (hA₁0 : ∀ x ∈ U, A₁ 0 x = FixedTangent.metric)
    (hd_eq : ∀ x ∈ U, jetTrunc N (fun ε => d₂ ε x) = jetTrunc N (fun ε => d₁ ε x))
    (hA_eq : ∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => A₂ ε x a b) = jetTrunc N (fun ε => A₁ ε x a b))
    (Λ₁ Λ₂ : ℂ → ℂ) (r : ℕ) (hA_poly : D5Tensor) (hd_poly : D5Poly)
    (hpA : ∀ a b x, MvPolynomial.eval x (hA_poly a b) =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => A₂ ε (t • x) a b - A₁ ε (t • x) a b) (N + 1)) (r + 2))
    (hpd : ∀ x, MvPolynomial.eval x hd_poly =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => d₂ ε (t • x) - d₁ ε (t • x)) (N + 1)) (r + 2)) :
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A₁ ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A₂ ε x
    ∀ a₁ j : ℕ,
      (jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residuePlusComp r (d5RecordFun r hA_poly).1 a₁ j) ∧
      (jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residueMinusComp r (d5RecordFun r hA_poly).2 a₁ j) := by
  intro g₁ g₂
  have hconf := ft13_conformal_metric_shift hd₁ hd₂ hA₁ hA₂ hd₁0 hA₁0 hd_eq hA_eq
  let h_poly : D5Tensor := hA_poly - d5EtaMul ((2 : ℂ) • hd_poly)
  have hp : ∀ a b x, MvPolynomial.eval x (h_poly a b) =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => g₂ ε (t • x) a b - g₁ ε (t • x) a b) (N + 1)) (r + 2) := by
    intro a b x
    have hcont : ContinuousAt (fun t : ℂ => t • x) (0 : ℂ) :=
      (continuous_id.smul continuous_const).continuousAt
    have htend : Tendsto (fun t : ℂ => t • x) (𝓝 (0 : ℂ)) (𝓝 (0 : MPt)) := by
      simpa only [zero_smul] using hcont.tendsto
    have hev : (fun t : ℂ => ampTaylorCoeff (fun ε => g₂ ε (t • x) a b - g₁ ε (t • x) a b) (N + 1)) =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => ampTaylorCoeff (fun ε => A₂ ε (t • x) a b - A₁ ε (t • x) a b) (N + 1) -
          (2 * FixedTangent.metric a b) * ampTaylorCoeff (fun ε => d₂ ε (t • x) - d₁ ε (t • x)) (N + 1)) := by
      filter_upwards [htend.eventually (hU.mem_nhds h0U)] with t ht
      rw [hconf.2.2.2.2 (t • x) ht a b]
      ring
    have hAnA : AnalyticAt ℂ (fun t : ℂ =>
        ampTaylorCoeff (fun ε => A₂ ε (t • x) a b - A₁ ε (t • x) a b) (N + 1)) 0 := by
      have h0 : AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => A₂ ε y a b - A₁ ε y a b) (N + 1))
          ((0 : ℂ) • x) := by
        simpa only [zero_smul] using
          lc_ampTaylorCoeff_analyticAt_x ((hA₂ 0 h0U a b).fun_sub (hA₁ 0 h0U a b)) (N + 1)
      exact h0.comp (g := fun y => ampTaylorCoeff (fun ε => A₂ ε y a b - A₁ ε y a b) (N + 1))
        (f := fun t : ℂ => t • x) (analyticAt_id.fun_smul analyticAt_const)
    have hAnd : AnalyticAt ℂ (fun t : ℂ =>
        ampTaylorCoeff (fun ε => d₂ ε (t • x) - d₁ ε (t • x)) (N + 1)) 0 := by
      have h0 : AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => d₂ ε y - d₁ ε y) (N + 1))
          ((0 : ℂ) • x) := by
        simpa only [zero_smul] using
          lc_ampTaylorCoeff_analyticAt_x ((hd₂ 0 h0U).fun_sub (hd₁ 0 h0U)) (N + 1)
      exact h0.comp (g := fun y => ampTaylorCoeff (fun ε => d₂ ε y - d₁ ε y) (N + 1))
        (f := fun t : ℂ => t • x) (analyticAt_id.fun_smul analyticAt_const)
    rw [lc_ampTaylorCoeff_congr hev (r + 2),
      lc_ampTaylorCoeff_sub hAnA (analyticAt_const.fun_mul hAnd) (r + 2),
      lc_ampTaylorCoeff_const_mul _ hAnd (r + 2), ← hpA a b x, ← hpd x]
    change MvPolynomial.eval x (hA_poly a b - FixedTangent.metric a b • ((2 : ℂ) • hd_poly)) = _
    simp only [map_sub, MvPolynomial.smul_eval]
    ring
  have hrec := ft13_linearized_record_shift hU h0U hconf.1 hconf.2.1 hconf.2.2.1 hconf.2.2.2.1
    Λ₁ Λ₂ r h_poly hp
  have hweyl : d5RecordFun r h_poly = d5RecordFun r hA_poly := by
    have hw : d5LinWeyl h_poly = d5LinWeyl hA_poly := by
      dsimp only [h_poly]
      rw [map_sub, lc_weyl_eta, sub_zero]
    unfold d5RecordFun d5RecordJet
    rw [hw]
  intro a₁ j
  simpa only [hweyl] using hrec a₁ j

/-! ## Part 7: Exact nonlinear contracted 2nd Bianchi & constant Einstein trace (S-6) -/

private theorem lc_inverse_symm (G : MetricField) (x : Point)
    (hSym : ∀ a b, G x a b = G x b a) (a b : Index) :
    ordinaryMetricInverse G x a b = ordinaryMetricInverse G x b a := by
  have hgT : (G x).transpose = G x := by
    ext i j; exact hSym j i
  have hiT : (ordinaryMetricInverse G x).transpose = ordinaryMetricInverse G x := by
    change (G x)⁻¹.transpose = (G x)⁻¹
    rw [Matrix.transpose_nonsing_inv, hgT]
  exact congrArg (fun M : Matrix Index Index ℂ => M b a) hiT

private theorem lc_covariant_ricci_eq (G : MetricField) (x : Point)
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) x) (hdet : (G x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i) (a c d : Index) :
    (∑ b : Index, ∑ e : Index, ordinaryMetricInverse G x b e *
      ActualMetricSecondBianchi.covariantCurvatureDerivative G x a b c d e) =
    coordPartial a (fun y => generationRicci G y c d) x -
      (∑ m : Index, connection G (ordinaryMetricInverse G) x a c m * generationRicci G x m d) -
      (∑ m : Index, connection G (ordinaryMetricInverse G) x a d m * generationRicci G x c m) := by
  let I := ordinaryMetricInverse G
  let Γ := connection G I
  let R := curvature G I
  have hIAn (p q : Index) : AnalyticAt ℂ (fun y => I y p q) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component G hG hdet p q
  have hRAn (b e : Index) : AnalyticAt ℂ (fun y => R y b c d e) x :=
    ActualFullRiemannJets.analyticAt_curvature G x hG hdet b c d e
  have hline (f : Point → ℂ) (hf : AnalyticAt ℂ f x) :
      HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
    have hf' : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
    exact (hf'.comp (g := f) (f := shift x a)
      (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt
  have hdRic : coordPartial a (fun y => generationRicci G y c d) x =
      (∑ b : Index, ∑ e : Index, coordPartial a (fun y => I y b e) x * R x b c d e) +
      (∑ b : Index, ∑ e : Index, I x b e * coordPartial a (fun y => R y b c d e) x) := by
    have hD := HasDerivAt.fun_sum (u := Finset.univ) fun (b : Index) _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun (e : Index) _ =>
        (hline _ (hIAn b e)).fun_mul (hline _ (hRAn b e))
    simpa only [generationRicci, WaveMetricGeometry.ricci, coordPartial, shift_zero,
      Finset.sum_add_distrib, I, R] using hD.deriv
  have hdI (b e : Index) : coordPartial a (fun y => I y b e) x =
      -(∑ m : Index, Γ x a m b * I x m e) - ∑ m : Index, Γ x a m e * I x b m :=
    ActualMetricCompatibility.actual_inverse_metric_compatible G x hG hdet hsym a b e
  have hcancel1 :
      (∑ b : Index, ∑ e : Index, (∑ m : Index, Γ x a m b * I x m e) * R x b c d e) =
      ∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a b m * R x m c d e) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have h1 : (∑ b : Index, ∑ e : Index, ∑ m : Index, Γ x a m b * I x m e * R x b c d e) =
        ∑ m : Index, ∑ e : Index, ∑ b : Index, Γ x a m b * I x m e * R x b c d e := by
      calc
        _ = ∑ b : Index, ∑ m : Index, ∑ e : Index, Γ x a m b * I x m e * R x b c d e :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ m : Index, ∑ b : Index, ∑ e : Index, Γ x a m b * I x m e * R x b c d e :=
          Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun m _ => by ring
  have hcancel2 :
      (∑ b : Index, ∑ e : Index, (∑ m : Index, Γ x a m e * I x b m) * R x b c d e) =
      ∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a e m * R x b c d m) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => by ring
  have htermC :
      (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a c m * R x b m d e)) =
      ∑ m : Index, Γ x a c m * generationRicci G x m d := by
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ b : Index, ∑ m : Index, ∑ e : Index, I x b e * (Γ x a c m * R x b m d e) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ m : Index, ∑ b : Index, ∑ e : Index, I x b e * (Γ x a c m * R x b m d e) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [generationRicci, WaveMetricGeometry.ricci, Finset.mul_sum, I, R]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have htermD :
      (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a d m * R x b c m e)) =
      ∑ m : Index, Γ x a d m * generationRicci G x c m := by
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ b : Index, ∑ m : Index, ∑ e : Index, I x b e * (Γ x a d m * R x b c m e) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ m : Index, ∑ b : Index, ∑ e : Index, I x b e * (Γ x a d m * R x b c m e) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [generationRicci, WaveMetricGeometry.ricci, Finset.mul_sum, I, R]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hI_sum : (∑ b : Index, ∑ e : Index, coordPartial a (fun y => I y b e) x * R x b c d e) =
      -(∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a b m * R x m c d e)) -
       (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a e m * R x b c d m)) := by
    simp_rw [hdI, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hcancel1, hcancel2]
  have hcov : (∑ b : Index, ∑ e : Index, I x b e *
      ActualMetricSecondBianchi.covariantCurvatureDerivative G x a b c d e) =
      (∑ b : Index, ∑ e : Index, I x b e * coordPartial a (fun y => R y b c d e) x) -
      (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a b m * R x m c d e)) -
      (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a c m * R x b m d e)) -
      (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a d m * R x b c m e)) -
      (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x a e m * R x b c d m)) := by
    unfold ActualMetricSecondBianchi.covariantCurvatureDerivative
    simp only [mul_sub, Finset.sum_sub_distrib, I, Γ, R]
  rw [hcov, hdRic, hI_sum, htermC, htermD]
  ring

private theorem lc_covariant_curv_swap12 (G : MetricField) (x : Point)
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) x) (hdet : (G x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i) (a b c d e : Index) :
    ActualMetricSecondBianchi.covariantCurvatureDerivative G x a b c d e =
      -ActualMetricSecondBianchi.covariantCurvatureDerivative G x a c b d e := by
  have hAn : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => G z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hG i j).eventually_analyticAt
  have hUnit : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det G hG).continuousAt.eventually_ne hdet
  have hAlgNear : ∀ᶠ y in 𝓝 x, OrderZeroCurvature.IsAlgebraic (curvature G (ordinaryMetricInverse G) y) := by
    filter_upwards [hAn, hUnit, hsym.eventually_nhds] with y hy hdy hsy
    exact ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic G y hy hdy hsy
  have hAlg0 := hAlgNear.self_of_nhds
  have hD : coordPartial a (fun y => curvature G (ordinaryMetricInverse G) y b c d e) x =
      -coordPartial a (fun y => curvature G (ordinaryMetricInverse G) y c b d e) x := by
    have hev : (fun y => curvature G (ordinaryMetricInverse G) y b c d e) =ᶠ[𝓝 x]
        (fun y => (-1 : ℂ) * curvature G (ordinaryMetricInverse G) y c b d e) := by
      filter_upwards [hAlgNear] with y hy
      rw [hy.first_swap c b d e]; ring
    rw [lc_coordPartial_congr hev a,
      lc_coordPartial_const_mul (-1 : ℂ) (ActualFullRiemannJets.analyticAt_curvature G x hG hdet c b d e) a]
    ring
  unfold ActualMetricSecondBianchi.covariantCurvatureDerivative
  rw [hD]
  have h1 (n : Index) : curvature G (ordinaryMetricInverse G) x n c d e =
      -curvature G (ordinaryMetricInverse G) x c n d e := hAlg0.first_swap c n d e
  have h2 (n : Index) : curvature G (ordinaryMetricInverse G) x b n d e =
      -curvature G (ordinaryMetricInverse G) x n b d e := hAlg0.first_swap n b d e
  have h3 (n : Index) : curvature G (ordinaryMetricInverse G) x b c n e =
      -curvature G (ordinaryMetricInverse G) x c b n e := hAlg0.first_swap c b n e
  have h4 (n : Index) : curvature G (ordinaryMetricInverse G) x b c d n =
      -curvature G (ordinaryMetricInverse G) x c b d n := hAlg0.first_swap c b d n
  simp_rw [h1, h2, h3, h4, mul_neg, Finset.sum_neg_distrib]
  ring

private theorem lc_covariant_curv_swap_both (G : MetricField) (x : Point)
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) x) (hdet : (G x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i) (b c a d e : Index) :
    ActualMetricSecondBianchi.covariantCurvatureDerivative G x b c a d e =
      ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d := by
  have hAn : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => G z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hG i j).eventually_analyticAt
  have hUnit : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det G hG).continuousAt.eventually_ne hdet
  have hAlgNear : ∀ᶠ y in 𝓝 x, OrderZeroCurvature.IsAlgebraic (curvature G (ordinaryMetricInverse G) y) := by
    filter_upwards [hAn, hUnit, hsym.eventually_nhds] with y hy hdy hsy
    exact ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic G y hy hdy hsy
  have hAlg0 := hAlgNear.self_of_nhds
  have hboth (y : Point) (hy : OrderZeroCurvature.IsAlgebraic (curvature G (ordinaryMetricInverse G) y))
      (p q r s : Index) :
      curvature G (ordinaryMetricInverse G) y p q r s =
        curvature G (ordinaryMetricInverse G) y q p s r := by
    rw [hy.first_swap q p r s, hy.last_swap q p s r, neg_neg]
  have hD : coordPartial b (fun y => curvature G (ordinaryMetricInverse G) y c a d e) x =
      coordPartial b (fun y => curvature G (ordinaryMetricInverse G) y a c e d) x :=
    lc_coordPartial_congr (hAlgNear.mono fun y hy => hboth y hy c a d e) b
  unfold ActualMetricSecondBianchi.covariantCurvatureDerivative
  rw [hD]
  have h1 (n : Index) : curvature G (ordinaryMetricInverse G) x n a d e =
      curvature G (ordinaryMetricInverse G) x a n e d := hboth x hAlg0 n a d e
  have h2 (n : Index) : curvature G (ordinaryMetricInverse G) x c n d e =
      curvature G (ordinaryMetricInverse G) x n c e d := hboth x hAlg0 c n d e
  have h3 (n : Index) : curvature G (ordinaryMetricInverse G) x c a n e =
      curvature G (ordinaryMetricInverse G) x a c e n := hboth x hAlg0 c a n e
  have h4 (n : Index) : curvature G (ordinaryMetricInverse G) x c a d n =
      curvature G (ordinaryMetricInverse G) x a c n d := hboth x hAlg0 c a d n
  simp_rw [h1, h2, h3, h4]
  ring

/-- Exact nonlinear contracted 2nd Bianchi identity:
`∂_c Λ = 2 ∑_{a,d} g^{ad} ∇_a P°_{cd}` for every analytic, nondegenerate, locally symmetric metric `G`. -/
private theorem ft13_actual_contracted_bianchi (G : MetricField) (x : Point)
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) x) (hdet : (G x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i) (c : Index) :
    coordPartial c (generationEinsteinTrace G) x =
      2 * ∑ a : Index, ∑ d : Index, ordinaryMetricInverse G x a d *
        (coordPartial a (fun y => generationTraceFreeSchouten G y c d) x -
          (∑ m : Index, connection G (ordinaryMetricInverse G) x a c m *
            generationTraceFreeSchouten G x m d) -
          (∑ m : Index, connection G (ordinaryMetricInverse G) x a d m *
            generationTraceFreeSchouten G x c m)) := by
  let I := ordinaryMetricInverse G
  let Γ := connection G I
  let Ric := generationRicci G
  let Λ := generationEinsteinTrace G
  let P := generationTraceFreeSchouten G
  have hIAn (p q : Index) : AnalyticAt ℂ (fun y => I y p q) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component G hG hdet p q
  have hRicAn (p q : Index) : AnalyticAt ℂ (fun y => Ric y p q) x := by
    unfold Ric generationRicci WaveMetricGeometry.ricci
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hIAn a d).fun_mul (ActualFullRiemannJets.analyticAt_curvature G x hG hdet a p q d)
  have hΛAn : AnalyticAt ℂ Λ x := by
    unfold Λ generationEinsteinTrace
    exact lc_analyticAt_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => (hIAn a d).fun_mul (hRicAn a d)) 4
  have hPAn (p q : Index) : AnalyticAt ℂ (fun y => P y p q) x := by
    unfold P generationTraceFreeSchouten
    exact lc_analyticAt_div_const ((hRicAn p q).fun_sub (hΛAn.fun_mul (hG p q))) 2
  have hline (f : Point → ℂ) (hf : AnalyticAt ℂ f x) (k : Index) :
      HasDerivAt (fun t : ℂ => f (shift x k t)) (coordPartial k f x) 0 := by
    have hf' : AnalyticAt ℂ f (shift x k 0) := by simpa only [shift_zero] using hf
    exact (hf'.comp (g := f) (f := shift x k)
      (FiniteWaveGeometry.analyticAt_shift x k)).differentiableAt.hasDerivAt
  -- Contract 2nd Bianchi `∇_a R_{bcde} + ∇_b R_{cade} + ∇_c R_{abde} = 0` with `I^{be} I^{ad}`:
  have hbianchi_sum :
      (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x a b c d e) +
      (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x b c a d e) +
      (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x c a b d e) = 0 := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
    rw [ActualMetricSecondBianchi.actual_differential_bianchi G x hG hdet hsym a b c d e, mul_zero]
  -- Term 1 = ∑ a, d, I^{ad} ∇_a Ric_{cd}
  have hTerm1 :
      (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x a b c d e) =
      ∑ a : Index, ∑ d : Index, I x a d *
        (coordPartial a (fun y => Ric y c d) x -
          (∑ m : Index, Γ x a c m * Ric x m d) -
          (∑ m : Index, Γ x a d m * Ric x c m)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← lc_covariant_ricci_eq G x hG hdet hsym a c d]
    simp only [Finset.mul_sum, mul_assoc, I]
  -- Term 2 = Term 1
  have hTerm2 :
      (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x b c a d e) =
      ∑ a : Index, ∑ d : Index, I x a d *
        (coordPartial a (fun y => Ric y c d) x -
          (∑ m : Index, Γ x a c m * Ric x m d) -
          (∑ m : Index, Γ x a d m * Ric x c m)) := by
    have hswap : (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x b c a d e) =
        ∑ b : Index, ∑ e : Index, I x b e *
          (∑ a : Index, ∑ d : Index, I x a d *
            ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d) := by
      calc
        _ = ∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
              I x b e * (I x a d *
                ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
          rw [lc_covariant_curv_swap_both G x hG hdet hsym b c a d e]; ring
        _ = ∑ b : Index, ∑ e : Index, ∑ a : Index, ∑ d : Index,
              I x b e * (I x a d *
                ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d) := by
          calc
            _ = ∑ a : Index, ∑ b : Index, ∑ d : Index, ∑ e : Index,
                  I x b e * (I x a d *
                    ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ b : Index, ∑ a : Index, ∑ d : Index, ∑ e : Index,
                  I x b e * (I x a d *
                    ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d) :=
              Finset.sum_comm
            _ = ∑ b : Index, ∑ a : Index, ∑ e : Index, ∑ d : Index,
                  I x b e * (I x a d *
                    ActualMetricSecondBianchi.covariantCurvatureDerivative G x b a c e d) :=
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = _ := by simp only [Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    rw [lc_covariant_ricci_eq G x hG hdet hsym b c e]
  -- Term 3 = -4 * ∂_c Λ
  have hTerm3 :
      (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
        I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x c a b d e) =
      -4 * coordPartial c Λ x := by
    have hstep1 :
        (∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ e : Index,
          I x a d * I x b e * ActualMetricSecondBianchi.covariantCurvatureDerivative G x c a b d e) =
        -(∑ a : Index, ∑ d : Index, I x a d *
          (coordPartial c (fun y => Ric y a d) x -
            (∑ m : Index, Γ x c a m * Ric x m d) -
            (∑ m : Index, Γ x c d m * Ric x a m))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← lc_covariant_ricci_eq G x hG hdet hsym c a d]
      have h1 : -(I x a d * ∑ b : Index, ∑ e : Index,
            ordinaryMetricInverse G x b e *
              ActualMetricSecondBianchi.covariantCurvatureDerivative G x c b a d e) =
          ∑ b : Index, ∑ e : Index,
            -(I x a d * (ordinaryMetricInverse G x b e *
              ActualMetricSecondBianchi.covariantCurvatureDerivative G x c b a d e)) := by
        simp only [Finset.mul_sum, Finset.sum_neg_distrib]
      rw [h1]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
      rw [lc_covariant_curv_swap12 G x hG hdet hsym c a b d e]
      change I x a d * I x b e * _ = -(I x a d * (I x b e * _))
      ring
    have hdScal : coordPartial c (fun y => ∑ a : Index, ∑ d : Index, I y a d * Ric y a d) x =
        (∑ a : Index, ∑ d : Index, coordPartial c (fun y => I y a d) x * Ric x a d) +
        (∑ a : Index, ∑ d : Index, I x a d * coordPartial c (fun y => Ric y a d) x) := by
      have hD := HasDerivAt.fun_sum (u := Finset.univ) fun (a : Index) _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun (d : Index) _ =>
          (hline _ (hIAn a d) c).fun_mul (hline _ (hRicAn a d) c)
      simpa only [coordPartial, shift_zero, Finset.sum_add_distrib] using hD.deriv
    have hdI_c (a d : Index) : coordPartial c (fun y => I y a d) x =
        -(∑ m : Index, Γ x c m a * I x m d) - ∑ m : Index, Γ x c m d * I x a m :=
      ActualMetricCompatibility.actual_inverse_metric_compatible G x hG hdet hsym c a d
    have hcanA : (∑ a : Index, ∑ d : Index, (∑ m : Index, Γ x c m a * I x m d) * Ric x a d) =
        ∑ a : Index, ∑ d : Index, I x a d * (∑ m : Index, Γ x c a m * Ric x m d) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc
        _ = ∑ a : Index, ∑ m : Index, ∑ d : Index, Γ x c m a * I x m d * Ric x a d :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ m : Index, ∑ a : Index, ∑ d : Index, Γ x c m a * I x m d * Ric x a d :=
          Finset.sum_comm
        _ = ∑ m : Index, ∑ d : Index, ∑ a : Index, Γ x c m a * I x m d * Ric x a d :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun m _ => by ring
    have hcanD : (∑ a : Index, ∑ d : Index, (∑ m : Index, Γ x c m d * I x a m) * Ric x a d) =
        ∑ a : Index, ∑ d : Index, I x a d * (∑ m : Index, Γ x c d m * Ric x a m) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by ring
    have hscal_eq : (∑ a : Index, ∑ d : Index, I x a d *
        (coordPartial c (fun y => Ric y a d) x -
          (∑ m : Index, Γ x c a m * Ric x m d) -
          (∑ m : Index, Γ x c d m * Ric x a m))) =
        coordPartial c (fun y => ∑ a : Index, ∑ d : Index, I y a d * Ric y a d) x := by
      rw [hdScal]
      have hI_sum : (∑ a : Index, ∑ d : Index, coordPartial c (fun y => I y a d) x * Ric x a d) =
          -(∑ a : Index, ∑ d : Index, I x a d * (∑ m : Index, Γ x c a m * Ric x m d)) -
           (∑ a : Index, ∑ d : Index, I x a d * (∑ m : Index, Γ x c d m * Ric x a m)) := by
        simp_rw [hdI_c, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        rw [hcanA, hcanD]
      rw [hI_sum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hΛ_div : coordPartial c Λ x =
        coordPartial c (fun y => ∑ a : Index, ∑ d : Index, I y a d * Ric y a d) x / 4 :=
      lc_coordPartial_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ => (hIAn a d).fun_mul (hRicAn a d)) 4 c
    rw [hstep1, hscal_eq, hΛ_div]
    ring
  -- Substitute `Ric = 2 * P + Λ * G` into `∑ a, d, I^{ad} ∇_a Ric_{cd}`:
  have hRic_decomp (y : Point) (p q : Index) : Ric y p q = 2 * P y p q + Λ y * G y p q := by
    unfold P generationTraceFreeSchouten; ring
  have hcov_split (a d : Index) :
      (coordPartial a (fun y => Ric y c d) x -
        (∑ m : Index, Γ x a c m * Ric x m d) -
        (∑ m : Index, Γ x a d m * Ric x c m)) =
      2 * (coordPartial a (fun y => P y c d) x -
        (∑ m : Index, Γ x a c m * P x m d) -
        (∑ m : Index, Γ x a d m * P x c m)) +
      coordPartial a Λ x * G x c d := by
    have hD_ric : coordPartial a (fun y => Ric y c d) x =
        2 * coordPartial a (fun y => P y c d) x +
          (coordPartial a Λ x * G x c d + Λ x * coordPartial a (fun y => G y c d) x) := by
      have heq : (fun y => Ric y c d) = fun y => 2 * P y c d + Λ y * G y c d :=
        funext fun y => hRic_decomp y c d
      rw [heq, lc_coordPartial_add (analyticAt_const.fun_mul (hPAn c d)) (hΛAn.fun_mul (hG c d)) a,
        lc_coordPartial_const_mul 2 (hPAn c d) a]
      have hprod := (hline Λ hΛAn a).fun_mul (hline (fun y => G y c d) (hG c d) a)
      have hpd : coordPartial a (fun y => Λ y * G y c d) x =
          coordPartial a Λ x * G x c d + Λ x * coordPartial a (fun y => G y c d) x := by
        simpa only [coordPartial, shift_zero] using hprod.deriv
      rw [hpd]
    rw [hD_ric, ActualMetricCompatibility.actual_metric_compatible G x hdet hsym a c d]
    simp_rw [hRic_decomp x, mul_add, Finset.sum_add_distrib]
    have h2m1 : (∑ m : Index, Γ x a c m * (2 * P x m d)) =
        2 * ∑ m : Index, Γ x a c m * P x m d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have h2m2 : (∑ m : Index, Γ x a d m * (2 * P x c m)) =
        2 * ∑ m : Index, Γ x a d m * P x c m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hLm1 : (∑ m : Index, Γ x a c m * (Λ x * G x m d)) =
        Λ x * ∑ m : Index, Γ x a c m * G x m d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hLm2 : (∑ m : Index, Γ x a d m * (Λ x * G x c m)) =
        Λ x * ∑ m : Index, G x c m * Γ x a d m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [h2m1, h2m2, hLm1, hLm2]
    ring
  have hcontract_Λ :
      (∑ a : Index, ∑ d : Index, I x a d * (coordPartial a Λ x * G x c d)) =
      coordPartial c Λ x := by
    have hGI : G x * I x = 1 := Matrix.mul_nonsing_inv (G x) (isUnit_iff_ne_zero.mpr hdet)
    have hIsym : ∀ a d, I x a d = I x d a := lc_inverse_symm G x hsym.self_of_nhds
    calc
      (∑ a : Index, ∑ d : Index, I x a d * (coordPartial a Λ x * G x c d))
          = ∑ a : Index, coordPartial a Λ x * (∑ d : Index, G x c d * I x d a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hIsym a d]; ring
      _ = ∑ a : Index, coordPartial a Λ x * (if c = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have h := congrFun (congrFun hGI c) a
        simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (coordPartial a Λ x * ·) h
      _ = coordPartial c Λ x := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hTerm1, hTerm2, hTerm3] at hbianchi_sum
  simp_rw [hcov_split, mul_add, Finset.sum_add_distrib, hcontract_Λ] at hbianchi_sum
  have h2pull : (∑ a : Index, ∑ d : Index, I x a d *
      (2 * (coordPartial a (fun y => P y c d) x -
        (∑ m : Index, Γ x a c m * P x m d) -
        (∑ m : Index, Γ x a d m * P x c m)))) =
      2 * ∑ a : Index, ∑ d : Index, I x a d *
        (coordPartial a (fun y => P y c d) x -
          (∑ m : Index, Γ x a c m * P x m d) -
          (∑ m : Index, Γ x a d m * P x c m)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  rw [h2pull] at hbianchi_sum
  dsimp only [I, Γ, Λ, P] at hbianchi_sum
  linear_combination -hbianchi_sum / 2

set_option maxHeartbeats 400000 in
private theorem lc_contracted_bianchi_deriv_zero [FT13LinCurvCtx] {r : ℝ} {N : ℕ}
    {g : ℂ → MetricField}
    (hg : ∀ x ∈ ball (0 : MPt) r, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hg0 : ∀ x ∈ ball (0 : MPt) r, g 0 x = FixedTangent.metric)
    (hsym : ∀ x ∈ ball (0 : MPt) r, ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ a b, g p.1 p.2 a b = g p.1 p.2 b a)
    (hP : ∀ x ∈ ball (0 : MPt) r, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g ε) x b c) = 0)
    (x : MPt) (hx : x ∈ ball (0 : MPt) r) (c : Index) :
    jetTrunc N (fun ε => coordPartial c (generationEinsteinTrace (g ε)) x) = 0 := by
  have hdet : (g 0 x).det ≠ 0 := by rw [hg0 x hx]; exact lc_eta_det_ne_zero
  obtain ⟨ρ, hρ, hsym_ball⟩ := Metric.mem_nhds_iff.mp (hsym x hx)
  have hAn_all : ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ a b,
      AnalyticAt ℂ (fun q : ℂ × MPt => g q.1 q.2 a b) p :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hg x hx a b).eventually_analyticAt
  obtain ⟨ρ₁, hρ₁, hAn_ball⟩ := Metric.mem_nhds_iff.mp hAn_all
  have hdet_ev : ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), (g p.1 p.2).det ≠ 0 :=
    (lc_analyticAt_joint_det (hg x hx)).continuousAt.eventually_ne hdet
  obtain ⟨ρ₂, hρ₂, hdet_ball⟩ := Metric.mem_nhds_iff.mp hdet_ev
  let ρ₀ : ℝ := min ρ (min ρ₁ ρ₂)
  have hρ₀ : 0 < ρ₀ := lt_min hρ (lt_min hρ₁ hρ₂)
  have hρ₀_le : ρ₀ ≤ ρ := min_le_left _ _
  have hρ₀_le1 : ρ₀ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀_le2 : ρ₀ ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hbianchi_ev : (fun ε => coordPartial c (generationEinsteinTrace (g ε)) x) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => 2 * ∑ a : Index, ∑ d : Index, ordinaryMetricInverse (g ε) x a d *
        (coordPartial a (fun y => generationTraceFreeSchouten (g ε) y c d) x -
          (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
            generationTraceFreeSchouten (g ε) x m d) -
          (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
            generationTraceFreeSchouten (g ε) x c m))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ₀] with ε hε
    have hε_lt : dist ε 0 < ρ₀ := Metric.mem_ball.mp hε
    have hεx_ball : (ε, x) ∈ ball ((0 : ℂ), x) ρ₀ :=
      Metric.mem_ball.mpr (by rw [Prod.dist_eq, dist_self]; exact max_lt hε_lt hρ₀)
    have hG : ∀ i j, AnalyticAt ℂ (fun y => g ε y i j) x := fun i j =>
      lc_analyticAt_slice_x (hAn_ball (ball_subset_ball hρ₀_le1 hεx_ball) i j)
    have hdetε : (g ε x).det ≠ 0 :=
      hdet_ball (ball_subset_ball hρ₀_le2 hεx_ball)
    have hsymε : ∀ᶠ y in 𝓝 x, ∀ i j, g ε y i j = g ε y j i := by
      filter_upwards [Metric.ball_mem_nhds x hρ₀] with y hy
      have hy_lt : dist y x < ρ := (Metric.mem_ball.mp hy).trans_le hρ₀_le
      have hmem : (ε, y) ∈ ball ((0 : ℂ), x) ρ :=
        Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (hε_lt.trans_le hρ₀_le) hy_lt)
      exact hsym_ball hmem
    exact ft13_actual_contracted_bianchi (g ε) x hG hdetε hsymε c
  have hP_an (p q : Index) := lc_analyticAt_joint_traceFreeSchouten (hg x hx) hdet p q
  have hP_van (p q : Index) : ∀ k, k ≤ N →
      ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g ε) x p q) k = 0 :=
    (lc_jetTrunc_zero_iff N _).mp (hP x hx p q)
  have hdP_van (a p q : Index) : ∀ k, k ≤ N →
      ampTaylorCoeff (fun ε => coordPartial a (fun y => generationTraceFreeSchouten (g ε) y p q) x) k = 0 := by
    intro k hk
    rw [lc_ampTaylorCoeff_coordPartial (hP_an p q) a k]
    have hev : (fun y => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g ε) y p q) k) =ᶠ[𝓝 x]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact (lc_jetTrunc_zero_iff N _).mp (hP y hy p q) k hk
    rw [lc_coordPartial_congr hev a, lc_coordPartial_const]
  have hIAn (a d : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_inverse (hg x hx) hdet a d)
  have hGAn (a p m : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_connection (hg x hx) hdet a p m)
  have hPe (p q : Index) := lc_analyticAt_slice_eps (hP_an p q)
  have hdPe (a p q : Index) := lc_analyticAt_slice_eps (lc_analyticAt_joint_coordPartial (hP_an p q) a)
  have hinnerAn (a d : Index) : AnalyticAt ℂ (fun ε =>
      coordPartial a (fun y => generationTraceFreeSchouten (g ε) y c d) x -
        (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
          generationTraceFreeSchouten (g ε) x m d) -
        (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
          generationTraceFreeSchouten (g ε) x c m)) 0 :=
    ((hdPe a c d).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      (hGAn a c m).fun_mul (hPe m d))).fun_sub
    (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hGAn a d m).fun_mul (hPe c m))
  have hinner_van (a d : Index) : ∀ k, k ≤ N →
      ampTaylorCoeff (fun ε =>
        coordPartial a (fun y => generationTraceFreeSchouten (g ε) y c d) x -
          (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
            generationTraceFreeSchouten (g ε) x m d) -
          (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
            generationTraceFreeSchouten (g ε) x c m)) k = 0 := by
    intro k hk
    rw [lc_ampTaylorCoeff_sub
          ((hdPe a c d).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
            (hGAn a c m).fun_mul (hPe m d)))
          (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hGAn a d m).fun_mul (hPe c m)) k,
      lc_ampTaylorCoeff_sub (hdPe a c d)
        (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hGAn a c m).fun_mul (hPe m d)) k,
      hdP_van a c d k hk,
      lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ => (hGAn a c m).fun_mul (hPe m d)) k,
      lc_ampTaylorCoeff_sum Finset.univ _ (fun m _ => (hGAn a d m).fun_mul (hPe c m)) k]
    have hs1 : (∑ m : Index, ampTaylorCoeff (fun ε =>
        connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
          generationTraceFreeSchouten (g ε) x m d) k) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hre : (fun ε => connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
          generationTraceFreeSchouten (g ε) x m d) =
          fun ε => generationTraceFreeSchouten (g ε) x m d *
            connection (g ε) (ordinaryMetricInverse (g ε)) x a c m := by funext ε; ring
      rw [hre]
      exact (lc_ampTaylorCoeff_mul_of_vanish_left (hPe m d) (hGAn a c m) (hP_van m d)).1 k hk
    have hs2 : (∑ m : Index, ampTaylorCoeff (fun ε =>
        connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
          generationTraceFreeSchouten (g ε) x c m) k) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hre : (fun ε => connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
          generationTraceFreeSchouten (g ε) x c m) =
          fun ε => generationTraceFreeSchouten (g ε) x c m *
            connection (g ε) (ordinaryMetricInverse (g ε)) x a d m := by funext ε; ring
      rw [hre]
      exact (lc_ampTaylorCoeff_mul_of_vanish_left (hPe c m) (hGAn a d m) (hP_van c m)).1 k hk
    rw [hs1, hs2, sub_self, sub_self]
  rw [lc_jetTrunc_zero_iff]
  intro k hk
  rw [lc_ampTaylorCoeff_congr hbianchi_ev k,
    lc_ampTaylorCoeff_const_mul 2 (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => (hIAn a d).fun_mul (hinnerAn a d)) k,
    lc_ampTaylorCoeff_sum Finset.univ _ (fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => (hIAn a d).fun_mul (hinnerAn a d)) k]
  suffices h0 : (∑ a : Index, ampTaylorCoeff (fun ε => ∑ d : Index,
      ordinaryMetricInverse (g ε) x a d *
        (coordPartial a (fun y => generationTraceFreeSchouten (g ε) y c d) x -
          (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
            generationTraceFreeSchouten (g ε) x m d) -
          (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
            generationTraceFreeSchouten (g ε) x c m))) k) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [lc_ampTaylorCoeff_sum Finset.univ _ (fun d _ => (hIAn a d).fun_mul (hinnerAn a d)) k]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hre : (fun ε => ordinaryMetricInverse (g ε) x a d *
      (coordPartial a (fun y => generationTraceFreeSchouten (g ε) y c d) x -
        (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
          generationTraceFreeSchouten (g ε) x m d) -
        (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
          generationTraceFreeSchouten (g ε) x c m))) =
      fun ε => (coordPartial a (fun y => generationTraceFreeSchouten (g ε) y c d) x -
        (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a c m *
          generationTraceFreeSchouten (g ε) x m d) -
        (∑ m : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x a d m *
          generationTraceFreeSchouten (g ε) x c m)) *
        ordinaryMetricInverse (g ε) x a d := by funext ε; ring
  rw [hre]
  exact (lc_ampTaylorCoeff_mul_of_vanish_left (hinnerAn a d) (hIAn a d) (hinner_van a d)).1 k hk

/-- Jet-level contracted 2nd Bianchi (S-6): if `g` is a jointly analytic, locally symmetric
metric family on `ball (0 : MPt) r` (`r > 0`) with `g 0 x = η` and trace-free Schouten
vanishing mod `ε^{N+1}` on `ball 0 r`, then `generationEinsteinTrace (g ε) x` is spatially
constant mod `ε^{N+1}` across `ball 0 r`! -/
private theorem ft13_contracted_bianchi_const_trace [FT13LinCurvCtx] {r : ℝ} (hr : 0 < r) {N : ℕ}
    {g : ℂ → MetricField}
    (hg : ∀ x ∈ ball (0 : MPt) r, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hg0 : ∀ x ∈ ball (0 : MPt) r, g 0 x = FixedTangent.metric)
    (hsym : ∀ x ∈ ball (0 : MPt) r, ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ a b, g p.1 p.2 a b = g p.1 p.2 b a)
    (hP : ∀ x ∈ ball (0 : MPt) r, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g ε) x b c) = 0) :
    ∀ x ∈ ball (0 : MPt) r,
      jetTrunc N (fun ε => generationEinsteinTrace (g ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g ε) 0) := by
  have hdet (x : MPt) (hx : x ∈ ball (0 : MPt) r) : (g 0 x).det ≠ 0 := by
    rw [hg0 x hx]; exact lc_eta_det_ne_zero
  have hderiv_zero : ∀ x ∈ ball (0 : MPt) r, ∀ c : Index,
      jetTrunc N (fun ε => coordPartial c (generationEinsteinTrace (g ε)) x) = 0 :=
    lc_contracted_bianchi_deriv_zero hg hg0 hsym hP
  -- Step 2: For every `k ≤ N`, `f_k(x) := ampTaylorCoeff (fun ε => Λ(g ε) x) k` has zero `fderiv`
  -- on `ball 0 r`, hence is constant along the segment `t ↦ (t : ℂ) • x` for `t ∈ [0, 1]`.
  intro x hx
  rw [lc_jetTrunc_eq_iff]
  intro k hk
  let fk : MPt → ℂ := fun y => ampTaylorCoeff (fun ε => generationEinsteinTrace (g ε) y) k
  have hfk_an : ∀ y ∈ ball (0 : MPt) r, AnalyticAt ℂ fk y := fun y hy =>
    lc_ampTaylorCoeff_analyticAt_x (lc_analyticAt_joint_einsteinTrace (hg y hy) (hdet y hy)) k
  have hfk_fderiv : ∀ y ∈ ball (0 : MPt) r, fderiv ℂ fk y = 0 := by
    intro y hy
    ext v
    have hv_sum : v = ∑ c : Index, v c • Pi.single c (1 : ℂ) := by
      funext j
      simp [Pi.single_apply]
    rw [hv_sum, map_sum, _root_.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_smul, smul_eq_mul, ← lc_coordPartial_eq_fderiv (hfk_an y hy) c]
    have hcomm := lc_ampTaylorCoeff_coordPartial
      (lc_analyticAt_joint_einsteinTrace (hg y hy) (hdet y hy)) c k
    have hz := (lc_jetTrunc_zero_iff N _).mp (hderiv_zero y hy c) k hk
    rw [← hcomm, hz, mul_zero]
  have hfk_const : fk x = fk 0 := by
    have hdiff : DifferentiableOn ℝ fk (ball (0 : MPt) r) := fun y hy =>
      ((hfk_an y hy).differentiableAt.restrictScalars ℝ).differentiableWithinAt
    have hfderiv_zero : ∀ y ∈ ball (0 : MPt) r, fderivWithin ℝ fk (ball (0 : MPt) r) y = 0 := by
      intro y hy
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      have hC := (hfk_an y hy).differentiableAt.hasFDerivAt
      rw [hfk_fderiv y hy] at hC
      rw [(hC.restrictScalars ℝ).fderiv]
      ext w
      rfl
    exact (convex_ball (0 : MPt) r).is_const_of_fderivWithin_eq_zero hdiff hfderiv_zero
      hx (Metric.mem_ball_self hr)
  exact hfk_const


@[expose] public section

theorem S_5_ft13_linearized_curvature_v1_v1
    (h1 : T_5_jet_coeff_basic)
    (h2 : T_6_amp_coeff_spatial_deriv)
    (h3 : T_6_jet_coeff_trunc_formula)
    (h4 : T_6_jet_trunc_lift)
    (h5 : T_6_jet_trunc_ring_hom) :
    T_5_ft13_linearized_curvature_v1 := by
  have : FT13LinCurvCtx := ⟨h1, h2, h3, h4, h5⟩
  exact ⟨
    ft13_linearized_curvature_shift,
    ft13_conformal_metric_shift,
    ft13_pure_conformal_curvature_shift,
    ft13_quadratic_conformal_shift,
    ft13_linearized_riemannJet_shift,
    ft13_linearized_record_shift,
    ft13_conformal_record_invariance,
    ft13_actual_contracted_bianchi,
    ft13_contracted_bianchi_const_trace⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
