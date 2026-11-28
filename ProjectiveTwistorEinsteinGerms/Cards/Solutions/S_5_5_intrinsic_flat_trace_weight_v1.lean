module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_intrinsic_flat_trace_weight
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_lower_trial_schouten
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

theorem S_5_5_intrinsic_flat_trace_weight_v1.coeff_weight {N : ℕ} (d : ℕ) (F : MarkedTrial.Field N)
    (α : Index →₀ ℕ) :
    (weight d F).coeff α = if α.degree = d then highest N (coeff α F) else 0 := by
  rw [weight, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  by_cases h : α.degree = d
  · simp [h, coeff_apply, spatialTop]
  · simp [h]

theorem S_5_5_intrinsic_flat_trace_weight_v1.weight_sum {N : ℕ} {ι : Type*} (d : ℕ) (s : Finset ι)
    (f : ι → MarkedTrial.Field N) :
    weight d (∑ a ∈ s, f a) = ∑ a ∈ s, weight d (f a) := by
  classical
  ext α
  by_cases e : α.degree = d <;> simp [coeff_weight, e]

theorem S_5_5_intrinsic_flat_trace_weight_v1.weight_scale {N : ℕ} (d : ℕ) (c : ℂ) (f : MarkedTrial.Field N) :
    weight d (sc N c * f) = c • weight d f := by
  ext α
  rw [coeff_weight, MvPolynomial.coeff_smul, coeff_weight]
  by_cases e : α.degree = d
  · simp only [e, ↓reduceIte, sc, coeff_C_mul]
    rw [← Algebra.smul_def, map_smul]
  · simp [e]

theorem S_5_5_intrinsic_flat_trace_weight_v1.weight_zero (N d : ℕ) : weight d (0 : MarkedTrial.Field N) = 0 := by
  ext α
  simp [coeff_weight]

theorem S_5_5_intrinsic_flat_trace_weight_v1.res_scalar (N : ℕ) (c : ℂ) : res N (sc N c) = C c := by
  rw [res, sc, MvPowerSeries.map_C]
  exact congrArg C ((residue (N+1)).commutes c)

theorem S_5_5_intrinsic_flat_trace_weight_v1.reduce_product {N : ℕ} {v w : MarkedTrial.Field N} {c : ℂ}
    (hv : res N v = C c) (hw : red N w = 0) : v*w = sc N c * w := by
  apply sub_eq_zero.mp
  rw [← sub_mul]
  have hr : res N (v-sc N c) = 0 := by rw [map_sub, hv, res_scalar, sub_self]
  apply MvPowerSeries.ext
  intro α
  rw [coeff_mul, map_zero]
  apply Finset.sum_eq_zero
  intro ij _
  have h₁ := congrArg (coeff ij.1) hr
  have h₂ := congrArg (coeff ij.2) hw
  simp only [res, red, coeff_map, map_zero] at h₁ h₂
  have hm : coeff ij.2 w ∈ highestIdeal N := by
    rw [← restriction_kernel, RingHom.mem_ker]
    exact h₂
  obtain ⟨a, ha⟩ := (mem_highestIdeal_iff N _).mp hm
  change residue (N+1) (coeff ij.1 (v-sc N c)) = 0 at h₁
  rw [ha, mul_smul_comm, mul_highestGenerator, h₁, zero_smul, smul_zero]

theorem S_5_5_intrinsic_flat_trace_weight_v1.inverse_residue {N : ℕ} (g : MarkedTrial.Metric N)
    (hd : IsUnit g.det) (hg : HasFlatResidue g)
    (a b : Index) : res N (g⁻¹ a b) = C (metricInverse a b) := by
  let f : Matrix Index Index ℂ →+* Matrix Index Index (MvPowerSeries Index ℂ) :=
    (C : ℂ →+* MvPowerSeries Index ℂ).mapMatrix
  have h₁ := congrArg (res N).mapMatrix (Matrix.nonsing_inv_mul g hd)
  rw [map_mul, map_one, hg] at h₁
  have h₂ : f metric * f metricInverse = 1 := by
    rw [← map_mul, metricInverse_eq_metric, metric_mul_self, map_one]
  have h := left_inv_eq_right_inv h₁ h₂
  exact congrArg (fun M : Matrix Index Index (MvPowerSeries Index ℂ) => M a b) h

theorem S_5_5_intrinsic_flat_trace_weight_v1.metric_trace_four {N : ℕ} (g : MarkedTrial.Metric N)
    (hd : IsUnit g.det) : traceIn g g = 4 := by
  have h i : ∑ j, g⁻¹ i j * g j i = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : MarkedTrial.Metric N => M i i) (Matrix.nonsing_inv_mul g hd)
  simp [traceIn, h, Fintype.card_prod]

theorem S_5_5_intrinsic_flat_trace_weight_v1.contract_sub_scale {K : Type*} [CommRing K] (I G R : Index → Index → K) (c k : K) :
    (∑ i, ∑ j, I i j * (c * (R j i - k * G j i))) =
      c * ((∑ i, ∑ j, I i j * R j i) - k * ∑ i, ∑ j, I i j * G j i) := by
  have entry i j : I i j * (c*(R j i-k*G j i)) =
      c * (I i j * R j i) - (c*k)*(I i j * G j i) := by ring
  simp_rw [entry]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem S_5_5_intrinsic_flat_trace_weight_v1.trace_trialP {N : ℕ} (g : MarkedTrial.Metric N) (hd : IsUnit g.det) :
    traceIn g (trialP g) = 0 := by
  let R := trialRicci g
  let S := traceIn g R
  let c := sc N (1/2)
  let k := sc N (1/4)
  have h : traceIn g (trialP g) = c * (S - k * S * traceIn g g) := by
    exact contract_sub_scale (K := MarkedTrial.Field N) (g⁻¹ : MarkedTrial.Metric N) g R c (k*S)
  have quarter : k * 4 = 1 := by
    let f : ℂ →+* MarkedTrial.Field N := C.comp (algebraMap ℂ _)
    change f (1/4) * 4 = 1
    simpa only [map_mul, map_ofNat, map_one] using congrArg f (show (1/4 : ℂ)*4=1 by norm_num)
  rw [h, metric_trace_four g hd, show k*S*4 = S from by
    calc
      _ = (k*4)*S := by ring
      _ = S := by rw [quarter, one_mul], sub_self, mul_zero]

theorem S_5_5_intrinsic_flat_trace_weight_v1.main (lower_trialP : T_5_5_marked_lower_trial_schouten) {N : ℕ} (g : MarkedTrial.Metric N) (hd : IsUnit g.det) (hg : HasFlatResidue g)
    (L : MvPowerSeries Index (JetAlgebra N))
    (hE : ∀ a b, red N (trialRicci g a b) = L * red N (g a b)) (d : ℕ) :
    d5Trace (trialWeight d g) = 0 := by
  have hp := lower_trialP g hd L hE
  have sw i j : metricInverse j i = metricInverse i j := by
    rw [metricInverse_eq_metric]; exact metric_symmetric _ _
  have h : (∑ i, ∑ j, sc N (metricInverse i j) * trialP g i j) = 0 := by
    have raw := trace_trialP g hd
    unfold traceIn at raw
    simp_rw [fun i j => reduce_product (inverse_residue g hd hg i j) (hp j i)] at raw
    rw [Finset.sum_comm] at raw
    simpa only [sw] using raw
  have e := congrArg (weight d) h
  simpa only [weight_sum, weight_scale, weight_zero, d5Trace, d5Ev2, d5Ev1,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply] using e

theorem S_5_5_intrinsic_flat_trace_weight_v1 (h1 : T_5_5_marked_lower_trial_schouten) : T_5_5_intrinsic_flat_trace_weight :=
  @S_5_5_intrinsic_flat_trace_weight_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
