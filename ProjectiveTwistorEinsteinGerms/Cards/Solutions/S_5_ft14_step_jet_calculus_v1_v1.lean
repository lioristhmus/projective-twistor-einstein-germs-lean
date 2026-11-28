module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of `T_5_ft14_step_jet_calculus_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter
open MultiParameterNativeJets ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators

private class JetCalcHyp (P : Prop) : Prop where
  out : P

private abbrev C_6_jet_trunc_ring_hom [JetCalcHyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := JetCalcHyp.out
private abbrev C_6_jet_trunc_residue [JetCalcHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := JetCalcHyp.out
private abbrev C_6_jet_trunc_lift [JetCalcHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := JetCalcHyp.out
private abbrev C_6_jet_coeff_trunc_formula [JetCalcHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := JetCalcHyp.out
private abbrev C_6_amp_coeff_spatial_deriv [JetCalcHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := JetCalcHyp.out
private abbrev C_6_jet_amp_coeff_circle [JetCalcHyp T_6_jet_amp_coeff_circle] : T_6_jet_amp_coeff_circle := JetCalcHyp.out
private abbrev C_6_jet_multivariate_comp_inner [JetCalcHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := JetCalcHyp.out
private abbrev C_5_jet_coeff_basic [JetCalcHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := JetCalcHyp.out
private abbrev C_5_flat_charts_cocycle [JetCalcHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := JetCalcHyp.out
private abbrev C_holo_osgood [JetCalcHyp T_holo_osgood] : T_holo_osgood := JetCalcHyp.out
private abbrev C_holo_series_differentiable [JetCalcHyp T_holo_series_differentiable] : T_holo_series_differentiable := JetCalcHyp.out

private theorem ft14j_jetLift_zero [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_trunc_lift] (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  have h := C_6_jet_trunc_residue M (jetLift M a)
  rw [C_6_jet_trunc_lift M a] at h
  exact h.symm


private theorem ft14j_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := fun n => by
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]


private theorem ft14j_jetTrunc_const [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (C_6_jet_trunc_ring_hom M (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c


private theorem ft14j_jetTrunc_zero [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [ft14j_jetTrunc_const, map_zero]


private theorem ft14j_jetTrunc_one [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) : jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1 := by
  rw [ft14j_jetTrunc_const, map_one]


private theorem ft14j_jetTrunc_add [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).1


private theorem ft14j_jetTrunc_mul [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).2.1


private theorem ft14j_jetTrunc_neg [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f := by
  have e : (fun ε => -f ε) = fun ε => (-1 : ℂ) * f ε := funext fun _ => by ring
  rw [e, ft14j_jetTrunc_mul M analyticAt_const hf, ft14j_jetTrunc_const, map_neg, map_one,
    neg_one_mul]


private theorem ft14j_jetTrunc_sub [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have e : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun _ => sub_eq_add_neg _ _
  rw [e, ft14j_jetTrunc_add M hf hg.fun_neg, ft14j_jetTrunc_neg M hg, sub_eq_add_neg]


private theorem ft14j_jetTrunc_sum [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ft14j_jetTrunc_zero M
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : AnalyticAt ℂ (fun ε => ∑ b ∈ s, f b ε) 0 :=
      Finset.analyticAt_fun_sum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have e : (fun ε => ∑ b ∈ insert a s, f b ε) = fun ε => f a ε + ∑ b ∈ s, f b ε :=
      funext fun ε => Finset.sum_insert ha
    rw [e, ft14j_jetTrunc_add M hfa hfs, Finset.sum_insert ha,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]


private theorem ft14j_jetTrunc_inv_mul [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0 ≠ 0) :
    jetTrunc M (fun ε => (f ε)⁻¹) * jetTrunc M f = 1 ∧
    jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹) = 1 := by
  have hfi : AnalyticAt ℂ (fun ε => (f ε)⁻¹) 0 := hf.fun_inv hf0
  have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε ≠ 0 := hf.continuousAt.eventually_ne hf0
  refine ⟨?_, ?_⟩
  · rw [← ft14j_jetTrunc_mul M hfi hf, ← ft14j_jetTrunc_one M]
    exact ft14j_jetTrunc_congr M (hev.mono fun ε hε => inv_mul_cancel₀ hε)
  · rw [← ft14j_jetTrunc_mul M hf hfi, ← ft14j_jetTrunc_one M]
    exact ft14j_jetTrunc_congr M (hev.mono fun ε hε => mul_inv_cancel₀ hε)


private theorem ft14j_jetTrunc_inv_congr [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_trunc_residue] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hf0 : f 0 ≠ 0) (heq : jetTrunc M f = jetTrunc M g) :
    jetTrunc M (fun ε => (f ε)⁻¹) = jetTrunc M (fun ε => (g ε)⁻¹) := by
  have hg0 : g 0 ≠ 0 := by
    have hr := congrArg (residue M) heq
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    rwa [← hr]
  have h1 := (ft14j_jetTrunc_inv_mul M hf hf0).2
  have h2 := (ft14j_jetTrunc_inv_mul M hg hg0).1
  rw [← heq] at h2
  calc jetTrunc M (fun ε => (f ε)⁻¹)
      = 1 * jetTrunc M (fun ε => (f ε)⁻¹) := (one_mul _).symm
    _ = (jetTrunc M (fun ε => (g ε)⁻¹) * jetTrunc M f) * jetTrunc M (fun ε => (f ε)⁻¹) := by rw [h2]
    _ = jetTrunc M (fun ε => (g ε)⁻¹) * (jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹)) := mul_assoc _ _ _
    _ = jetTrunc M (fun ε => (g ε)⁻¹) * 1 := by rw [h1]
    _ = jetTrunc M (fun ε => (g ε)⁻¹) := mul_one _


private theorem ft14j_jetTrunc_div [JetCalcHyp T_6_jet_trunc_ring_hom] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    jetTrunc M (fun ε => f ε / g ε) = jetTrunc M f * jetTrunc M (fun ε => (g ε)⁻¹) := by
  have e : (fun ε => f ε / g ε) = fun ε => f ε * (g ε)⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [e]
  exact ft14j_jetTrunc_mul M hf (hg.fun_inv hg0)


private theorem ft14j_jetTrunc_eq_iff [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) (f g : ℂ → ℂ) :
    jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k := by
  constructor
  · intro h k hk
    have h1 := C_6_jet_coeff_trunc_formula M f k
    have h2 := C_6_jet_coeff_trunc_formula M g k
    rw [h] at h1
    have h12 := h1.symm.trans h2
    simpa only [hk, ↓reduceIte] using h12
  · intro h
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
    simp only [hk, ↓reduceIte]
    exact h k hk


private theorem ft14j_jetTrunc_eq_zero_iff [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) (f : ℂ → ℂ) :
    jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0 := by
  rw [← ft14j_jetTrunc_zero M, ft14j_jetTrunc_eq_iff]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  have h0 : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
    have hc := C_6_jet_coeff_trunc_formula k (fun _ : ℂ => (0 : ℂ)) k
    rw [ft14j_jetTrunc_zero] at hc
    have hz : jetCoeff k (0 : JetAlgebra k) k = 0 := by
      have hb := (C_5_jet_coeff_basic k).2.2.2.1 0 k
      rw [map_zero] at hb
      simpa using hb
    rw [hz] at hc
    simpa only [le_refl, ↓reduceIte] using hc.symm
  rw [h0]


private theorem ft14j_ampTaylorCoeff_succ (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff f (k + 1) = (((k + 1 : ℕ) : ℂ))⁻¹ * ampTaylorCoeff (deriv f) k := by
  unfold ampTaylorCoeff
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, smul_eq_mul, smul_eq_mul,
    mul_assoc]


private theorem ft14j_jetTrunc_succ_eq_zero_of_deriv [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) (f : ℂ → ℂ)
    (hf0 : f 0 = 0) (hd : jetTrunc M (deriv f) = 0) :
    jetTrunc (M + 1) f = 0 := by
  rw [ft14j_jetTrunc_eq_zero_iff] at hd ⊢
  intro k hk
  cases k with
  | zero =>
    simpa [ampTaylorCoeff] using hf0
  | succ m =>
    rw [ft14j_ampTaylorCoeff_succ, hd m (by omega), mul_zero]


private theorem ft14j_jetTrunc_deriv_eq_zero_of_succ [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) (f : ℂ → ℂ)
    (h : jetTrunc (M + 1) f = 0) : jetTrunc M (deriv f) = 0 := by
  rw [ft14j_jetTrunc_eq_zero_iff] at h ⊢
  intro k hk
  have h1 := h (k + 1) (by omega)
  rw [ft14j_ampTaylorCoeff_succ] at h1
  have hne : (((k + 1 : ℕ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
  exact (mul_eq_zero.1 h1).resolve_left hne


private theorem ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_5_jet_coeff_basic] (m : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0 = 0) (hg0 : jetTrunc m g = 0) :
    jetTrunc (m + 1) (fun ε => f ε * g ε) = 0 := by
  rw [ft14j_jetTrunc_mul (m + 1) hf hg]
  have hfm : jetTrunc (m + 1) f =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap ℂ (JetAlgebra (m + 1)) (ampTaylorCoeff f (k + 1)) *
          parameter (m + 1) ^ (k + 1) := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum, Finset.sum_range_succ']
    have hz : ampTaylorCoeff f 0 = 0 := by simpa [ampTaylorCoeff] using hf0
    simp only [hz, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  have hgm : jetTrunc (m + 1) g =
      algebraMap ℂ (JetAlgebra (m + 1)) (ampTaylorCoeff g (m + 1)) *
        parameter (m + 1) ^ (m + 1) := by
    have hg_coeff := (ft14j_jetTrunc_eq_zero_iff m g).1 hg0
    unfold jetTrunc jetTruncPoly
    rw [map_sum, Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range (m + 1),
        AdjoinRoot.mk (vanishingPolynomial (m + 1))
          (Polynomial.C (ampTaylorCoeff g k) * Polynomial.X ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hg_coeff k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)), map_zero, zero_mul, map_zero]
    rw [hlow, zero_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  rw [hfm, hgm, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hpow : parameter (m + 1) ^ (k + 1) * parameter (m + 1) ^ (m + 1) = 0 := by
    rw [← pow_add, show k + 1 + (m + 1) = (m + 1 + 1) + k by omega, pow_add,
      parameter_pow_succ (m + 1), zero_mul]
  calc (algebraMap ℂ (JetAlgebra (m + 1)) (ampTaylorCoeff f (k + 1)) *
          parameter (m + 1) ^ (k + 1)) *
        (algebraMap ℂ (JetAlgebra (m + 1)) (ampTaylorCoeff g (m + 1)) *
          parameter (m + 1) ^ (m + 1))
      = (algebraMap ℂ (JetAlgebra (m + 1)) (ampTaylorCoeff f (k + 1)) *
          algebraMap ℂ (JetAlgebra (m + 1)) (ampTaylorCoeff g (m + 1))) *
        (parameter (m + 1) ^ (k + 1) * parameter (m + 1) ^ (m + 1)) := by ring
    _ = 0 := by rw [hpow, mul_zero]


private theorem ft14j_hasDerivAt_pi {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (h : ∀ a : ι, HasDerivAt (fun s => f s a) (f' a) t) :
    HasDerivAt f f' t := by
  have hfd : HasFDerivAt f (ContinuousLinearMap.pi fun a =>
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f' a)) t :=
    hasFDerivAt_pi.2 fun a => (h a).hasFDerivAt
  convert hfd.hasDerivAt using 1
  funext a
  simp


private theorem ft14j_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  convert (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt using 1
  apply Prod.ext <;> simp


private theorem ft14j_analyticAt_deriv_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {p₀ : E × ℂ} (hF : AnalyticAt ℂ F p₀) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ := by
  have hlin : AnalyticAt ℂ (fun p : E × ℂ => fderiv ℂ F p ((0 : E), (1 : ℂ))) p₀ :=
    AnalyticAt.comp (g := ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))) (f := fderiv ℂ F)
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt (fderiv ℂ F p₀)) hF.fderiv
  refine hlin.congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  have hd : HasDerivAt (fun s : ℂ => (p.1, s)) ((0 : E), (1 : ℂ)) p.2 :=
    ft14j_hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv.symm


private theorem ft14j_analyticAt_deriv_1d {f : ℂ → ℂ} {t₀ : ℂ} (hf : AnalyticAt ℂ f t₀) :
    AnalyticAt ℂ (deriv f) t₀ := by
  have hlin : AnalyticAt ℂ (fun t : ℂ => fderiv ℂ f t (1 : ℂ)) t₀ :=
    AnalyticAt.comp (g := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) (f := fderiv ℂ f)
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (fderiv ℂ f t₀)) hf.fderiv
  refine hlin.congr ?_
  filter_upwards [hf.eventually_analyticAt] with t ht
  exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).deriv.symm


private theorem ft14j_fderiv_one_eq_deriv {f : ℂ → ℂ} {t : ℂ} (hf : DifferentiableAt ℂ f t) :
    fderiv ℂ f t (1 : ℂ) = deriv f t :=
  (hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).deriv.symm


private theorem ft14j_ampTaylorCoeff_deriv_snd [JetCalcHyp T_6_amp_coeff_spatial_deriv] {F : ℂ × ℂ → ℂ} {t₀ : ℂ}
    (hF : AnalyticAt ℂ F (0, t₀)) (k : ℕ) :
    AnalyticAt ℂ (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ ∧
    deriv (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ =
      ampTaylorCoeff (fun ε => deriv (fun t => F (ε, t)) t₀) k := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hF.eventually_analyticAt
  have hFA : AnalyticOnNhd ℂ F (ball (0 : ℂ) δ ×ˢ ball t₀ δ) := fun p hp =>
    hball (by rw [← ball_prod_same]; exact hp)
  have hsd := C_6_amp_coeff_spatial_deriv ℂ (ball t₀ δ) δ F isOpen_ball hδ hFA
  have hAk : AnalyticAt ℂ (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) t₀ :=
    hsd.1 k t₀ (mem_ball_self hδ)
  refine ⟨hAk, ?_⟩
  have h1 := hsd.2 k 1 t₀ (mem_ball_self hδ) (fun _ => (1 : ℂ))
  simp only [iteratedFDeriv_one_apply] at h1
  rw [ft14j_fderiv_one_eq_deriv hAk.differentiableAt] at h1
  rw [h1]
  have hev : (fun ε => fderiv ℂ (fun t => F (ε, t)) t₀ (1 : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => deriv (fun t => F (ε, t)) t₀) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun ε hε => ?_
    have hεt : DifferentiableAt ℂ (fun t => F (ε, t)) t₀ :=
      (hFA (ε, t₀) (Set.mk_mem_prod hε (mem_ball_self hδ))).differentiableAt.comp t₀
        ((differentiableAt_const ε).prodMk differentiableAt_id)
    exact ft14j_fderiv_one_eq_deriv hεt
  show ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k _ 0 (fun _ => 1) =
    ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k _ 0 (fun _ => 1)
  rw [(hev.iteratedFDeriv ℂ k).eq_of_nhds]


private theorem ft14j_jetTrunc_deriv_snd_congr [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_6_amp_coeff_spatial_deriv] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) {F G : ℂ × ℂ → ℂ} {t₀ : ℂ}
    (hF : AnalyticAt ℂ F (0, t₀)) (hG : AnalyticAt ℂ G (0, t₀))
    (heq : ∀ᶠ t in 𝓝 t₀, jetTrunc M (fun ε => F (ε, t)) = jetTrunc M (fun ε => G (ε, t))) :
    jetTrunc M (fun ε => deriv (fun t => F (ε, t)) t₀) =
      jetTrunc M (fun ε => deriv (fun t => G (ε, t)) t₀) := by
  rw [ft14j_jetTrunc_eq_iff]
  intro k hk
  rw [← (ft14j_ampTaylorCoeff_deriv_snd hF k).2, ← (ft14j_ampTaylorCoeff_deriv_snd hG k).2]
  have hcoeff : (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) =ᶠ[𝓝 t₀]
      fun t => ampTaylorCoeff (fun ε => G (ε, t)) k :=
    heq.mono fun t ht => (ft14j_jetTrunc_eq_iff M _ _).1 ht k hk
  exact hcoeff.deriv_eq


private theorem ft14j_const_on_ball {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hdiff : ∀ t ∈ ball c ρ, DifferentiableAt ℂ f t)
    (hder : ∀ t ∈ ball c ρ, deriv f t = 0) :
    ∀ t ∈ ball c ρ, f t = f c := by
  have hdiffOn : DifferentiableOn ℂ f (ball c ρ) :=
    fun s hs => (hdiff s hs).differentiableWithinAt
  have hdev : deriv f =ᶠ[𝓝 c] fun _ : ℂ => (0 : ℂ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) hder
  have hzero_it : ∀ m : ℕ, iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) c = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ']
      have hd0 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) :=
        funext fun s => deriv_const s (0 : ℂ)
      rw [hd0]
      exact ih
  intro t ht
  have hT := Complex.hasSum_taylorSeries_on_ball hdiffOn ht
  have hS : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - c) ^ n • iteratedDeriv n f c) (f c) := by
    have hs := hasSum_single (f := fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - c) ^ n • iteratedDeriv n f c) 0
      (fun n hn => by
        cases n with
        | zero => exact absurd rfl hn
        | succ m =>
          rw [iteratedDeriv_succ', hdev.iteratedDeriv_eq m, hzero_it m, smul_zero, smul_zero])
    simpa using hs
  exact hT.unique hS


private theorem ft14j_jetTrunc_zero_of_deriv_zero [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_6_amp_coeff_spatial_deriv] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℂ × ℂ → ℂ} (hF : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ F (0, t))
    (h0 : jetTrunc M (fun ε => F (ε, 0)) = 0)
    (hder : ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc M (fun ε => deriv (fun s => F (ε, s)) t) = 0) :
    ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc M (fun ε => F (ε, t)) = 0 := by
  intro t ht
  rw [ft14j_jetTrunc_eq_zero_iff]
  intro k hk
  have hc0 : ampTaylorCoeff (fun ε => F (ε, 0)) k = 0 :=
    (ft14j_jetTrunc_eq_zero_iff M _).1 h0 k hk
  have hconst := ft14j_const_on_ball hρ (f := fun s => ampTaylorCoeff (fun ε => F (ε, s)) k)
    (fun s hs => (ft14j_ampTaylorCoeff_deriv_snd (hF s hs) k).1.differentiableAt)
    (fun s hs => by
      rw [(ft14j_ampTaylorCoeff_deriv_snd (hF s hs) k).2]
      exact (ft14j_jetTrunc_eq_zero_iff M _).1 (hder s hs) k hk) t ht
  exact hconst.trans hc0


private theorem ft14j_jetTrunc_fderiv_zero [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_6_amp_coeff_spatial_deriv] [JetCalcHyp T_5_jet_coeff_basic] {ι : Type} [Fintype ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (y₀ : ι → ℂ) (hH : AnalyticAt ℂ H (0, y₀))
    (h0 : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0) (w : ι → ℂ) :
    ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => fderiv ℂ H (ε, y) (0, w)) = 0 := by
  have hev_eq : ∀ᶠ p : ℂ × (ι → ℂ) in 𝓝 ((0 : ℂ), y₀),
      jetTrunc M (fun ε => H (ε, p.2)) = 0 :=
    (continuous_snd : Continuous (Prod.snd : ℂ × (ι → ℂ) → (ι → ℂ))).continuousAt.eventually
      (p := fun y => jetTrunc M (fun ε => H (ε, y)) = 0) h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hH.eventually_analyticAt.and hev_eq)
  have hHA : AnalyticOnNhd ℂ H (ball (0 : ℂ) δ ×ˢ ball y₀ δ) := fun p hp =>
    (hball (by rw [← ball_prod_same]; exact hp)).1
  have hDH := (C_6_amp_coeff_spatial_deriv (ι → ℂ) (ball y₀ δ) δ H isOpen_ball hδ hHA).2
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun y hy => ?_
  rw [ft14j_jetTrunc_eq_zero_iff]
  intro k hk
  have hcoeff_eq : (fun u => ampTaylorCoeff (fun ε => H (ε, u)) k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun u hu => ?_
    have hju := (hball (show ((0 : ℂ), u) ∈ ball ((0 : ℂ), y₀) δ by
      rw [← ball_prod_same]
      exact Set.mk_mem_prod (mem_ball_self hδ) hu)).2
    exact (ft14j_jetTrunc_eq_zero_iff M _).1 hju k hk
  have hd := hDH k 1 y hy (fun _ => w)
  simp only [iteratedFDeriv_one_apply] at hd
  have hfd0 : fderiv ℂ (fun u => ampTaylorCoeff (fun ε => H (ε, u)) k) y w = 0 := by
    rw [hcoeff_eq.fderiv_eq (𝕜 := ℂ), (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) y).fderiv]
    rfl
  have hev_fd : (fun ε => fderiv ℂ H (ε, y) (0, w)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun u => H (ε, u)) y w := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun ε hε => ?_
    have hcomp := (hHA (ε, y) (Set.mk_mem_prod hε hy)).differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℂ) ε y).prodMk (hasFDerivAt_id y))
    have hfd_eq : fderiv ℂ (fun u => H (ε, u)) y = _ := hcomp.fderiv
    dsimp only
    rw [hfd_eq]
    rfl
  have hteq : ampTaylorCoeff (fun ε => fderiv ℂ H (ε, y) (0, w)) k =
      ampTaylorCoeff (fun ε => fderiv ℂ (fun u => H (ε, u)) y w) k := by
    show ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k _ 0 (fun _ => 1) =
      ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k _ 0 (fun _ => 1)
    rw [(hev_fd.iteratedFDeriv ℂ k).eq_of_nhds]
  rw [hteq, ← hd, hfd0]


private theorem ft14j_chain_deriv_comp {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, Y 0))
    (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0) :
    (deriv (fun ε => H (ε, Y ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ H (ε, Y ε) (1, 0) +
        ∑ a : ι, deriv (fun s => Y s a) ε * fderiv ℂ H (ε, Y ε) (0, Pi.single a 1) := by
  have hYp : AnalyticAt ℂ Y 0 := AnalyticAt.pi hY
  have hcomp_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ H (ε, Y ε) :=
    (continuousAt_id.prodMk hYp.continuousAt).eventually hH.eventually_analyticAt
  have hY_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a : ι, AnalyticAt ℂ (fun s => Y s a) ε := by
    rw [Filter.eventually_all]
    exact fun a => (hY a).eventually_analyticAt
  filter_upwards [hcomp_ev, hY_ev] with ε hHε hYε
  have hYd : HasDerivAt Y (fun a => deriv (fun s => Y s a) ε) ε :=
    ft14j_hasDerivAt_pi fun a => (hYε a).differentiableAt.hasDerivAt
  have hpair : HasDerivAt (fun s => (s, Y s)) (1, fun a => deriv (fun s => Y s a) ε) ε :=
    ft14j_hasDerivAt_prodMk (hasDerivAt_id ε) hYd
  have hder : deriv (fun s => H (s, Y s)) ε =
      fderiv ℂ H (ε, Y ε) (1, fun a => deriv (fun s => Y s a) ε) :=
    (hHε.differentiableAt.hasFDerivAt.comp_hasDerivAt ε hpair).deriv
  have hdecomp : ((1 : ℂ), fun a => deriv (fun s => Y s a) ε) =
      ((1 : ℂ), (0 : ι → ℂ)) +
        ∑ a : ι, deriv (fun s => Y s a) ε • ((0 : ℂ), (Pi.single a (1 : ℂ) : ι → ℂ)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
    · funext b
      simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_add, Prod.snd_sum,
        Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        simp [Pi.single_eq_of_ne (Ne.symm hab)]
      · intro hm; exact absurd (Finset.mem_univ b) hm
  rw [hder, hdecomp, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]


private theorem ft14j_jetTrunc_comp_zero [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_6_amp_coeff_spatial_deriv] [JetCalcHyp T_5_jet_coeff_basic] {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, Y 0))
    (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (h0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => H (ε, y)) = 0) :
    jetTrunc M (fun ε => H (ε, Y ε)) = 0 := by
  induction M generalizing H with
  | zero =>
    have h00 : H (0, Y 0) = 0 := by
      have hr := congrArg (residue 0) h0.self_of_nhds
      rwa [C_6_jet_trunc_residue, map_zero] at hr
    rw [ft14j_jetTrunc_eq_zero_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [ampTaylorCoeff] using h00
  | succ m ih =>
    have hH0 : H (0, Y 0) = 0 := by
      have hr := congrArg (residue (m + 1)) h0.self_of_nhds
      rwa [C_6_jet_trunc_residue, map_zero] at hr
    let Hε : ℂ × (ι → ℂ) → ℂ := fun p => fderiv ℂ H p ((1 : ℂ), (0 : ι → ℂ))
    let Ha : ι → ℂ × (ι → ℂ) → ℂ := fun a p => fderiv ℂ H p ((0 : ℂ), Pi.single a 1)
    have hHεA : AnalyticAt ℂ Hε (0, Y 0) :=
      AnalyticAt.comp (g := ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ι → ℂ))) (f := fderiv ℂ H)
        ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ι → ℂ))).analyticAt _) hH.fderiv
    have hHaA : ∀ a : ι, AnalyticAt ℂ (Ha a) (0, Y 0) := fun a => by
      let ev : (ℂ × (ι → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : ι → ℂ))
      exact AnalyticAt.comp (g := ev) (f := fderiv ℂ H) (ev.analyticAt (fderiv ℂ H (0, Y 0)))
        hH.fderiv
    have hHε0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc m (fun ε => Hε (ε, y)) = 0 := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hH.eventually_analyticAt
      have hev_ball : ∀ᶠ y in 𝓝 (Y 0), y ∈ ball (Y 0) δ :=
        isOpen_ball.mem_nhds (mem_ball_self hδ)
      filter_upwards [hev_ball, h0] with y hy hy0
      have heq : (fun ε => Hε (ε, y)) =ᶠ[𝓝 (0 : ℂ)] deriv (fun ε => H (ε, y)) := by
        refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun ε hε => ?_
        have hA : AnalyticAt ℂ H (ε, y) :=
          hball (by rw [← ball_prod_same]; exact Set.mk_mem_prod hε hy)
        exact (hA.differentiableAt.hasFDerivAt.comp_hasDerivAt ε
          (ft14j_hasDerivAt_prodMk (hasDerivAt_id ε) (hasDerivAt_const ε y))).deriv.symm
      rw [ft14j_jetTrunc_congr m heq]
      exact ft14j_jetTrunc_deriv_eq_zero_of_succ m (fun ε => H (ε, y)) hy0
    have hHa0 : ∀ a : ι, ∀ᶠ y in 𝓝 (Y 0), jetTrunc m (fun ε => Ha a (ε, y)) = 0 := fun a => by
      have hm0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc m (fun ε => H (ε, y)) = 0 :=
        h0.mono fun y hy => by
          rw [ft14j_jetTrunc_eq_zero_iff] at hy ⊢
          exact fun k hk => hy k (by omega)
      exact ft14j_jetTrunc_fderiv_zero m H (Y 0) hH hm0 (Pi.single a 1)
    have hYp : AnalyticAt ℂ Y 0 := AnalyticAt.pi hY
    have h1 : jetTrunc m (fun ε => Hε (ε, Y ε)) = 0 := ih Hε hHεA hHε0
    have h2 : ∀ a : ι, jetTrunc m (fun ε => Ha a (ε, Y ε)) = 0 := fun a =>
      ih (Ha a) (hHaA a) (hHa0 a)
    have hchain := ft14j_chain_deriv_comp H Y hH hY
    have hder0 : jetTrunc m (deriv (fun ε => H (ε, Y ε))) = 0 := by
      rw [ft14j_jetTrunc_congr m hchain]
      have hHεc : AnalyticAt ℂ (fun ε => Hε (ε, Y ε)) 0 :=
        AnalyticAt.comp (g := Hε) (f := fun ε => (ε, Y ε)) hHεA (analyticAt_id.prod hYp)
      have hHa_c : ∀ a : ι, AnalyticAt ℂ (fun ε => Ha a (ε, Y ε)) 0 := fun a =>
        AnalyticAt.comp (g := Ha a) (f := fun ε => (ε, Y ε)) (hHaA a) (analyticAt_id.prod hYp)
      have htermA : ∀ a : ι, AnalyticAt ℂ (fun ε => deriv (fun s => Y s a) ε * Ha a (ε, Y ε)) 0 :=
        fun a => (ft14j_analyticAt_deriv_1d (hY a)).fun_mul (hHa_c a)
      rw [ft14j_jetTrunc_add m hHεc (Finset.analyticAt_fun_sum Finset.univ fun a _ => htermA a),
        h1, zero_add, ft14j_jetTrunc_sum m Finset.univ _ fun a _ => htermA a]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ft14j_jetTrunc_mul m (ft14j_analyticAt_deriv_1d (hY a)) (hHa_c a), h2 a, mul_zero]
    exact ft14j_jetTrunc_succ_eq_zero_of_deriv m (fun ε => H (ε, Y ε)) hH0 hder0


private theorem ft14j_jetTrunc_comp_zero_scalar [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_6_amp_coeff_spatial_deriv] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ)
    (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ)
    (hH : AnalyticAt ℂ H (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (h0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => H (ε, t)) = 0) :
    jetTrunc M (fun ε => H (ε, τ ε)) = 0 := by
  let H1 : ℂ × (Fin 1 → ℂ) → ℂ := fun p => H (p.1, p.2 0)
  let Y1 : ℂ → Fin 1 → ℂ := fun ε _ => τ ε
  have hH1 : AnalyticAt ℂ H1 (0, Y1 0) :=
    AnalyticAt.comp (g := H) (f := fun p : ℂ × (Fin 1 → ℂ) => (p.1, p.2 0)) hH
      (analyticAt_fst.prod
        (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
          ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt (Y1 0))
          analyticAt_snd))
  have h01 : ∀ᶠ y : Fin 1 → ℂ in 𝓝 (Y1 0), jetTrunc M (fun ε => H1 (ε, y)) = 0 :=
    ((continuous_apply (0 : Fin 1)).continuousAt (x := Y1 0)).tendsto.eventually h0
  exact ft14j_jetTrunc_comp_zero M H1 Y1 hH1 (fun _ => hτ) h01


private theorem ft14j_jetTrunc_comp_succ_of_const_zero [JetCalcHyp T_6_jet_trunc_ring_hom] [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_6_jet_multivariate_comp_inner] [JetCalcHyp T_5_jet_coeff_basic] {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (Y₁ Y₂ : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, Y₁ 0))
    (hY₁ : ∀ a : ι, AnalyticAt ℂ (fun ε => Y₁ ε a) 0)
    (hY₂ : ∀ a : ι, AnalyticAt ℂ (fun ε => Y₂ ε a) 0)
    (hconst : ∀ᶠ y in 𝓝 (Y₁ 0), H (0, y) = H (0, Y₁ 0))
    (hjet : jetTruncVec k Y₁ = jetTruncVec k Y₂) :
    jetTrunc (k + 1) (fun ε => H (ε, Y₁ ε)) = jetTrunc (k + 1) (fun ε => H (ε, Y₂ ε)) := by
  have hY0 : Y₁ 0 = Y₂ 0 := by
    funext a
    have hr := congrArg (residue k) (congrFun hjet a)
    change residue k (jetTrunc k (fun ε => Y₁ ε a)) = residue k (jetTrunc k (fun ε => Y₂ ε a)) at hr
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  have hY₁p : AnalyticAt ℂ Y₁ 0 := AnalyticAt.pi hY₁
  have hY₂p : AnalyticAt ℂ Y₂ 0 := AnalyticAt.pi hY₂
  have hH₂ : AnalyticAt ℂ H (0, Y₂ 0) := by rwa [← hY0]
  have hC₁ : AnalyticAt ℂ (fun ε => H (ε, Y₁ ε)) 0 :=
    AnalyticAt.comp (g := H) (f := fun ε => (ε, Y₁ ε)) hH (analyticAt_id.prod hY₁p)
  have hC₂ : AnalyticAt ℂ (fun ε => H (ε, Y₂ ε)) 0 :=
    AnalyticAt.comp (g := H) (f := fun ε => (ε, Y₂ ε)) hH₂ (analyticAt_id.prod hY₂p)
  suffices hsub : jetTrunc (k + 1) (fun ε => H (ε, Y₁ ε) - H (ε, Y₂ ε)) = 0 by
    rw [ft14j_jetTrunc_sub (k + 1) hC₁ hC₂] at hsub
    exact sub_eq_zero.1 hsub
  have hΔ0 : H (0, Y₁ 0) - H (0, Y₂ 0) = 0 := by rw [hY0, sub_self]
  let Hε : ℂ × (ι → ℂ) → ℂ := fun p => fderiv ℂ H p ((1 : ℂ), (0 : ι → ℂ))
  let Ha : ι → ℂ × (ι → ℂ) → ℂ := fun a p => fderiv ℂ H p ((0 : ℂ), Pi.single a 1)
  have hHεA : AnalyticAt ℂ Hε (0, Y₁ 0) :=
    AnalyticAt.comp (g := ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ι → ℂ))) (f := fderiv ℂ H)
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ι → ℂ))).analyticAt _) hH.fderiv
  have hHaA : ∀ a : ι, AnalyticAt ℂ (Ha a) (0, Y₁ 0) := fun a => by
    let ev : (ℂ × (ι → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : ι → ℂ))
    exact AnalyticAt.comp (g := ev) (f := fderiv ℂ H) (ev.analyticAt (fderiv ℂ H (0, Y₁ 0)))
      hH.fderiv
  have hHa0 : ∀ a : ι, Ha a (0, Y₂ 0) = 0 := fun a => by
    rw [← hY0]
    have hcomp := hH.differentiableAt.hasFDerivAt.comp (Y₁ 0)
      ((hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (Y₁ 0)).prodMk (hasFDerivAt_id (Y₁ 0)))
    have hfd : fderiv ℂ (fun y => H (0, y)) (Y₁ 0) = _ := hcomp.fderiv
    have h1 : Ha a (0, Y₁ 0) = fderiv ℂ (fun y => H (0, y)) (Y₁ 0) (Pi.single a 1) := by
      rw [hfd]
      rfl
    have hceq : (fun y => H (0, y)) =ᶠ[𝓝 (Y₁ 0)] fun _ => H (0, Y₁ 0) := hconst
    rw [h1, hceq.fderiv_eq (𝕜 := ℂ), (hasFDerivAt_const (𝕜 := ℂ) (H (0, Y₁ 0)) (Y₁ 0)).fderiv]
    rfl
  have hch1 := ft14j_chain_deriv_comp H Y₁ hH hY₁
  have hch2 := ft14j_chain_deriv_comp H Y₂ hH₂ hY₂
  have hder_ev : deriv (fun ε => H (ε, Y₁ ε) - H (ε, Y₂ ε)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (Hε (ε, Y₁ ε) - Hε (ε, Y₂ ε)) +
        ∑ a : ι, ((Ha a (ε, Y₁ ε) - Ha a (ε, Y₂ ε)) * deriv (fun s => Y₁ s a) ε +
          Ha a (ε, Y₂ ε) * (deriv (fun s => Y₁ s a) ε - deriv (fun s => Y₂ s a) ε)) := by
    filter_upwards [hC₁.eventually_analyticAt, hC₂.eventually_analyticAt, hch1, hch2] with
      ε h1ε h2ε hc1 hc2
    have hsubd : deriv (fun s => H (s, Y₁ s) - H (s, Y₂ s)) ε =
        deriv (fun s => H (s, Y₁ s)) ε - deriv (fun s => H (s, Y₂ s)) ε :=
      (h1ε.differentiableAt.hasDerivAt.sub h2ε.differentiableAt.hasDerivAt).deriv
    rw [hsubd, hc1, hc2]
    calc (Hε (ε, Y₁ ε) + ∑ a : ι, deriv (fun s => Y₁ s a) ε * Ha a (ε, Y₁ ε)) -
          (Hε (ε, Y₂ ε) + ∑ a : ι, deriv (fun s => Y₂ s a) ε * Ha a (ε, Y₂ ε))
        = (Hε (ε, Y₁ ε) - Hε (ε, Y₂ ε)) +
          ∑ a : ι, (deriv (fun s => Y₁ s a) ε * Ha a (ε, Y₁ ε) -
            deriv (fun s => Y₂ s a) ε * Ha a (ε, Y₂ ε)) := by
            rw [Finset.sum_sub_distrib]; ring
      _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => by ring
  have hHε1 : AnalyticAt ℂ (fun ε => Hε (ε, Y₁ ε)) 0 :=
    AnalyticAt.comp (g := Hε) (f := fun ε => (ε, Y₁ ε)) hHεA (analyticAt_id.prod hY₁p)
  have hHε2 : AnalyticAt ℂ (fun ε => Hε (ε, Y₂ ε)) 0 :=
    AnalyticAt.comp (g := Hε) (f := fun ε => (ε, Y₂ ε)) (by rwa [← hY0]) (analyticAt_id.prod hY₂p)
  have hHa1 : ∀ a, AnalyticAt ℂ (fun ε => Ha a (ε, Y₁ ε)) 0 := fun a =>
    AnalyticAt.comp (g := Ha a) (f := fun ε => (ε, Y₁ ε)) (hHaA a) (analyticAt_id.prod hY₁p)
  have hHa2 : ∀ a, AnalyticAt ℂ (fun ε => Ha a (ε, Y₂ ε)) 0 := fun a =>
    AnalyticAt.comp (g := Ha a) (f := fun ε => (ε, Y₂ ε)) (by rw [← hY0]; exact hHaA a)
      (analyticAt_id.prod hY₂p)
  have hder0 : jetTrunc k (deriv (fun ε => H (ε, Y₁ ε) - H (ε, Y₂ ε))) = 0 := by
    rw [ft14j_jetTrunc_congr k hder_ev]
    have htermA : ∀ a : ι, AnalyticAt ℂ (fun ε =>
        (Ha a (ε, Y₁ ε) - Ha a (ε, Y₂ ε)) * deriv (fun s => Y₁ s a) ε +
        Ha a (ε, Y₂ ε) * (deriv (fun s => Y₁ s a) ε - deriv (fun s => Y₂ s a) ε)) 0 := fun a =>
      (((hHa1 a).fun_sub (hHa2 a)).fun_mul (ft14j_analyticAt_deriv_1d (hY₁ a))).fun_add
        ((hHa2 a).fun_mul
          ((ft14j_analyticAt_deriv_1d (hY₁ a)).fun_sub (ft14j_analyticAt_deriv_1d (hY₂ a))))
    rw [ft14j_jetTrunc_add k (hHε1.fun_sub hHε2)
          (Finset.analyticAt_fun_sum Finset.univ fun a _ => htermA a),
        ft14j_jetTrunc_sub k hHε1 hHε2,
        C_6_jet_multivariate_comp_inner ι k Hε Y₁ Y₂ hY₁p hY₂p hHεA hjet, sub_self, zero_add,
        ft14j_jetTrunc_sum k Finset.univ _ fun a _ => htermA a]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hd1A := ft14j_analyticAt_deriv_1d (hY₁ a)
    have hd2A := ft14j_analyticAt_deriv_1d (hY₂ a)
    rw [ft14j_jetTrunc_add k (((hHa1 a).fun_sub (hHa2 a)).fun_mul hd1A)
          ((hHa2 a).fun_mul (hd1A.fun_sub hd2A)),
        ft14j_jetTrunc_mul k ((hHa1 a).fun_sub (hHa2 a)) hd1A,
        ft14j_jetTrunc_sub k (hHa1 a) (hHa2 a),
        C_6_jet_multivariate_comp_inner ι k (Ha a) Y₁ Y₂ hY₁p hY₂p (hHaA a) hjet,
        sub_self, zero_mul, zero_add]
    cases k with
    | zero =>
      rw [ft14j_jetTrunc_eq_zero_iff]
      intro l hl
      have hl0 : l = 0 := by omega
      subst hl0
      simp [ampTaylorCoeff, hHa0 a]
    | succ m =>
      have hdsub0 : jetTrunc m (fun ε => deriv (fun s => Y₁ s a) ε - deriv (fun s => Y₂ s a) ε) = 0 := by
        have hYsub0 : jetTrunc (m + 1) (fun ε => Y₁ ε a - Y₂ ε a) = 0 := by
          have hja : jetTrunc (m + 1) (fun ε => Y₁ ε a) = jetTrunc (m + 1) (fun ε => Y₂ ε a) :=
            congrFun hjet a
          rw [ft14j_jetTrunc_sub (m + 1) (hY₁ a) (hY₂ a), hja, sub_self]
        have hdeq : deriv (fun ε => Y₁ ε a - Y₂ ε a) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun s => Y₁ s a) ε - deriv (fun s => Y₂ s a) ε := by
          filter_upwards [(hY₁ a).eventually_analyticAt, (hY₂ a).eventually_analyticAt] with ε h1 h2
          exact (h1.differentiableAt.hasDerivAt.sub h2.differentiableAt.hasDerivAt).deriv
        rw [← ft14j_jetTrunc_congr m hdeq]
        exact ft14j_jetTrunc_deriv_eq_zero_of_succ m _ hYsub0
      exact ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero m (hHa2 a) (hd1A.fun_sub hd2A)
        (hHa0 a) hdsub0
  exact ft14j_jetTrunc_succ_eq_zero_of_deriv k _ hΔ0 hder0


private theorem ft14j_jetTrunc_polySum [JetCalcHyp T_6_jet_trunc_lift] [JetCalcHyp T_6_jet_coeff_trunc_formula] [JetCalcHyp T_5_jet_coeff_basic] (M : ℕ) (f : ℂ → ℂ) :
    jetTrunc M (fun ε => ∑ k ∈ Finset.range (M + 1), ampTaylorCoeff f k * ε ^ k) = jetTrunc M f := by
  have hev : (fun ε => ∑ l ∈ Finset.range (M + 1), ampTaylorCoeff f l * ε ^ l) =
      jetLift M (jetTrunc M f) := by
    funext ε
    have hsum : jetLift M (jetTrunc M f) ε =
        ∑ l ∈ Finset.range (M + 1), jetCoeff M (jetTrunc M f) l * ε ^ l := by
      refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M (jetTrunc M f))
        (n := M + 1) (Nat.lt_add_one_iff.mpr ?_) ε
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact fun j hj => (C_5_jet_coeff_basic M).2.2.1 _ j hj
    rw [hsum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [C_6_jet_coeff_trunc_formula]
    simp [Nat.le_of_lt_succ (Finset.mem_range.1 hl)]
  rw [hev, C_6_jet_trunc_lift]



private theorem ft14j_circleIntegral_cauchy_norm_le {ρ M : ℝ} (hρ : 0 < ρ) (k : ℕ) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ = ρ → ‖g w‖ ≤ M) :
    ‖circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w) 0 ρ‖ ≤
      (ρ⁻¹) ^ k * M := by
  have hnorm_pi : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
      Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w‖ ≤
        ((2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹) * M := by
    intro w hw
    have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
    rw [norm_mul, norm_mul, hnorm_pi, norm_inv, norm_pow, hwn]
    exact mul_le_mul_of_nonneg_left (hg w hwn) (by positivity)
  have hci := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hint
  have hpi : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hρ_cancel : ρ * (ρ ^ (k + 1))⁻¹ = (ρ⁻¹) ^ k := by
    rw [pow_succ, mul_inv, inv_pow, ← mul_assoc, mul_comm ρ _, mul_assoc,
      mul_inv_cancel₀ hρ.ne', mul_one]
  calc ‖circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w) 0 ρ‖
      ≤ 2 * Real.pi * ρ * (((2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹) * M) := hci
    _ = (2 * Real.pi * (2 * Real.pi)⁻¹) * (ρ * (ρ ^ (k + 1))⁻¹) * M := by ring
    _ = (ρ⁻¹) ^ k * M := by rw [hpi, hρ_cancel, one_mul]


private theorem ft14j_antideriv_holo [JetCalcHyp T_6_amp_coeff_spatial_deriv] [JetCalcHyp T_6_jet_amp_coeff_circle] [JetCalcHyp T_holo_osgood] [JetCalcHyp T_holo_series_differentiable] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ProperSpace E] {U : Set E} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    {f : E → ℂ → ℂ} {f0 : E → ℂ} {h : E × ℂ → ℂ}
    (hf0 : AnalyticOnNhd ℂ f0 U)
    (hh : AnalyticOnNhd ℂ h (U ×ˢ ball (0 : ℂ) ρ))
    (hval0 : ∀ z ∈ U, f z 0 = f0 z)
    (hder : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (f z) (h (z, t)) t) :
    AnalyticOnNhd ℂ (fun p : E × ℂ => f p.1 p.2) (U ×ˢ ball (0 : ℂ) ρ) := by
  let a : ℕ → E → ℂ := fun n z =>
    match n with
    | 0 => f0 z
    | m + 1 => (((m + 1 : ℕ) : ℂ))⁻¹ * ampTaylorCoeff (fun t => h (z, t)) m
  have ha_ana : ∀ n : ℕ, AnalyticOnNhd ℂ (a n) U := by
    intro n
    cases n with
    | zero => exact hf0
    | succ m =>
      intro z₀ hz₀
      have hswap : AnalyticOnNhd ℂ (fun p : ℂ × E => h (p.2, p.1)) (ball (0 : ℂ) ρ ×ˢ U) :=
        fun p hp => AnalyticAt.comp (g := h) (f := fun q : ℂ × E => (q.2, q.1))
          (hh (p.2, p.1) (Set.mk_mem_prod hp.2 hp.1)) (analyticAt_snd.prod analyticAt_fst)
      have hc := (C_6_amp_coeff_spatial_deriv E U ρ (fun p : ℂ × E => h (p.2, p.1)) hU hρ hswap).1
        m z₀ hz₀
      exact analyticAt_const.fun_mul hc
  have hsum : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, HasSum (fun n => a n p.1 * p.2 ^ n) (f p.1 p.2) := by
    intro ⟨z, t⟩ ⟨hz, ht⟩
    have hdiff : DifferentiableOn ℂ (f z) (ball (0 : ℂ) ρ) :=
      fun s hs => (hder z hz s hs).differentiableAt.differentiableWithinAt
    have hT := Complex.hasSum_taylorSeries_on_ball hdiff ht
    refine hT.congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul]
    cases n with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one,
        iteratedDeriv_zero, a]
      exact (hval0 z hz).symm
    | succ m =>
      have hdev : deriv (f z) =ᶠ[𝓝 (0 : ℂ)] fun s => h (z, s) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun s hs =>
          (hder z hz s hs).deriv
      have hcoeff : ((m + 1).factorial : ℂ)⁻¹ * iteratedDeriv (m + 1) (f z) 0 = a (m + 1) z := by
        change ((m + 1).factorial : ℂ)⁻¹ * iteratedDeriv (m + 1) (f z) 0 =
          (((m + 1 : ℕ) : ℂ))⁻¹ * ampTaylorCoeff (fun s => h (z, s)) m
        rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc]
        congr 1
        show ((m.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ m (deriv (f z)) 0 (fun _ => 1) =
          ((m.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ m (fun s => h (z, s)) 0 (fun _ => 1)
        rw [(hdev.iteratedFDeriv ℂ m).eq_of_nhds, smul_eq_mul]
      calc a (m + 1) z * t ^ (m + 1)
          = (((m + 1).factorial : ℂ)⁻¹ * iteratedDeriv (m + 1) (f z) 0) * t ^ (m + 1) := by
              rw [← hcoeff]
        _ = ((m + 1).factorial : ℂ)⁻¹ * (t ^ (m + 1) * iteratedDeriv (m + 1) (f z) 0) := by ring
  have hterm_diff : ∀ n : ℕ,
      DifferentiableOn ℂ (fun p : E × ℂ => a n p.1 * p.2 ^ n) (U ×ˢ ball (0 : ℂ) ρ) := by
    intro n p hp
    have h1 : AnalyticAt ℂ (fun q : E × ℂ => a n q.1) p :=
      AnalyticAt.comp (g := a n) (f := Prod.fst) (ha_ana n p.1 hp.1) analyticAt_fst
    have h2 : AnalyticAt ℂ (fun q : E × ℂ => q.2 ^ n) p := analyticAt_snd.pow n
    exact (h1.fun_mul h2).differentiableAt.differentiableWithinAt
  have hloc : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ∃ ε : ℝ, 0 < ε ∧ ball p ε ⊆ U ×ˢ ball (0 : ℂ) ρ ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ q ∈ ball p ε, ‖a n q.1 * q.2 ^ n‖ ≤ u n := by
    intro ⟨z₀, t₀⟩ ⟨hz₀, ht₀⟩
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
    let r₁ : ℝ := r₀ / 2
    have hr₁ : 0 < r₁ := half_pos hr₀
    have hcbz : closedBall z₀ r₁ ⊆ U := (closedBall_subset_ball (by dsimp [r₁]; linarith)).trans hr₀U
    have ht₀n : ‖t₀‖ < ρ := mem_ball_zero_iff.1 ht₀
    let s₁ : ℝ := (‖t₀‖ + ρ) / 2
    let s₂ : ℝ := (s₁ + ρ) / 2
    have ht₀s₁ : ‖t₀‖ < s₁ := by dsimp [s₁]; linarith
    have hs₁ : 0 < s₁ := (norm_nonneg t₀).trans_lt ht₀s₁
    have hs₁s₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hs₂ : 0 < s₂ := hs₁.trans hs₁s₂
    have hs₂ρ : s₂ < ρ := by dsimp [s₁, s₂]; linarith
    have hcb_prod : closedBall z₀ r₁ ×ˢ closedBall (0 : ℂ) s₂ ⊆ U ×ˢ ball (0 : ℂ) ρ :=
      Set.prod_mono hcbz (closedBall_subset_ball hs₂ρ)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn
      (hf0.continuousOn.mono hcbz)
    obtain ⟨M₁, hM₁⟩ := ((isCompact_closedBall z₀ r₁).prod (isCompact_closedBall (0 : ℂ) s₂)).exists_bound_of_continuousOn
      (hh.continuousOn.mono hcb_prod)
    let M : ℝ := max 0 M₁
    have hM0 : 0 ≤ M := le_max_left 0 M₁
    let ε : ℝ := min r₁ (s₁ - ‖t₀‖)
    have hε : 0 < ε := lt_min hr₁ (sub_pos.2 ht₀s₁)
    have hball_sub : ball (z₀, t₀) ε ⊆ U ×ˢ ball (0 : ℂ) ρ := by
      intro ⟨z, t⟩ hzt
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hzt
      refine ⟨hcbz (Metric.mem_closedBall.2 (hzt.1.le.trans (min_le_left _ _))), ?_⟩
      rw [mem_ball_zero_iff]
      have hdt : ‖t - t₀‖ < s₁ - ‖t₀‖ := (dist_eq_norm t t₀ ▸ hzt.2).trans_le (min_le_right _ _)
      have ht_lt : ‖t‖ < s₁ := by
        have h1 := norm_add_le (t - t₀) t₀
        rw [sub_add_cancel] at h1
        linarith
      exact ht_lt.trans (hs₁s₂.trans hs₂ρ)
    let u : ℕ → ℝ := fun n =>
      match n with
      | 0 => max 0 M₀
      | m + 1 => (M * s₁) * (s₁ / s₂) ^ m
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 1]
      have hq0 : 0 ≤ s₁ / s₂ := div_nonneg hs₁.le hs₂.le
      have hq1 : s₁ / s₂ < 1 := (div_lt_one hs₂).2 hs₁s₂
      exact (summable_geometric_of_lt_one hq0 hq1).mul_left (M * s₁)
    refine ⟨ε, hε, hball_sub, u, hu_sum, fun n ⟨z, t⟩ hzt => ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hzt
    have hz_cb : z ∈ closedBall z₀ r₁ :=
      Metric.mem_closedBall.2 (hzt.1.le.trans (min_le_left _ _))
    have ht_lt : ‖t‖ ≤ s₁ := by
      have hdt : ‖t - t₀‖ < s₁ - ‖t₀‖ := (dist_eq_norm t t₀ ▸ hzt.2).trans_le (min_le_right _ _)
      have h1 := norm_add_le (t - t₀) t₀
      rw [sub_add_cancel] at h1
      linarith
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, a, u]
      exact (hM₀ z hz_cb).trans (le_max_right 0 M₀)
    | succ m =>
      have hdiff_s₂ : DifferentiableOn ℂ (fun w : ℂ => h (z, w)) (closedBall (0 : ℂ) s₂) :=
        fun w hw => (AnalyticAt.comp (g := h) (f := fun w' : ℂ => (z, w'))
          (hh (z, w) (hcb_prod (Set.mk_mem_prod hz_cb hw)))
          (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
      have hcirc := C_6_jet_amp_coeff_circle (fun w => h (z, w)) s₂ hs₂ hdiff_s₂ m
      have hbound_c : ‖ampTaylorCoeff (fun w => h (z, w)) m‖ ≤ (s₂⁻¹) ^ m * M := by
        rw [hcirc]
        exact ft14j_circleIntegral_cauchy_norm_le hs₂ m fun w hw =>
          (hM₁ (z, w) (Set.mk_mem_prod hz_cb (by rw [mem_closedBall_zero_iff, hw]))).trans
            (le_max_right 0 M₁)
      have hinv_le : ‖(((m + 1 : ℕ) : ℂ))⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      have hpow_le : ‖t‖ ^ (m + 1) ≤ s₁ ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg t) ht_lt (m + 1)
      calc ‖a (m + 1) z * t ^ (m + 1)‖
          = ‖(((m + 1 : ℕ) : ℂ))⁻¹‖ * ‖ampTaylorCoeff (fun w => h (z, w)) m‖ * ‖t‖ ^ (m + 1) := by
              rw [norm_mul, norm_mul, norm_pow]
        _ ≤ 1 * ((s₂⁻¹) ^ m * M) * s₁ ^ (m + 1) := by
              have h1 := mul_le_mul hinv_le hbound_c (norm_nonneg _) zero_le_one
              exact mul_le_mul h1 hpow_le (pow_nonneg (norm_nonneg t) _)
                (mul_nonneg zero_le_one (mul_nonneg (pow_nonneg (inv_nonneg.2 hs₂.le) _) hM0))
        _ = (M * s₁) * (s₁ / s₂) ^ m := by
              rw [one_mul, pow_succ, div_eq_mul_inv, mul_pow]
              ring
  have hser := (C_holo_series_differentiable (E × ℂ) ℕ (U ×ˢ ball (0 : ℂ) ρ)
    (fun n p => a n p.1 * p.2 ^ n) (hU.prod isOpen_ball) hterm_diff hloc).1
  have hdiff_f : DifferentiableOn ℂ (fun p : E × ℂ => f p.1 p.2) (U ×ˢ ball (0 : ℂ) ρ) :=
    hser.congr fun p hp => (hsum p hp).tsum_eq.symm
  exact C_holo_osgood (E × ℂ) (U ×ˢ ball (0 : ℂ) ρ) (fun p => f p.1 p.2)
    (hU.prod isOpen_ball) hdiff_f



private theorem ft14_trialMetricOfGraph_symm (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt)
    (a b : Index) :
    trialMetricOfGraph f ε x a b = trialMetricOfGraph f ε x b a := by
  have hunpack : ∀ u : Fin 10 → ℂ, (trialUnpack u)ᵀ = trialUnpack u := fun u => by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    rw [Matrix.transpose_apply]
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [trialUnpack, trialMetricSpinIndex]
  have htr : (trialMetricOfGraph f ε x)ᵀ = trialMetricOfGraph f ε x := by
    unfold trialMetricOfGraph
    rw [Matrix.transpose_nonsing_inv, hunpack]
  exact congrFun (congrFun htr b) a


private theorem ft14_stage_point_residue [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_trunc_lift] [JetCalcHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (hP : IsGenerationPresentation P)
    (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r) (hann : FT4OverlapInAnnulus C r) :
    (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z := by
  have hres_log : ∀ (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra (N + 1)) (w : P9Pt),
      residue (N + 1) (generationLogAction (N + 1) h f w) = 0 := fun h f w => by
    unfold generationLogAction
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
  have hres_pt : ∀ (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 5),
      residue (N + 1) (generationPointFromLog (N + 1) h i j z q) = k5Transition i j z q :=
    fun h i j z q => by
      unfold generationPointFromLog
      rw [map_sum, Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range (N + 1),
          residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1))
            (((-1 : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) *
            ((generationLogAction (N + 1) h)^[k + 1]) (fun w => algebraMap ℂ _ (w q))
              (k5Transition i j z)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [map_mul, Function.iterate_succ_apply', hres_log, mul_zero]
      rw [hrest, zero_add, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, map_one, one_mul]
      simpa using (residue (N + 1)).commutes (k5Transition i j z q)
  have hov : ∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j := by
    intro i j z hz
    obtain ⟨a2, a4⟩ := hann i j z hz
    have hr0 : (0 : ℝ) < r⁻¹ := inv_pos.2 (by linarith)
    exact ⟨fun hne1 => norm_pos_iff.1 (hr0.trans (a4 hne1)),
      fun hne2 => norm_pos_iff.1 (hr0.trans (a2 hne2))⟩
  refine ⟨hov, fun i j z hz => ?_⟩
  obtain ⟨-, hopen, hdiag, -, -, hinv, -⟩ := hfin
  have hres_eq : ∀ u : P9Pt, ft4PolyTransition C.point 0 i j u =
      fun q => residue (N + 1) (C.point i j u q) :=
    fun u => funext fun q => ft14j_jetLift_zero (N + 1) _
  rw [hres_eq z]
  by_cases hij : i = j
  · subst hij
    funext q
    rw [(hdiag i).2 z ((hopen i i).2 hz) q]
    have htr : k5Transition i i z = z := by unfold k5Transition; simp
    rw [htr]
    simpa using (residue (N + 1)).commutes (z q)
  · by_cases hpi : P.independent i j
    · funext q
      rw [hind i j hpi z hz q, hres_pt]
    · have hpji : P.independent j i := (hP.2.2.1 i j hij).not.1 hpi |> not_not.1
      have hw_ov : (fun q => residue (N + 1) (C.point i j z q)) ∈ C.overlap j i :=
        (hinv i j z hz).1
      let w : P9Pt := fun q => residue (N + 1) (C.point i j z q)
      have hback : k5Transition j i w = z := by
        funext q
        have hcomp := (hinv i j z hz).2 q
        have hr := congrArg (residue (N + 1)) hcomp
        unfold generationPointComp at hr
        rw [C_6_jet_trunc_residue] at hr
        have hw0 : (fun s => jetLift (N + 1) (C.point i j z s) 0) = w :=
          funext fun s => ft14j_jetLift_zero (N + 1) _
        rw [hw0, ft14j_jetLift_zero, hind j i hpji w hw_ov q, hres_pt] at hr
        have hzq : residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (z q)) = z q := by
          simpa using (residue (N + 1)).commutes (z q)
        exact hr.trans hzq
      have hw_k5 : w ∈ k5Overlap j i := hov j i w hw_ov
      have hinv_k5 := (C_5_flat_charts_cocycle.2.1 j i w hw_k5).2
      rw [hback] at hinv_k5
      exact hinv_k5.symm


private theorem ft14_flat_rayDir_null (i : K5Chart) (z : P9Pt) :
    metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 := by
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [metricPair, ft2RayDir, ft2Coord, ft2Sign, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower, p1Hat,
      p1Other] <;> ring


private theorem ft14_flat_rayDir_mul (i j : K5Chart) (z : P9Pt) (hz : z ∈ k5Overlap i j) :
    ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z := by
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  obtain ⟨h1, h2⟩ := hz
  funext ⟨a, b⟩
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    fin_cases a <;> fin_cases b <;>
    simp_all [ft2RayDir, ft2Coord, ft2Sign, k5Transition, k5FlipPi, k5FlipKappa,
      k5Multiplier, p1Hat, p1Other] <;>
    field_simp [*]


private theorem ft14_auxMetric_zero_eq_flat [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_trunc_lift] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt) :
    R.lift.auxMetric 0 x = FixedTangent.metric := by
  have hDet : (R.lift.auxMetric 0 x).det ≠ 0 := by
    have h9 := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 x
    rw [hCan.1] at h9
    exact (h9 hx).1
  rw [hCan.2.2.2.2.2.1] at hDet ⊢
  let f := fun e => ft4GraphLift C.graph e (false, false)
  let A : Matrix (Fin 10) (Fin 10) ℂ := trialNineDirectionSystem f (0, x)
  have hA_det : A.det ≠ 0 := by
    intro h0
    have hinv0 : A⁻¹ = 0 := by
      rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul]
    have hcoeff0 : trialNineDirectionCoefficients f (0, x) = 0 := by
      unfold trialNineDirectionCoefficients
      change A⁻¹.mulVec nineTraceRhs = 0
      rw [hinv0, Matrix.zero_mulVec]
    have hunp0 : trialUnpack (trialNineDirectionCoefficients f (0, x)) = 0 := by
      rw [hcoeff0]
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
        simp [trialUnpack, trialMetricSpinIndex]
    have haux0 : trialMetricOfGraph f 0 x = 0 := by
      unfold trialMetricOfGraph
      rw [hunp0]
      rw [Matrix.inv_def, Matrix.det_zero, Ring.inverse_zero, zero_smul]
    rw [haux0] at hDet
    exact hDet Matrix.det_zero
  have hcov : ∀ j : Fin 9, nineGraphCovectors (f 0) x j =
      fun a => ft2FlatScalar (false, false) (Pi.single a 1)
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
    intro j
    funext a
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    have hev : (fun y : MPt => f 0 y qj) =ᶠ[𝓝 x] fun y => ft2FlatScalar (false, false) y qj := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => ?_
      show jetLift (N + 1) (C.graph (false, false) y qj) 0 = ft2FlatScalar (false, false) y qj
      rw [ft14j_jetLift_zero]
      exact hGraph.2.2.2.2.2.2.2.1 (false, false) y hy qj
    have hclm : (fun y => ft2FlatScalar (false, false) y qj) = ⇑(ft2ScalarCLM (false, false) qj) :=
      funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
    change fderiv ℂ (fun y => f 0 y qj) x (Pi.single a 1) = _
    rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]
    simp [qj, ft2ScalarCLM, ft2FlatScalar]
  let u_flat : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]
  have hdot_uflat : ∀ v : Fin 10 → ℂ, dotProduct v u_flat = v 3 - v 5 := fun v => by
    rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    change v 0 * 0 + (v 1 * 0 + (v 2 * 0 + (v 3 * 1 + (v 4 * 0 + (v 5 * (-1) +
      (v 6 * 0 + (v 7 * 0 + (v 8 * 0 + v 9 * 0)))))))) = v 3 - v 5
    ring
  have hrhs : ∀ r : Fin 10, nineTraceRhs r = if r = 9 then 4 else 0 := fun r => by
    fin_cases r <;> rfl
  have hAu : A.mulVec u_flat = nineTraceRhs := by
    funext r
    change dotProduct (A r) u_flat = nineTraceRhs r
    rw [hdot_uflat, hrhs]
    fin_cases r <;>
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow,
        nineSpinEntries, hcov, nineDirectionGrid, ft2FlatScalar,
        p1Hat, p1Other]
    norm_num
  have hcoeff : trialNineDirectionCoefficients f (0, x) = u_flat := by
    change A⁻¹.mulVec nineTraceRhs = u_flat
    rw [← hAu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA_det),
      Matrix.one_mulVec]
  have hunp : trialUnpack u_flat = FixedTangent.metric := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      norm_num [trialUnpack, trialMetricSpinIndex, u_flat, FixedTangent.metric,
        epsilonLower]
  unfold trialMetricOfGraph
  rw [hcoeff, hunp]
  exact Matrix.inv_eq_right_inv FixedTangent.metric_mul_self


private theorem ft14_flat_ray_in_ball {M : ℕ} {C : GenerationStage M} {r_pt r_dir ρ₀ : ℝ}
    (hfit : FT14LightStageChartFit C r_pt r_dir ρ₀) {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    ft2RayPoint i z t ∈ ball (0 : MPt) r_pt := by
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hbd := (hfit.2.1 i z hz).2.2
  have htn : ‖t‖ < ρ₀ := mem_ball_zero_iff.1 ht
  rw [mem_ball_zero_iff]
  unfold ft2RayPoint
  calc ‖ft2RayBase i z + t • ft2RayDir i z‖
      ≤ ‖ft2RayBase i z‖ + ‖t • ft2RayDir i z‖ := norm_add_le _ _
    _ = ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [norm_smul]
    _ ≤ ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ := by
          have : ‖t‖ ≤ 2 * ρ₀ := by linarith
          nlinarith [norm_nonneg (ft2RayDir i z)]
    _ < r_pt := hbd


private theorem ft14_flat_ray_eq [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_trunc_lift] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧ R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt := by
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hz_ov : z ∈ C.overlap i i := by rw [(hGraph.1.2.2.1 i).1]; exact hz
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  have hx_ana : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun u => R.lift.rayPoint 0 i z u a) s := by
    intro s hs a
    have hR := hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)
    exact AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a)
      (f := fun u : ℂ => ((0 : ℂ), u)) (hR.1 a) (analyticAt_const.prod analyticAt_id)
  have hx_cont : ContinuousOn (fun s => R.lift.rayPoint 0 i z s) (ball (0 : ℂ) ρ₀) := by
    intro s hs
    exact (continuousAt_pi.2 fun a => (hx_ana s hs a).continuousAt).continuousWithinAt
  have hf_cont : Continuous (ft2RayPoint i z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hvel0 : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
      metricPair (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z s))
        (deriv (R.lift.rayPoint 0 i z) s) v =
      fderiv ℂ (fun y => R.lift.graph 0 i y ![z 2, z 4]) (R.lift.rayPoint 0 i z s) v := by
    intro s hs v
    have hray := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov
    have hv := hray.2.2.2.1 s (by rw [hCan.2.2.1]; exact hs) v
    have hr := congrArg (residue (N + 1)) hv
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    rw [hCan.2.2.2.2.2.2.2.2.1] at hr
    exact hr
  let S : Set ℂ := {s ∈ ball (0 : ℂ) ρ₀ | R.lift.rayPoint 0 i z s = ft2RayPoint i z s}
  have hS0 : (0 : ℂ) ∈ S := by
    refine ⟨mem_ball_self hρ₀, ?_⟩
    rw [hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i z hz]
    simp [ft2RayPoint]
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    have hs₀_ball : s₀ ∈ ball (0 : ℂ) ρ₀ := hs₀.1
    have hs₀_in : R.lift.rayPoint 0 i z s₀ ∈ ball (0 : MPt) r_pt := by
      rw [hs₀.2]
      exact ft14_flat_ray_in_ball hfit hz hs₀_ball
    have hcont_at : ContinuousAt (R.lift.rayPoint 0 i z) s₀ :=
      hx_cont.continuousAt (isOpen_ball.mem_nhds hs₀_ball)
    have hnhds : ball (0 : ℂ) ρ₀ ∩ (R.lift.rayPoint 0 i z)⁻¹' (ball (0 : MPt) r_pt) ∈ 𝓝 s₀ :=
      Filter.inter_mem (isOpen_ball.mem_nhds hs₀_ball)
        (hcont_at.preimage_mem_nhds (isOpen_ball.mem_nhds hs₀_in))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnhds
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hs_ball : s ∈ ball (0 : ℂ) ρ₀ := (hδ_sub hs).1
    refine ⟨hs_ball, ?_⟩
    funext a
    have hdiff : ∀ u ∈ ball s₀ δ,
        DifferentiableAt ℂ (fun w => R.lift.rayPoint 0 i z w a - ft2RayPoint i z w a) u := by
      intro u hu
      have h1 := (hx_ana u (hδ_sub hu).1 a).differentiableAt
      have h2 : DifferentiableAt ℂ (fun w => ft2RayPoint i z w a) u := by
        show DifferentiableAt ℂ (fun w => ft2RayBase i z a + w * ft2RayDir i z a) u
        exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
      exact h1.sub h2
    have hder0 : ∀ u ∈ ball s₀ δ,
        deriv (fun w => R.lift.rayPoint 0 i z w a - ft2RayPoint i z w a) u = 0 := by
      intro u hu
      have hu_ball : u ∈ ball (0 : ℂ) ρ₀ := (hδ_sub hu).1
      have hu_pt : R.lift.rayPoint 0 i z u ∈ ball (0 : MPt) r_pt := (hδ_sub hu).2
      have haux_u : R.lift.auxMetric 0 (R.lift.rayPoint 0 i z u) = FixedTangent.metric :=
        ft14_auxMetric_zero_eq_flat C d B R hGraph hCan hu_pt
      have hG_ev : (fun y => R.lift.graph 0 i y ![z 2, z 4]) =ᶠ[𝓝 (R.lift.rayPoint 0 i z u)]
          fun y => ft2FlatScalar i y ![z 2, z 4] := by
        refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_pt) fun y hy => ?_
        rw [hCan.2.2.2.1]
        show jetLift (N + 1) (C.graph i y ![z 2, z 4]) 0 = ft2FlatScalar i y ![z 2, z 4]
        rw [ft14j_jetLift_zero]
        exact hGraph.2.2.2.2.2.2.2.1 i y hy ![z 2, z 4]
      have hclm : (fun y => ft2FlatScalar i y ![z 2, z 4]) = ⇑(ft2ScalarCLM i ![z 2, z 4]) :=
        funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
      have hvel_eq : ∀ v : MPt,
          metricPair FixedTangent.metric (deriv (R.lift.rayPoint 0 i z) u) v =
          metricPair FixedTangent.metric (ft2RayDir i z) v := fun v => by
        have hv := hvel0 u hu_ball v
        rw [haux_u, hG_ev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv] at hv
        rw [hv]
        have heq : ft2ScalarCLM i ![z 2, z 4] v = ft2FlatScalar i v ![z 2, z 4] := by
          simp [ft2ScalarCLM, ft2FlatScalar]
        rw [heq]
        rcases i with ⟨_ | _, _ | _⟩ <;>
          simp [metricPair, ft2RayDir, ft2Coord, ft2Sign, ft2FlatScalar, dotProduct, Matrix.mulVec,
            Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower, p1Hat,
            p1Other] <;> ring
      have hvec_eq : deriv (R.lift.rayPoint 0 i z) u = ft2RayDir i z := by
        have hmv : FixedTangent.metric.mulVec (deriv (R.lift.rayPoint 0 i z) u) =
            FixedTangent.metric.mulVec (ft2RayDir i z) := by
          funext b
          have hv := hvel_eq (Pi.single b 1)
          have hsym : ∀ w : MPt, metricPair FixedTangent.metric w (Pi.single b 1) =
              FixedTangent.metric.mulVec w b := fun w => by
            simp only [metricPair, dotProduct, Matrix.mulVec]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single b]
            · simp only [Pi.single_eq_same, FixedTangent.metric_symmetric c b, mul_comm, one_mul]
            · intro e _ heb; simp [Pi.single_eq_of_ne heb]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          rwa [hsym, hsym] at hv
        have hmul := congrArg (FixedTangent.metric.mulVec) hmv
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, FixedTangent.metric_mul_self,
          Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      have hda : HasDerivAt (fun w => R.lift.rayPoint 0 i z w a) (ft2RayDir i z a) u := by
        have hpi : HasDerivAt (R.lift.rayPoint 0 i z) (deriv (R.lift.rayPoint 0 i z) u) u :=
          (differentiableAt_pi.2 fun b => (hx_ana u hu_ball b).differentiableAt).hasDerivAt
        have hcomp := ((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).hasFDerivAt).comp_hasDerivAt u hpi
        rw [hvec_eq] at hcomp
        exact hcomp
      have hdb : HasDerivAt (fun w => ft2RayPoint i z w a) (ft2RayDir i z a) u := by
        show HasDerivAt (fun w => ft2RayBase i z a + w * ft2RayDir i z a) (ft2RayDir i z a) u
        simpa using ((hasDerivAt_id u).mul_const (ft2RayDir i z a)).const_add (ft2RayBase i z a)
      have hsub : deriv (fun w => R.lift.rayPoint 0 i z w a - ft2RayPoint i z w a) u =
          ft2RayDir i z a - ft2RayDir i z a := (hda.sub hdb).deriv
      rw [hsub, sub_self]
    have hconst : R.lift.rayPoint 0 i z s a - ft2RayPoint i z s a =
        R.lift.rayPoint 0 i z s₀ a - ft2RayPoint i z s₀ a :=
      ft14j_const_on_ball hδ hdiff hder0 s hs
    rw [hs₀.2, sub_self] at hconst
    exact sub_eq_zero.1 hconst
  let T : Set ℂ := {s ∈ ball (0 : ℂ) ρ₀ | R.lift.rayPoint 0 i z s ≠ ft2RayPoint i z s}
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    have hcont_at : ContinuousAt (R.lift.rayPoint 0 i z) s₀ :=
      hx_cont.continuousAt (isOpen_ball.mem_nhds hs₀.1)
    have hne : ∀ᶠ s in 𝓝 s₀, R.lift.rayPoint 0 i z s ≠ ft2RayPoint i z s :=
      ((hcont_at.sub hf_cont.continuousAt).eventually_ne (sub_ne_zero.2 hs₀.2)).mono
        fun s hs => sub_ne_zero.1 hs
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (isOpen_ball.mem_nhds hs₀.1) hne)
    exact ⟨δ, hδ, fun s hs => hsub hs⟩
  have htS : t ∈ S := by
    by_contra hnt
    have htT : t ∈ T := ⟨ht, fun heq => hnt ⟨ht, heq⟩⟩
    have hconn := (convex_ball (0 : ℂ) ρ₀).isPreconnected S T hS_open hT_open
      (fun s hs => by
        by_cases h : R.lift.rayPoint 0 i z s = ft2RayPoint i z s
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, h⟩)
      ⟨0, mem_ball_self hρ₀, hS0⟩ ⟨t, ht, htT⟩
    obtain ⟨s, -, hsS, hsT⟩ := hconn
    exact hsT.2 hsS.2
  exact ⟨htS.2, htS.2.symm ▸ ft14_flat_ray_in_ball hfit hz ht⟩


private theorem ft14_ricci_congr_of_eventuallyEq {g g' : MetricField} {x : MPt}
    (heq : g =ᶠ[𝓝 x] g') (b c : Index) :
    generationRicci g x b c = generationRicci g' x b c := by
  have hfirst : ∀ a p q, (fun y => metricFirst g y a p q) =ᶠ[𝓝 x]
      fun y => metricFirst g' y a p q := fun a p q => by
    filter_upwards [eventually_eventually_nhds.2 heq] with y hy
    have hs : (fun t : ℂ => g (shift y a t) p q) =ᶠ[𝓝 (0 : ℂ)] fun t => g' (shift y a t) p q := by
      have ht : Tendsto (shift y a) (𝓝 0) (𝓝 y) := by
        simpa only [shift_zero] using ((continuous_shift y a).continuousAt (x := (0 : ℂ))).tendsto
      exact (ht.eventually hy).mono fun t ht' => congrFun (congrFun ht' p) q
    exact hs.deriv_eq
  have hinv : (fun y => ordinaryMetricInverse g y) =ᶠ[𝓝 x] fun y => ordinaryMetricInverse g' y :=
    heq.mono fun _ hy => congrArg Inv.inv hy
  have hconn : ∀ p q m, (fun y => connection g (ordinaryMetricInverse g) y p q m) =ᶠ[𝓝 x]
      fun y => connection g' (ordinaryMetricInverse g') y p q m := fun p q m => by
    have hall : ∀ᶠ y in 𝓝 x, ∀ r : Index,
        metricFirst g y p q r = metricFirst g' y p q r ∧
        metricFirst g y q p r = metricFirst g' y q p r ∧
        metricFirst g y r p q = metricFirst g' y r p q := by
      rw [Filter.eventually_all]
      intro r
      exact (hfirst p q r).and ((hfirst q p r).and (hfirst r p q))
    filter_upwards [hinv, hall] with y hyi hyf
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hyi, (hyf r).1, (hyf r).2.1, (hyf r).2.2]
  have hrc : ∀ a p q m,
      raisedCurvature g (ordinaryMetricInverse g) x a p q m =
      raisedCurvature g' (ordinaryMetricInverse g') x a p q m := fun a p q m => by
    have hpd : ∀ d₁ d₂ d₃ d₄,
        coordPartial d₁ (fun y => connection g (ordinaryMetricInverse g) y d₂ d₃ d₄) x =
        coordPartial d₁ (fun y => connection g' (ordinaryMetricInverse g') y d₂ d₃ d₄) x :=
      fun d₁ d₂ d₃ d₄ => by
        have ht : Tendsto (shift x d₁) (𝓝 0) (𝓝 x) := by
          simpa only [shift_zero] using ((continuous_shift x d₁).continuousAt (x := (0 : ℂ))).tendsto
        have hev : (fun t => connection g (ordinaryMetricInverse g) (shift x d₁ t) d₂ d₃ d₄) =ᶠ[𝓝 (0 : ℂ)]
            fun t => connection g' (ordinaryMetricInverse g') (shift x d₁ t) d₂ d₃ d₄ :=
          ht.eventually (hconn d₂ d₃ d₄)
        exact hev.deriv_eq
    unfold raisedCurvature
    rw [hpd a p q m, hpd p a q m]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hc1 : connection g (ordinaryMetricInverse g) x a n m =
        connection g' (ordinaryMetricInverse g') x a n m := (hconn a n m).self_of_nhds
    have hc2 : connection g (ordinaryMetricInverse g) x p q n =
        connection g' (ordinaryMetricInverse g') x p q n := (hconn p q n).self_of_nhds
    have hc3 : connection g (ordinaryMetricInverse g) x p n m =
        connection g' (ordinaryMetricInverse g') x p n m := (hconn p n m).self_of_nhds
    have hc4 : connection g (ordinaryMetricInverse g) x a q n =
        connection g' (ordinaryMetricInverse g') x a q n := (hconn a q n).self_of_nhds
    rw [hc1, hc2, hc3, hc4]
  have hinv_x : ordinaryMetricInverse g x = ordinaryMetricInverse g' x := hinv.self_of_nhds
  have hg_x : g x = g' x := heq.self_of_nhds
  unfold generationRicci WaveMetricGeometry.ricci curvature
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hinv_x]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hg_x, hrc a b c m]


private theorem ft14_ricci_flat_zero (x : MPt) (b c : Index) :
    generationRicci (fun _ => FixedTangent.metric) x b c = 0 := by
  have hconn : ∀ y p q m,
      connection (fun _ => FixedTangent.metric)
        (ordinaryMetricInverse (fun _ => FixedTangent.metric)) y p q m = 0 := fun y p q m => by
    simp [connection, metricFirst, lowerConnection, coordPartial]
    exact congrFun (Matrix.mulVec_zero _) m
  simp [generationRicci, WaveMetricGeometry.ricci, curvature, raisedCurvature, hconn, coordPartial]


private theorem ft14_flat_fundamental_eq [JetCalcHyp T_6_jet_trunc_residue] [JetCalcHyp T_6_jet_trunc_lift] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    R.lift.fundamental 0 i t z = !![1, t; 0, 1] := by
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hF0 : IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀)
      (ft14LightStageOptPot R.lift 0 i z) (fun s => R.lift.fundamental 0 i s z) :=
    (hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz).self_of_nhds
  obtain ⟨-, -, hFinit, hFode⟩ := hF0
  have hFinit' : R.lift.fundamental 0 i 0 z = 1 := hFinit
  have hκ0 : ∀ s ∈ ball (0 : ℂ) ρ₀, ft14LightStageOptPot R.lift 0 i z s = 0 := by
    intro s hs
    have hxs := (ft14_flat_ray_eq C d B R hGraph hCan hz hs).2
    have haux_ev : R.lift.auxMetric 0 =ᶠ[𝓝 (R.lift.rayPoint 0 i z s)] fun _ => FixedTangent.metric :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hxs) fun y hy =>
        ft14_auxMetric_zero_eq_flat C d B R hGraph hCan hy
    unfold ft14LightStageOptPot
    have hsum0 : ∑ a : Index, ∑ b : Index,
        generationRicci (R.lift.auxMetric 0) (R.lift.rayPoint 0 i z s) a b *
          deriv (R.lift.rayPoint 0 i z) s a * deriv (R.lift.rayPoint 0 i z) s b = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        rw [ft14_ricci_congr_of_eventuallyEq haux_ev a b, ft14_ricci_flat_zero]
        ring
    rw [hsum0, mul_zero]
  have hrow1 : ∀ j : Fin 2, ∀ s ∈ ball (0 : ℂ) ρ₀,
      R.lift.fundamental 0 i s z 1 j = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j := by
    intro j s hs
    have hconst := ft14j_const_on_ball hρ₀
      (f := fun u => R.lift.fundamental 0 i u z 1 j)
      (fun u hu => (hFode u hu j).2.differentiableAt)
      (fun u hu => by
        have hd : deriv (fun w => R.lift.fundamental 0 i w z 1 j) u =
            -(ft14LightStageOptPot R.lift 0 i z u * R.lift.fundamental 0 i u z 0 j) :=
          (hFode u hu j).2.deriv
        rw [hd, hκ0 u hu, zero_mul, neg_zero]) s hs
    rw [hconst, hFinit']
  have h00 : R.lift.fundamental 0 i t z 0 0 = 1 := by
    have hconst := ft14j_const_on_ball hρ₀
      (f := fun u => R.lift.fundamental 0 i u z 0 0)
      (fun u hu => (hFode u hu 0).1.differentiableAt)
      (fun u hu => by
        have hd : deriv (fun w => R.lift.fundamental 0 i w z 0 0) u =
            R.lift.fundamental 0 i u z 1 0 := (hFode u hu 0).1.deriv
        rw [hd, hrow1 0 u hu]; simp) t ht
    rw [hconst, hFinit']
    simp
  have h01 : R.lift.fundamental 0 i t z 0 1 = t := by
    have hconst := ft14j_const_on_ball hρ₀
      (f := fun u => R.lift.fundamental 0 i u z 0 1 - u)
      (fun u hu => ((hFode u hu 1).1.differentiableAt).sub differentiableAt_id)
      (fun u hu => by
        have hd : deriv (fun w => R.lift.fundamental 0 i w z 0 1 - w) u =
            R.lift.fundamental 0 i u z 1 1 - 1 := ((hFode u hu 1).1.sub (hasDerivAt_id u)).deriv
        rw [hd, hrow1 1 u hu]
        simp) t ht
    simp only [sub_zero] at hconst
    rw [hFinit'] at hconst
    have h01_init : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp
    rw [h01_init] at hconst
    exact sub_eq_zero.1 hconst
  ext a b
  fin_cases a <;> fin_cases b
  · exact h00
  · exact h01
  · simpa using hrow1 0 t ht
  · simpa using hrow1 1 t ht



@[expose] public section

theorem S_5_ft14_step_jet_calculus_v1_v1
    (h_hom : T_6_jet_trunc_ring_hom)
    (h_res : T_6_jet_trunc_residue)
    (h_lift : T_6_jet_trunc_lift)
    (h_tf : T_6_jet_coeff_trunc_formula)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_circ : T_6_jet_amp_coeff_circle)
    (h_mci : T_6_jet_multivariate_comp_inner)
    (h_jcb : T_5_jet_coeff_basic)
    (h_coc : T_5_flat_charts_cocycle)
    (h_osg : T_holo_osgood)
    (h_ser : T_holo_series_differentiable) :
    T_5_ft14_step_jet_calculus_v1 := by
  have : JetCalcHyp T_6_jet_trunc_ring_hom := ⟨h_hom⟩
  have : JetCalcHyp T_6_jet_trunc_residue := ⟨h_res⟩
  have : JetCalcHyp T_6_jet_trunc_lift := ⟨h_lift⟩
  have : JetCalcHyp T_6_jet_coeff_trunc_formula := ⟨h_tf⟩
  have : JetCalcHyp T_6_amp_coeff_spatial_deriv := ⟨h_amp⟩
  have : JetCalcHyp T_6_jet_amp_coeff_circle := ⟨h_circ⟩
  have : JetCalcHyp T_6_jet_multivariate_comp_inner := ⟨h_mci⟩
  have : JetCalcHyp T_5_jet_coeff_basic := ⟨h_jcb⟩
  have : JetCalcHyp T_5_flat_charts_cocycle := ⟨h_coc⟩
  have : JetCalcHyp T_holo_osgood := ⟨h_osg⟩
  have : JetCalcHyp T_holo_series_differentiable := ⟨h_ser⟩
  exact ⟨⟨ft14j_jetLift_zero, ft14j_jetTrunc_congr, ft14j_jetTrunc_const, ft14j_jetTrunc_zero,
          ft14j_jetTrunc_one, ft14j_jetTrunc_add, ft14j_jetTrunc_mul, ft14j_jetTrunc_neg,
          ft14j_jetTrunc_sub, ft14j_jetTrunc_sum, ft14j_jetTrunc_inv_mul, ft14j_jetTrunc_inv_congr,
          ft14j_jetTrunc_div, ft14j_jetTrunc_eq_iff, ft14j_jetTrunc_eq_zero_iff,
          ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero⟩,
         ⟨ft14j_hasDerivAt_pi, ft14j_analyticAt_deriv_snd, ft14j_ampTaylorCoeff_deriv_snd,
          ft14j_jetTrunc_deriv_snd_congr, ft14j_const_on_ball, ft14j_jetTrunc_zero_of_deriv_zero,
          ft14j_jetTrunc_fderiv_zero, ft14j_jetTrunc_comp_zero, ft14j_jetTrunc_comp_zero_scalar,
          ft14j_jetTrunc_comp_succ_of_const_zero, ft14j_jetTrunc_polySum, ft14j_antideriv_holo⟩,
         ⟨ft14_trialMetricOfGraph_symm, ft14_stage_point_residue, ft14_flat_rayDir_null,
          ft14_flat_rayDir_mul, ft14_auxMetric_zero_eq_flat, ft14_flat_ray_in_ball,
          ft14_flat_ray_eq, ft14_ricci_congr_of_eventuallyEq, ft14_ricci_flat_zero,
          ft14_flat_fundamental_eq⟩⟩

end

end ProjectiveTwistorEinsteinGerms.Cards
