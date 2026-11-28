module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_trial_ray_ode_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_5_trial_ray_ode_defect_v1` (Section 5, Theorem 5.5, v1)

Strategy (completely non-circular, zero `IsGenerationStep` / `opticalClass` hypotheses):
1. Propagate the order-`N` vanishing of `generationTraceFreeSchouten (g_trial ε)` from a
   neighborhood of `0` to the whole open ball `ball (0 : MPt) r_pt` by analytic continuation
   (`T_6_amp_coeff_spatial_deriv` + `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).
2. Establish the auxiliary-metric null-geodesic equations modulo `ε^(N + 2)` from
   `FT14LightStageGraphHyp` and `FT14CanonicalReadoutData` alone.
3. Apply `T_5_4_normal_tractor_prolongation_v1` (4) (`conformal_traceFreeSchouten_eq`) to
   `g_trial ε = normalRescaledMetric (auxMetric ε) (fun y => (d_trial ε y)⁻¹)` to obtain the
   inhomogeneous optical ODE modulo `ε^(N + 2)` along each chart ray:
   `σ'' + κ σ ≡ σ * P^{trial,∘}(x(t))(x'(t), x'(t)) (mod ε^(N + 2))`.
4. Prove order-`N` vanishing of the Cauchy evolution discrepancy `(w, dw)` by induction on
   `m ≤ N`, then use `κ(0, s) = 0` to drop `κ * w` at order `N + 1`, obtaining
   `W''(s) = Q_i(s)`, `W(0) = W'(0) = 0`, and integrate along `u ∈ [0, 1]` by the Fundamental
   Theorem of Calculus.
5. Apply `T_5_7_strict_contact_multiplier_v1` (3) and (4) together with the landing law to
   identify `finiteSourceOpticalDefect T_strict.lift` modulo `ε^(N + 2)` with `(w(τ), c_trial * dw(τ))`,
   yielding both order-`N` defect vanishing and the explicit `ε^(N + 1)`-order integral formulas.
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter Set
open ActualMetricCovariantSlotCommutator DirectionalDerivatives
open MultiParameterNativeJets (analyticAt_coordinatePartial)
open scoped Topology BigOperators

private class TrialRayHyp (P : Prop) : Prop where
  out : P

private abbrev t55_hStrict [h : TrialRayHyp T_5_7_strict_contact_multiplier_v1] :
    T_5_7_strict_contact_multiplier_v1 := h.out
private abbrev t55_hProlong [h : TrialRayHyp T_5_4_normal_tractor_prolongation_v1] :
    T_5_4_normal_tractor_prolongation_v1 := h.out
private abbrev t55_hJC [h : TrialRayHyp T_5_ft14_step_jet_calculus_v1] :
    T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev t55_hMoser [h : TrialRayHyp T_5_moser_local_moving_contact_v1] :
    T_5_moser_local_moving_contact_v1 := h.out
private abbrev t55_hAmpSD [h : TrialRayHyp T_6_amp_coeff_spatial_deriv] :
    T_6_amp_coeff_spatial_deriv := h.out
private abbrev t55_hVanFac [h : TrialRayHyp T_6_2_jet_vanishing_factor] :
    T_6_2_jet_vanishing_factor := h.out
private abbrev t55_hCompIn [h : TrialRayHyp T_6_jet_multivariate_comp_inner] :
    T_6_jet_multivariate_comp_inner := h.out
private abbrev t55_hRes [h : TrialRayHyp T_6_jet_trunc_residue] :
    T_6_jet_trunc_residue := h.out

/-! ## Section 1: Basic calculus, analyticity, and `ampTaylorCoeff` helpers -/

private theorem t55_slice_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {x : E} (hF : AnalyticAt ℂ F (0, x)) :
    AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) hF (analyticAt_id.prod analyticAt_const)

private theorem t55_spatial_fderiv_analyticAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Φ : ℂ × E → F} {p₀ : ℂ × E} (hΦ : AnalyticAt ℂ Φ p₀) (u : E) :
    AnalyticAt ℂ (fun p : ℂ × E => fderiv ℂ (fun w => Φ (p.1, w)) p.2 u) p₀ := by
  let ev : (ℂ × E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F ((0 : ℂ), u)
  have hlin : AnalyticAt ℂ (fun p : ℂ × E => fderiv ℂ Φ p ((0 : ℂ), u)) p₀ :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ Φ) (ev.analyticAt _) hΦ.fderiv
  refine hlin.congr ?_
  filter_upwards [hΦ.eventually_analyticAt] with p hp
  have hcomp := hp.differentiableAt.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have hfd : fderiv ℂ (fun w => Φ (p.1, w)) p.2 = _ := hcomp.fderiv
  rw [hfd]
  rfl

private theorem t55_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have he : (fun t : ℂ => shift x a t) = fun t => x + t • Pi.single a (1 : ℂ) := by
    funext t j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  have h0 : x + (0 : ℂ) • Pi.single a (1 : ℂ) = x := by simp
  have h1 := hf.hasFDerivAt
  rw [← h0] at h1
  have hcomp := h1.comp_hasDerivAt 0
    (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x)
  simpa only [coordPartial, he, Function.comp_def, id_eq, h0, one_smul] using hcomp.deriv

private theorem t55_coordPartial_comm {f : MPt → ℂ} {x : MPt} (hf : AnalyticAt ℂ f x)
    (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have hev_b : coordPartial b f =ᶠ[𝓝 x] directional (Pi.single b 1) f :=
    hf.eventually_analyticAt.mono fun y hy => t55_coordPartial_eq_fderiv hy.differentiableAt b
  have hev_a : coordPartial a f =ᶠ[𝓝 x] directional (Pi.single a 1) f :=
    hf.eventually_analyticAt.mono fun y hy => t55_coordPartial_eq_fderiv hy.differentiableAt a
  have hdb : AnalyticAt ℂ (directional (Pi.single b 1) f) x := analyticAt_directional hf _
  have hda : AnalyticAt ℂ (directional (Pi.single a 1) f) x := analyticAt_directional hf _
  have h1 : coordPartial a (coordPartial b f) x =
      directional (Pi.single a 1) (directional (Pi.single b 1) f) x := by
    rw [t55_coordPartial_eq_fderiv (hdb.differentiableAt.congr_of_eventuallyEq hev_b) a]
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1)) (hev_b.fderiv_eq (𝕜 := ℂ))
  have h2 : coordPartial b (coordPartial a f) x =
      directional (Pi.single b 1) (directional (Pi.single a 1) f) x := by
    rw [t55_coordPartial_eq_fderiv (hda.differentiableAt.congr_of_eventuallyEq hev_a) b]
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b 1)) (hev_a.fderiv_eq (𝕜 := ℂ))
  rw [h1, h2]
  exact directional_commute hf (Pi.single a 1) (Pi.single b 1)

private theorem t55_coordPartial_congr {f g : MPt → ℂ} {x : MPt} (a : Index)
    (h : f =ᶠ[𝓝 x] g) : coordPartial a f x = coordPartial a g x := by
  have ht : Tendsto (shift x a) (𝓝 0) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact Filter.EventuallyEq.deriv_eq (ht.eventually h)

private theorem t55_coordPartial_add {f g : MPt → ℂ} {x : MPt} (a : Index)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    coordPartial a (fun y => f y + g y) x = coordPartial a f x + coordPartial a g x := by
  have hfd : fderiv ℂ (fun y => f y + g y) x = fderiv ℂ f x + fderiv ℂ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [t55_coordPartial_eq_fderiv (hf.fun_add hg) a, t55_coordPartial_eq_fderiv hf a,
    t55_coordPartial_eq_fderiv hg a, hfd]
  rfl

private theorem t55_hasDerivAt_shift (x : MPt) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a 1) 0 := by
  have he : shift x a = fun t : ℂ => x + t • Pi.single a (1 : ℂ) := by
    funext t j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  rw [he]
  simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x

private theorem t55_coordPartial_mul {f g : MPt → ℂ} {x : MPt} (a : Index)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    coordPartial a (fun y => f y * g y) x =
      coordPartial a f x * g x + f x * coordPartial a g x := by
  have hs := t55_hasDerivAt_shift x a
  have h1 : HasDerivAt (fun t => f (shift x a t)) (coordPartial a f x) 0 := by
    have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (shift_zero x a).symm
    rwa [← t55_coordPartial_eq_fderiv hf a] at hc
  have h2 : HasDerivAt (fun t => g (shift x a t)) (coordPartial a g x) 0 := by
    have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (shift_zero x a).symm
    rwa [← t55_coordPartial_eq_fderiv hg a] at hc
  have hmul := h1.mul h2
  simp only [shift_zero] at hmul
  exact hmul.deriv

private theorem t55_coordPartial_sum {ι : Type*} (s : Finset ι) (f : ι → MPt → ℂ)
    {x : MPt} (a : Index) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    coordPartial a (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordPartial a (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [coordPartial]
  | insert i s hi ih =>
    have hfi : DifferentiableAt ℂ (f i) x := hf i (Finset.mem_insert_self i s)
    have hfs : DifferentiableAt ℂ (fun y => ∑ j ∈ s, f j y) x :=
      DifferentiableAt.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e, t55_coordPartial_add a hfi hfs, Finset.sum_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem t55_analyticAt_coordPartial {f : MPt → ℂ} {x : MPt} (hf : AnalyticAt ℂ f x)
    (a : Index) : AnalyticAt ℂ (coordPartial a f) x :=
  (analyticAt_directional hf (Pi.single a 1)).congr
    (hf.eventually_analyticAt.mono fun _ hy => (t55_coordPartial_eq_fderiv hy.differentiableAt a).symm)

private theorem t55_chain_deriv_ray {F : MPt → ℂ} {x : ℂ → MPt} {t : ℂ}
    (hF : DifferentiableAt ℂ F (x t)) (hx : DifferentiableAt ℂ x t) :
    HasDerivAt (fun s => F (x s)) (∑ a : Index, coordPartial a F (x t) * deriv x t a) t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  have hdecomp : deriv x t = ∑ a : Index, deriv x t a • (Pi.single a (1 : ℂ) : MPt) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  have heval : fderiv ℂ F (x t) (deriv x t) =
      ∑ a : Index, coordPartial a F (x t) * deriv x t a := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, t55_coordPartial_eq_fderiv hF a, mul_comm]
  simpa only [Function.comp_def, heval] using hcomp

private theorem t55_coordPartial_matInv (A : MetricField) (y : MPt) (a p q : Index)
    (hA : ∀ r s, DifferentiableAt ℂ (fun u => A u r s) y)
    (hAi : ∀ r s, DifferentiableAt ℂ (fun u => (A u)⁻¹ r s) y)
    (hdet : ∀ᶠ u in 𝓝 y, (A u).det ≠ 0) :
    coordPartial a (fun u => (A u)⁻¹ p q) y =
      -∑ r : Index, ∑ s : Index, (A y)⁻¹ p r * metricFirst A y a r s * (A y)⁻¹ s q := by
  have hmul_ev : ∀ r : Index, (fun u => ∑ s : Index, (A u)⁻¹ p s * A u s r) =ᶠ[𝓝 y]
      fun _ => if p = r then (1 : ℂ) else 0 := fun r =>
    hdet.mono fun u hu => by
      dsimp only
      have hm : (∑ s : Index, (A u)⁻¹ p s * A u s r) = ((A u)⁻¹ * A u) p r := rfl
      rw [hm, Matrix.nonsing_inv_mul (A u) (isUnit_iff_ne_zero.2 hu), Matrix.one_apply]
  have h0 : ∀ r : Index,
      (∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y * A y s r) =
      -(∑ s : Index, (A y)⁻¹ p s * metricFirst A y a s r) := fun r => by
    have hpd := t55_coordPartial_congr a (hmul_ev r)
    have hterm_diff : ∀ s ∈ (Finset.univ : Finset Index),
        DifferentiableAt ℂ (fun u => (A u)⁻¹ p s * A u s r) y := fun s _ => (hAi p s).mul (hA s r)
    rw [t55_coordPartial_sum Finset.univ (fun s u => (A u)⁻¹ p s * A u s r) a hterm_diff] at hpd
    have hconst0 : coordPartial a (fun _ : MPt => if p = r then (1 : ℂ) else 0) y = 0 := by
      simp [coordPartial]
    rw [hconst0] at hpd
    have hterm : ∀ s : Index,
        coordPartial a (fun u => (A u)⁻¹ p s * A u s r) y =
        coordPartial a (fun u => (A u)⁻¹ p s) y * A y s r +
          (A y)⁻¹ p s * metricFirst A y a s r := fun s =>
      t55_coordPartial_mul a (hAi p s) (hA s r)
    simp_rw [hterm, Finset.sum_add_distrib] at hpd
    exact eq_neg_of_add_eq_zero_left hpd
  calc coordPartial a (fun u => (A u)⁻¹ p q) y
      = ∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y * (if s = q then (1 : ℂ) else 0) := by
          simp
    _ = ∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y *
          (∑ r : Index, A y s r * (A y)⁻¹ r q) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hm : (∑ r : Index, A y s r * (A y)⁻¹ r q) = (A y * (A y)⁻¹) s q := rfl
          rw [hm, Matrix.mul_nonsing_inv (A y) (isUnit_iff_ne_zero.2 hdet.self_of_nhds),
            Matrix.one_apply]
    _ = ∑ r : Index, (∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y * A y s r) *
          (A y)⁻¹ r q := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
    _ = ∑ r : Index, -(∑ s : Index, (A y)⁻¹ p s * metricFirst A y a s r) * (A y)⁻¹ r q := by
          simp_rw [h0]
    _ = -∑ r : Index, ∑ s : Index, (A y)⁻¹ p r * metricFirst A y a r s * (A y)⁻¹ s q := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]

private theorem t55_ricci_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, y) := by
  have hraised : ∀ a p q m : Index, AnalyticAt ℂ (fun u : ℂ × MPt =>
      raisedCurvature (g u.1) (ordinaryMetricInverse (g u.1)) u.2 a p q m) (0, y) :=
    fun a p q m => by
      have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet
      unfold raisedCurvature
      exact ((analyticAt_coordinatePartial (conn p q m) a).fun_sub
        (analyticAt_coordinatePartial (conn a q m) p)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((conn a n m).fun_mul (conn p q n)).fun_sub ((conn p n m).fun_mul (conn a q n)))
  unfold generationRicci WaveMetricGeometry.ricci curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun e _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a e).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg e m).fun_mul (hraised a b c m))

private theorem t55_trace_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, y) := by
  unfold generationEinsteinTrace
  exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a b).fun_mul
        (t55_ricci_joint_analyticAt g y hg hdet a b)).div_const

private theorem t55_schouten_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c) (0, y) := by
  unfold generationTraceFreeSchouten
  exact ((t55_ricci_joint_analyticAt g y hg hdet b c).fun_sub
    ((t55_trace_joint_analyticAt g y hg hdet).fun_mul (hg b c))).div_const

private theorem t55_scalarCurvature_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      WaveMetricGeometry.scalarCurvature (g p.1) (ordinaryMetricInverse (g p.1)) p.2) (0, y) := by
  unfold WaveMetricGeometry.scalarCurvature
  exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet b c).fun_mul
        (t55_ricci_joint_analyticAt g y hg hdet b c)

private theorem t55_normalSchoutenTrace_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × MPt => normalSchoutenTrace (g p.1) p.2) (0, y) := by
  have hS : ∀ b c : Index, AnalyticAt ℂ (fun p : ℂ × MPt => normalSchouten (g p.1) p.2 b c) (0, y) :=
    fun b c => by
      unfold normalSchouten WaveMetricGeometry.schouten
      exact ((t55_ricci_joint_analyticAt g y hg hdet b c).fun_sub
        (((t55_scalarCurvature_joint_analyticAt g y hg hdet).div_const).fun_mul (hg b c))).div_const
  unfold normalSchoutenTrace normalSchoutenSharp
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet i j).fun_mul (hS j i)

private theorem t55_normalLaplacian_joint_analyticAt (g : ℂ → MetricField) (d : ℂ → MPt → ℂ) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0)
    (hd : AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, y)) :
    AnalyticAt ℂ (fun p : ℂ × MPt => normalLaplacian (g p.1) (d p.1) p.2) (0, y) := by
  have hGrad : AnalyticAt ℂ (fun p : ℂ × MPt => normalGradient (g p.1) (d p.1) p.2) (0, y) := by
    refine AnalyticAt.pi fun a => ?_
    unfold normalGradient
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a b).fun_mul
        (t55_spatial_fderiv_analyticAt hd (Pi.single b 1))
  have hGradC : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => normalGradient (g p.1) (d p.1) p.2 a) (0, y) :=
    fun a => AnalyticAt.comp (g := fun w : MPt => w a)
      (f := fun p : ℂ × MPt => normalGradient (g p.1) (d p.1) p.2)
      ((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).analyticAt _) hGrad
  unfold normalLaplacian normalCovariantDerivative
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
  have h1 : AnalyticAt ℂ (fun p : ℂ × MPt =>
      fderiv ℂ (normalGradient (g p.1) (d p.1)) p.2 (Pi.single i 1) i) (0, y) :=
    AnalyticAt.comp (g := fun w : MPt => w i)
      (f := fun p : ℂ × MPt => fderiv ℂ (fun w => normalGradient (g p.1) (d p.1) w) p.2 (Pi.single i 1))
      ((ContinuousLinearMap.proj i : MPt →L[ℂ] ℂ).analyticAt _)
      (t55_spatial_fderiv_analyticAt hGrad (Pi.single i 1))
  have h2 : AnalyticAt ℂ (fun p : ℂ × MPt =>
      christoffelAction (g p.1) p.2 (Pi.single i 1) (normalGradient (g p.1) (d p.1) p.2) i) (0, y) := by
    unfold christoffelAction
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet a b i).fun_mul
          analyticAt_const).fun_mul (hGradC b)
  exact h1.fun_add h2

private theorem t55_ampTaylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  simp only [ampTaylorCoeff, smul_eq_mul, iteratedDeriv_const_mul_field]
  ring

private theorem t55_jetTrunc_pow_succ_zero [TrialRayHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) :
    jetTrunc N (fun ε : ℂ => ε ^ (N + 1)) = 0 := by
  induction N with
  | zero =>
    rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [ampTaylorCoeff]
  | succ m ih =>
    have he : (fun ε : ℂ => ε ^ (m + 2)) = fun ε => ε * ε ^ (m + 1) := by
      funext ε; ring
    rw [he]
    exact t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m analyticAt_id
      (analyticAt_id.pow (m + 1)) rfl ih

private theorem t55_ampTaylorCoeff_mul_of_jetTrunc_zero [TrialRayHyp T_5_ft14_step_jet_calculus_v1]
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : jetTrunc N g = 0) :
    ampTaylorCoeff (fun ε => f ε * g ε) (N + 1) = f 0 * ampTaylorCoeff g (N + 1) := by
  have he : (fun ε => f ε * g ε) = fun ε => (f ε - f 0) * g ε + f 0 * g ε := funext fun ε => by ring
  have h0 : jetTrunc (N + 1) (fun ε => (f ε - f 0) * g ε) = 0 :=
    t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 N (hf.fun_sub analyticAt_const) hg (sub_self (f 0)) hg0
  have htr : jetTrunc (N + 1) (fun ε => f ε * g ε) = jetTrunc (N + 1) (fun ε => f 0 * g ε) := by
    rw [he, t55_hJC.1.2.2.2.2.2.1 (N + 1) ((hf.fun_sub analyticAt_const).fun_mul hg)
      (analyticAt_const.fun_mul hg), h0, zero_add]
  have hc := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 htr (N + 1) le_rfl
  exact hc.trans (t55_ampTaylorCoeff_const_mul (f 0) g (N + 1))

private theorem t55_ampTaylorCoeff_comp_of_jetTrunc_zero
    [TrialRayHyp T_5_ft14_step_jet_calculus_v1] [TrialRayHyp T_6_2_jet_vanishing_factor]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (H : ℂ × E → ℂ) (Y : ℂ → E)
    (hH : AnalyticAt ℂ H (0, Y 0)) (hY : AnalyticAt ℂ Y 0)
    (h0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc N (fun ε => H (ε, y)) = 0) :
    ampTaylorCoeff (fun ε => H (ε, Y ε)) (N + 1) =
      ampTaylorCoeff (fun ε => H (ε, Y 0)) (N + 1) := by
  let Hs : ℂ × E → ℂ := fun p => H (p.1, Y 0 + p.2)
  have hshiftA : AnalyticAt ℂ (fun p : ℂ × E => (p.1, Y 0 + p.2)) (0, 0) :=
    analyticAt_fst.prod (analyticAt_const.fun_add analyticAt_snd)
  have hHsA : AnalyticAt ℂ Hs (0, 0) :=
    AnalyticAt.comp (g := H) (f := fun p : ℂ × E => (p.1, Y 0 + p.2))
      (by simpa only [add_zero] using hH) hshiftA
  have h0s : ∀ᶠ y in 𝓝 (0 : E), jetTrunc N (fun ε => Hs (ε, y)) = 0 := by
    have hcont : ContinuousAt (fun y : E => Y 0 + y) 0 := continuousAt_const.add continuousAt_id
    exact hcont.eventually (by simpa only [add_zero] using h0)
  obtain ⟨Q, hQA, hQeq⟩ := t55_hVanFac N Hs hHsA h0s
  have hYsubA : AnalyticAt ℂ (fun ε => Y ε - Y 0) 0 := hY.fun_sub analyticAt_const
  have hYsub0 : Y 0 - Y 0 = 0 := sub_self (Y 0)
  have hpair : ((0 : ℂ), Y 0 - Y 0) = ((0 : ℂ), (0 : E)) := Prod.ext rfl hYsub0
  have hQY_A : AnalyticAt ℂ (fun ε => Q (ε, Y ε - Y 0)) 0 :=
    AnalyticAt.comp (g := Q) (f := fun ε => (ε, Y ε - Y 0)) (hpair.symm ▸ hQA)
      (analyticAt_id.prod hYsubA)
  have hQ0_A : AnalyticAt ℂ (fun ε => Q (ε, 0)) 0 :=
    AnalyticAt.comp (g := Q) (f := fun ε => (ε, (0 : E))) hQA
      (analyticAt_id.prod analyticAt_const)
  have hev1 : (fun ε => H (ε, Y ε)) =ᶠ[𝓝 (0 : ℂ)] fun ε => Q (ε, Y ε - Y 0) * ε ^ (N + 1) := by
    have hcont : ContinuousAt (fun ε : ℂ => (ε, Y ε - Y 0)) 0 :=
      continuousAt_id.prodMk hYsubA.continuousAt
    filter_upwards [hcont.eventually (hpair.symm ▸ hQeq)] with ε hε
    have h1 : H (ε, Y ε) = Hs (ε, Y ε - Y 0) := by simp [Hs]
    rw [h1, hε, mul_comm]
  have hev2 : (fun ε => H (ε, Y 0)) =ᶠ[𝓝 (0 : ℂ)] fun ε => Q (ε, 0) * ε ^ (N + 1) := by
    have hcont : ContinuousAt (fun ε : ℂ => (ε, (0 : E))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hQeq] with ε hε
    have h1 : H (ε, Y 0) = Hs (ε, 0) := by simp [Hs]
    rw [h1, hε, mul_comm]
  have h1 := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1
    (t55_hJC.1.2.1 (N + 1) hev1) (N + 1) le_rfl
  have h2 := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1
    (t55_hJC.1.2.1 (N + 1) hev2) (N + 1) le_rfl
  have hpow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  rw [h1, h2,
    t55_ampTaylorCoeff_mul_of_jetTrunc_zero N hQY_A hpow (t55_jetTrunc_pow_succ_zero N),
    t55_ampTaylorCoeff_mul_of_jetTrunc_zero N hQ0_A hpow (t55_jetTrunc_pow_succ_zero N),
    hYsub0]

private theorem t55_ampTaylorCoeff_sum
    {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => ∑ a ∈ s, f a ε) k = ∑ a ∈ s, ampTaylorCoeff (f a) k := by
  classical
  induction s using Finset.induction with
  | empty => simp [ampTaylorCoeff]
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : AnalyticAt ℂ (fun ε => ∑ b ∈ s, f b ε) 0 :=
      Finset.analyticAt_fun_sum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have he : (fun ε => ∑ b ∈ insert a s, f b ε) = fun ε => f a ε + ∑ b ∈ s, f b ε :=
      funext fun ε => Finset.sum_insert ha
    have hadd : ampTaylorCoeff (fun ε => f a ε + ∑ b ∈ s, f b ε) k =
        ampTaylorCoeff (f a) k + ampTaylorCoeff (fun ε => ∑ b ∈ s, f b ε) k := by
      simp only [ampTaylorCoeff, iteratedDeriv_fun_add hfa.contDiffAt hfs.contDiffAt, smul_add]
    rw [he, hadd, Finset.sum_insert ha, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

/-! ## Section 2: Neighborhood-to-ball propagation of `jetTrunc N (generationTraceFreeSchouten g_trial) = 0` -/

private theorem t55_schouten_prev_zero_on_ball
    [TrialRayHyp T_5_ft14_step_jet_calculus_v1] [TrialRayHyp T_6_amp_coeff_spatial_deriv]
    {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp trial_d r_pt d_trial)
    (hCan : FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read)
    (hP_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0) :
    ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0 := by
  let g := T_read.lift.rawMetric
  have hrpt : 0 < r_pt := hGraph.2.2.1
  have hg_an : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y) := fun y hy a b =>
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 y (by rw [hCan.1]; exact hy)).2 a b
  have hgdet : ∀ y ∈ ball (0 : MPt) r_pt, (g 0 y).det ≠ 0 := fun y hy => by
    have hAdet : (T_read.lift.auxMetric 0 y).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
    have hd0 : d_trial 0 y ≠ 0 := (hDen y hy).2.1
    have hAeq : T_read.lift.auxMetric 0 y = (d_trial 0 y ^ 2) • g 0 y := by
      dsimp only [g]
      rw [hCan.2.2.2.2.2.1, hCan.2.2.2.2.2.2.1]
      unfold ft5RawOfAux
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hd0), one_smul]
    rw [hAeq, Matrix.det_smul] at hAdet
    exact right_ne_zero_of_mul hAdet
  have hP_anOn : ∀ (b c : Index) (k : ℕ),
      AnalyticOnNhd ℂ (fun y : MPt =>
        ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g ε) y b c) k) (ball (0 : MPt) r_pt) := by
    intro b c k y hy
    have hJ : AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c) (0, y) :=
      t55_schouten_joint_analyticAt g y (hg_an y hy) (hgdet y hy) b c
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hJ.eventually_analyticAt
    have hprod : AnalyticOnNhd ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c)
        (ball (0 : ℂ) δ ×ˢ ball y δ) := fun p hp =>
      hball (show p ∈ ball ((0 : ℂ), y) δ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hp.1, hp.2⟩)
    exact (t55_hAmpSD MPt (ball y δ) δ
      (fun p => generationTraceFreeSchouten (g p.1) p.2 b c) isOpen_ball hδ hprod).1 k y
      (mem_ball_self hδ)
  intro x hx b c
  rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N]
  intro k hk
  have hev0 : (fun y : MPt => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g ε) y b c) k)
      =ᶠ[𝓝 (0 : MPt)] 0 :=
    hP_nhds.mono fun y hy => (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _).1 (hy b c) k hk
  exact (hP_anOn b c k).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : MPt) r_pt).isPreconnected (mem_ball_self hrpt) hev0 hx

/-! ## Section 3: Auxiliary-metric null-geodesic equations mod `ε^(N + 2)` -/

private theorem t55_eikonal_ray_null_geodesic [TrialRayHyp T_5_ft14_step_jet_calculus_v1]
    {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    let x := fun ε s => R.lift.rayPoint ε i z s
    let A := R.lift.auxMetric
    jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
    ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun s => deriv (x ε) s m) t +
        ∑ a : Index, ∑ b : Index,
          connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) a b m *
            deriv (x ε) t a * deriv (x ε) t b) = 0 := by
  intro x A
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hz_ov : z ∈ C.overlap i i := by rw [(hGraph.1.2.2.1 i).1]; exact hz
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  have hx0_in : x 0 t ∈ ball (0 : MPt) r_pt :=
    (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).2
  have hq_in : (![z 2, z 4] : K5Dir) ∈ ball (0 : K5Dir) r_dir := by
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff (zero_lt_one.trans hGraph.2.2.2.1)).2 fun m => by
      fin_cases m
      · exact (hfit.2.1 i z hz).1
      · exact (hfit.2.1 i z hz).2.1
  let G : ℂ × MPt → ℂ := fun p => R.lift.graph p.1 i p.2 ![z 2, z 4]
  have hGA : ∀ y ∈ ball (0 : MPt) r_pt, AnalyticAt ℂ G (0, y) := fun y hy => by
    have h1 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 i y (by rw [hCan.1]; exact hy) ![z 2, z 4]
      (by rw [hCan.2.1]; exact mem_ball_zero_iff.1 hq_in)
    exact AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
      (f := fun p : ℂ × MPt => (p.1, (p.2, ![z 2, z 4]))) h1
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hAA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, y) := fun y hy a b =>
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) a b
  have hAdet : ∀ y ∈ ball (0 : MPt) r_pt, (A 0 y).det ≠ 0 := fun y hy =>
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
  have hAsym : ∀ ε y a b, A ε y a b = A ε y b a := fun ε y a b => by
    dsimp only [A]
    rw [hCan.2.2.2.2.2.1]
    exact t55_hJC.2.2.1 _ ε y a b
  have hAinv_sym : ∀ ε y a b, (A ε y)⁻¹ a b = (A ε y)⁻¹ b a := fun ε y a b => by
    have htr : ((A ε y)⁻¹)ᵀ = (A ε y)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      congr 1; ext p q; exact hAsym ε y q p
    exact congrFun (congrFun htr b) a
  have hAinvA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => (A p.1 p.2)⁻¹ a b) (0, y) := fun y hy a b =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => A p.1 p.2)
      (hAA y hy) (hAdet y hy) a b
  have hGpdA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun u => G (p.1, u)) p.2) (0, y) :=
    fun y hy a => analyticAt_coordinatePartial (hGA y hy) a
  have hxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, s) := fun s hs a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
  have hxdA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, s) := fun s hs a => by
    have h1 := t55_hJC.2.1.2.1 (hxA s hs a)
    refine h1.congr ?_
    have hev_all : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, s), ∀ b : Index,
        AnalyticAt ℂ (fun u : ℂ => x v.1 u b) v.2 := by
      rw [Filter.eventually_all]; intro b
      exact (hxA s hs b).eventually_analyticAt.mono fun v hv =>
        AnalyticAt.comp (g := fun w : ℂ × ℂ => x w.1 w.2 b) (f := fun u : ℂ => (v.1, u)) hv
          (analyticAt_const.prod analyticAt_id)
    exact hev_all.mono fun v hv => by
      have hpi : HasDerivAt (x v.1) (fun b => deriv (fun u => x v.1 u b) v.2) v.2 :=
        t55_hJC.2.1.1 fun b => (hv b).differentiableAt.hasDerivAt
      exact (congrFun hpi.deriv a).symm
  have hxddA : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (fun s => deriv (x ε) s a) t) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s => deriv (x v.1) s a) v.2)
      (f := fun ε : ℂ => (ε, t)) (t55_hJC.2.1.2.1 (hxdA t ht a))
      (analyticAt_id.prod analyticAt_const)
  have hx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε t a) 0 := fun a =>
    t55_slice_eps (hxA t ht a)
  have hxp_eps : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi hx_eps
  have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (x ε) t a) 0 := fun a =>
    t55_slice_eps (hxdA t ht a)
  have hAx_eps : ∀ a b : Index, AnalyticAt ℂ (fun ε => A ε (x ε t) a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 a b) (f := fun ε => (ε, x ε t))
      (hAA (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)
  have hAix_eps : ∀ a b : Index, AnalyticAt ℂ (fun ε => (A ε (x ε t))⁻¹ a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => (A p.1 p.2)⁻¹ a b) (f := fun ε => (ε, x ε t))
      (hAinvA (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)
  have hGpdx_eps : ∀ a : Index,
      AnalyticAt ℂ (fun ε => coordPartial a (fun u => G (ε, u)) (x ε t)) 0 := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun u => G (p.1, u)) p.2)
      (f := fun ε => (ε, x ε t)) (hGpdA (x 0 t) hx0_in a) (analyticAt_id.prod hxp_eps)
  have hvel_s : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε s) c b * deriv (x ε) s b) =
      jetTrunc (N + 1) (fun ε => coordPartial c (fun u => G (ε, u)) (x ε s)) := by
    intro s hs c
    have hxs_in : x 0 s ∈ ball (0 : MPt) r_pt :=
      (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hray := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov
    have hv := hray.2.2.2.1 s (by rw [hCan.2.2.1]; exact hs) (Pi.single c 1)
    rw [hCan.2.2.2.2.2.2.2.2.1] at hv
    have eL : (fun ε => metricPair (A ε (x ε s)) (deriv (x ε) s) (Pi.single c 1)) =
        fun ε => ∑ b : Index, A ε (x ε s) c b * deriv (x ε) s b := funext fun ε => by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp only [Pi.single_eq_same, hAsym ε (x ε s) b c, mul_comm, one_mul]
      · intro a _ hac; simp [Pi.single_eq_of_ne hac]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have hxps : AnalyticAt ℂ (fun ε => x ε s) 0 := AnalyticAt.pi fun a => t55_slice_eps (hxA s hs a)
    have hGeps : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun u => G (ε, u)) (x ε s) :=
      ((continuousAt_id.prodMk hxps.continuousAt).eventually
        (hGA (x 0 s) hxs_in).eventually_analyticAt).mono fun ε hε =>
        hε.differentiableAt.comp (x ε s) ((differentiableAt_const ε).prodMk differentiableAt_id)
    have eR : (fun ε => fderiv ℂ (fun u => G (ε, u)) (x ε s) (Pi.single c 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => coordPartial c (fun u => G (ε, u)) (x ε s) :=
      hGeps.mono fun ε hε => (t55_coordPartial_eq_fderiv hε c).symm
    rw [← eL]
    exact hv.trans (t55_hJC.1.2.1 (N + 1) eR)
  have hvel_inv : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (x ε) t a) =
      jetTrunc (N + 1) (fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ a c *
        coordPartial c (fun u => G (ε, u)) (x ε t)) := by
    intro a
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t)) hAx_eps).continuousAt.eventually_ne
        (hAdet (x 0 t) hx0_in)
    have h1 : (fun ε => deriv (x ε) t a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ a c *
          (∑ b : Index, A ε (x ε t) c b * deriv (x ε) t b) := by
      refine hdet_ev.mono fun ε hε => ?_
      calc deriv (x ε) t a
          = ∑ b : Index, (if a = b then (1 : ℂ) else 0) * deriv (x ε) t b := by simp
        _ = ∑ b : Index, (∑ c : Index, (A ε (x ε t))⁻¹ a c * A ε (x ε t) c b) *
              deriv (x ε) t b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hm : (∑ c : Index, (A ε (x ε t))⁻¹ a c * A ε (x ε t) c b) =
                  ((A ε (x ε t))⁻¹ * A ε (x ε t)) a b := rfl
              rw [hm, Matrix.nonsing_inv_mul (A ε (x ε t)) (isUnit_iff_ne_zero.2 hε),
                Matrix.one_apply]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [t55_hJC.1.2.1 (N + 1) h1,
      t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun c _ =>
        (hAix_eps a c).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAx_eps c b).fun_mul (hxd_eps b)),
      t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun c _ => (hAix_eps a c).fun_mul (hGpdx_eps c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps a c)
          (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxd_eps b)),
        t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps a c) (hGpdx_eps c), hvel_s t ht c]
  let Eik : ℂ × MPt → ℂ := fun p =>
    ∑ a : Index, ∑ b : Index, (A p.1 p.2)⁻¹ a b *
      coordPartial a (fun u => G (p.1, u)) p.2 * coordPartial b (fun u => G (p.1, u)) p.2
  have hEikA : AnalyticAt ℂ Eik (0, x 0 t) :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hAinvA (x 0 t) hx0_in a b).fun_mul (hGpdA (x 0 t) hx0_in a)).fun_mul
          (hGpdA (x 0 t) hx0_in b)
  have hEik0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Eik (ε, y)) = 0 := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) fun y hy => ?_
    have he := hGraph.2.2.2.2.2.2.2.2.1 i y hy ![z 2, z 4] hq_in
    have hGeps : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun u => G (ε, u)) y :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => y) 0)).eventually
        (hGA y hy).eventually_analyticAt).mono fun ε hε =>
        hε.differentiableAt.comp y ((differentiableAt_const ε).prodMk differentiableAt_id)
    have hcongr : (fun ε => Eik (ε, y)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ft14LightStageEik (fun p : MPt × K5Dir => ft4GraphLift C.graph ε i p.1 p.2)
          (trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false, false)) ε y)⁻¹ y
          ![z 2, z 4] := by
      refine hGeps.mono fun ε hε => ?_
      dsimp only [Eik, A, ft14LightStageEik]
      rw [hCan.2.2.2.2.2.1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [t55_coordPartial_eq_fderiv hε a, t55_coordPartial_eq_fderiv hε b]
      dsimp only [G]; rw [hCan.2.2.2.1]; ring
    exact (t55_hJC.1.2.1 (N + 1) hcongr).trans he
  have hNull : jetTrunc (N + 1)
      (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 := by
    have hEik_x : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) = 0 :=
      t55_hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) Eik (fun ε => x ε t) hEikA hx_eps hEik0
    have hEik_eq : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) =
        jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) := by
      have h1 : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) =
          ∑ a : Index, jetTrunc (N + 1) (fun ε => deriv (x ε) t a) *
            jetTrunc (N + 1) (fun ε => coordPartial a (fun u => G (ε, u)) (x ε t)) := by
        have eEik : (fun ε => Eik (ε, x ε t)) =
            fun ε => ∑ a : Index,
              (∑ b : Index, (A ε (x ε t))⁻¹ a b * coordPartial b (fun u => G (ε, u)) (x ε t)) *
              coordPartial a (fun u => G (ε, u)) (x ε t) := funext fun ε => by
          dsimp only [Eik]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [eEik, t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ =>
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAix_eps a b).fun_mul (hGpdx_eps b)).fun_mul (hGpdx_eps a)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1)
          (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGpdx_eps b))
          (hGpdx_eps a), ← hvel_inv a]
      have h2 : jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
          ∑ a : Index, jetTrunc (N + 1) (fun ε => deriv (x ε) t a) *
            jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε t) a b * deriv (x ε) t b) := by
        have eM : (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
            fun ε => ∑ a : Index, deriv (x ε) t a *
              ∑ b : Index, A ε (x ε t) a b * deriv (x ε) t b := funext fun ε => by
          simp [metricPair, dotProduct, Matrix.mulVec]
        rw [eM, t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ =>
          (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAx_eps a b).fun_mul (hxd_eps b))]
        exact Finset.sum_congr rfl fun a _ =>
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hxd_eps a)
            (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps a b).fun_mul (hxd_eps b))
      rw [h1, h2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hvel_s t ht a]
    exact hEik_eq.symm.trans hEik_x
  refine ⟨hNull, ?_⟩
  have hEik_pd : ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
        coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
      jetTrunc (N + 1) (fun ε => (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) := by
    intro c
    let Ec : ℂ × MPt → ℂ := fun p => fderiv ℂ Eik p ((0 : ℂ), Pi.single c 1)
    have hEcA : AnalyticAt ℂ Ec (0, x 0 t) := by
      let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single c (1 : ℂ) : MPt))
      exact AnalyticAt.comp (g := ev) (f := fderiv ℂ Eik) (ev.analyticAt (fderiv ℂ Eik (0, x 0 t)))
        hEikA.fderiv
    have hEc0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Ec (ε, y)) = 0 :=
      t55_hJC.2.1.2.2.2.2.2.2.1 (N + 1) Eik (x 0 t) hEikA hEik0 (Pi.single c 1)
    have hEc_x : jetTrunc (N + 1) (fun ε => Ec (ε, x ε t)) = 0 :=
      t55_hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) Ec (fun ε => x ε t) hEcA hx_eps hEc0
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ u in 𝓝 (x ε t), (A ε u).det ≠ 0 := by
      have hdet_joint : ∀ᶠ p : ℂ × MPt in 𝓝 (0, x 0 t), (A p.1 p.2).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => A p.1 p.2)
          (hAA (x 0 t) hx0_in)).continuousAt.eventually_ne (hAdet (x 0 t) hx0_in)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hdet_joint
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ((ε, x ε t) : ℂ × MPt) ∈ ball (0, x 0 t) δ :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (isOpen_ball.mem_nhds (mem_ball_self hδ))
      exact hev.mono fun ε hε => by
        have hopen : IsOpen {u : MPt | ((ε, u) : ℂ × MPt) ∈ ball (0, x 0 t) δ} :=
          isOpen_ball.preimage (continuous_const.prodMk continuous_id)
        exact Filter.eventually_of_mem (hopen.mem_nhds hε) fun u hu => hball hu
    have hreg_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ Eik (ε, x ε t) ∧
        AnalyticAt ℂ (fun u => G (ε, u)) (x ε t) ∧
        (∀ p q, AnalyticAt ℂ (fun u => A ε u p q) (x ε t)) ∧
        (∀ p q, AnalyticAt ℂ (fun u => (A ε u)⁻¹ p q) (x ε t)) := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ Eik (ε, x ε t) :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually hEikA.eventually_analyticAt
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ G (ε, x ε t) :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hGA (x 0 t) hx0_in).eventually_analyticAt
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q, AnalyticAt ℂ (fun u : ℂ × MPt => A u.1 u.2 p q) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hAA (x 0 t) hx0_in p q).eventually_analyticAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q, AnalyticAt ℂ (fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hAinvA (x 0 t) hx0_in p q).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with ε h1ε h2ε h3ε h4ε
      exact ⟨h1ε,
        AnalyticAt.comp (g := G) (f := fun u : MPt => (ε, u)) h2ε (analyticAt_const.prod analyticAt_id),
        fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => A u.1 u.2 p q) (f := fun u : MPt => (ε, u))
          (h3ε p q) (analyticAt_const.prod analyticAt_id),
        fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (f := fun u : MPt => (ε, u))
          (h4ε p q) (analyticAt_const.prod analyticAt_id)⟩
    let W := fun ε a => ∑ b : Index, (A ε (x ε t))⁻¹ a b * coordPartial b (fun u => G (ε, u)) (x ε t)
    have hEc_ev : (fun ε => Ec (ε, x ε t)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -(∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) +
          2 * ∑ a : Index, W ε a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
      filter_upwards [hdet_ev, hreg_ev] with ε hdetε hregε
      obtain ⟨hEε, hGε, hAε, hAiε⟩ := hregε
      have hcomp := hEε.differentiableAt.hasFDerivAt.comp (x ε t)
        ((hasFDerivAt_const (𝕜 := ℂ) ε (x ε t)).prodMk (hasFDerivAt_id (x ε t)))
      have hfd_eq : fderiv ℂ (fun u => Eik (ε, u)) (x ε t) = _ := hcomp.fderiv
      have hcd : DifferentiableAt ℂ (fun u => Eik (ε, u)) (x ε t) := hcomp.differentiableAt
      have hEc_eq : Ec (ε, x ε t) = coordPartial c (fun u => Eik (ε, u)) (x ε t) := by
        rw [t55_coordPartial_eq_fderiv hcd c, hfd_eq]; rfl
      rw [hEc_eq]
      have hGpdε : ∀ a : Index, AnalyticAt ℂ (coordPartial a (fun u => G (ε, u))) (x ε t) :=
        fun a => t55_analyticAt_coordPartial hGε a
      have hprod_diff : ∀ a b : Index, DifferentiableAt ℂ
          (fun u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u) (x ε t) :=
        fun a b => (hAiε a b).differentiableAt.mul (hGpdε a).differentiableAt
      have hterm_diff : ∀ a b : Index, DifferentiableAt ℂ
          (fun u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
            coordPartial b (fun v => G (ε, v)) u) (x ε t) :=
        fun a b => (hprod_diff a b).mul (hGpdε b).differentiableAt
      have hsum_diff : ∀ a ∈ (Finset.univ : Finset Index), DifferentiableAt ℂ
          (fun u => ∑ b : Index, (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
            coordPartial b (fun v => G (ε, v)) u) (x ε t) :=
        fun a _ => DifferentiableAt.fun_sum fun b _ => hterm_diff a b
      dsimp only [Eik]
      rw [t55_coordPartial_sum Finset.univ
        (fun a u => ∑ b : Index, (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
          coordPartial b (fun v => G (ε, v)) u) c hsum_diff]
      have hinner : ∀ a : Index,
          coordPartial c (fun u => ∑ b : Index, (A ε u)⁻¹ a b *
            coordPartial a (fun v => G (ε, v)) u * coordPartial b (fun v => G (ε, v)) u) (x ε t) =
          ∑ b : Index,
            (coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) *
              coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t) +
            (A ε (x ε t))⁻¹ a b *
              coordPartial c (coordPartial a (fun v => G (ε, v))) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t) +
            (A ε (x ε t))⁻¹ a b *
              coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial c (coordPartial b (fun v => G (ε, v))) (x ε t)) := fun a => by
        rw [t55_coordPartial_sum Finset.univ
          (fun b u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
            coordPartial b (fun v => G (ε, v)) u) c fun b _ => hterm_diff a b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [t55_coordPartial_mul c (hprod_diff a b) (hGpdε b).differentiableAt,
          t55_coordPartial_mul c (hAiε a b).differentiableAt (hGpdε a).differentiableAt]
        ring
      simp_rw [hinner, Finset.sum_add_distrib]
      have hterm1 : (∑ a : Index, ∑ b : Index,
            coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) *
              coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t)) =
          -(∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) := by
        have hmi : ∀ a b : Index, coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) =
            -∑ p : Index, ∑ q : Index, (A ε (x ε t))⁻¹ a p *
              metricFirst (A ε) (x ε t) c p q * (A ε (x ε t))⁻¹ q b := fun a b =>
          t55_coordPartial_matInv (A ε) (x ε t) c a b
            (fun r s => (hAε r s).differentiableAt) (fun r s => (hAiε r s).differentiableAt) hdetε
        simp_rw [hmi, neg_mul, Finset.sum_neg_distrib]
        congr 1
        dsimp only [W]
        calc ∑ a : Index, ∑ b : Index,
              (∑ p : Index, ∑ q : Index, (A ε (x ε t))⁻¹ a p *
                metricFirst (A ε) (x ε t) c p q * (A ε (x ε t))⁻¹ q b) *
                coordPartial a (fun v => G (ε, v)) (x ε t) *
                coordPartial b (fun v => G (ε, v)) (x ε t)
            = ∑ a : Index, ∑ b : Index, ∑ p : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [hAinv_sym ε (x ε t) a p]; ring
          _ = ∑ p : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                (∑ a : Index, (A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                (∑ b : Index, (A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
      have hterm2 : (∑ a : Index, ∑ b : Index, (A ε (x ε t))⁻¹ a b *
            coordPartial c (coordPartial a (fun v => G (ε, v))) (x ε t) *
            coordPartial b (fun v => G (ε, v)) (x ε t)) =
          ∑ a : Index, W ε a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [W]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [t55_coordPartial_comm hGε c a]; ring
      have hterm3 : (∑ a : Index, ∑ b : Index, (A ε (x ε t))⁻¹ a b *
            coordPartial a (fun v => G (ε, v)) (x ε t) *
            coordPartial c (coordPartial b (fun v => G (ε, v))) (x ε t)) =
          ∑ b : Index, W ε b *
            coordPartial b (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [W]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hAinv_sym ε (x ε t) a b, t55_coordPartial_comm hGε c b]
      rw [hterm1, hterm2, hterm3]; ring
    have hWA : ∀ a : Index, AnalyticAt ℂ (fun ε => W ε a) 0 := fun a =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGpdx_eps b)
    have hmfA : ∀ p q : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) c p q) 0 :=
      fun p q => AnalyticAt.comp
        (g := fun u : ℂ × MPt => coordPartial c (fun v => A u.1 v p q) u.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hAA (x 0 t) hx0_in p q) c)
        (analyticAt_id.prod hxp_eps)
    have hG2A : ∀ a : Index, AnalyticAt ℂ
        (fun ε => coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) 0 :=
      fun a => AnalyticAt.comp
        (g := fun u : ℂ × MPt => coordPartial a (fun v => coordPartial c (fun w => G (u.1, w)) v) u.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hGpdA (x 0 t) hx0_in c) a)
        (analyticAt_id.prod hxp_eps)
    rw [t55_hJC.1.2.1 (N + 1) hEc_ev] at hEc_x
    have hS1A : AnalyticAt ℂ (fun ε => ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q)
    have hS2A : AnalyticAt ℂ (fun ε => ∑ a : Index, W ε a *
        coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun a _ => (hWA a).fun_mul (hG2A a)
    rw [t55_hJC.1.2.2.2.2.2.1 (N + 1) hS1A.fun_neg (analyticAt_const.fun_mul hS2A),
      t55_hJC.1.2.2.2.2.2.2.2.1 (N + 1) hS1A,
      t55_hJC.1.2.2.2.2.2.2.1 (N + 1) analyticAt_const hS2A, t55_hJC.1.2.2.1] at hEc_x
    have hW_eq : ∀ a : Index, jetTrunc (N + 1) (fun ε => W ε a) =
        jetTrunc (N + 1) (fun ε => deriv (x ε) t a) := fun a => (hvel_inv a).symm
    have hS1_eq : jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) =
        jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) := by
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q),
          t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q),
          t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1) ((hmfA p q).fun_mul (hWA p)) (hWA q),
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hmfA p q) (hWA p),
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) ((hmfA p q).fun_mul (hxd_eps p)) (hxd_eps q),
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hmfA p q) (hxd_eps p), hW_eq p, hW_eq q]
    have hS2_eq : jetTrunc (N + 1) (fun ε => ∑ a : Index, W ε a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
        jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) := by
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ => (hWA a).fun_mul (hG2A a),
          t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ => (hxd_eps a).fun_mul (hG2A a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hWA a) (hG2A a),
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hxd_eps a) (hG2A a), hW_eq a]
    rw [hS1_eq, hS2_eq] at hEc_x
    have h2eq : algebraMap ℂ (JetAlgebra (N + 1)) 2 *
          jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
        jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) :=
      eq_of_sub_eq_zero (by linear_combination hEc_x)
    have hhalf := congrArg (fun u => algebraMap ℂ (JetAlgebra (N + 1)) (1 / 2 : ℂ) * u) h2eq
    have h12 : algebraMap ℂ (JetAlgebra (N + 1)) (1 / 2 : ℂ) *
        algebraMap ℂ (JetAlgebra (N + 1)) 2 = 1 := by
      rw [← map_mul]; norm_num
    rw [← mul_assoc, h12, one_mul] at hhalf
    rw [hhalf, t55_hJC.1.2.2.2.2.2.2.1 (N + 1) analyticAt_const
      (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)),
      t55_hJC.1.2.2.1]
  have hlow_eq : ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
        ∑ a : Index, ∑ b : Index,
          lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b) = 0 := by
    intro c
    let FL : ℂ × ℂ → ℂ := fun v => ∑ b : Index, A v.1 (x v.1 v.2) c b * deriv (x v.1) v.2 b
    let FR : ℂ × ℂ → ℂ := fun v => coordPartial c (fun u => G (v.1, u)) (x v.1 v.2)
    have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (0, t) :=
      AnalyticAt.pi fun a => hxA t ht a
    have hFLA : AnalyticAt ℂ FL (0, t) :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 c b)
          (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hAA (x 0 t) hx0_in c b)
          (analyticAt_fst.prod hxp2)).fun_mul (hxdA t ht b)
    have hFRA : AnalyticAt ℂ FR (0, t) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial c (fun u => G (p.1, u)) p.2)
        (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hGpdA (x 0 t) hx0_in c)
        (analyticAt_fst.prod hxp2)
    have hder := t55_hJC.2.1.2.2.2.1 (N + 1) hFLA hFRA
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => hvel_s s hs c)
    have hEv_eps : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) ∧
        (∀ b, AnalyticAt ℂ (fun u => A ε u c b) (x ε t)) ∧
        AnalyticAt ℂ (x ε) t ∧
        (∀ b, AnalyticAt ℂ (fun s => deriv (x ε) s b) t) := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun p : ℂ × MPt =>
          coordPartial c (fun v => G (p.1, v)) p.2) (ε, x ε t) :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hGpdA (x 0 t) hx0_in c).eventually_analyticAt
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b,
          AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 c b) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro b
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hAA (x 0 t) hx0_in c b).eventually_analyticAt
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (ε, t) :=
        (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          hxp2.eventually_analyticAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b,
          AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 b) (ε, t) := by
        rw [Filter.eventually_all]; intro b
        exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hxdA t ht b).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with ε h1ε h2ε h3ε h4ε
      exact ⟨AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial c (fun v => G (p.1, v)) p.2)
          (f := fun u : MPt => (ε, u)) h1ε (analyticAt_const.prod analyticAt_id),
        fun b => AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 c b)
          (f := fun u : MPt => (ε, u)) (h2ε b) (analyticAt_const.prod analyticAt_id),
        AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2) (f := fun s : ℂ => (ε, s)) h3ε
          (analyticAt_const.prod analyticAt_id),
        fun b => AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (x v.1) v.2 b)
          (f := fun s : ℂ => (ε, s)) (h4ε b) (analyticAt_const.prod analyticAt_id)⟩
    have hL_ev : (fun ε => deriv (fun s => FL (ε, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b := by
      refine hEv_eps.mono fun ε hε => ?_
      obtain ⟨_, hAε, hxε, hxdε⟩ := hε
      have hd_sum : HasDerivAt (fun s => FL (ε, s))
          (∑ b : Index, ((∑ a : Index, metricFirst (A ε) (x ε t) a c b * deriv (x ε) t a) *
              deriv (x ε) t b +
            A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t)) t := by
        refine HasDerivAt.fun_sum fun b _ => ?_
        exact (t55_chain_deriv_ray (hAε b).differentiableAt hxε.differentiableAt).mul
          (hxdε b).differentiableAt.hasDerivAt
      change deriv (fun s => FL (ε, s)) t = _
      rw [hd_sum.deriv, Finset.sum_add_distrib, add_comm]
      congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hR_ev : (fun ε => deriv (fun s => FR (ε, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, deriv (x ε) t a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
      refine hEv_eps.mono fun ε hε => ?_
      obtain ⟨hGcε, _, hxε, _⟩ := hε
      have hd_r : deriv (fun s => FR (ε, s)) t =
          ∑ a : Index, coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) *
            deriv (x ε) t a :=
        (t55_chain_deriv_ray hGcε.differentiableAt hxε.differentiableAt).deriv
      change deriv (fun s => FR (ε, s)) t = _
      rw [hd_r]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [t55_hJC.1.2.1 (N + 1) hL_ev, t55_hJC.1.2.1 (N + 1) hR_ev, hEik_pd c] at hder
    have hmf_all : ∀ p q r : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) p q r) 0 :=
      fun p q r => AnalyticAt.comp
        (g := fun u : ℂ × MPt => coordPartial p (fun v => A u.1 v q r) u.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hAA (x 0 t) hx0_in q r) p)
        (analyticAt_id.prod hxp_eps)
    have hLA : AnalyticAt ℂ (fun ε => ∑ b : Index, A ε (x ε t) c b *
        deriv (fun s => deriv (x ε) s b) t +
        ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
          deriv (x ε) t a * deriv (x ε) t b) 0 :=
      (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxddA b)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            ((hmf_all a c b).fun_mul (hxd_eps a)).fun_mul (hxd_eps b))
    have hRA : AnalyticAt ℂ (fun ε => (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) 0 :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          ((hmf_all c p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q))
    have hsub0 : jetTrunc (N + 1) (fun ε =>
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b) -
        (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) = 0 := by
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hLA hRA, hder, sub_self]
    have hsym_eq : (fun ε =>
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b) -
        (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) =
        fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b := funext fun ε => by
      have hswap : (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b) =
          (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            (metricFirst (A ε) (x ε t) a b c + metricFirst (A ε) (x ε t) b a c) *
              deriv (x ε) t a * deriv (x ε) t b := by
        have h1 : ∀ a b : Index, metricFirst (A ε) (x ε t) a c b = metricFirst (A ε) (x ε t) a b c :=
          fun a b => by
            show coordPartial a (fun u => A ε u c b) (x ε t) = coordPartial a (fun u => A ε u b c) (x ε t)
            congr 1; funext u; exact hAsym ε u c b
        simp_rw [h1]
        have h2 : (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) b a c *
              deriv (x ε) t a * deriv (x ε) t b) =
            ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a b c *
              deriv (x ε) t a * deriv (x ε) t b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hex : (∑ a : Index, ∑ b : Index,
            (metricFirst (A ε) (x ε t) a b c + metricFirst (A ε) (x ε t) b a c) *
              deriv (x ε) t a * deriv (x ε) t b) =
            (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a b c *
              deriv (x ε) t a * deriv (x ε) t b) +
            (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) b a c *
              deriv (x ε) t a * deriv (x ε) t b) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        rw [hex, h2]; ring
      rw [hswap]
      have hsub_s : (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            (metricFirst (A ε) (x ε t) a b c + metricFirst (A ε) (x ε t) b a c) *
              deriv (x ε) t a * deriv (x ε) t b -
          (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            metricFirst (A ε) (x ε t) c a b * deriv (x ε) t a * deriv (x ε) t b =
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold lowerConnection; ring
      linear_combination hsub_s
    rwa [hsym_eq] at hsub0
  intro m
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t)) hAx_eps).continuousAt.eventually_ne
      (hAdet (x 0 t) hx0_in)
  have hmf_all : ∀ p q r : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) p q r) 0 :=
    fun p q r => AnalyticAt.comp
      (g := fun u : ℂ × MPt => coordPartial p (fun v => A u.1 v q r) u.2)
      (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hAA (x 0 t) hx0_in q r) p)
      (analyticAt_id.prod hxp_eps)
  have hlowA : ∀ c : Index, AnalyticAt ℂ (fun ε =>
      ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
      ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
        deriv (x ε) t a * deriv (x ε) t b) 0 := fun c =>
    (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxddA b)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          ((((hmf_all a b c).fun_add (hmf_all b a c)).fun_sub (hmf_all c a b)).div_const.fun_mul
            (hxd_eps a)).fun_mul (hxd_eps b))
  have hcongr : (fun ε => deriv (fun s => deriv (x ε) s m) t +
        ∑ a : Index, ∑ b : Index,
          connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) a b m *
            deriv (x ε) t a * deriv (x ε) t b) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ m c *
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b) := by
    refine hdet_ev.mono fun ε hε => ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc deriv (fun s => deriv (x ε) s m) t
          = ∑ b : Index, (if m = b then (1 : ℂ) else 0) * deriv (fun s => deriv (x ε) s b) t := by
              simp
        _ = ∑ b : Index, (∑ c : Index, (A ε (x ε t))⁻¹ m c * A ε (x ε t) c b) *
              deriv (fun s => deriv (x ε) s b) t := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hm : (∑ c : Index, (A ε (x ε t))⁻¹ m c * A ε (x ε t) c b) =
                  ((A ε (x ε t))⁻¹ * A ε (x ε t)) m b := rfl
              rw [hm, Matrix.nonsing_inv_mul (A ε (x ε t)) (isUnit_iff_ne_zero.2 hε),
                Matrix.one_apply]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    · simp_rw [connection, Matrix.mulVec, dotProduct, ordinaryMetricInverse, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [t55_hJC.1.2.1 (N + 1) hcongr,
    t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun c _ => (hAix_eps m c).fun_mul (hlowA c)]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps m c) (hlowA c), hlow_eq c, mul_zero]

/-! ## Section 4: Inhomogeneous optical ODE mod `ε^(N + 2)` via `T_5_4_normal_tractor_prolongation_v1` (4) -/

private theorem t55_density_inhom_optical_ode
    [TrialRayHyp T_5_4_normal_tractor_prolongation_v1] [TrialRayHyp T_5_ft14_step_jet_calculus_v1]
    {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    let x := fun ε s => R.lift.rayPoint ε i z s
    jetTrunc (N + 1) (fun ε =>
        deriv (deriv (sourceRayDensity R.lift ε i z)) t +
          ft14LightStageOptPot R.lift ε i z t * sourceRayDensity R.lift ε i z t) =
      jetTrunc (N + 1) (fun ε =>
        sourceRayDensity R.lift ε i z t * ∑ b : Index, ∑ c : Index,
          generationTraceFreeSchouten (R.lift.rawMetric ε) (x ε t) b c *
            deriv (x ε) t b * deriv (x ε) t c) := by
  intro x
  let A := R.lift.auxMetric
  let g := R.lift.rawMetric
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  have hx0_in : x 0 t ∈ ball (0 : MPt) r_pt :=
    (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).2
  have hd_an : ∀ y ∈ ball (0 : MPt) r_pt, AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, y) :=
    fun y hy => (hDen y hy).1
  have hd0 : ∀ y ∈ ball (0 : MPt) r_pt, d 0 y ≠ 0 := fun y hy => (hDen y hy).2.1
  have hA_an : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, y) := fun y hy a b =>
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) a b
  have hAdet : (A 0 (x 0 t)).det ≠ 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 (x 0 t) (by rw [hCan.1]; exact hx0_in)).1
  have hAsym : ∀ ε y a b, A ε y a b = A ε y b a := fun ε y a b => by
    dsimp only [A]; rw [hCan.2.2.2.2.2.1]; exact t55_hJC.2.2.1 _ ε y a b
  have hg_rescaled : ∀ ε, g ε = normalRescaledMetric (A ε) (fun y => (d ε y)⁻¹) := fun ε => by
    funext y
    dsimp only [g, A]
    rw [hCan.2.2.2.2.2.1, hCan.2.2.2.2.2.2.1]
    simp only [ft5RawOfAux, normalRescaledMetric, inv_pow]
  have hxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, s) := fun s hs a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
  have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (0, t) := AnalyticAt.pi fun a => hxA t ht a
  have hx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε t a) 0 := fun a => t55_slice_eps (hxA t ht a)
  have hxp_eps : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi hx_eps
  have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, t) := fun a => by
    have h1 := t55_hJC.2.1.2.1 (hxA t ht a)
    refine h1.congr ?_
    have hev_all : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, t), ∀ b : Index,
        AnalyticAt ℂ (fun u : ℂ => x v.1 u b) v.2 := by
      rw [Filter.eventually_all]; intro b
      exact (hxA t ht b).eventually_analyticAt.mono fun v hv =>
        AnalyticAt.comp (g := fun w : ℂ × ℂ => x w.1 w.2 b) (f := fun u : ℂ => (v.1, u)) hv
          (analyticAt_const.prod analyticAt_id)
    exact hev_all.mono fun v hv => by
      have hpi : HasDerivAt (x v.1) (fun b => deriv (fun u => x v.1 u b) v.2) v.2 :=
        t55_hJC.2.1.1 fun b => (hv b).differentiableAt.hasDerivAt
      exact (congrFun hpi.deriv a).symm
  have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (x ε) t a) 0 := fun a =>
    t55_slice_eps (hxdA a)
  have hxdd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (fun s => deriv (x ε) s a) t) 0 :=
    fun a => t55_slice_eps (t55_hJC.2.1.2.1 (hxdA a))
  have hσ_eps : AnalyticAt ℂ (fun ε => d ε (x ε t)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2) (f := fun ε => (ε, x ε t))
      (hd_an (x 0 t) hx0_in) (analyticAt_id.prod hxp_eps)
  have hdpd_eps : ∀ m : Index, AnalyticAt ℂ (fun ε => coordPartial m (d ε) (x ε t)) 0 := fun m =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial m (d p.1) p.2) (f := fun ε => (ε, x ε t))
      (analyticAt_coordinatePartial (hd_an (x 0 t) hx0_in) m) (analyticAt_id.prod hxp_eps)
  have hd2_eps : ∀ b c : Index,
      AnalyticAt ℂ (fun ε => coordPartial b (coordPartial c (d ε)) (x ε t)) 0 := fun b c =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial b (coordPartial c (d p.1)) p.2)
      (f := fun ε => (ε, x ε t))
      (analyticAt_coordinatePartial (analyticAt_coordinatePartial (hd_an (x 0 t) hx0_in) c) b)
      (analyticAt_id.prod hxp_eps)
  have hconnA_eps : ∀ b c m : Index,
      AnalyticAt ℂ (fun ε => connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m) 0 :=
    fun b c m => AnalyticAt.comp
      (g := fun p : ℂ × MPt => connection (A p.1) (ordinaryMetricInverse (A p.1)) p.2 b c m)
      (f := fun ε => (ε, x ε t))
      (GenericAnalyticGeodesic.analyticAt_connection_joint A (hA_an (x 0 t) hx0_in) hAdet b c m)
      (analyticAt_id.prod hxp_eps)
  -- Nullity and geodesic equation for `A` mod `ε^(N + 2)`
  obtain ⟨hNull, hGeod⟩ := t55_eikonal_ray_null_geodesic C d B R hGraph hCan hz ht
  -- Chain rule: `σ''(ε, t) ≡ ∑ b c, normalHessian (A ε) (d ε) (x ε t) b c * x' b * x' c (mod ε^(N + 2))`
  have hσdd_ev : (fun ε => deriv (deriv (sourceRayDensity R.lift ε i z)) t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (∑ b : Index, ∑ c : Index, coordPartial b (coordPartial c (d ε)) (x ε t) *
          deriv (x ε) t b * deriv (x ε) t c) +
        ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun v : ℂ × MPt => d v.1 v.2) (ε, x ε t) :=
      (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (hd_an (x 0 t) hx0_in).eventually_analyticAt
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (ε, t) :=
      (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        hxp2.eventually_analyticAt
    have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ m, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 m) (ε, t) := by
      rw [Filter.eventually_all]; intro m
      exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        (hxdA m).eventually_analyticAt
    filter_upwards [h1, h2, h3] with ε h1ε h2ε h3ε
    have hd_at : AnalyticAt ℂ (d ε) (x ε t) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt => d v.1 v.2) (f := fun u : MPt => (ε, u)) h1ε
        (analyticAt_const.prod analyticAt_id)
    have hx_at : AnalyticAt ℂ (x ε) t :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2) (f := fun s : ℂ => (ε, s)) h2ε
        (analyticAt_const.prod analyticAt_id)
    have hσ_ev : deriv (sourceRayDensity R.lift ε i z) =ᶠ[𝓝 t]
        fun s => ∑ m : Index, coordPartial m (d ε) (x ε s) * deriv (x ε) s m := by
      have h1s := hx_at.continuousAt.eventually hd_at.eventually_analyticAt
      have h2s := hx_at.eventually_analyticAt
      filter_upwards [h1s, h2s] with s h1s' h2s'
      have e : sourceRayDensity R.lift ε i z = fun u => d ε (x ε u) := funext fun u => by
        unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
      rw [e]
      exact (t55_chain_deriv_ray h1s'.differentiableAt h2s'.differentiableAt).deriv
    rw [hσ_ev.deriv_eq]
    have hterm : ∀ m : Index, HasDerivAt (fun s => coordPartial m (d ε) (x ε s) * deriv (x ε) s m)
        ((∑ b : Index, coordPartial b (coordPartial m (d ε)) (x ε t) * deriv (x ε) t b) *
            deriv (x ε) t m +
          coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) t := fun m => by
      have hdm : AnalyticAt ℂ (coordPartial m (d ε)) (x ε t) := t55_analyticAt_coordPartial hd_at m
      have hxm : AnalyticAt ℂ (fun s => deriv (x ε) s m) t :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (x v.1) v.2 m) (f := fun s => (ε, s))
          (h3ε m) (analyticAt_const.prod analyticAt_id)
      exact (t55_chain_deriv_ray hdm.differentiableAt hx_at.differentiableAt).mul
        hxm.differentiableAt.hasDerivAt
    rw [(HasDerivAt.fun_sum fun m _ => hterm m).deriv, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hσdd_hess : jetTrunc (N + 1) (fun ε => deriv (deriv (sourceRayDensity R.lift ε i z)) t) =
      jetTrunc (N + 1) (fun ε => ∑ b : Index, ∑ c : Index,
        normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) := by
    rw [t55_hJC.1.2.1 (N + 1) hσdd_ev]
    have hdiff_eq : (fun ε => ((∑ b : Index, ∑ c : Index,
          coordPartial b (coordPartial c (d ε)) (x ε t) * deriv (x ε) t b * deriv (x ε) t c) +
          ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) -
        ∑ b : Index, ∑ c : Index,
          normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) =
        fun ε => ∑ m : Index, coordPartial m (d ε) (x ε t) *
          (deriv (fun s => deriv (x ε) s m) t +
            ∑ b : Index, ∑ c : Index,
              connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                deriv (x ε) t b * deriv (x ε) t c) := funext fun ε => by
      simp only [normalHessian, sub_mul, Finset.sum_sub_distrib]
      have hswap : (∑ b : Index, ∑ c : Index,
            (∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
              coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) =
          ∑ m : Index, coordPartial m (d ε) (x ε t) *
            ∑ b : Index, ∑ c : Index,
              connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                deriv (x ε) t b * deriv (x ε) t c := by
        calc _ = ∑ b : Index, ∑ c : Index, ∑ m : Index,
                coordPartial m (d ε) (x ε t) *
                  (connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                    deriv (x ε) t b * deriv (x ε) t c) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ => by ring
          _ = _ := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hswap]; ring
    have hdiff_zero : jetTrunc (N + 1) (fun ε => ((∑ b : Index, ∑ c : Index,
          coordPartial b (coordPartial c (d ε)) (x ε t) * deriv (x ε) t b * deriv (x ε) t c) +
          ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) -
        ∑ b : Index, ∑ c : Index,
          normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) = 0 := by
      rw [hdiff_eq, t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun m _ =>
        (hdpd_eps m).fun_mul ((hxdd_eps m).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            Finset.analyticAt_fun_sum Finset.univ fun c _ =>
              ((hconnA_eps b c m).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)))]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hdpd_eps m) ((hxdd_eps m).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          Finset.analyticAt_fun_sum Finset.univ fun c _ =>
            ((hconnA_eps b c m).fun_mul (hxd_eps b)).fun_mul (hxd_eps c))),
        hGeod m, mul_zero]
    have hL_A : AnalyticAt ℂ (fun ε => (∑ b : Index, ∑ c : Index,
        coordPartial b (coordPartial c (d ε)) (x ε t) * deriv (x ε) t b * deriv (x ε) t c) +
        ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) 0 :=
      (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((hd2_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hdpd_eps m).fun_mul (hxdd_eps m))
    have hR_A : AnalyticAt ℂ (fun ε => ∑ b : Index, ∑ c : Index,
        normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          (((hd2_eps b c).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
            (hconnA_eps b c m).fun_mul (hdpd_eps m))).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)
    rw [t55_hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hL_A hR_A] at hdiff_zero
    exact sub_eq_zero.1 hdiff_zero
  -- Pointwise conformal Schouten identity via `T_5_4_normal_tractor_prolongation_v1` (4)
  let trCoeff : ℂ → ℂ := fun ε =>
    (WaveMetricGeometry.scalarCurvature (A ε) (ordinaryMetricInverse (A ε)) (x ε t) / 12) * d ε (x ε t) +
      (normalLaplacian (A ε) (d ε) (x ε t) + normalSchoutenTrace (A ε) (x ε t) * d ε (x ε t)) / 4
  have hConf_ev : (fun ε =>
        sourceRayDensity R.lift ε i z t * ∑ b : Index, ∑ c : Index,
          generationTraceFreeSchouten (g ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) =ᶠ[𝓝 (0 : ℂ)]
      fun ε =>
        (∑ b : Index, ∑ c : Index,
          normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) +
        ft14LightStageOptPot R.lift ε i z t * sourceRayDensity R.lift ε i z t -
        trCoeff ε * metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) := by
    have hA_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (ε, x ε t) := by
      rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
      exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (hA_an (x 0 t) hx0_in a b).eventually_analyticAt
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t))
        (fun a b => AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 a b)
          (f := fun ε => (ε, x ε t)) (hA_an (x 0 t) hx0_in a b)
          (analyticAt_id.prod hxp_eps))).continuousAt.eventually_ne hAdet
    have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (ε, x ε t) ∧ d ε (x ε t) ≠ 0 :=
      ((continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (hd_an (x 0 t) hx0_in).eventually_analyticAt).and
        (hσ_eps.continuousAt.eventually_ne (hd0 (x 0 t) hx0_in))
    filter_upwards [hA_ev, hdet_ev, hd_ev] with ε hAε hdetε ⟨hdεA, hdε0⟩
    have hA_loc : ∀ a b : Index, AnalyticAt ℂ (fun u => A ε u a b) (x ε t) := fun a b =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 a b) (f := fun u : MPt => (ε, u))
        (hAε a b) (analyticAt_const.prod analyticAt_id)
    have hd_loc : AnalyticAt ℂ (d ε) (x ε t) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2) (f := fun u : MPt => (ε, u))
        hdεA (analyticAt_const.prod analyticAt_id)
    have hsym_loc : ∀ᶠ u in 𝓝 (x ε t), ∀ a b : Index, A ε u a b = A ε u b a :=
      Filter.Eventually.of_forall fun u a b => hAsym ε u a b
    have hconf_bc : ∀ b c : Index,
        d ε (x ε t) * generationTraceFreeSchouten (g ε) (x ε t) b c =
          normalTraceFreeHessianSchouten (A ε) (d ε) (x ε t) b c := fun b c => by
      rw [hg_rescaled ε, t55_hProlong.2.2.2.1 (A ε) (d ε) (x ε t) hA_loc hdetε hsym_loc hd_loc hdε0 b c,
        ← mul_assoc, mul_inv_cancel₀ hdε0, one_mul]
    have hσ_eq : sourceRayDensity R.lift ε i z t = d ε (x ε t) := by
      unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
    rw [hσ_eq]
    have hLHS : d ε (x ε t) * ∑ b : Index, ∑ c : Index,
          generationTraceFreeSchouten (g ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c =
        ∑ b : Index, ∑ c : Index,
          normalTraceFreeHessianSchouten (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hconf_bc b c]; ring
    rw [hLHS]
    have hMP : metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) =
        ∑ b : Index, ∑ c : Index, A ε (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c := by
      simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hMP]
    unfold ft14LightStageOptPot
    change ∑ b : Index, ∑ c : Index,
        normalTraceFreeHessianSchouten (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c =
      (∑ b : Index, ∑ c : Index,
        normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) +
      (1 / 2 : ℂ) * (∑ b : Index, ∑ c : Index,
        generationRicci (A ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) * d ε (x ε t) -
      trCoeff ε * ∑ b : Index, ∑ c : Index, A ε (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c
    have hsplit : ∀ b c : Index,
        normalTraceFreeHessianSchouten (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c =
        normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c +
        ((1 / 2 : ℂ) * (generationRicci (A ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) * d ε (x ε t)) -
        trCoeff ε * (A ε (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) := fun b c => by
      simp only [normalTraceFreeHessianSchouten, normalSchouten, WaveMetricGeometry.schouten,
        generationRicci, trCoeff, Matrix.of_apply]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [← Finset.mul_sum]
  -- Analyticity of the three terms on the RHS of `hConf_ev`
  have hHessA : AnalyticAt ℂ (fun ε => ∑ b : Index, ∑ c : Index,
      normalHessian (A ε) (d ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        (((hd2_eps b c).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hconnA_eps b c m).fun_mul (hdpd_eps m))).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)
  have hRicA_J : ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (A p.1) p.2 b c) (0, x 0 t) := fun b c =>
    t55_ricci_joint_analyticAt A (x 0 t) (hA_an (x 0 t) hx0_in) hAdet b c
  have hσ1A : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z t) 0 := by
    have e : (fun ε => sourceRayDensity R.lift ε i z t) = fun ε => d ε (x ε t) := funext fun ε => by
      unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
    rw [e]; exact hσ_eps
  have hpot_A : AnalyticAt ℂ (fun ε =>
      ft14LightStageOptPot R.lift ε i z t * sourceRayDensity R.lift ε i z t) 0 := by
    have hp : AnalyticAt ℂ (fun ε => ft14LightStageOptPot R.lift ε i z t) 0 := by
      unfold ft14LightStageOptPot
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (A p.1) p.2 b c)
            (f := fun ε => (ε, x ε t)) (hRicA_J b c)
            (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b)).fun_mul (hxd_eps c))
    exact hp.fun_mul hσ1A
  have htrCoeffA : AnalyticAt ℂ trCoeff 0 := by
    have hsc := AnalyticAt.comp
      (g := fun p : ℂ × MPt => WaveMetricGeometry.scalarCurvature (A p.1) (ordinaryMetricInverse (A p.1)) p.2)
      (f := fun ε => (ε, x ε t))
      (t55_scalarCurvature_joint_analyticAt A (x 0 t) (hA_an (x 0 t) hx0_in) hAdet)
      (analyticAt_id.prod hxp_eps)
    have hlap := AnalyticAt.comp
      (g := fun p : ℂ × MPt => normalLaplacian (A p.1) (d p.1) p.2)
      (f := fun ε => (ε, x ε t))
      (t55_normalLaplacian_joint_analyticAt A d (x 0 t) (hA_an (x 0 t) hx0_in) hAdet (hd_an (x 0 t) hx0_in))
      (analyticAt_id.prod hxp_eps)
    have hnst := AnalyticAt.comp
      (g := fun p : ℂ × MPt => normalSchoutenTrace (A p.1) p.2)
      (f := fun ε => (ε, x ε t))
      (t55_normalSchoutenTrace_joint_analyticAt A (x 0 t) (hA_an (x 0 t) hx0_in) hAdet)
      (analyticAt_id.prod hxp_eps)
    exact (hsc.div_const.fun_mul hσ_eps).fun_add ((hlap.fun_add (hnst.fun_mul hσ_eps)).div_const)
  have hMPA : AnalyticAt ℂ (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 := by
    have eM : (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
        fun ε => ∑ a : Index, deriv (x ε) t a * ∑ b : Index,
          A ε (x ε t) a b * deriv (x ε) t b := funext fun ε => by
      simp [metricPair, dotProduct, Matrix.mulVec]
    rw [eM]
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 a b) (f := fun ε => (ε, x ε t))
          (hA_an (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b))
  have hσdd_A : AnalyticAt ℂ (fun ε => deriv (deriv (sourceRayDensity R.lift ε i z)) t) 0 := by
    have hσ2 : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, t) := by
      have e : (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) =
          fun v => d v.1 (x v.1 v.2) := funext fun v => by unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
      rw [e]
      exact AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hd_an (x 0 t) hx0_in)
        (analyticAt_fst.prod hxp2)
    exact t55_slice_eps (t55_hJC.2.1.2.1 (t55_hJC.2.1.2.1 hσ2))
  rw [t55_hJC.1.2.2.2.2.2.1 (N + 1) hσdd_A hpot_A, hσdd_hess,
    t55_hJC.1.2.1 (N + 1) hConf_ev,
    t55_hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (hHessA.fun_add hpot_A) (htrCoeffA.fun_mul hMPA),
    t55_hJC.1.2.2.2.2.2.1 (N + 1) hHessA hpot_A,
    t55_hJC.1.2.2.2.2.2.2.1 (N + 1) htrCoeffA hMPA, hNull, mul_zero, sub_zero]

/-! ## Section 5: Discrepancy `(w, dw)` vanishing through order `N` and integral formula at order `N + 1` -/

private theorem t55_flat_ray_deriv
    [TrialRayHyp T_5_ft14_step_jet_calculus_v1]
    {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {s : ℂ} (hs : s ∈ ball (0 : ℂ) ρ₀) :
    deriv (R.lift.rayPoint 0 i z) s = ft2RayDir i z := by
  have hev : R.lift.rayPoint 0 i z =ᶠ[𝓝 s] ft2RayPoint i z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hs) fun u hu =>
      (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hu).1
  rw [hev.deriv_eq]
  have hd : HasDerivAt (ft2RayPoint i z) (ft2RayDir i z) s :=
    t55_hJC.2.1.1 fun a => by
      have h := ((hasDerivAt_id s).mul_const (ft2RayDir i z a)).const_add (ft2RayBase i z a)
      simpa only [ft2RayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using h
  exact hd.deriv

private theorem t55_fundamental_discrepancy_order_succ
    [TrialRayHyp T_5_4_normal_tractor_prolongation_v1]
    [TrialRayHyp T_5_ft14_step_jet_calculus_v1]
    [TrialRayHyp T_6_2_jet_vanishing_factor]
    {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (hP_ball : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) :
    let σ := fun ε s => sourceRayDensity R.lift ε i z s
    let F := fun ε s => R.lift.fundamental ε i s z
    let w : ℂ × ℂ → ℂ := fun v =>
      σ v.1 v.2 - ((F v.1 v.2).mulVec (finiteSourceState R.lift v.1 i z)) 0
    let dw : ℂ × ℂ → ℂ := fun v =>
      deriv (σ v.1) v.2 - ((F v.1 v.2).mulVec (finiteSourceState R.lift v.1 i z)) 1
    let v₀ : MPt := ft2RayDir i z
    let Q_i : ℂ → ℂ := fun s =>
      d 0 (ft2RayPoint i z s) *
        ∑ b : Index, ∑ c : Index,
          ampTaylorCoeff
            (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) (ft2RayPoint i z s) b c)
            (N + 1) * v₀ b * v₀ c
    (∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ w (0, s) ∧ AnalyticAt ℂ dw (0, s)) ∧
    (∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc N (fun ε => w (ε, s)) = 0 ∧
      jetTrunc N (fun ε => dw (ε, s)) = 0) ∧
    ∀ τ₀ ∈ ball (0 : ℂ) ρ₀,
      ampTaylorCoeff (fun ε => w (ε, τ₀)) (N + 1) =
        ∫ u in (0 : ℝ)..1, (1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀) ∧
      ampTaylorCoeff (fun ε => dw (ε, τ₀)) (N + 1) =
        ∫ u in (0 : ℝ)..1, τ₀ * Q_i ((u : ℂ) * τ₀) := by
  intro σ F w dw v₀ Q_i
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  let κ := fun ε s => ft14LightStageOptPot R.lift ε i z s
  let g := R.lift.rawMetric
  have hσA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun v : ℂ × ℂ => σ v.1 v.2) (0, s) := by
    intro s hs
    have hxs := (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hxA : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, s) :=
      AnalyticAt.pi fun a =>
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
    have e : (fun v : ℂ × ℂ => σ v.1 v.2) = fun v => d v.1 (R.lift.rayPoint v.1 i z v.2) :=
      funext fun v => by unfold σ sourceRayDensity; rw [hCan.2.2.2.2.1]
    rw [e]
    exact AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
      (f := fun v : ℂ × ℂ => (v.1, R.lift.rayPoint v.1 i z v.2))
      (hDen (R.lift.rayPoint 0 i z s) hxs).1 (analyticAt_fst.prod hxA)
  have hFA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ q r : Fin 2,
      AnalyticAt ℂ (fun v : ℂ × ℂ => F v.1 v.2 q r) (0, s) := fun s hs q r =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).2.2.1 q r
  have hFode_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (κ ε) (F ε) :=
    hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz
  have hσ0A : AnalyticAt ℂ (fun ε => σ ε 0) 0 := t55_slice_eps (hσA 0 (mem_ball_self hρ₀))
  have hσ0'A : AnalyticAt ℂ (fun ε => deriv (σ ε) 0) 0 :=
    t55_slice_eps (t55_hJC.2.1.2.1 (hσA 0 (mem_ball_self hρ₀)))
  have hw_eq : ∀ v : ℂ × ℂ,
      w v = σ v.1 v.2 - (F v.1 v.2 0 0 * σ v.1 0 + F v.1 v.2 0 1 * deriv (σ v.1) 0) := fun v => by
    simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet,
      σ, sourceRayDensity, Function.comp_def]
  have hdw_eq : ∀ v : ℂ × ℂ,
      dw v = deriv (σ v.1) v.2 - (F v.1 v.2 1 0 * σ v.1 0 + F v.1 v.2 1 1 * deriv (σ v.1) 0) :=
    fun v => by
      simp [dw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet,
        σ, sourceRayDensity, Function.comp_def]
  have hwA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ w (0, s) := fun s hs => by
    rw [show w = fun v => σ v.1 v.2 - (F v.1 v.2 0 0 * σ v.1 0 + F v.1 v.2 0 1 * deriv (σ v.1) 0)
      from funext hw_eq]
    exact (hσA s hs).fun_sub
      (((hFA s hs 0 0).fun_mul (AnalyticAt.comp (g := fun ε => σ ε 0) (f := Prod.fst) hσ0A analyticAt_fst)).fun_add
        ((hFA s hs 0 1).fun_mul (AnalyticAt.comp (g := fun ε => deriv (σ ε) 0) (f := Prod.fst) hσ0'A analyticAt_fst)))
  have hdwA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ dw (0, s) := fun s hs => by
    rw [show dw = fun v => deriv (σ v.1) v.2 - (F v.1 v.2 1 0 * σ v.1 0 + F v.1 v.2 1 1 * deriv (σ v.1) 0)
      from funext hdw_eq]
    exact (t55_hJC.2.1.2.1 (hσA s hs)).fun_sub
      (((hFA s hs 1 0).fun_mul (AnalyticAt.comp (g := fun ε => σ ε 0) (f := Prod.fst) hσ0A analyticAt_fst)).fun_add
        ((hFA s hs 1 1).fun_mul (AnalyticAt.comp (g := fun ε => deriv (σ ε) 0) (f := Prod.fst) hσ0'A analyticAt_fst)))
  have hw0_ev : (fun ε => w (ε, 0)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    hFode_ev.mono fun ε hFε => by
      obtain ⟨-, -, hinit, -⟩ := hFε
      have hinit' : F ε 0 = 1 := hinit
      dsimp only
      rw [hw_eq, hinit']; simp
  have hdw0_ev : (fun ε => dw (ε, 0)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    hFode_ev.mono fun ε hFε => by
      obtain ⟨-, -, hinit, -⟩ := hFε
      have hinit' : F ε 0 = 1 := hinit
      dsimp only
      rw [hdw_eq, hinit']; simp
  have hderiv_w : ∀ s ∈ ball (0 : ℂ) ρ₀,
      (fun ε => deriv (fun u => w (ε, u)) s) =ᶠ[𝓝 (0 : ℂ)] fun ε => dw (ε, s) := by
    intro s hs
    have hσs : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (σ ε) s :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (hσA s hs).eventually_analyticAt).mono fun ε hε =>
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => σ v.1 v.2) (f := fun u : ℂ => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
    filter_upwards [hFode_ev, hσs] with ε hFε hσε
    obtain ⟨-, -, -, hode⟩ := hFε
    have hlin : HasDerivAt (fun u => F ε u 0 0 * σ ε 0 + F ε u 0 1 * deriv (σ ε) 0)
        (F ε s 1 0 * σ ε 0 + F ε s 1 1 * deriv (σ ε) 0) s :=
      ((hode s hs 0).1.mul_const (σ ε 0)).add ((hode s hs 1).1.mul_const (deriv (σ ε) 0))
    have hd : HasDerivAt (fun u => w (ε, u)) (dw (ε, s)) s := by
      rw [show (fun u => w (ε, u)) = fun u => σ ε u - (F ε u 0 0 * σ ε 0 + F ε u 0 1 * deriv (σ ε) 0)
        from funext fun u => hw_eq (ε, u), hdw_eq]
      exact hσε.hasDerivAt.sub hlin
    exact hd.deriv
  have hκ0 : ∀ s ∈ ball (0 : ℂ) ρ₀, κ 0 s = 0 := by
    intro s hs
    have hxs := (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have haux_ev : R.lift.auxMetric 0 =ᶠ[𝓝 (R.lift.rayPoint 0 i z s)] fun _ => FixedTangent.metric :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hxs) fun y hy =>
        t55_hJC.2.2.2.2.2.2.1 C d B R hGraph hCan hy
    unfold κ ft14LightStageOptPot
    have hsum0 : ∑ a : Index, ∑ b : Index,
        generationRicci (R.lift.auxMetric 0) (R.lift.rayPoint 0 i z s) a b *
          deriv (R.lift.rayPoint 0 i z) s a * deriv (R.lift.rayPoint 0 i z) s b = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        rw [t55_hJC.2.2.2.2.2.2.2.2.2.1 haux_ev a b, t55_hJC.2.2.2.2.2.2.2.2.2.2.1]; ring
    rw [hsum0, mul_zero]
  have hκA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun ε => κ ε s) 0 := by
    intro s hs
    have hxs := (t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hA_an : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b)
        (0, R.lift.rayPoint 0 i z s) := fun a b =>
      hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hxs) a b
    have hAdet : (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z s)).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxs)).1
    have hRicJ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt =>
        generationRicci (R.lift.auxMetric p.1) p.2 a b) (0, R.lift.rayPoint 0 i z s) := fun a b =>
      t55_ricci_joint_analyticAt R.lift.auxMetric (R.lift.rayPoint 0 i z s) hA_an hAdet a b
    have hxA_s : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, s) :=
      fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
    have hxp_s : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z s) 0 :=
      AnalyticAt.pi fun a => t55_slice_eps (hxA_s a)
    have hxd_s : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) s a) 0 := fun a => by
      have h1 : AnalyticAt ℂ (fun ε => deriv (fun u => R.lift.rayPoint ε i z u a) s) 0 :=
        t55_slice_eps (t55_hJC.2.1.2.1 (hxA_s a))
      refine h1.congr ?_
      have hev_all : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b : Index,
          AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u b) s := by
        rw [Filter.eventually_all]; intro b
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
          (hxA_s b).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b)
            (f := fun u : ℂ => (ε, u)) hε (analyticAt_const.prod analyticAt_id)
      exact hev_all.mono fun ε hε => by
        have hpi : HasDerivAt (R.lift.rayPoint ε i z)
            (fun b => deriv (fun u => R.lift.rayPoint ε i z u b) s) s :=
          t55_hJC.2.1.1 fun b => (hε b).differentiableAt.hasDerivAt
        exact (congrFun hpi.deriv a).symm
    unfold κ ft14LightStageOptPot
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (R.lift.auxMetric p.1) p.2 a b)
          (f := fun ε => (ε, R.lift.rayPoint ε i z s)) (hRicJ a b)
          (analyticAt_id.prod hxp_s)).fun_mul (hxd_s a)).fun_mul (hxd_s b))
  -- Inhomogeneous ODE for `(w, dw)` mod `ε^(N + 2)`
  let rhs : ℂ → ℂ → ℂ := fun ε s =>
    σ ε s * ∑ b : Index, ∑ c : Index,
      generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c *
        deriv (R.lift.rayPoint ε i z) s b * deriv (R.lift.rayPoint ε i z) s c
  have hode_w : ∀ s ∈ ball (0 : ℂ) ρ₀,
      jetTrunc (N + 1) (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) =
        jetTrunc (N + 1) (fun ε => rhs ε s) := by
    intro s hs
    have hσds : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (deriv (σ ε)) s :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (t55_hJC.2.1.2.1 (hσA s hs)).eventually_analyticAt).mono fun ε hε =>
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (σ v.1) v.2) (f := fun u : ℂ => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hev : (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (deriv (σ ε)) s + κ ε s * σ ε s := by
      filter_upwards [hFode_ev, hσds] with ε hFε hσε
      obtain ⟨-, -, -, hode⟩ := hFε
      have hlin : HasDerivAt (fun u => F ε u 1 0 * σ ε 0 + F ε u 1 1 * deriv (σ ε) 0)
          (-(κ ε s * F ε s 0 0) * σ ε 0 + -(κ ε s * F ε s 0 1) * deriv (σ ε) 0) s :=
        ((hode s hs 0).2.mul_const (σ ε 0)).add ((hode s hs 1).2.mul_const (deriv (σ ε) 0))
      have hd : HasDerivAt (fun u => dw (ε, u))
          (deriv (deriv (σ ε)) s - (-(κ ε s * F ε s 0 0) * σ ε 0 +
            -(κ ε s * F ε s 0 1) * deriv (σ ε) 0)) s := by
        rw [show (fun u => dw (ε, u)) = fun u => deriv (σ ε) u -
          (F ε u 1 0 * σ ε 0 + F ε u 1 1 * deriv (σ ε) 0) from funext fun u => hdw_eq (ε, u)]
        exact hσε.hasDerivAt.sub hlin
      rw [hd.deriv, hw_eq]
      ring
    rw [t55_hJC.1.2.1 (N + 1) hev]
    exact t55_density_inhom_optical_ode C d B R hGraph hDen hCan hz hs
  -- Analyticity and order-`N` vanishing / order-`(N + 1)` evaluation of `rhs ε s`
  have hrhs_props : ∀ s ∈ ball (0 : ℂ) ρ₀,
      jetTrunc N (fun ε => rhs ε s) = 0 ∧
      ampTaylorCoeff (fun ε => rhs ε s) (N + 1) = Q_i s := by
    intro s hs
    obtain ⟨hx0_eq, hx0_in⟩ := t55_hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs
    have hxA_s : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, s) :=
      fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
    have hx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z s a) 0 :=
      fun a => t55_slice_eps (hxA_s a)
    have hxp_eps : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z s) 0 := AnalyticAt.pi hx_eps
    have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) s a) 0 := fun a => by
      have h1 : AnalyticAt ℂ (fun ε => deriv (fun u => R.lift.rayPoint ε i z u a) s) 0 :=
        t55_slice_eps (t55_hJC.2.1.2.1 (hxA_s a))
      refine h1.congr ?_
      have hev_all : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b : Index,
          AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u b) s := by
        rw [Filter.eventually_all]; intro b
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
          (hxA_s b).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b)
            (f := fun u : ℂ => (ε, u)) hε (analyticAt_const.prod analyticAt_id)
      exact hev_all.mono fun ε hε => by
        have hpi : HasDerivAt (R.lift.rayPoint ε i z)
            (fun b => deriv (fun u => R.lift.rayPoint ε i z u b) s) s :=
          t55_hJC.2.1.1 fun b => (hε b).differentiableAt.hasDerivAt
        exact (congrFun hpi.deriv a).symm
    have hg_an : ∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, R.lift.rayPoint 0 i z s) := fun a b =>
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hx0_in)).2 a b
    have hgdet : (g 0 (R.lift.rayPoint 0 i z s)).det ≠ 0 := by
      have hAdet : (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z s)).det ≠ 0 :=
        (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hx0_in)).1
      have hd0s : d 0 (R.lift.rayPoint 0 i z s) ≠ 0 := (hDen _ hx0_in).2.1
      have hAeq : R.lift.auxMetric 0 (R.lift.rayPoint 0 i z s) =
          (d 0 (R.lift.rayPoint 0 i z s) ^ 2) • g 0 (R.lift.rayPoint 0 i z s) := by
        dsimp only [g]; rw [hCan.2.2.2.2.2.1, hCan.2.2.2.2.2.2.1]
        unfold ft5RawOfAux; rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hd0s), one_smul]
      rw [hAeq, Matrix.det_smul] at hAdet
      exact right_ne_zero_of_mul hAdet
    have hPJ : ∀ b c : Index, AnalyticAt ℂ (fun p : ℂ × MPt =>
        generationTraceFreeSchouten (g p.1) p.2 b c) (0, R.lift.rayPoint 0 i z s) := fun b c =>
      t55_schouten_joint_analyticAt g _ hg_an hgdet b c
    have hP_eps : ∀ b c : Index, AnalyticAt ℂ (fun ε =>
        generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c) 0 := fun b c =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c)
        (f := fun ε => (ε, R.lift.rayPoint ε i z s)) (hPJ b c) (analyticAt_id.prod hxp_eps)
    have hP0_s : ∀ b c : Index, jetTrunc N (fun ε =>
        generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c) = 0 := fun b c =>
      t55_hJC.2.1.2.2.2.2.2.2.2.1 N (fun p => generationTraceFreeSchouten (g p.1) p.2 b c)
        (fun ε => R.lift.rayPoint ε i z s) (hPJ b c) hx_eps
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) fun y hy => hP_ball y hy b c)
    have hσsA : AnalyticAt ℂ (fun ε => σ ε s) 0 := t55_slice_eps (hσA s hs)
    have hSumA : AnalyticAt ℂ (fun ε => ∑ b : Index, ∑ c : Index,
        generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c *
          deriv (R.lift.rayPoint ε i z) s b * deriv (R.lift.rayPoint ε i z) s c) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((hP_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)
    have hSum0 : jetTrunc N (fun ε => ∑ b : Index, ∑ c : Index,
        generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c *
          deriv (R.lift.rayPoint ε i z) s b * deriv (R.lift.rayPoint ε i z) s c) = 0 := by
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((hP_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun c _ =>
        ((hP_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [t55_hJC.1.2.2.2.2.2.2.1 N ((hP_eps b c).fun_mul (hxd_eps b)) (hxd_eps c),
        t55_hJC.1.2.2.2.2.2.2.1 N (hP_eps b c) (hxd_eps b), hP0_s b c, zero_mul, zero_mul]
    refine ⟨?_, ?_⟩
    · rw [t55_hJC.1.2.2.2.2.2.2.1 N hσsA hSumA, hSum0, mul_zero]
    · rw [t55_ampTaylorCoeff_mul_of_jetTrunc_zero N hσsA hSumA hSum0]
      have hσ0_val : σ 0 s = d 0 (ft2RayPoint i z s) := by
        unfold σ sourceRayDensity; rw [hCan.2.2.2.2.1, hx0_eq]
      rw [hσ0_val]
      congr 1
      rw [t55_ampTaylorCoeff_sum Finset.univ _ (fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((hP_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)) (N + 1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [t55_ampTaylorCoeff_sum Finset.univ _ (fun c _ =>
        ((hP_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)) (N + 1)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have he : (fun ε => generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c *
            deriv (R.lift.rayPoint ε i z) s b * deriv (R.lift.rayPoint ε i z) s c) =
          fun ε => (deriv (R.lift.rayPoint ε i z) s b * deriv (R.lift.rayPoint ε i z) s c) *
            generationTraceFreeSchouten (g ε) (R.lift.rayPoint ε i z s) b c := funext fun ε => by ring
      rw [he, t55_ampTaylorCoeff_mul_of_jetTrunc_zero N ((hxd_eps b).fun_mul (hxd_eps c))
        (hP_eps b c) (hP0_s b c)]
      have hcomp := t55_ampTaylorCoeff_comp_of_jetTrunc_zero N
        (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c)
        (fun ε => R.lift.rayPoint ε i z s) (hPJ b c) hxp_eps
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) fun y hy => hP_ball y hy b c)
      rw [hcomp, hx0_eq, t55_flat_ray_deriv C d B R hGraph hCan hz hs]
      ring
  -- Order-`N` vanishing of `(w, dw)` by induction on `m ≤ N`
  have hwdw_zero : ∀ m : ℕ, m ≤ N → ∀ s ∈ ball (0 : ℂ) ρ₀,
      jetTrunc m (fun ε => w (ε, s)) = 0 ∧ jetTrunc m (fun ε => dw (ε, s)) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hdw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc 0 (fun ε => dw (ε, s)) = 0 := by
        refine t55_hJC.2.1.2.2.2.2.2.1 0 hρ₀ hdwA
          ((t55_hJC.1.2.1 0 hdw0_ev).trans (t55_hJC.1.2.2.2.1 0)) fun s hs => ?_
        have hode0 : jetTrunc 0 (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) = 0 := by
          rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0]
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          have heq := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 (hode_w s hs) 0 (Nat.zero_le _)
          exact heq.trans ((t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _).1 (hrhs_props s hs).1 0 (Nat.zero_le _))
        have hder_A : AnalyticAt ℂ (fun ε => deriv (fun u => dw (ε, u)) s) 0 :=
          t55_slice_eps (t55_hJC.2.1.2.1 (hdwA s hs))
        have hw_sA : AnalyticAt ℂ (fun ε => w (ε, s)) 0 := t55_slice_eps (hwA s hs)
        rw [t55_hJC.1.2.2.2.2.2.1 0 hder_A ((hκA s hs).fun_mul hw_sA)] at hode0
        have hκw0 : jetTrunc 0 (fun ε => κ ε s * w (ε, s)) = 0 := by
          rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0]
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp [ampTaylorCoeff, hκ0 s hs]
        rwa [hκw0, add_zero] at hode0
      have hw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc 0 (fun ε => w (ε, s)) = 0 :=
        t55_hJC.2.1.2.2.2.2.2.1 0 hρ₀ hwA
          ((t55_hJC.1.2.1 0 hw0_ev).trans (t55_hJC.1.2.2.2.1 0)) fun s hs =>
          (t55_hJC.1.2.1 0 (hderiv_w s hs)).trans (hdw_z s hs)
      exact fun s hs => ⟨hw_z s hs, hdw_z s hs⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hdw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc (m + 1) (fun ε => dw (ε, s)) = 0 := by
        refine t55_hJC.2.1.2.2.2.2.2.1 (m + 1) hρ₀ hdwA
          ((t55_hJC.1.2.1 (m + 1) hdw0_ev).trans (t55_hJC.1.2.2.2.1 (m + 1))) fun s hs => ?_
        have hode_m : jetTrunc (m + 1) (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) = 0 := by
          rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m + 1)]
          intro k hk
          have heq := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 (hode_w s hs) k (by omega)
          exact heq.trans ((t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _).1 (hrhs_props s hs).1 k (by omega))
        have hder_A : AnalyticAt ℂ (fun ε => deriv (fun u => dw (ε, u)) s) 0 :=
          t55_slice_eps (t55_hJC.2.1.2.1 (hdwA s hs))
        have hw_sA : AnalyticAt ℂ (fun ε => w (ε, s)) 0 := t55_slice_eps (hwA s hs)
        rw [t55_hJC.1.2.2.2.2.2.1 (m + 1) hder_A ((hκA s hs).fun_mul hw_sA)] at hode_m
        have hκw0 : jetTrunc (m + 1) (fun ε => κ ε s * w (ε, s)) = 0 :=
          t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m (hκA s hs) hw_sA (hκ0 s hs) (hprev s hs).1
        rwa [hκw0, add_zero] at hode_m
      have hw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc (m + 1) (fun ε => w (ε, s)) = 0 :=
        t55_hJC.2.1.2.2.2.2.2.1 (m + 1) hρ₀ hwA
          ((t55_hJC.1.2.1 (m + 1) hw0_ev).trans (t55_hJC.1.2.2.2.1 (m + 1))) fun s hs =>
          (t55_hJC.1.2.1 (m + 1) (hderiv_w s hs)).trans (hdw_z s hs)
      exact fun s hs => ⟨hw_z s hs, hdw_z s hs⟩
  -- Order-`(N + 1)` scalar ODE `W'(s) = dW(s)`, `dW'(s) = Q_i(s)`, `W(0) = dW(0) = 0`
  let W_i : ℂ → ℂ := fun s => ampTaylorCoeff (fun ε => w (ε, s)) (N + 1)
  let dW_i : ℂ → ℂ := fun s => ampTaylorCoeff (fun ε => dw (ε, s)) (N + 1)
  have hW_0 : W_i 0 = 0 := by
    have h := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1
      (t55_hJC.1.2.1 (N + 1) hw0_ev) (N + 1) le_rfl
    exact h.trans (by simp [ampTaylorCoeff])
  have hdW_0 : dW_i 0 = 0 := by
    have h := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1
      (t55_hJC.1.2.1 (N + 1) hdw0_ev) (N + 1) le_rfl
    exact h.trans (by simp [ampTaylorCoeff])
  have hW_an : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ W_i s ∧ deriv W_i s = dW_i s := fun s hs => by
    obtain ⟨hA, hd⟩ := t55_hJC.2.1.2.2.1 (hwA s hs) (N + 1)
    have hcon := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1
      (t55_hJC.1.2.1 (N + 1) (hderiv_w s hs)) (N + 1) le_rfl
    exact ⟨hA, hd.trans hcon⟩
  have hdW_an : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ dW_i s ∧ deriv dW_i s = Q_i s := fun s hs => by
    obtain ⟨hA, hd⟩ := t55_hJC.2.1.2.2.1 (hdwA s hs) (N + 1)
    have hder_A : AnalyticAt ℂ (fun ε => deriv (fun u => dw (ε, u)) s) 0 :=
      t55_slice_eps (t55_hJC.2.1.2.1 (hdwA s hs))
    have hw_sA : AnalyticAt ℂ (fun ε => w (ε, s)) 0 := t55_slice_eps (hwA s hs)
    have hκw0 : jetTrunc (N + 1) (fun ε => κ ε s * w (ε, s)) = 0 :=
      t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 N (hκA s hs) hw_sA (hκ0 s hs)
        (hwdw_zero N le_rfl s hs).1
    have hode_s := hode_w s hs
    rw [t55_hJC.1.2.2.2.2.2.1 (N + 1) hder_A ((hκA s hs).fun_mul hw_sA), hκw0, add_zero] at hode_s
    have hcoeff := (t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hode_s (N + 1) le_rfl
    exact ⟨hA, hd.trans (hcoeff.trans (hrhs_props s hs).2)⟩
  refine ⟨fun s hs => ⟨hwA s hs, hdwA s hs⟩, hwdw_zero N le_rfl, fun τ₀ hτ₀ => ?_⟩
  -- Integrate along `u ∈ [0, 1]` using the Fundamental Theorem of Calculus
  have hmem : ∀ u ∈ Set.uIcc (0 : ℝ) 1, ((u : ℂ) * τ₀) ∈ ball (0 : ℂ) ρ₀ := fun u hu => by
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    have hτ_lt : ‖τ₀‖ < ρ₀ := mem_ball_zero_iff.1 hτ₀
    calc u * ‖τ₀‖ ≤ 1 * ‖τ₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg τ₀)
      _ = ‖τ₀‖ := one_mul _
      _ < ρ₀ := hτ_lt
  have hQ_cont : ContinuousOn (fun u : ℝ => Q_i ((u : ℂ) * τ₀)) (Set.uIcc 0 1) := by
    have hQ_eq : Set.EqOn (fun u : ℝ => Q_i ((u : ℂ) * τ₀))
        (fun u : ℝ => deriv dW_i ((u : ℂ) * τ₀)) (Set.uIcc 0 1) := fun u hu =>
      (hdW_an _ (hmem u hu)).2.symm
    refine ContinuousOn.congr ?_ hQ_eq
    intro u hu
    have hda : AnalyticAt ℂ (deriv dW_i) ((u : ℂ) * τ₀) := (hdW_an _ (hmem u hu)).1.deriv
    have hcomp : ContinuousAt (fun t : ℝ => deriv dW_i ((t : ℂ) * τ₀)) u :=
      ContinuousAt.comp (g := deriv dW_i) (f := fun t : ℝ => (t : ℂ) * τ₀) hda.continuousAt
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    exact hcomp.continuousWithinAt
  have hderiv_comp : ∀ (f f' : ℂ → ℂ),
      (∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ f s ∧ deriv f s = f' s) →
      ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f ((t : ℂ) * τ₀)) (τ₀ * f' ((u : ℂ) * τ₀)) u := fun f f' hf u hu => by
    obtain ⟨hfA, hfd⟩ := hf _ (hmem u hu)
    have h1 : HasDerivAt f (f' ((u : ℂ) * τ₀)) ((u : ℂ) * τ₀) :=
      hfd ▸ hfA.differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ => w * τ₀) τ₀ (u : ℂ) := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (u : ℂ)).mul_const τ₀
    have h2 := h1.scomp_of_eq (u : ℂ) hmul rfl
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
      simpa using (hasDerivAt_id' u).ofReal_comp
    have h4 := h2.scomp_of_eq u h3 rfl
    rw [smul_eq_mul, smul_eq_mul, one_mul] at h4
    exact h4
  constructor
  · -- Formula for `W_i τ₀` via `g₂(u) = W_i(u τ₀) + (1 - u) τ₀ dW_i(u τ₀)`
    have hg2_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => W_i ((t : ℂ) * τ₀) + (1 - (t : ℂ)) * τ₀ * dW_i ((t : ℂ) * τ₀))
          ((1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀)) u := fun u hu => by
      have hW_u := hderiv_comp W_i dW_i hW_an u hu
      have hdW_u := hderiv_comp dW_i Q_i hdW_an u hu
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
        simpa using (hasDerivAt_id' u).ofReal_comp
      have hcoef : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * τ₀) (-τ₀) u := by
        simpa only [neg_mul, one_mul] using (h3.const_sub (1 : ℂ)).mul_const τ₀
      have hsum := hW_u.add (hcoef.mul hdW_u)
      have halg : τ₀ * dW_i ((u : ℂ) * τ₀) + (-τ₀ * dW_i ((u : ℂ) * τ₀) +
          (1 - (u : ℂ)) * τ₀ * (τ₀ * Q_i ((u : ℂ) * τ₀))) =
          (1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀) := by ring
      rwa [halg] at hsum
    have hint2 : IntervalIntegrable
        (fun u : ℝ => (1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul
        continuousOn_const).mul hQ_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg2_deriv hint2
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_self,
      add_zero, sub_zero, hW_0, hdW_0, mul_zero] at hftc
    exact hftc.symm
  · -- Formula for `dW_i τ₀` via `g₁(u) = dW_i(u τ₀)`
    have hg1_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => dW_i ((t : ℂ) * τ₀)) (τ₀ * Q_i ((u : ℂ) * τ₀)) u :=
      hderiv_comp dW_i Q_i hdW_an
    have hint1 : IntervalIntegrable (fun u : ℝ => τ₀ * Q_i ((u : ℂ) * τ₀)) MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul hQ_cont).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg1_deriv hint1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, hdW_0, sub_zero] at hftc
    exact hftc.symm

/-! ## Section 6: Overlap defect assembly (`T_5_5_trial_ray_ode_defect_v1`) -/

private theorem t55_trial_ray_ode_defect_main
    [TrialRayHyp T_5_7_strict_contact_multiplier_v1]
    [TrialRayHyp T_5_4_normal_tractor_prolongation_v1]
    [TrialRayHyp T_5_ft14_step_jet_calculus_v1]
    [TrialRayHyp T_5_moser_local_moving_contact_v1]
    [TrialRayHyp T_6_amp_coeff_spatial_deriv]
    [TrialRayHyp T_6_2_jet_vanishing_factor]
    [TrialRayHyp T_6_jet_multivariate_comp_inner]
    [TrialRayHyp T_6_jet_trunc_residue] :
    T_5_5_trial_ray_ode_defect_v1 := by
  intro N P trial_d r_pt r_dir ρ₀ d_trial T_read hP hGraph hCG hDen hCan hP_nhds T_strict g_trial
  have hStrict : IsStrictSourceContactMultiplierV2 trial_d T_strict :=
    t55_hStrict.2.2.1 trial_d T_strict hP hGraph hCG (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hP_ball : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x b c) = 0 :=
    t55_schouten_prev_zero_on_ball trial_d d_trial T_read hGraph hDen hCan hP_nhds
  -- Per-overlap reduction of `finiteSourceOpticalDefect T_strict.lift` to `(w(τ), c_trial * dw(τ))`
  have hoverlap : ∀ (i j : K5Chart) {z : P9Pt}, z ∈ trial_d.overlap i j →
      (∀ q : Fin 2, jetTrunc N (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z q) = 0) ∧
      let τ₀ : ℂ := ft2HitTime i j z
      let v₀ : MPt := ft2RayDir i z
      let Q_i : ℂ → ℂ := fun s =>
        d_trial 0 (ft2RayPoint i z s) *
          ∑ b : Index, ∑ c : Index,
            ampTaylorCoeff
              (fun ε => generationTraceFreeSchouten (g_trial ε) (ft2RayPoint i z s) b c)
              (N + 1) * v₀ b * v₀ c
      trialActualDefectAtOrder N T_strict i j z 0 =
        ∫ u in (0 : ℝ)..1, (1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀) ∧
      trialActualDefectAtOrder N T_strict i j z 1 =
        k5Multiplier i j z * ∫ u in (0 : ℝ)..1, τ₀ * Q_i ((u : ℂ) * τ₀) := by
    intro i j z hz
    let φ := ft4PolyTransition trial_d.point
    let c_tr := strictContactMultiplier trial_d
    let τ : ℂ → ℂ := fun ε => T_read.lift.hitTime ε i j z
    let x_i : ℂ → ℂ → MPt := fun ε t => T_read.lift.rayPoint ε i z t
    let x_j : ℂ → ℂ → MPt := fun ε s => T_read.lift.rayPoint ε j (φ ε i j z) s
    let v_i : ℂ → MPt := fun ε => deriv (x_i ε) (τ ε)
    let v_j : ℂ → MPt := fun ε => deriv (x_j ε) 0
    let σ := fun ε s => sourceRayDensity T_read.lift ε i z s
    let F := fun ε s => T_read.lift.fundamental ε i s z
    let w : ℂ × ℂ → ℂ := fun v =>
      σ v.1 v.2 - ((F v.1 v.2).mulVec (finiteSourceState T_read.lift v.1 i z)) 0
    let dw : ℂ × ℂ → ℂ := fun v =>
      deriv (σ v.1) v.2 - ((F v.1 v.2).mulVec (finiteSourceState T_read.lift v.1 i z)) 1
    have hfit := hGraph.2.2.2.2.2.2.2.2.2
    have hρ₀ : 0 < ρ₀ := hfit.1
    have hres_pt := t55_hJC.2.2.2.1 trial_d hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
    have hz_ch : z ∈ trial_d.chart i := (hGraph.1.2.1 i j).2 hz
    have hφ0 : φ 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
    have hw_ch : k5Transition i j z ∈ trial_d.chart j := by
      have hres_w : (fun m => residue (N + 1) (trial_d.point i j z m)) = k5Transition i j z := by
        rw [← hφ0]; funext m; exact (t55_hJC.1.1 (N + 1) _).symm
      exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
    have hw_base : φ 0 i j z ∈ readoutRayBase trial_d T_read j := by
      right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
    have hy0_in : x_j 0 0 ∈ ball (0 : MPt) r_pt := by
      change T_read.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt
      rw [hφ0]
      exact (t55_hJC.2.2.2.2.2.2.2.2.1 trial_d d_trial ft14LightConstBundle T_read
        hGraph hCan hw_ch (mem_ball_self hρ₀)).2
    have hτ0_eq : τ 0 = ft2HitTime i j z := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
    have hτ0_in : τ 0 ∈ ball (0 : ℂ) ρ₀ := by
      rw [hτ0_eq, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
    have hφ_eps : AnalyticAt ℂ (fun ε => φ ε i j z) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 i j p.2) (f := fun ε : ℂ => (ε, z))
        ((t55_hMoser.1 trial_d hGraph.1).1 i j 0 z hz) (analyticAt_id.prod analyticAt_const)
    have hτA : AnalyticAt ℂ τ 0 := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
    have hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × ℂ => x_i p.1 p.2 a) (0, t) := fun t ht a =>
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).1 a
    have hxj_A : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => x_j p.1 p.2 a) (0, 0) := fun a =>
      AnalyticAt.comp (g := fun p : ℂ × P9Pt × ℂ => T_read.lift.rayPoint p.1 j p.2.1 p.2.2 a)
        (f := fun p : ℂ × ℂ => (p.1, φ p.1 i j z, p.2))
        ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
        (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst)
          hφ_eps analyticAt_fst).prod analyticAt_snd))
    have hxiτ_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_i ε (τ ε) a) 0 := fun a =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 a) (f := fun ε => (ε, τ ε))
        (hxi_A _ hτ0_in a) (analyticAt_id.prod hτA)
    have hxj0_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_j ε 0 a) 0 := fun a => t55_slice_eps (hxj_A a)
    have hland : ∀ a : Index, jetTrunc (N + 1) (fun ε => x_i ε (τ ε) a) =
        jetTrunc (N + 1) (fun ε => x_j ε 0 a) := by
      intro a
      have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 a
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL
      exact hL
    have hxiτ_0 : x_i 0 (τ 0) = x_j 0 0 := funext fun a => by
      have hr := congrArg (residue (N + 1)) (hland a)
      rwa [t55_hRes, t55_hRes] at hr
    have hvi_coord : ∀ a : Index, (fun ε => v_i ε a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun t => x_i ε t a) (τ ε) := fun a => by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun t => x_i ε t c) (τ ε) := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk hτA.continuousAt).eventually
          (hxi_A _ hτ0_in c).eventually_analyticAt).mono fun ε hε =>
            AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 c) (f := fun t => (ε, t)) hε
              (analyticAt_const.prod analyticAt_id)
      exact hev.mono fun ε hε =>
        congrFun (t55_hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv a
    have hvj_coord : ∀ a : Index, (fun ε => v_j ε a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun s => x_j ε s a) 0 := fun a => by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun s => x_j ε s c) 0 := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
          (hxj_A c).eventually_analyticAt).mono fun ε hε =>
            AnalyticAt.comp (g := fun p : ℂ × ℂ => x_j p.1 p.2 c) (f := fun s => (ε, s)) hε
              (analyticAt_const.prod analyticAt_id)
      exact hev.mono fun ε hε =>
        congrFun (t55_hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv a
    have hvi_A : ∀ a : Index, AnalyticAt ℂ (fun ε => v_i ε a) 0 := fun a =>
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun t => x_i p.1 t a) p.2)
        (f := fun ε => (ε, τ ε)) (t55_hJC.2.1.2.1 (hxi_A _ hτ0_in a))
        (analyticAt_id.prod hτA)).congr (hvi_coord a).symm
    have hvj_A : ∀ a : Index, AnalyticAt ℂ (fun ε => v_j ε a) 0 := fun a =>
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s => x_j p.1 s a) p.2)
        (f := fun ε => (ε, (0 : ℂ))) (t55_hJC.2.1.2.1 (hxj_A a))
        (analyticAt_id.prod analyticAt_const)).congr (hvj_coord a).symm
    have hcollinear : ∀ a : Index,
        jetTrunc (N + 1) (fun ε => v_j ε a) =
          jetTrunc (N + 1) (fun ε => c_tr ε i j z * v_i ε a) := fun a =>
      t55_hStrict.2.2.2.1 trial_d trial_d.density d_trial hP hGraph hCG T_read hCan hz a
    -- Discrepancy properties along ray `i`
    obtain ⟨hwdw_A, hwdw_N, hwdw_int⟩ :=
      t55_fundamental_discrepancy_order_succ trial_d d_trial ft14LightConstBundle T_read
        hGraph hDen hCan hP_ball hz_ch
    have hw_τ_A : AnalyticAt ℂ (fun ε => w (ε, τ ε)) 0 :=
      AnalyticAt.comp (g := w) (f := fun ε => (ε, τ ε)) (hwdw_A _ hτ0_in).1 (analyticAt_id.prod hτA)
    have hdw_τ_A : AnalyticAt ℂ (fun ε => dw (ε, τ ε)) 0 :=
      AnalyticAt.comp (g := dw) (f := fun ε => (ε, τ ε)) (hwdw_A _ hτ0_in).2 (analyticAt_id.prod hτA)
    have hc_eps : AnalyticAt ℂ (fun ε => c_tr ε i j z) 0 :=
      t55_slice_eps (hStrict.1.1 i j z hz).1
    have hc_0 : c_tr 0 i j z = k5Multiplier i j z := (hStrict.1.1 i j z hz).2
    have hd_A : AnalyticAt ℂ (fun p : ℂ × MPt => d_trial p.1 p.2) (0, x_j 0 0) := (hDen _ hy0_in).1
    have hdj_A : AnalyticAt ℂ (fun ε => d_trial ε (x_j ε 0)) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_trial p.1 p.2) (f := fun ε => (ε, x_j ε 0))
        hd_A (analyticAt_id.prod (AnalyticAt.pi hxj0_A))
    have hdi_A : AnalyticAt ℂ (fun ε => d_trial ε (x_i ε (τ ε))) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_trial p.1 p.2) (f := fun ε => (ε, x_i ε (τ ε)))
        (hxiτ_0.symm ▸ hd_A) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
    -- Slot `q = 0`: `jetTrunc (N + 1) (defect 0) = jetTrunc (N + 1) (w (ε, τ ε))`
    have hdef0_eq : jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z 0) =
        jetTrunc (N + 1) (fun ε => w (ε, τ ε)) := by
      have hrw : (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z 0) =
          fun ε => (d_trial ε (x_j ε 0) - d_trial ε (x_i ε (τ ε))) + w (ε, τ ε) := funext fun ε => by
        have hdef : finiteSourceOpticalDefect T_strict.lift ε i j z 0 =
            finiteSourceState T_read.lift ε j (φ ε i j z) 0 -
              ((F ε (τ ε)).mulVec (finiteSourceState T_read.lift ε i z)) 0 := by
          change finiteSourceState T_read.lift ε j (φ ε i j z) 0 -
            ((!![1, 0; 0, c_tr ε i j z] * F ε (τ ε)).mulVec
              (finiteSourceState T_read.lift ε i z)) 0 = _
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
        have hstj : finiteSourceState T_read.lift ε j (φ ε i j z) 0 = d_trial ε (x_j ε 0) := by
          change T_read.lift.density ε (x_j ε 0) = _; rw [hCan.2.2.2.2.1]
        have hσi : σ ε (τ ε) = d_trial ε (x_i ε (τ ε)) := by
          unfold σ sourceRayDensity; rw [hCan.2.2.2.2.1]
        rw [hdef, hstj]; dsimp only [w]; rw [hσi]; ring
      rw [hrw, t55_hJC.1.2.2.2.2.2.1 (N + 1) (hdj_A.fun_sub hdi_A) hw_τ_A,
        t55_hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hdj_A hdi_A,
        t55_hCompIn Index (N + 1) (fun p => d_trial p.1 p.2)
          (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
          (hxiτ_0.symm ▸ hd_A) (funext hland),
        sub_self, zero_add]
    -- Slot `q = 1`: `jetTrunc (N + 1) (defect 1) = jetTrunc (N + 1) (c_tr ε i j z * dw (ε, τ ε))`
    have hdef1_eq : jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z 1) =
        jetTrunc (N + 1) (fun ε => c_tr ε i j z * dw (ε, τ ε)) := by
      let dpd : ℂ × MPt → Index → ℂ := fun p a => fderiv ℂ (fun u => d_trial p.1 u) p.2 (Pi.single a 1)
      have hdpdA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => dpd p a) (0, x_j 0 0) := fun a =>
        t55_spatial_fderiv_analyticAt hd_A (Pi.single a 1)
      have hdpd_jA : ∀ a : Index, AnalyticAt ℂ (fun ε => dpd (ε, x_j ε 0) a) 0 := fun a =>
        AnalyticAt.comp (g := fun p => dpd p a) (f := fun ε => (ε, x_j ε 0))
          (hdpdA a) (analyticAt_id.prod (AnalyticAt.pi hxj0_A))
      have hdpd_iA : ∀ a : Index, AnalyticAt ℂ (fun ε => dpd (ε, x_i ε (τ ε)) a) 0 := fun a =>
        AnalyticAt.comp (g := fun p => dpd p a) (f := fun ε => (ε, x_i ε (τ ε)))
          (hxiτ_0.symm ▸ hdpdA a) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
      have hst1_ev : (fun ε => finiteSourceState T_read.lift ε j (φ ε i j z) 1) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ a : Index, dpd (ε, x_j ε 0) a * v_j ε a := by
        have hev1 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
          (AnalyticAt.pi hxj_A).eventually_analyticAt
        have hev2 := (continuousAt_id.prodMk (AnalyticAt.pi hxj0_A).continuousAt).eventually
          hd_A.eventually_analyticAt
        filter_upwards [hev1, hev2] with ε h1ε h2ε
        have hx_diff : DifferentiableAt ℂ (x_j ε) 0 :=
          (h1ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
        have hd_diff : DifferentiableAt ℂ (d_trial ε) (x_j ε 0) :=
          (h2ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
        change deriv (fun s => T_read.lift.density ε (x_j ε s)) 0 = _
        have hcomp : HasDerivAt (fun s => d_trial ε (x_j ε s))
            (fderiv ℂ (d_trial ε) (x_j ε 0) (deriv (x_j ε) 0)) 0 :=
          hd_diff.hasFDerivAt.comp_hasDerivAt 0 hx_diff.hasDerivAt
        rw [hCan.2.2.2.2.1, hcomp.deriv]
        have hdecomp : v_j ε = ∑ a : Index, v_j ε a • (Pi.single a (1 : ℂ) : MPt) := by
          funext b; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [show deriv (x_j ε) 0 = v_j ε from rfl, hdecomp, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hopt1_ev : (fun ε => deriv (σ ε) (τ ε)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ a : Index, dpd (ε, x_i ε (τ ε)) a * v_i ε a := by
        have hev1 := (continuousAt_id.prodMk hτA.continuousAt).eventually
          (AnalyticAt.pi (hxi_A _ hτ0_in)).eventually_analyticAt
        have hev2 := (continuousAt_id.prodMk (AnalyticAt.pi hxiτ_A).continuousAt).eventually
          (hxiτ_0.symm ▸ hd_A).eventually_analyticAt
        filter_upwards [hev1, hev2] with ε h1ε h2ε
        have hx_diff : DifferentiableAt ℂ (x_i ε) (τ ε) :=
          (h1ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
        have hd_diff : DifferentiableAt ℂ (d_trial ε) (x_i ε (τ ε)) :=
          (h2ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
        change deriv (fun s => T_read.lift.density ε (x_i ε s)) (τ ε) = _
        have hcomp : HasDerivAt (fun s => d_trial ε (x_i ε s))
            (fderiv ℂ (d_trial ε) (x_i ε (τ ε)) (deriv (x_i ε) (τ ε))) (τ ε) :=
          hd_diff.hasFDerivAt.comp_hasDerivAt (τ ε) hx_diff.hasDerivAt
        rw [hCan.2.2.2.2.1, hcomp.deriv]
        have hdecomp : v_i ε = ∑ a : Index, v_i ε a • (Pi.single a (1 : ℂ) : MPt) := by
          funext b; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [show deriv (x_i ε) (τ ε) = v_i ε from rfl, hdecomp, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hst1_A : AnalyticAt ℂ (fun ε => finiteSourceState T_read.lift ε j (φ ε i j z) 1) 0 :=
        (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdpd_jA a).fun_mul (hvj_A a)).congr hst1_ev.symm
      have hopt1_A : AnalyticAt ℂ (fun ε => deriv (σ ε) (τ ε)) 0 :=
        (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdpd_iA a).fun_mul (hvi_A a)).congr hopt1_ev.symm
      have hrw : (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z 1) =
          fun ε => (finiteSourceState T_read.lift ε j (φ ε i j z) 1 - c_tr ε i j z * deriv (σ ε) (τ ε)) +
            c_tr ε i j z * dw (ε, τ ε) := funext fun ε => by
        have hdef : finiteSourceOpticalDefect T_strict.lift ε i j z 1 =
            finiteSourceState T_read.lift ε j (φ ε i j z) 1 -
              c_tr ε i j z * ((F ε (τ ε)).mulVec (finiteSourceState T_read.lift ε i z)) 1 := by
          change finiteSourceState T_read.lift ε j (φ ε i j z) 1 -
            ((!![1, 0; 0, c_tr ε i j z] * F ε (τ ε)).mulVec
              (finiteSourceState T_read.lift ε i z)) 1 = _
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hdef]; dsimp only [dw]; ring
      have hcancel : jetTrunc (N + 1) (fun ε =>
          finiteSourceState T_read.lift ε j (φ ε i j z) 1 - c_tr ε i j z * deriv (σ ε) (τ ε)) = 0 := by
        rw [t55_hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hst1_A (hc_eps.fun_mul hopt1_A),
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps hopt1_A,
          t55_hJC.1.2.1 (N + 1) hst1_ev, t55_hJC.1.2.1 (N + 1) hopt1_ev,
          t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ => (hdpd_jA a).fun_mul (hvj_A a)),
          t55_hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ => (hdpd_iA a).fun_mul (hvi_A a)),
          Finset.mul_sum]
        refine sub_eq_zero.2 (Finset.sum_congr rfl fun a _ => ?_)
        rw [t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hdpd_jA a) (hvj_A a),
          t55_hJC.1.2.2.2.2.2.2.1 (N + 1) (hdpd_iA a) (hvi_A a),
          hcollinear a, t55_hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hvi_A a)]
        have hdpd_eq := t55_hCompIn Index (N + 1) (fun p => dpd p a)
          (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
          (hxiτ_0.symm ▸ hdpdA a) (funext hland)
        rw [hdpd_eq]; ring
      rw [hrw, t55_hJC.1.2.2.2.2.2.1 (N + 1) (hst1_A.fun_sub (hc_eps.fun_mul hopt1_A))
        (hc_eps.fun_mul hdw_τ_A), hcancel, zero_add]
    -- Order-`N` vanishing of `w (ε, τ ε)` and `dw (ε, τ ε)`
    have hw_τ_N : jetTrunc N (fun ε => w (ε, τ ε)) = 0 :=
      t55_hJC.2.1.2.2.2.2.2.2.2.2.1 N w τ (hwdw_A _ hτ0_in).1 hτA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun s hs => (hwdw_N s hs).1)
    have hdw_τ_N : jetTrunc N (fun ε => dw (ε, τ ε)) = 0 :=
      t55_hJC.2.1.2.2.2.2.2.2.2.2.1 N dw τ (hwdw_A _ hτ0_in).2 hτA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun s hs => (hwdw_N s hs).2)
    have hdef_N : ∀ q : Fin 2, jetTrunc N (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z q) = 0 := by
      intro q
      rw [t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N]
      intro k hk
      fin_cases q
      · exact ((t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hdef0_eq k (by omega)).trans
          ((t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _).1 hw_τ_N k hk)
      · have hc_dw_N : jetTrunc N (fun ε => c_tr ε i j z * dw (ε, τ ε)) = 0 := by
          rw [t55_hJC.1.2.2.2.2.2.2.1 N hc_eps hdw_τ_A, hdw_τ_N, mul_zero]
        exact ((t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hdef1_eq k (by omega)).trans
          ((t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _).1 hc_dw_N k hk)
    -- Order-`(N + 1)` integral formulas
    obtain ⟨hint0, hint1⟩ := hwdw_int (τ 0) hτ0_in
    refine ⟨hdef_N, ?_, ?_⟩
    · change ampTaylorCoeff (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z 0) (N + 1) = _
      rw [(t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hdef0_eq (N + 1) le_rfl,
        t55_ampTaylorCoeff_comp_of_jetTrunc_zero N w τ (hwdw_A _ hτ0_in).1 hτA
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun s hs => (hwdw_N s hs).1),
        hint0, hτ0_eq]
    · change ampTaylorCoeff (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z 1) (N + 1) = _
      rw [(t55_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hdef1_eq (N + 1) le_rfl,
        t55_ampTaylorCoeff_mul_of_jetTrunc_zero N hc_eps hdw_τ_A hdw_τ_N,
        hc_0,
        t55_ampTaylorCoeff_comp_of_jetTrunc_zero N dw τ (hwdw_A _ hτ0_in).2 hτA
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun s hs => (hwdw_N s hs).2),
        hint1, hτ0_eq]
  exact ⟨hStrict, fun i j z hz => (hoverlap i j hz).1, fun i j z hz => (hoverlap i j hz).2⟩

@[expose] public section

theorem S_5_5_trial_ray_ode_defect_v1_v1
    (h_strict : T_5_7_strict_contact_multiplier_v1)
    (h_prolong : T_5_4_normal_tractor_prolongation_v1)
    (h_jc : T_5_ft14_step_jet_calculus_v1)
    (h_moser : T_5_moser_local_moving_contact_v1)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_van : T_6_2_jet_vanishing_factor)
    (h_comp : T_6_jet_multivariate_comp_inner)
    (h_res : T_6_jet_trunc_residue) :
    T_5_5_trial_ray_ode_defect_v1 := by
  have : TrialRayHyp T_5_7_strict_contact_multiplier_v1 := ⟨h_strict⟩
  have : TrialRayHyp T_5_4_normal_tractor_prolongation_v1 := ⟨h_prolong⟩
  have : TrialRayHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_jc⟩
  have : TrialRayHyp T_5_moser_local_moving_contact_v1 := ⟨h_moser⟩
  have : TrialRayHyp T_6_amp_coeff_spatial_deriv := ⟨h_amp⟩
  have : TrialRayHyp T_6_2_jet_vanishing_factor := ⟨h_van⟩
  have : TrialRayHyp T_6_jet_multivariate_comp_inner := ⟨h_comp⟩
  have : TrialRayHyp T_6_jet_trunc_residue := ⟨h_res⟩
  intro N P trial_d r_pt r_dir ρ₀ d_trial T_read hP hGraph hCG hDen hCan hP_nhds
  exact t55_trial_ray_ode_defect_main trial_d d_trial T_read hP hGraph hCG hDen hCan hP_nhds

end

end ProjectiveTwistorEinsteinGerms.Cards

end
